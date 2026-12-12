import Owl2Verify.SemWeb.Full.ActivityPub.Base
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.State

  The server-state datatype of the state machine, the parameters (`Env`), the implementation
  choices the document leaves open (`Config`), state edits as data (`Edit`, `Server.apply`),
  and the document's pure algorithms: object and actor rules (3, 3.1, 3.3, 4, 4.1), collections
  (5), visibility (3.2, 5.1, 5.2, 5.6, 4.1 sharedInbox), partial update (6.3.1), tombstones
  (6.4), delivery targeting (7.1, 7.1.1, 7.1.3) and the inbox-forwarding conditions (7.1.2).
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-! ## Parameters -/

/-- Everything ActivityPub delegates to other specifications, or to the rest of the network,
as explicit parameters.  `fetch` is the network: the answer a remote server gives to an HTTP
GET of an IRI with the `Accept` header of 3.2, made with the credentials of an actor (`none`:
anonymous); it is a snapshot, i.e. the network does not change during one request. -/
structure Env where
  /-- The origin (scheme and authority, RFC 6454) of this server. -/
  self : String
  /-- The origin of an IRI (RFC 3986 / RFC 6454). -/
  origin : IRI → String
  /-- URI syntax (RFC 3986), used by ID normalisation (4). -/
  isValidUri : String → Bool
  /-- The URI scheme (B.4). -/
  scheme : IRI → String
  /-- "is a localhost URI" (B.3). -/
  isLocalhost : IRI → Bool
  /-- Media-type equivalence with `application/ld+json; profile="..."` (RFC 7231 3.1.1.1:
  case, white space and parameter order). -/
  isLdAs : String → Bool
  /-- Media-type equivalence with `application/activity+json`. -/
  isActJson : String → Bool
  /-- Proactive negotiation (RFC 7231 5.3.2): the `Accept` header value admits the media type. -/
  acceptAllows : String → String → Bool
  /-- Authentication (B.1, delegated): the actor whose credentials the request carries. -/
  authUser : Request → Option IRI
  /-- The rest of the network: GET of a remote IRI with an actor's credentials. -/
  fetch : Option IRI → IRI → Option Json
  /-- Identifier allocation: the IRI minted for counter value `n`. -/
  mint : Nat → IRI
  /-- Headers that authorise a delivery POST on behalf of an actor (B.1, delegated). -/
  credentials : IRI → Headers

/-- The properties the document assumes of the parameters. -/
structure Env.WF (E : Env) : Prop where
  ldAs : E.isLdAs asMediaType = true
  actJson : E.isActJson activityJson = true
  acceptLdAs : E.acceptAllows asMediaType asMediaType = true
  acceptActJson : E.acceptAllows activityJson activityJson = true
  /-- Minted identifiers are distinct ("unique global identifiers", 3.1). -/
  mint_inj : ∀ m n, E.mint m = E.mint n → m = n
  /-- Minted identifiers belong to this server ("with their authority belonging to that of their
  originating server", 3.1). -/
  mint_origin : ∀ n, E.origin (E.mint n) = E.self

/-- The implementation choices the document leaves to the server (its MAYs and "at the
server's discretion" clauses).  None of them is constrained except as stated in `Config.WF`. -/
structure Config where
  /-- Implements the client-to-server protocol (2.1). -/
  c2s : Bool
  /-- Implements the federation protocol (2.1). -/
  s2s : Bool
  /-- 6: "Servers MAY interpret a Content-Type or Accept header of application/activity+json as
  equivalent ... for client-to-server interactions". -/
  actJsonC2S : Bool
  /-- 7.1: the limit on "layers of indirections through collections", "which MAY be one". -/
  depth : Nat
  /-- 7.1.2: the "maximum limit for recursion" through linked objects. -/
  forwardDepth : Nat
  /-- 6.4 / 7.4: "MAY replace the object with a Tombstone". -/
  tombstones : Bool
  /-- 3.2: "MAY instead respond with a status code of 404 Not Found". -/
  hideExistence : Bool
  /-- 3.1: "intentionally transient" objects (no identifier). -/
  isTransient : Json → Bool
  /-- 6.6 / 7.8: the object may be added to the target collection ("at the receiving server's
  discretion"). -/
  allowAdd : IRI → IRI → Bool
  /-- 6.7 / 7.9: the object may be removed from the target collection. -/
  allowRemove : IRI → IRI → Bool
  /-- 7.5: the answer to a received Follow: `some true` Accept, `some false` Reject, `none` no
  answer now ("MAY be the result of user input (possibly after some delay)"). -/
  answerFollow : Json → Option Bool
  /-- 7.5: "Servers MAY choose to not explicitly send a Reject". -/
  sendReject : Bool
  /-- 7.1.2 / B.6: implementation-specific filtering of delivery targets (spam filtering). -/
  keepTarget : IRI → Bool
  /-- 7.1.3: deliver to followers through a shared `sharedInbox`. -/
  sharedInboxes : Bool
  /-- 7.1.3: deliver publicly addressed objects to all known `sharedInbox` endpoints. -/
  publicToAllShared : Bool
  /-- 7.1.3: the known `sharedInbox` endpoints. -/
  knownShared : List IRI
  /-- B.3: requests to localhost URIs permitted ("defaults to off"). -/
  allowLocalhost : Bool
  /-- B.4: the URI schemes the server dereferences. -/
  safeSchemes : List String

/-- The one constraint on the choices: 7.1 "MUST limit the number of layers ... which MAY be
one"; a positive limit is assumed, else collections would never be expanded. -/
def Config.WF (C : Config) : Prop := 1 ≤ C.depth

/-! ## The server state -/

/-- The collections an ActivityPub server hosts (4.1, 5). -/
inductive Kind where
  | inbox | outbox | followers | following | liked | likes | shares | sharedInbox | other
  deriving DecidableEq, Repr

/-- A collection hosted by the server: its IRI, the actor or object it belongs to, its kind,
whether it is an `OrderedCollection`, and its items, newest first.  An item is a link (the IRI
as a string) or, for an object without identifier (transient), the object itself. -/
structure Coll where
  id : IRI
  owner : IRI
  kind : Kind
  ordered : Bool
  items : List Json
  deriving DecidableEq

/-- The state of one server: the objects it holds (its own and local copies of remote ones;
Tombstones included), its collections, the activity ids it has seen in an inbox, the blocks
in force (blocker, blocked), the identifier counter, and the delivery requests it has issued
(newest first). -/
structure Server where
  store : List Json
  colls : List Coll
  seen : List IRI
  blocks : List (IRI × IRI)
  counter : Nat
  sent : List Request

/-- A change of state.  Handlers return their side effects as a list of edits, so side effects
are data that clauses can speak about. -/
inductive Edit where
  /-- store or replace the object with this object's `id` -/
  | put (o : Json)
  /-- remove the object with this id -/
  | del (id : IRI)
  /-- add an item at the front of a collection (no-op if an item with the same id is there) -/
  | push (c : IRI) (x : Json)
  /-- remove the items with this id from a collection -/
  | drop (c : IRI) (id : IRI)
  /-- record an activity id as seen -/
  | seen (id : IRI)
  /-- a block comes into force / is undone -/
  | block (a b : IRI)
  | unblock (a b : IRI)
  /-- advance the identifier counter -/
  | tick
  /-- issue an HTTP request (a delivery POST) -/
  | send (r : Request)
  deriving DecidableEq

/-- Add an item in front, unless an item with the same identifier is already present. -/
def Coll.push (c : Coll) (x : Json) : Coll :=
  match x.idOf with
  | some i => if c.items.any (fun y => y.idOf == some i) then c else { c with items := x :: c.items }
  | none => { c with items := x :: c.items }

/-- Remove the items with identifier `i`. -/
def Coll.drop (c : Coll) (i : IRI) : Coll := { c with items := c.items.filter (fun y => y.idOf != some i) }

/-- Apply `f` to the collection with IRI `cid`. -/
def Server.modColl (s : Server) (cid : IRI) (f : Coll → Coll) : Server :=
  { s with colls := s.colls.map (fun c => if c.id = cid then f c else c) }

/-- Apply one edit. -/
def Server.apply1 (s : Server) : Edit → Server
  | .put o => { s with store := o :: s.store.filter (fun p => p.idOf != o.idOf) }
  | .del i => { s with store := s.store.filter (fun p => p.idOf != some i) }
  | .push c x => s.modColl c (·.push x)
  | .drop c i => s.modColl c (·.drop i)
  | .seen i => { s with seen := i :: s.seen }
  | .block a b => { s with blocks := (a, b) :: s.blocks }
  | .unblock a b => { s with blocks := s.blocks.filter (· != (a, b)) }
  | .tick => { s with counter := s.counter + 1 }
  | .send r => { s with sent := r :: s.sent }

/-- Apply a list of edits in order. -/
def Server.apply (s : Server) (es : List Edit) : Server := es.foldl Server.apply1 s

/-! ## Lookups -/

/-- The stored object with identifier `i`. -/
def Server.lookup (s : Server) (i : IRI) : Option Json := s.store.find? (fun o => o.idOf == some i)

/-- The hosted collection with IRI `i`. -/
def Server.coll? (s : Server) (i : IRI) : Option Coll := s.colls.find? (fun c => c.id == i)

/-- 5.1 / 5.2: "discovered through the outbox / inbox property of an actor's profile": the
collection IRI that property `k` of the stored actor `a` names. -/
def Server.actorColl (s : Server) (a : IRI) (k : String) : Option IRI :=
  (s.lookup a).bind (fun o => (o.first? k).bind Json.idOf)

/-- The items of a collection, as identifiers. -/
def Coll.ids (c : Coll) : List IRI := c.items.filterMap Json.idOf

/-- 5: an `OrderedCollection` / `Collection` presentation of a hosted collection. -/
def Coll.render (c : Coll) (items : List Json) : Json :=
  if c.ordered then
    jo [("@context", js "https://www.w3.org/ns/activitystreams"), ("id", js c.id),
        ("type", js "OrderedCollection"), ("totalItems", .num items.length),
        ("orderedItems", ja items)]
  else
    jo [("@context", js "https://www.w3.org/ns/activitystreams"), ("id", js c.id),
        ("type", js "Collection"), ("totalItems", .num items.length), ("items", ja items)]

/-- The member IRIs of a collection document (first page only: `items` / `orderedItems`). -/
def collMembers (o : Json) : List IRI := o.refsOf "orderedItems" ++ o.refsOf "items"

/-- Dereference an IRI as the server sees it: its own objects and collections locally, any
other IRI through the network with the given credentials (7.1: "dereference the collection
(with the user's credentials)"). -/
def deref (E : Env) (s : Server) (as : Option IRI) (i : IRI) : Option Json :=
  if E.origin i = E.self then
    match s.coll? i with
    | some c => some (c.render c.items)
    | none => s.lookup i
  else E.fetch as i

/-! ## 3, 3.1, 3.3: objects and identifiers -/

/-- 3.1, first group: "Publicly dereferencable URIs, such as HTTPS URIs, with their authority
belonging to that of their originating server". -/
def IdFromOrigin (E : Env) (originServer : String) (i : IRI) : Prop :=
  E.isValidUri i = true ∧ E.origin i = originServer

/-- 3.1: the identifier of an object distributed by `originServer` falls "into one of the
following groups": a dereferenceable URI of that server, or "explicitly specified as the JSON
null object, which implies an anonymous object"; or it is absent and the object is transient. -/
def IdentifierOk (E : Env) (C : Config) (originServer : String) (o : Json) : Prop :=
  match o.get? "id" with
  | some (.str i) => IdFromOrigin E originServer i
  | some .null => True
  | none => C.isTransient o = true
  | some _ => False

/-- Errata (3.1, null identifiers): "the identifier MAY be omitted [if transient or
anonymous]. If present, the identifiers MUST be publicly dereferencable URIs ...". -/
def IdentifierOkErrata (E : Env) (originServer : String) (o : Json) : Prop :=
  match o.get? "id" with
  | some (.str i) => IdFromOrigin E originServer i
  | none => True
  | some _ => False

/-- 3.1: "Publicly facing content SHOULD use HTTPS URIs". -/
def PublicUsesHttps (E : Env) (o : Json) : Prop :=
  o.isPublic = true → ∀ i, o.idOf = some i → E.scheme i = "https"

/-- 3.1: "All objects have the following properties: id ... (unless the object is transient,
in which case the id MAY be omitted), type". -/
def HasIdAndType (C : Config) (o : Json) : Prop :=
  (C.isTransient o = false → (o.get? "id").isSome = true) ∧ o.types ≠ []

/-- 3: "Implementers SHOULD include the ActivityPub context in their object definitions":
`@context` is the AS context IRI or an array containing it. -/
def hasAsContext (o : Json) : Bool :=
  (o.refsOf "@context").contains "https://www.w3.org/ns/activitystreams"

/-- 3.3: "The value of source is itself an object which uses its own content and mediaType
fields to supply source information." -/
def sourceOk (o : Json) : Bool :=
  match o.get? "source" with
  | none => true
  | some src => src.isObj && ((src.get? "content").bind Json.asStr?).isSome &&
                ((src.get? "mediaType").bind Json.asStr?).isSome

/-- 3 and B.2: content validation against spoofing: an embedded object whose identifier is
not on the sender's origin must be what its origin serves ("checking that the object appears as
received at its origin"). Returns true when the check passes.  The comparison ignores members
that only the receiver adds; here it is plain equality of the `attributedTo` and `content`
members and of the type. -/
def originConfirms (E : Env) (o : Json) : Bool :=
  match o.idOf with
  | none => false
  | some i =>
    match E.fetch none i with
    | none => false
    | some o' => o'.types == o.types && o'.get? "attributedTo" == o.get? "attributedTo" &&
                 o'.get? "content" == o.get? "content"

/-! ## 4: ID normalisation -/

/-- 4: "ID normalization SHOULD be performed as follows: If the entered ID is a valid URI,
then it is to be used directly. If it appears that the user neglected to add a scheme ...
clients MAY attempt to provide a default scheme, preferably https. Otherwise, the entered
value should be considered invalid." -/
def normalizeId (E : Env) (addScheme : Bool) (entered : String) : Option IRI :=
  if E.isValidUri entered then some entered
  else if addScheme && E.isValidUri ("https://" ++ entered) then some ("https://" ++ entered)
  else none

/-! ## 4.1: actor objects -/

/-- 4.1: "Actor objects MUST have, in addition to the properties mandated by 3.1 Object
Identifiers, the following properties: inbox ... outbox". -/
def actorMust (o : Json) : Bool :=
  (o.idOf).isSome && !o.types.isEmpty && (o.get? "inbox").isSome && (o.get? "outbox").isSome

/-- 4.1: "Implementations SHOULD, in addition, provide ... following ... followers". -/
def actorShould (o : Json) : Bool := (o.get? "following").isSome && (o.get? "followers").isSome

/-- 4.1: the `endpoints` mapping, nested or linked; its optional members. -/
structure Endpoints where
  proxyUrl : Option IRI
  oauthAuthorizationEndpoint : Option IRI
  oauthTokenEndpoint : Option IRI
  provideClientKey : Option IRI
  signClientKey : Option IRI
  sharedInbox : Option IRI
  deriving DecidableEq, Repr

/-- Read the `endpoints` of an actor; a linked endpoints document is fetched through `E`. -/
def endpointsOf (E : Env) (o : Json) : Option Endpoints :=
  let doc := match o.get? "endpoints" with
    | some (.obj kvs) => some (Json.obj kvs)
    | some (.str i) => E.fetch none i
    | _ => none
  doc.map fun d =>
    { proxyUrl := (d.get? "proxyUrl").bind Json.idOf
      oauthAuthorizationEndpoint := (d.get? "oauthAuthorizationEndpoint").bind Json.idOf
      oauthTokenEndpoint := (d.get? "oauthTokenEndpoint").bind Json.idOf
      provideClientKey := (d.get? "provideClientKey").bind Json.idOf
      signClientKey := (d.get? "signClientKey").bind Json.idOf
      sharedInbox := (d.get? "sharedInbox").bind Json.idOf }

/-- 4.1 `proxyUrl`: "the client posts an x-www-form-urlencoded id parameter with the value being
the id of the requested ActivityStreams object".  The body is kept as the decoded form (a
member list); the form encoding is not modelled. -/
def proxyRequest (proxy : IRI) (cred : Headers) (target : IRI) : Request :=
  { method := .post, url := proxy,
    headers := ("Content-Type", "application/x-www-form-urlencoded") :: cred,
    body := some (jo [("id", js target)]) }

/-! ## Visibility (3.2, 5.1, 5.2, 5.6) -/

/-- The objects that are readable by anyone: actors and collections (retrieved "like any other
Object", 4), and objects addressed to Public (5.6: "shall be accessible to all users, without
authentication").  Any other object is visible to its actor or author, to the actors it
addresses directly, and to the members of the hosted collections it addresses. -/
def visibleTo (s : Server) (viewer : Option IRI) (o : Json) : Bool :=
  o.isPublic || actorTypes.any o.hasType || collectionTypes.any o.hasType ||
  match viewer with
  | none => false
  | some v =>
    o.actorOf == some v || (o.refsOf "attributedTo").contains v || o.audience.contains v ||
    o.audience.any (fun t => match s.coll? t with
                             | some c => c.ids.contains v
                             | none => false)

/-- An item of a collection, resolved through the store when it is a link. -/
def Server.resolveItem (s : Server) (x : Json) : Json :=
  match x with
  | .str i => (s.lookup i).getD x
  | _ => x

/-- Keep the first item of each identifier (5.2: "comparing the id of the activities and
dropping any activities already seen"). -/
def dedupById : List IRI → List Json → List Json
  | _, [] => []
  | seen, x :: xs =>
    match x.idOf with
    | some i => if seen.contains i then dedupById seen xs else x :: dedupById (i :: seen) xs
    | none => x :: dedupById seen xs

/-- The items of a hosted collection that a GET by `viewer` presents:
* inbox: everything for the owner, the visible items for others, de-duplicated (5.2);
* outbox: the items visible to the viewer, i.e. the Public ones without authorization (5.1);
* sharedInbox: only items addressed to Public (4.1);
* other collections: all items ("MAY be filtered"). -/
def presentItems (s : Server) (viewer : Option IRI) (c : Coll) : List Json :=
  match c.kind with
  | .inbox =>
    dedupById [] (if viewer = some c.owner then c.items else c.items.filter (fun x => visibleTo s viewer (s.resolveItem x)))
  | .outbox => c.items.filter (fun x => visibleTo s viewer (s.resolveItem x))
  | .sharedInbox => dedupById [] (c.items.filter (fun x => (s.resolveItem x).isPublic))
  | _ => c.items

/-! ## 6.3.1 partial update and 6.4 tombstones -/

/-- 6.3.1: "any key value pair supplied is used to replace the existing value with the new
value. This only applies to the top-level fields ... when the value is the json null type ...
this field should be removed". -/
def partialUpdateObj : JObj → List (String × Json) → JObj
  | o, [] => o
  | o, (k, .null) :: rest => partialUpdateObj (o.erase k) rest
  | o, (k, v) :: rest => partialUpdateObj (o.set k v) rest

/-- 6.3.1 applied to JSON objects. -/
def partialUpdate (old upd : Json) : Json :=
  match old, upd with
  | .obj o, .obj u => .obj (partialUpdateObj o u.toList)
  | _, _ => old

/-- Errata (6.3.1): the sentence on `null` is removed; JSON-LD compaction elides `null`, so a
`null` member is never received; here it is ignored. -/
def partialUpdateErrataObj : JObj → List (String × Json) → JObj
  | o, [] => o
  | o, (_, .null) :: rest => partialUpdateErrataObj o rest
  | o, (k, v) :: rest => partialUpdateErrataObj (o.set k v) rest

/-- 6.3.1 (errata reading) applied to JSON objects. -/
def partialUpdateErrata (old upd : Json) : Json :=
  match old, upd with
  | .obj o, .obj u => .obj (partialUpdateErrataObj o u.toList)
  | _, _ => old

/-- 6.4: "replace the object with a Tombstone of the object" (Activity Vocabulary
`Tombstone`, with `formerType`).  Timestamps are not modelled. -/
def tombstoneOf (o : Json) : Json :=
  jo ([("@context", js "https://www.w3.org/ns/activitystreams")] ++
      (match o.idOf with | some i => [("id", js i)] | none => []) ++
      [("type", js "Tombstone")] ++
      (match o.types with | t :: _ => [("formerType", js t)] | [] => []))

/-! ## 7.1 delivery targeting -/

/-- A resolved delivery recipient: the actor, its inbox, its `sharedInbox` (if any), and
whether it was reached through the sending actor's followers collection (7.1.3). -/
structure Recip where
  actor : IRI
  inbox : IRI
  shared : Option IRI
  viaFollowers : Bool
  deriving DecidableEq, Repr

/-- 7.1: "recipients are determined through following the appropriate links between objects
until you reach an actor"; "If a recipient is a Collection or OrderedCollection, then the
server MUST dereference the collection (with the user's credentials) and discover inboxes for
each item in the collection. Servers MUST limit the number of layers of indirections through
collections".  `fuel` is that limit; the Public collection is never a recipient (5.6: "MUST NOT
deliver to the "public" special collection"). -/
def resolveTarget (E : Env) (s : Server) (as : IRI) (followers : Option IRI) :
    Nat → Bool → IRI → List Recip
  | fuel, via, t =>
    if isPublicId t then [] else
    match deref E s (some as) t with
    | none => []
    | some o =>
      if collectionTypes.any o.hasType then
        match fuel with
        | 0 => []
        | n + 1 =>
          let via' := via || followers == some t
          (collMembers o).flatMap (fun m => resolveTarget E s as followers n via' m)
      else
        match (o.first? "inbox").bind Json.idOf with
        | some ib =>
          [{ actor := t, inbox := ib,
             shared := (endpointsOf E o).bind Endpoints.sharedInbox, viaFollowers := via }]
        | none => []

/-- Keep the first recipient of each actor. -/
def dedupRecips : List IRI → List Recip → List Recip
  | _, [] => []
  | seen, r :: rs => if seen.contains r.actor then dedupRecips seen rs else r :: dedupRecips (r.actor :: seen) rs

/-- Keep the first occurrence of each string. -/
def dedupStr : List IRI → List IRI → List IRI
  | _, [] => []
  | seen, x :: xs => if seen.contains x then dedupStr seen xs else x :: dedupStr (x :: seen) xs

/-- 7.1: the final recipient list of activity `a` over the properties `props` (7.1:
`to`, `bto`, `cc`, `bcc`, `audience`; 7.1.2: `to`, `cc`, `audience`): resolved, minus the actor of
the activity ("MUST also exclude actors from the list which are the same as the actor of the
Activity"), minus the excluded actors and the filtered ones, de-duplicated ("MUST de-duplicate
the final recipient list"). -/
def recipients (E : Env) (C : Config) (s : Server) (a : Json) (props : List String)
    (exclude : List IRI) : List Recip :=
  let actor := (a.actorOf).getD ""
  let followers := s.actorColl actor "followers"
  let ts := props.flatMap a.refsOf
  let rs := ts.flatMap (fun t => resolveTarget E s actor followers C.depth (followers == some t) t)
  dedupRecips [] (rs.filter (fun r => r.actor != actor && !exclude.contains r.actor && C.keepTarget r.actor))

/-- 7.1.3: the inboxes posted to.  Followers that share a `sharedInbox` are served by one
delivery to it (MAY); Public activities may in addition go to every known `sharedInbox` (MAY);
every other recipient keeps its own inbox ("MUST still deliver to actors and collections
otherwise addressed ... which do not have a sharedInbox"). -/
def deliveryInboxes (E : Env) (C : Config) (a : Json) (rs : List Recip) : List IRI :=
  let one := fun (r : Recip) =>
    if C.sharedInboxes && r.viaFollowers && E.origin r.inbox != E.self then r.shared.getD r.inbox else r.inbox
  let extra := if C.publicToAllShared && a.isPublic then C.knownShared else []
  dedupStr [] (rs.map one ++ extra)

/-- 7.1: "An HTTP POST request (with authorization of the submitting user) is then made to the
inbox, with the Activity as the body of the request"; 7: "POST requests ... MUST be made with a
Content-Type of application/ld+json; profile=...". -/
def deliveryRequest (E : Env) (actor : IRI) (inbox : IRI) (body : Json) : Request :=
  { method := .post, url := inbox, headers := ("Content-Type", asMediaType) :: E.credentials actor,
    body := some body }

/-- Push an item into a hosted inbox (or sharedInbox) collection; nothing for any other IRI. -/
def pushInbox (s : Server) (ib : IRI) (x : Json) : List Edit :=
  match s.coll? ib with
  | some c => if c.kind = .inbox ∨ c.kind = .sharedInbox then [.push ib x] else []
  | none => []

/-- Push an item into the hosted collection `cid` if it is of kind `k`. -/
def pushIf (s : Server) (cid : IRI) (k : Kind) (x : Json) : List Edit :=
  match s.coll? cid with
  | some c => if c.kind = k then [.push cid x] else []
  | none => []

/-- Remove the items with id `i` from the hosted collection `cid` if it is of kind `k`. -/
def dropIf (s : Server) (cid : IRI) (k : Kind) (i : IRI) : List Edit :=
  match s.coll? cid with
  | some c => if c.kind = k then [.drop cid i] else []
  | none => []

/-- 7.1: deliver `body` (the activity with `bto`/`bcc` removed) to the recipients of `a`:
local inboxes receive it directly ("Activities being distributed between actors on the same
origin may use any internal mechanism"), remote ones through a POST. -/
def deliverEdits (E : Env) (C : Config) (s : Server) (a body : Json) (props : List String)
    (exclude : List IRI) : List Edit :=
  let actor := (a.actorOf).getD ""
  (deliveryInboxes E C a (recipients E C s a props exclude)).flatMap fun ib =>
    if E.origin ib = E.self then pushInbox s ib (match body.idOf with | some i => js i | none => body)
    else [Edit.send (deliveryRequest E actor ib body)]

/-! ## 7.1.2 forwarding conditions -/

/-- The objects linked from `o` through `inReplyTo`, `object`, `target`, `tag`: embedded ones,
and linked ones looked up in the store or on the network. -/
def linkedObjects (E : Env) (s : Server) (o : Json) : List Json :=
  linkProps.flatMap fun k =>
    o.embedded k ++ (o.refsOf k).filterMap (fun i => match s.lookup i with
                                                     | some x => some x
                                                     | none => E.fetch none i)

/-- 7.1.2, third condition: "The values of inReplyTo, object, target and/or tag are objects
owned by the server. The server SHOULD recurse through these values to look for linked objects
owned by the server, and SHOULD set a maximum limit for recursion". -/
def ownsLinked (E : Env) (s : Server) : Nat → Json → Bool
  | 0, o => linkProps.any (fun k => (o.refsOf k).any (fun i => E.origin i == E.self))
  | n + 1, o => linkProps.any (fun k => (o.refsOf k).any (fun i => E.origin i == E.self)) ||
                (linkedObjects E s o).any (ownsLinked E s n)

/-- 7.1.2, second condition: "The values of to, cc, and/or audience contain a Collection owned
by the server." -/
def addressesOwnCollection (E : Env) (s : Server) (a : Json) : Bool :=
  (forwardProps.flatMap a.refsOf).any (fun t => E.origin t == E.self && (s.coll? t).isSome)

/-- 7.1.2: the three conditions together ("if and only if all of the following are true"),
the first being "This is the first time the server has seen this Activity". -/
def shouldForward (E : Env) (C : Config) (s : Server) (a : Json) : Bool :=
  (match a.idOf with
   | some i => !s.seen.contains i
   | none => false) &&
  addressesOwnCollection E s a && ownsLinked E s C.forwardDepth a

end Owl2Verify.SemWeb.Full.ActivityPub
