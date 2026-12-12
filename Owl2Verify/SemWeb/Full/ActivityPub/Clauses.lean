import Owl2Verify.SemWeb.Full.ActivityPub.Handlers
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Clauses

  The requirements of ActivityPub as `Prop`s over ANY server implementation `H` that works on
  the server-state datatype (`Handler`: state and request to response and edits), over client
  requests, and over the reference algorithms of `State` where the document defines an
  algorithm (delivery targeting, forwarding).  Each declaration quotes its clause.  The errata
  that change formal content have their own `Prop`s (suffix `Errata`).

  The conformance classes of 2.1 are the conjunctions at the end of the file.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-- A server implementation over the state datatype: one request, a response and the edits
(side effects) it makes.  The new state is `s.apply edits`. -/
abbrev Handler := Server → Request → Response × List Edit

/-- A POST to the hosted outbox collection `c`. -/
def IsOutboxPost (s : Server) (r : Request) (c : Coll) : Prop :=
  r.method = .post ∧ s.coll? r.url = some c ∧ c.kind = .outbox

/-- A POST to the hosted inbox or sharedInbox collection `c`. -/
def IsInboxPost (s : Server) (r : Request) (c : Coll) : Prop :=
  r.method = .post ∧ s.coll? r.url = some c ∧ (c.kind = .inbox ∨ c.kind = .sharedInbox)

/-- The edit pushes something into a collection of kind `k` (as the state names it). -/
def PushesInto (s : Server) (k : Kind) (e : Edit) : Prop :=
  ∃ cid x c, e = .push cid x ∧ s.coll? cid = some c ∧ c.kind = k

/-- The items a collection document presents (`orderedItems`, else `items`). -/
def presented (j : Json) : List Json :=
  match j.get? "orderedItems" with
  | some (.arr xs) => xs.toList
  | _ => match j.get? "items" with
    | some (.arr xs) => xs.toList
    | _ => []

/-- A delivery request has the form 7 requires: a POST with the AS media type. -/
def SendOk (q : Request) : Prop := q.method = .post ∧ header? q.headers "Content-Type" = some asMediaType

/-! ## 3 Objects, 3.2 Retrieving objects -/

/-- 3.2: "MUST present the ActivityStreams object representation in response to
application/ld+json; profile=..." (for an object the requester may see). -/
def S3_2_PresentsAS (E : Env) (H : Handler) : Prop :=
  ∀ s r o, r.method = .get → E.origin r.url = E.self → header? r.headers "Accept" = some asMediaType →
    s.coll? r.url = none → s.lookup r.url = some o → o.hasType "Tombstone" = false →
    visibleTo s (E.authUser r) o = true →
    (H s r).1.status = 200 ∧ ∃ j, (H s r).1.body = some j ∧ j.idOf = o.idOf

/-- 3.2: "SHOULD also present the ActivityStreams representation in response to
application/activity+json". -/
def S3_2_PresentsActJson (E : Env) (H : Handler) : Prop :=
  ∀ s r o, r.method = .get → E.origin r.url = E.self → header? r.headers "Accept" = some activityJson →
    s.coll? r.url = none → s.lookup r.url = some o → o.hasType "Tombstone" = false →
    visibleTo s (E.authUser r) o = true → (H s r).1.status = 200

/-- 3.2: "Servers SHOULD fail requests which do not pass their authorization checks with the
appropriate HTTP error code, or the 403 Forbidden error code ... MAY instead respond with a
status code of 404 Not Found." -/
def S3_2_FailsUnauthorized (E : Env) (H : Handler) : Prop :=
  ∀ s r o, r.method = .get → E.origin r.url = E.self → s.coll? r.url = none →
    s.lookup r.url = some o → o.hasType "Tombstone" = false →
    visibleTo s (E.authUser r) o = false →
    (H s r).1.status = 403 ∨ (H s r).1.status = 404 ∨ (H s r).1.status = 406

/-- 3.2 (client): "The client MUST specify an Accept header with the application/ld+json;
profile=... media type in order to retrieve the activity." -/
def ClientGetOk (E : Env) (r : Request) : Prop :=
  r.method = .get ∧ ∃ v, header? r.headers "Accept" = some v ∧ E.acceptAllows v asMediaType = true

/-- 3.1: "Identifiers MUST be provided for activities posted in server to server
communication, unless the activity is intentionally transient"; 7: "An Activity sent over the
network SHOULD have an id". -/
def S3_1_DeliveredHaveIds (C : Config) (H : Handler) : Prop :=
  ∀ s r c b0 q, IsOutboxPost s r c → r.body = some b0 → C.isTransient b0 = false →
    .send q ∈ (H s r).2 → ∀ b, q.body = some b → (b.idOf).isSome

/-- The freshness invariant of the identifier counter: no stored object has an identifier that
the counter has yet to mint. -/
def FreshIds (E : Env) (s : Server) : Prop := ∀ o ∈ s.store, ∀ m, s.counter ≤ m → o.idOf ≠ some (E.mint m)

/-! ## 5 Collections -/

/-- Pointwise relation between two lists. -/
inductive Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pointwise R [] []
  | cons {a b as bs} : R a b → Pointwise R as bs → Pointwise R (a :: as) (b :: bs)

/-- The items of a collection evolve in reverse chronological order: the new list is a list of
new items in front of an order-preserving sub-list of the old one. -/
def Evolves (old new : List Json) : Prop := ∃ fresh rest, new = fresh ++ rest ∧ rest.Sublist old

/-- 5: "An OrderedCollection MUST be presented consistently in reverse chronological order":
every transition keeps the relative order of surviving items and puts new items first. -/
def S5_ReverseChronological (H : Handler) : Prop :=
  ∀ (s : Server) (r : Request),
    Pointwise (fun (c c' : Coll) => c.id = c'.id ∧ Evolves c.items c'.items) s.colls (s.apply (H s r).2).colls

/-- 5.2: "The server MUST perform de-duplication of activities returned by the inbox ... by
comparing the id of the activities and dropping any activities already seen." -/
def S5_2_InboxDedup (H : Handler) : Prop :=
  ∀ s r c j, r.method = .get → s.coll? r.url = some c → c.kind = .inbox → (H s r).1.body = some j →
    ((presented j).filterMap Json.idOf).Nodup

/-- 5.2: "Non-federated servers SHOULD return a 405 Method Not Allowed upon receipt of a POST
request" (to an inbox). -/
def S5_2_NonFederated405 (C : Config) (H : Handler) : Prop :=
  C.s2s = false → ∀ s r c, IsInboxPost s r c → (H s r).1.status = 405

/-- 4.1 `sharedInbox`: "Reading from the sharedInbox endpoint MUST NOT present objects which are
not addressed to the Public endpoint." -/
def S4_1_SharedInboxPublic (H : Handler) : Prop :=
  ∀ s r c j, r.method = .get → s.coll? r.url = some c → c.kind = .sharedInbox →
    (H s r).1.body = some j → ∀ x ∈ presented j, (s.resolveItem x).isPublic = true

/-- 5.1: "If a user submits a request without Authorization the server should respond with all
of the Public posts" (read: the Public items are all presented). -/
def S5_1_OutboxPublic (E : Env) (H : Handler) : Prop :=
  ∀ s r c j, r.method = .get → E.authUser r = none → s.coll? r.url = some c → c.kind = .outbox →
    (H s r).1.body = some j →
    ∀ x ∈ c.items, (s.resolveItem x).isPublic = true → x ∈ presented j

/-! ## 6 Client to server -/

/-- 6: "clients MUST discover the URL of the actor's outbox from their profile and then MUST make
an HTTP POST request to this URL with the Content-Type of application/ld+json; profile=...";
"The request MUST be authenticated with the credentials of the user to whom the outbox
belongs"; "The body of the POST request MUST contain a single Activity ... or a single
non-Activity object"; 6.1: "MUST provide the object property ... MUST also provide the target
property". -/
def ClientPostOk (E : Env) (actor : Json) (r : Request) : Prop :=
  r.method = .post ∧ (actor.first? "outbox").bind Json.idOf = some r.url ∧
  header? r.headers "Content-Type" = some asMediaType ∧ E.authUser r = actor.idOf ∧
  ∃ b, r.body = some b ∧ b.isObj = true ∧ b.types ≠ [] ∧ hasRequiredProps b = true

/-- 6: every answer to an outbox POST is 201 Created or an error ("Servers MUST return a 201
Created HTTP code"). -/
def S6_CreatedOrError (H : Handler) : Prop :=
  ∀ s r c, IsOutboxPost s r c → (H s r).1.status = 201 ∨ 400 ≤ (H s r).1.status

/-- 6: the server accepts only requests authenticated as the owner of the outbox. -/
def S6_Authenticated (E : Env) (H : Handler) : Prop :=
  ∀ s r c, IsOutboxPost s r c → (H s r).1.status = 201 → E.authUser r = some c.owner

/-- 6.1: activities lacking `object` (or `target` for Add / Remove) are not accepted. -/
def S6_1_RequiredProps (H : Handler) : Prop :=
  ∀ s r c, IsOutboxPost s r c → (H s r).1.status = 201 → ∃ b, r.body = some b ∧ hasRequiredProps b = true

/-- 6: "If an Activity is submitted with a value in the id property, servers MUST ignore this
and generate a new id for the Activity. ... unless the activity is transient, MUST include the
new id in the Location header"; "The server MUST then add this new Activity to the outbox
collection".  "New" is read as: not the id of any object the server holds. -/
def S6_NewIdLocation (C : Config) (H : Handler) (Inv : Server → Prop) : Prop :=
  ∀ s r c b, Inv s → IsOutboxPost s r c → (H s r).1.status = 201 → r.body = some b → C.isTransient b = false →
    ∃ i, (H s r).1.location = some i ∧ (∀ o ∈ s.store, o.idOf ≠ some i) ∧
      (∃ a, .put a ∈ (H s r).2 ∧ a.idOf = some i) ∧ .push c.id (js i) ∈ (H s r).2

/-- 6: "The server MUST remove the bto and/or bcc properties, if they exist, from the
ActivityStreams object before delivery". -/
def S6_StripBlind (H : Handler) : Prop :=
  ∀ s r c q, IsOutboxPost s r c → .send q ∈ (H s r).2 → ∀ b, q.body = some b →
    b.get? "bto" = none ∧ b.get? "bcc" = none

/-- 6: "Attempts to submit objects to servers not implementing client to server support SHOULD
result in a 405 Method Not Allowed response." -/
def S6_NoC2S405 (C : Config) (H : Handler) : Prop :=
  C.c2s = false → ∀ s r c, IsOutboxPost s r c → (H s r).1.status = 405

/-- 6.2.1: "The server MUST accept a valid [ActivityStreams] object that isn't a subtype of
Activity ... MUST attach this object as the object of a Create Activity. For non-transient
objects, the server MUST attach an id to both the wrapping Create and its wrapped Object";
"Any to, bto, cc, bcc, and audience properties specified on the object MUST be copied over to
the new Create activity". -/
def S6_2_1_Wrap (C : Config) (H : Handler) : Prop :=
  ∀ s r c b, IsOutboxPost s r c → (H s r).1.status = 201 → r.body = some b → b.isActivity = false →
    C.isTransient b = false →
    ∃ a o, .put a ∈ (H s r).2 ∧ a.hasType "Create" = true ∧ a.get? "object" = some o ∧
      (a.idOf).isSome ∧ (o.idOf).isSome ∧ ∀ k ∈ audienceProps, ∀ t ∈ b.refsOf k, t ∈ a.refsOf k

/-- 6.3: "the object MUST be modified to reflect the new structure as defined in the update
activity, assuming the actor has permission"; 6.3.1 partial update. -/
def S6_3_Update (H : Handler) : Prop :=
  ∀ s r c b old u i, IsOutboxPost s r c → (H s r).1.status = 201 → r.body = some b →
    b.types = ["Update"] → b.first? "object" = some (.obj u) → b.objectId = some i →
    s.lookup i = some old → .put (partialUpdate old (.obj u)) ∈ (H s r).2

/-- 6.5: "the server SHOULD add the object to the actor's following Collection when and only if
an Accept activity is subsequently received": posting a Follow adds nothing to a following
collection. -/
def S6_5_FollowWaits (H : Handler) : Prop :=
  ∀ s r c b, IsOutboxPost s r c → r.body = some b → b.types = ["Follow"] →
    ∀ e ∈ (H s r).2, ¬ PushesInto s .following e

/-- 6.8: "the server SHOULD add the object to the actor's liked Collection". -/
def S6_8_Liked (H : Handler) : Prop :=
  ∀ s r c b o l lc, IsOutboxPost s r c → (H s r).1.status = 201 → r.body = some b →
    b.types = ["Like"] → b.objectId = some o → s.actorColl c.owner "liked" = some l →
    s.coll? l = some lc → lc.kind = .liked → .push l (js o) ∈ (H s r).2

/-- 6.9: "The server SHOULD prevent the blocked user from interacting with any object posted by
the actor" (read: activities from the blocked actor are not taken into the blocker's inbox). -/
def S6_9_BlockEnforced (H : Handler) : Prop :=
  ∀ s r c a actor, IsInboxPost s r c → c.kind = .inbox → r.body = some a → a.actorOf = some actor →
    (c.owner, actor) ∈ s.blocks → (H s r).2 = []

/-- 6.10: "The undo activity and the activity being undone MUST both have the same actor." -/
def S6_10_UndoSameActor (H : Handler) : Prop :=
  ∀ s r c b u, IsOutboxPost s r c → (H s r).1.status = 201 → r.body = some b → b.types = ["Undo"] →
    undone s b = some u → u.actorOf = some c.owner

/-! ## 7 Server to server -/

/-- 7: "POST requests (eg. to the inbox) MUST be made with a Content-Type of
application/ld+json; profile=...". -/
def S7_DeliveryContentType (H : Handler) : Prop :=
  ∀ s r q, .send q ∈ (H s r).2 → SendOk q

/-- 7.1 (on the reference targeting algorithm): "Implementations MUST NOT deliver to the
"public" special collection" (5.6); "MUST also exclude actors from the list which are the same
as the actor of the Activity"; "MUST de-duplicate the final recipient list". -/
def S7_1_Recipients (E : Env) (C : Config) : Prop :=
  ∀ s a props ex,
    (∀ x ∈ recipients E C s a props ex, isPublicId x.actor = false) ∧
    (∀ x ∈ recipients E C s a props ex, ∀ me, a.actorOf = some me → x.actor ≠ me) ∧
    ((recipients E C s a props ex).map Recip.actor).Nodup

/-- 7.1.2: "the server MUST target and deliver to the values of to, cc, and/or audience if and
only if all of the following are true", the three conditions as `Prop`s. -/
def ForwardConditions (E : Env) (C : Config) (s : Server) (a : Json) : Prop :=
  (∃ i, a.idOf = some i ∧ i ∉ s.seen) ∧
  (∃ t ∈ forwardProps.flatMap a.refsOf, E.origin t = E.self ∧ (s.coll? t).isSome) ∧
  ownsLinked E s C.forwardDepth a = true

/-- 7.1.3: "Origin servers sending publicly addressed activities to sharedInbox endpoints MUST
still deliver to actors and collections otherwise addressed ... which do not have a
sharedInbox". -/
def S7_1_3_StillDeliver (E : Env) (C : Config) : Prop :=
  ∀ a rs, ∀ x ∈ rs, x.shared = none → x.inbox ∈ deliveryInboxes E C a rs

/-- 7.3: "The receiving server MUST take care to be sure that the Update is authorized to modify
its object. At minimum, this may be done by ensuring that the Update and its object are of same
origin." Every object an inbox Update writes, other than the activity itself, has the origin
of the Update. -/
def S7_3_UpdateAuthorized (E : Env) (H : Handler) : Prop :=
  ∀ s r c a actor, IsInboxPost s r c → r.body = some a → a.types = ["Update"] → a.actorOf = some actor →
    ∀ o, .put o ∈ (H s r).2 → o = a ∨ ∃ i, o.idOf = some i ∧ E.origin i = E.origin ((a.idOf).getD actor)

/-- 7.4: "(assuming the object is owned by the sending actor / server) the server ... SHOULD
remove its representation": only objects of the sender's origin are removed. -/
def S7_4_DeleteOwned (E : Env) (H : Handler) : Prop :=
  ∀ s r c a actor, IsInboxPost s r c → r.body = some a → a.types = ["Delete"] → a.actorOf = some actor →
    ∀ i, .del i ∈ (H s r).2 → E.origin i = E.origin actor

/-- 7.5: "In the case of a Reject, the server MUST NOT add the actor to the object actor's
Followers Collection": an inbox Follow answered with a Reject adds nothing to a followers
collection. -/
def S7_5_RejectNoFollower (H : Handler) : Prop :=
  ∀ s r c a, IsInboxPost s r c → r.body = some a → a.types = ["Follow"] →
    (∃ rej, .put rej ∈ (H s r).2 ∧ rej.hasType "Reject" = true) → ∀ e ∈ (H s r).2, ¬ PushesInto s .followers e

/-- 7.5 as printed: "In the case of receiving an Accept referencing this Follow as the object,
the server SHOULD add the actor to the object actor's Followers Collection." -/
def S7_5_AcceptLiteral (H : Handler) : Prop :=
  ∀ s r c a fw f fl, IsInboxPost s r c → r.body = some a → a.types = ["Accept"] →
    a.objectId.bind s.lookup = some fw → fw.objectId = some f → s.actorColl f "followers" = some fl →
    ∃ x, .push fl x ∈ (H s r).2

/-- 7.7: "If the object of a Reject received to an inbox is a Follow activity previously sent
by the receiver ... The server MUST NOT add the actor to the receiver's Following Collection." -/
def S7_7_RejectNoFollowing (H : Handler) : Prop :=
  ∀ s r c a, IsInboxPost s r c → r.body = some a → a.types = ["Reject"] →
    ∀ e ∈ (H s r).2, ¬ PushesInto s .following e

/-- 7.12 with 6.10: an inbox Undo whose undone activity has another actor undoes nothing. -/
def S7_12_UndoSameActor (H : Handler) : Prop :=
  ∀ s r c a actor u, IsInboxPost s r c → r.body = some a → a.types = ["Undo"] → a.actorOf = some actor →
    undone s a = some u → u.actorOf ≠ some actor → ∀ cid i, .drop cid i ∉ (H s r).2

/-! ## 6.1 Client addressing -/

/-- 6.1: "Clients SHOULD look at any objects attached to the new Activity via the object,
target, inReplyTo and/or tag fields, retrieve their actor or attributedTo properties, and MAY
also retrieve their addressing properties, and add these to the to or cc fields". `fetch` is
the client's view of the network. -/
def suggestedAddressees (fetch : IRI → Option Json) (withAddressing : Bool) (a : Json) : List IRI :=
  linkProps.flatMap fun k =>
    ((a.embedded k) ++ (a.refsOf k).filterMap fetch).flatMap fun o =>
      o.refsOf "actor" ++ o.refsOf "attributedTo" ++
      (if withAddressing then o.refsOf "to" ++ o.refsOf "cc" else [])

/-- 6.1: the activity's `to` / `cc` contain the attached objects' actors and authors. -/
def ClientAddressesAttached (fetch : IRI → Option Json) (a : Json) : Prop :=
  ∀ t ∈ suggestedAddressees fetch false a, t ∈ a.refsOf "to" ++ a.refsOf "cc"

/-! ## Errata -/

/-- Errata 6.11 / 7.1.1: "Federated servers SHOULD perform delivery on all Activities posted to
the outbox ... Servers MAY filter activities for privacy, abuse mitigation, or other reasons":
the reference targeting removes only the filtered, excluded and self recipients. -/
def S7_1_1_DeliveryErrata (E : Env) (C : Config) : Prop :=
  ∀ s a props ex x, x ∈ recipients E C s a props ex →
    C.keepTarget x.actor = true ∧ x.actor ∉ ex

/-! ## Conformance classes (2.1) -/

/-- "ActivityPub conformant Server": the server portion of the client-to-server protocol
(the MUST clauses; SHOULD clauses with checkable content are listed separately in
`ServerShould`). -/
def ServerConforms (E : Env) (C : Config) (H : Handler) : Prop :=
  S3_2_PresentsAS E H ∧ S5_ReverseChronological H ∧ S5_2_InboxDedup H ∧ S4_1_SharedInboxPublic H ∧
  S6_CreatedOrError H ∧ S6_Authenticated E H ∧ S6_1_RequiredProps H ∧ S6_NewIdLocation C H (FreshIds E) ∧
  S6_StripBlind H ∧ S6_2_1_Wrap C H ∧ S6_3_Update H ∧ S6_10_UndoSameActor H

/-- SHOULD clauses of the server with checkable content. -/
def ServerShould (E : Env) (C : Config) (H : Handler) : Prop :=
  S3_2_PresentsActJson E H ∧ S3_2_FailsUnauthorized E H ∧ S5_1_OutboxPublic E H ∧
  S6_NoC2S405 C H ∧ S6_5_FollowWaits H ∧ S6_8_Liked H ∧ S6_9_BlockEnforced H

/-- "ActivityPub conformant Federated Server": the federation protocol's MUST clauses. -/
def FederatedConforms (E : Env) (C : Config) (H : Handler) : Prop :=
  S7_DeliveryContentType H ∧ S7_1_Recipients E C ∧ S7_1_3_StillDeliver E C ∧
  S7_3_UpdateAuthorized E H ∧ S7_5_RejectNoFollower H ∧ S7_7_RejectNoFollowing H ∧
  S7_12_UndoSameActor H ∧ S5_2_InboxDedup H

/-- "ActivityPub conformant Client": its outbox POSTs and its GETs. -/
def ClientConforms (E : Env) (actor : Json) (posts gets : List Request) : Prop :=
  (∀ r ∈ posts, ClientPostOk E actor r) ∧ (∀ r ∈ gets, ClientGetOk E r)

end Owl2Verify.SemWeb.Full.ActivityPub
