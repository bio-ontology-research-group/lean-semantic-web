import Owl2Verify.SemWeb.Full.ActivityPub.State
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Handlers

  The reference server as a state machine: `handle E C s r` answers request `r` in state `s`
  with a response and the list of state edits (its side effects); `step` applies the edits.

  * POST to an outbox: the client-to-server protocol (6, 6.1-6.11), with delivery (7.1, 7.1.1,
    7.1.3).
  * POST to an inbox or a `sharedInbox`: the server-to-server protocol (5.2, 7, 7.1.2-7.12).
  * GET: retrieval of objects and collections (3.2, 5.1, 5.2, 4.1 `sharedInbox`, 6.4).

  The checks a request must pass are collected in a context structure that carries their proofs
  (`OutCtx`, `InCtx`), so the theorems in `Proofs` can use them directly.  A failed check yields
  a 4xx response and no edits.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-- An error status (always a 4xx code). -/
structure Fail where
  code : Nat
  h : 400 ≤ code

/-- `Content-Type` check: AS media type, or `application/activity+json` when allowed. -/
def ctOk (E : Env) (allowActJson : Bool) (r : Request) : Bool :=
  match header? r.headers "Content-Type" with
  | some v => E.isLdAs v || (allowActJson && E.isActJson v)
  | none => false

/-- `Accept` check (3.2): the request asks for the AS representation. -/
def acceptOk (E : Env) (r : Request) : Bool :=
  match header? r.headers "Accept" with
  | some v => E.acceptAllows v asMediaType || E.acceptAllows v activityJson
  | none => false

/-- The value is of an Activity type. -/
def Json.isActivity (o : Json) : Bool := o.types.any activityTypes.contains

/-- 6.3, 6.4 ("assuming the actor has permission"): the actor may modify the object: it is the
object's actor or author, or the object is the actor itself. -/
def canModify (owner : IRI) (o : Json) : Bool :=
  o.actorOf == some owner || (o.refsOf "attributedTo").contains owner || o.idOf == some owner

/-- The activity an Undo refers to: the stored copy, else the embedded one. -/
def undone (s : Server) (a : Json) : Option Json :=
  match a.objectId.bind s.lookup with
  | some o => some o
  | none => (a.embedded "object").head?

/-- Outbox permission checks: Update and Delete need permission on a known object (6.3,
B.2); "The undo activity and the activity being undone MUST both have the same actor" (6.10). -/
def permOk (s : Server) (owner : IRI) (a : Json) : Bool :=
  if a.hasType "Update" || a.hasType "Delete" then
    match a.objectId.bind s.lookup with
    | some o => canModify owner o
    | none => false
  else if a.hasType "Undo" then
    match undone s a with
    | some u => u.actorOf == some owner
    | none => false
  else true

/-! ## Client to server: POST to an outbox -/

/-- The checks of an outbox POST, with their proofs. -/
structure OutCtx (E : Env) (C : Config) (s : Server) (r : Request) where
  coll : Coll
  hColl : s.coll? r.url = some coll
  hKind : coll.kind = .outbox
  /-- 6: "with the Content-Type of application/ld+json; profile=..." (or activity+json if the
  server chose to accept it). -/
  hCT : ctOk E C.actJsonC2S r = true
  /-- 6: "The request MUST be authenticated with the credentials of the user to whom the outbox
  belongs." -/
  hAuth : E.authUser r = some coll.owner
  body : Json
  hBody : r.body = some body
  /-- 3.1: every object has a type. -/
  hTyped : body.types ≠ []
  /-- 6.1: "MUST provide the object property ... MUST also provide the target property". -/
  hReq : hasRequiredProps body = true
  /-- B.2: "verify that new content is really posted by the actor that claims to be posting
  it" (an absent `actor` is filled in with the owner). -/
  hActor : body.actorOf = none ∨ body.actorOf = some coll.owner
  /-- 6.3, 6.4, 6.10 permission and same-actor checks. -/
  hPerm : permOk s coll.owner body = true

/-- Run the outbox checks. -/
def outboxCheck (E : Env) (C : Config) (s : Server) (r : Request) : Except Fail (OutCtx E C s r) :=
  match hc : s.coll? r.url with
  | none => .error ⟨404, by decide⟩
  | some coll =>
    if hk : coll.kind = .outbox then
    if h2 : ctOk E C.actJsonC2S r = true then
    if h3 : E.authUser r = some coll.owner then
    match hb : r.body with
    | none => .error ⟨400, by decide⟩
    | some b =>
      if h4 : b.types ≠ [] then
      if h5 : hasRequiredProps b = true then
      if h6 : (b.actorOf = none ∨ b.actorOf = some coll.owner) then
      if h7 : permOk s coll.owner b = true then
        .ok { coll := coll, hColl := hc, hKind := hk, hCT := h2, hAuth := h3, body := b,
              hBody := hb, hTyped := h4, hReq := h5, hActor := h6, hPerm := h7 }
      else .error ⟨403, by decide⟩
      else .error ⟨403, by decide⟩
      else .error ⟨400, by decide⟩
      else .error ⟨400, by decide⟩
    else .error (if E.authUser r = none then ⟨401, by decide⟩ else ⟨403, by decide⟩)
    else .error ⟨415, by decide⟩
    else .error ⟨405, by decide⟩

/-- 6.2: "a server SHOULD copy any recipients of the Create activity to its object upon
initial distribution, and likewise with copying recipients from the object to the wrapping
Create activity"; 6.2.1: "Any to, bto, cc, bcc, and audience properties specified on the object
MUST be copied over to the new Create activity". Both sides get the union, per property. -/
def mergeAud : List String → Json → Json → Json × Json
  | [], a, o => (a, o)
  | k :: ks, a, o =>
    let u := dedupStr [] (a.refsOf k ++ o.refsOf k)
    if u.isEmpty then mergeAud ks a o else mergeAud ks (a.set k (jas u)) (o.set k (jas u))

/-- 6.2 and 6.2.1: prepare a Create: "the actor of the activity SHOULD be copied onto the
object's attributedTo field"; the recipients are merged. -/
def prepCreate (owner : IRI) (act obj : Json) : Json :=
  let p := mergeAud audienceProps act (obj.set "attributedTo" (js owner))
  p.1.set "object" p.2

/-- The AS context IRI. -/
def asContext : String := "https://www.w3.org/ns/activitystreams"

/-- 6.2.1: "The server then MUST attach this object as the object of a Create Activity". -/
def wrapCreate (owner : IRI) (obj : Json) : Json :=
  prepCreate owner (jo [("@context", js asContext), ("type", js "Create"), ("actor", js owner)]) obj

/-- The activity the server stores for an outbox POST: the submitted activity, or the Create
wrapper of a non-activity object; ids are allocated from the counter (`mint n` for the
activity, `mint (n+1)` for a created object): 6 "servers MUST ignore this and generate a new id
for the Activity", 6.2.1 "the server MUST attach an id to both the wrapping Create and its
wrapped Object", 3.1 "SHOULD allocate an object ID". Transient objects get no id. -/
def outboxActivity (E : Env) (C : Config) (n : Nat) (owner : IRI) (body : Json) : Json :=
  let transient := C.isTransient body
  let withId := fun (o : Json) (i : IRI) => if transient then o.erase "id" else o.set "id" (js i)
  let body1 := if body.actorOf.isNone then body.set "actor" (js owner) else body
  if body.isActivity then
    if body.hasType "Create" then
      match body.first? "object" with
      | some (.obj o) => prepCreate owner (withId body1 (E.mint n)) (withId (.obj o) (E.mint (n + 1)))
      | _ => withId body1 (E.mint n)
    else withId body1 (E.mint n)
  else
    (withId (wrapCreate owner (withId body (E.mint (n + 1)))) (E.mint n))

/-- A collection item for an activity: its id, or the object itself when it has none. -/
def itemOf (a : Json) : Json :=
  match a.idOf with
  | some i => js i
  | none => a

/-- 6.2: "the object embedded within the Activity (in the object property) is created". -/
def effCreate (act : Json) : List Edit :=
  match act.first? "object" with
  | some (.obj o) => [.put (.obj o)]
  | _ => []

/-- 6.3: "the object MUST be modified to reflect the new structure"; 6.3.1 partial update. -/
def effUpdate (s : Server) (act : Json) : List Edit :=
  match act.objectId.bind s.lookup, act.first? "object" with
  | some old, some (.obj u) => [.put (partialUpdate old (.obj u))]
  | _, _ => []

/-- 6.4 / 7.4: remove the object, or "replace the object with a Tombstone" (MAY). -/
def effDelete (C : Config) (s : Server) (act : Json) : List Edit :=
  match act.objectId with
  | some i => match s.lookup i with
    | some old => if C.tombstones then [.put (tombstoneOf old)] else [.del i]
    | none => []
  | none => []

/-- 6.6 / 7.8: "SHOULD add the object to the collection specified in the target property,
unless: the target is not owned by the receiving server ...; the object is not allowed to be
added ... at the receiving server's discretion". -/
def effAdd (E : Env) (C : Config) (s : Server) (act : Json) : List Edit :=
  match act.objectId, act.targetId with
  | some o, some t =>
    if E.origin t == E.self && (s.coll? t).isSome && C.allowAdd t o then [.push t (js o)] else []
  | _, _ => []

/-- 6.7 / 7.9: remove the object from the target collection, with the same exceptions. -/
def effRemove (E : Env) (C : Config) (s : Server) (act : Json) : List Edit :=
  match act.objectId, act.targetId with
  | some o, some t =>
    if E.origin t == E.self && (s.coll? t).isSome && C.allowRemove t o then [.drop t o] else []
  | _, _ => []

/-- 6.8: "SHOULD add the object to the actor's liked Collection". -/
def effLike (s : Server) (owner : IRI) (act : Json) : List Edit :=
  match act.objectId, s.actorColl owner "liked" with
  | some o, some l => pushIf s l .liked (js o)
  | _, _ => []

/-- 6.9: "SHOULD prevent the blocked user from interacting with any object posted by the actor":
the block comes into force (enforced in `inboxSuccess`). -/
def effBlock (owner : IRI) (act : Json) : List Edit :=
  match act.objectId with
  | some b => [.block owner b]
  | none => []

/-- 6.10: "Side effects should be undone, to the extent possible" (Like, Follow, Block). -/
def effUndoOut (s : Server) (owner : IRI) (act : Json) : List Edit :=
  match undone s act with
  | some u =>
    if u.hasType "Like" then
      match u.objectId, s.actorColl owner "liked" with
      | some o, some l => dropIf s l .liked o
      | _, _ => []
    else if u.hasType "Follow" then
      match u.objectId, s.actorColl owner "following" with
      | some o, some f => dropIf s f .following o
      | _, _ => []
    else if u.hasType "Block" then
      match u.objectId with
      | some b => [.unblock owner b]
      | none => []
    else []
  | none => []

/-- The outbox side effects (6.2-6.10) of activity `act` posted by `owner`.  Follow (6.5):
nothing until an Accept arrives; Announce and the other types: none. -/
def outEffects (E : Env) (C : Config) (s : Server) (owner : IRI) (act : Json) : List Edit :=
  if act.hasType "Create" then effCreate act
  else if act.hasType "Update" then effUpdate s act
  else if act.hasType "Delete" then effDelete C s act
  else if act.hasType "Add" then effAdd E C s act
  else if act.hasType "Remove" then effRemove E C s act
  else if act.hasType "Like" then effLike s owner act
  else if act.hasType "Block" then effBlock owner act
  else if act.hasType "Undo" then effUndoOut s owner act
  else []

/-- 6.3.1: "Server to server interaction and updates from the server to the client should
contain the entire new representation of the object, after the partial update application has
been applied." -/
def deliveredForm (s : Server) (act : Json) : Json :=
  if act.hasType "Update" then
    match act.objectId.bind s.lookup, act.first? "object" with
    | some old, some (.obj u) => act.set "object" (partialUpdate old (.obj u))
    | _, _ => act
  else act

/-- 6.9: "Servers SHOULD NOT deliver Block Activities to their object." -/
def blockExclude (act : Json) : List IRI :=
  if act.hasType "Block" then (act.objectId).toList else []

/-- The response and edits of an accepted outbox POST. -/
def outboxSuccess (E : Env) (C : Config) (s : Server) (r : Request) (c : OutCtx E C s r) :
    Response × List Edit :=
  let owner := c.coll.owner
  let transient := C.isTransient c.body
  let act := outboxActivity E C s.counter owner c.body
  -- 6.11 / 7.1.1: delivery to to, bto, cc, bcc, audience, with bto/bcc removed from the body
  let deliveries := if C.s2s then
      deliverEdits E C s act (deliveredForm s act).stripBlind audienceProps (blockExclude act)
    else []
  let edits := [Edit.tick, Edit.tick] ++ (if transient then [] else [Edit.put act]) ++
    -- 6: "The server MUST then add this new Activity to the outbox collection."
    [Edit.push c.coll.id (itemOf act)] ++ outEffects E C s owner act ++ deliveries
  -- 6: "MUST return a 201 Created HTTP code, and unless the activity is transient, MUST include
  -- the new id in the Location header"
  (if transient then resp 201 else ⟨201, [("Location", E.mint s.counter)], none⟩, edits)

/-- POST to an outbox.  6: "Attempts to submit objects to servers not implementing client to
server support SHOULD result in a 405 Method Not Allowed response." -/
def postOutbox (E : Env) (C : Config) (s : Server) (r : Request) : Response × List Edit :=
  if C.c2s then
    match outboxCheck E C s r with
    | .error f => (resp f.code, [])
    | .ok c => outboxSuccess E C s r c
  else (resp 405, [])

/-! ## Server to server: POST to an inbox or a sharedInbox -/

/-- 3, B.2: an activity received from a server other than its origin is accepted if its origin
serves it with the same actor ("checking that the object appears as received at its origin"). -/
def originConfirmsAct (E : Env) (a : Json) (actor : IRI) : Bool :=
  match a.idOf with
  | some i => E.origin i == E.origin actor && ((E.fetch none i).bind Json.actorOf) == some actor
  | none => false

/-- The checks of an inbox POST, with their proofs. -/
structure InCtx (E : Env) (C : Config) (s : Server) (r : Request) where
  coll : Coll
  hColl : s.coll? r.url = some coll
  hKind : coll.kind = .inbox ∨ coll.kind = .sharedInbox
  /-- 7: "POST requests (eg. to the inbox) MUST be made with a Content-Type of ..."; "Servers
  SHOULD interpret ... application/activity+json as equivalent". -/
  hCT : ctOk E true r = true
  act : Json
  hBody : r.body = some act
  hAct : act.isActivity = true
  /-- 7: "MUST provide the object property ... MUST also provide the target property". -/
  hReq : hasRequiredProps act = true
  actor : IRI
  hActor : act.actorOf = some actor
  /-- 3 and B.2: "Servers SHOULD validate the content they receive". -/
  hVerified : E.authUser r = some actor ∨ originConfirmsAct E act actor = true

/-- Run the inbox checks. -/
def inboxCheck (E : Env) (s : Server) (r : Request) (C : Config) : Except Fail (InCtx E C s r) :=
  match hc : s.coll? r.url with
  | none => .error ⟨404, by decide⟩
  | some coll =>
    if hk : coll.kind = .inbox ∨ coll.kind = .sharedInbox then
    if h2 : ctOk E true r = true then
    match hb : r.body with
    | none => .error ⟨400, by decide⟩
    | some a =>
      if h3 : a.isActivity = true then
      if h4 : hasRequiredProps a = true then
      match ha : a.actorOf with
      | none => .error ⟨400, by decide⟩
      | some actor =>
        if h5 : (E.authUser r = some actor ∨ originConfirmsAct E a actor = true) then
          .ok { coll := coll, hColl := hc, hKind := hk, hCT := h2, act := a, hBody := hb,
                hAct := h3, hReq := h4, actor := actor, hActor := ha, hVerified := h5 }
        else .error ⟨403, by decide⟩
      else .error ⟨400, by decide⟩
      else .error ⟨400, by decide⟩
    else .error ⟨415, by decide⟩
    else .error ⟨405, by decide⟩

/-- 7.1.3: "the remote/receiving server participates in determining targeting and performing
delivery to specific inboxes": an activity posted to the sharedInbox goes to the sharedInbox
collection if it is Public, and to the inbox of every local actor that it addresses directly
or that follows its actor (and has not blocked it).  A POST to an actor's inbox goes to that
inbox. -/
def localTargets (s : Server) (c : Coll) (actor : IRI) (a : Json) : List Edit :=
  if c.kind = .sharedInbox then
    (if a.isPublic then pushInbox s c.id (itemOf a) else []) ++
    (s.colls.filter (fun k => k.kind == .inbox && !s.blocks.contains (k.owner, actor) &&
        (a.audience.contains k.owner ||
         match s.actorColl k.owner "following" with
         | some f => match s.coll? f with
                     | some fc => fc.ids.contains actor
                     | none => false
         | none => false))).flatMap (fun k => pushInbox s k.id (itemOf a))
  else pushInbox s c.id (itemOf a)

/-- 7.5: the Accept or Reject generated for a Follow. -/
def mkAnswer (ty : String) (id : IRI) (followed : IRI) (follow : Json) (follower : IRI) : Json :=
  jo [("@context", js asContext), ("type", js ty), ("id", js id), ("actor", js followed),
      ("object", follow), ("to", jas [follower])]

/-- The collection IRI that property `k` of stored object `o` names. -/
def Server.objColl (s : Server) (o : IRI) (k : String) : Option IRI :=
  (s.lookup o).bind (fun x => (x.first? k).bind Json.idOf)

/-- 7.2: "it is likely that the server will want to locally store a representation of this
activity and its accompanying object" (after the validation of 3). -/
def inCreate (E : Env) (actor : IRI) (a : Json) : List Edit :=
  match a.first? "object" with
  | some (.obj o) =>
    if (match (Json.obj o).idOf with
        | some i => E.origin i == E.origin actor
        | none => false) || originConfirms E (.obj o) then [.put (.obj o)] else []
  | _ => []

/-- 7.3: "SHOULD update its copy of the object of the same id to the copy supplied in the
Update activity ... a complete replacement"; "MUST take care to be sure that the Update is
authorized ... ensuring that the Update and its object are of same origin". -/
def inUpdate (E : Env) (actor : IRI) (a : Json) : List Edit :=
  match a.first? "object" with
  | some (.obj o) =>
    match (Json.obj o).idOf with
    | some i => if E.origin i == E.origin ((a.idOf).getD actor) then [.put (.obj o)] else []
    | none => []
  | _ => []

/-- 7.4: "(assuming the object is owned by the sending actor / server) ... SHOULD remove its
representation of the object with the same id, and MAY replace that representation with a
Tombstone object". -/
def inDelete (E : Env) (C : Config) (s : Server) (actor : IRI) (a : Json) : List Edit :=
  match a.objectId with
  | some i => if E.origin i == E.origin actor then effDelete C s a else []
  | none => []

/-- 7.5: the answer to a Follow ("SHOULD generate either an Accept or Reject activity with the
Follow as the object and deliver it to the actor of the Follow"); on Accept the follower joins
the followers collection (5.3, "added as a side effect"). -/
def inFollow (E : Env) (C : Config) (s : Server) (actor : IRI) (a : Json) : List Edit :=
  match a.objectId with
  | some f =>
    if E.origin f == E.self && (s.lookup f).isSome then
      match C.answerFollow a with
      | some true =>
        let acc := mkAnswer "Accept" (E.mint s.counter) f a actor
        [.tick, .put acc] ++
        (match s.actorColl f "outbox" with
         | some ob => pushIf s ob .outbox (itemOf acc)
         | none => []) ++
        (match s.actorColl f "followers" with
         | some fl => pushIf s fl .followers (js actor)
         | none => []) ++
        deliverEdits E C s acc acc audienceProps []
      | some false =>
        if C.sendReject then
          let rej := mkAnswer "Reject" (E.mint s.counter) f a actor
          [.tick, .put rej] ++
          (match s.actorColl f "outbox" with
           | some ob => pushIf s ob .outbox (itemOf rej)
           | none => []) ++
          deliverEdits E C s rej rej audienceProps []
        else []
      | none => []
    else []
  | none => []

/-- 7.6: "If the object of an Accept received to an inbox is a Follow activity previously sent
by the receiver, the server SHOULD add the actor to the receiver's Following Collection." -/
def inAccept (E : Env) (s : Server) (actor : IRI) (a : Json) : List Edit :=
  match a.objectId.bind s.lookup with
  | some fw =>
    if fw.hasType "Follow" && fw.objectId == some actor then
      match fw.actorOf with
      | some me =>
        if E.origin me == E.self then
          match s.actorColl me "following" with
          | some fl => pushIf s fl .following (js actor)
          | none => []
        else []
      | none => []
    else []
  | none => []

/-- 7.10 / 7.11: "SHOULD increment the object's count of likes [shares] by adding the received
activity to the likes [shares] collection if this collection is present". -/
def inCount (s : Server) (prop : String) (k : Kind) (a : Json) : List Edit :=
  match a.objectId with
  | some o => match s.objColl o prop with
    | some l => pushIf s l k (itemOf a)
    | none => []
  | none => []

/-- 7.12 with 6.10: undo a Follow, Like or Announce of the same actor. -/
def inUndo (s : Server) (actor : IRI) (a : Json) : List Edit :=
  match undone s a with
  | some u =>
    if u.actorOf == some actor then
      if u.hasType "Follow" then
        match u.objectId with
        | some f => match s.actorColl f "followers" with
          | some fl => dropIf s fl .followers actor
          | none => []
        | none => []
      else if u.hasType "Like" || u.hasType "Announce" then
        match u.objectId, u.idOf with
        | some o, some ui =>
          match s.objColl o (if u.hasType "Like" then "likes" else "shares") with
          | some l => dropIf s l (if u.hasType "Like" then .likes else .shares) ui
          | none => []
        | _, _ => []
      else []
    else []
  | none => []

/-- The inbox side effects (7.2-7.12) of activity `a` from `actor`.  Reject (7.7): "The server
MUST NOT add the actor to the receiver's Following Collection": no effect.  Block received:
none (6.9 says it should not be delivered). -/
def inboxEffects (E : Env) (C : Config) (s : Server) (actor : IRI) (a : Json) : List Edit :=
  if a.hasType "Create" then inCreate E actor a
  else if a.hasType "Update" then inUpdate E actor a
  else if a.hasType "Delete" then inDelete E C s actor a
  else if a.hasType "Follow" then inFollow E C s actor a
  else if a.hasType "Accept" then inAccept E s actor a
  else if a.hasType "Reject" then []
  else if a.hasType "Add" then effAdd E C s a
  else if a.hasType "Remove" then effRemove E C s a
  else if a.hasType "Like" then inCount s "likes" .likes a
  else if a.hasType "Announce" then inCount s "shares" .shares a
  else if a.hasType "Undo" then inUndo s actor a
  else []

/-- The response and edits of an accepted inbox POST.  The response code is not fixed by the
document (Observation); 202 Accepted is used. -/
def inboxSuccess (E : Env) (C : Config) (s : Server) (r : Request) (c : InCtx E C s r) :
    Response × List Edit :=
  let a := c.act
  let first := match a.idOf with
    | some i => !s.seen.contains i
    | none => true
  if c.coll.kind = .inbox ∧ s.blocks.contains (c.coll.owner, c.actor) then (resp 202, [])
  else
    let store := if first then (match a.idOf with
                                | some _ => [Edit.put a]
                                | none => []) else []
    let eff := if first then inboxEffects E C s c.actor a else []
    -- 7.1.2 forwarding: only the to, cc, audience of the original activity, body unchanged
    let fwd := if shouldForward E C s a then deliverEdits E C s a a forwardProps [] else []
    let seenE := match a.idOf with
      | some i => if first then [Edit.seen i] else []
      | none => []
    (resp 202, localTargets s c.coll c.actor a ++ store ++ eff ++ fwd ++ seenE)

/-- POST to an inbox.  5.2: "Non-federated servers SHOULD return a 405 Method Not Allowed upon
receipt of a POST request." -/
def postInbox (E : Env) (C : Config) (s : Server) (r : Request) : Response × List Edit :=
  if C.s2s then
    match inboxCheck E s r C with
    | .error f => (resp f.code, [])
    | .ok c => inboxSuccess E C s r c
  else (resp 405, [])

/-! ## GET -/

/-- B.11: "servers should omit these properties during display as well", except for the
author. -/
def presentObj (viewer : Option IRI) (o : Json) : Json :=
  match viewer with
  | some v => if o.actorOf == some v || (o.refsOf "attributedTo").contains v then o else o.stripBlind
  | none => o.stripBlind

/-- GET of an object or collection of this server (3.2, 5, 6.4). -/
def getResource (E : Env) (C : Config) (s : Server) (r : Request) : Response × List Edit :=
  let viewer := E.authUser r
  let ct : Headers := [("Content-Type", asMediaType)]
  if E.origin r.url != E.self then (resp 404, [])
  -- 3.2: "Servers MAY implement other behavior for requests which do not comply": 406 here
  else if !acceptOk E r then (resp 406, [])
  else match s.coll? r.url with
    | some c => (⟨200, ct, some (c.render (presentItems s viewer c))⟩, [])
    | none =>
      match s.lookup r.url with
      | none => (resp 404, [])
      | some o =>
        -- 6.4: "SHOULD respond with either the HTTP 410 Gone status code if a Tombstone object
        -- is presented as the response body, otherwise respond with a HTTP 404 Not Found"
        if o.hasType "Tombstone" then (⟨410, ct, some o⟩, [])
        else if visibleTo s viewer o then (⟨200, ct, some (presentObj viewer o)⟩, [])
        -- 3.2: "403 Forbidden ... where the existence of the object is considered private";
        -- "MAY instead respond with a status code of 404 Not Found"
        else (resp (if C.hideExistence then 404 else 403), [])

/-! ## The state machine -/

/-- The reference server: one request, one response and its side effects. -/
def handle (E : Env) (C : Config) (s : Server) (r : Request) : Response × List Edit :=
  match r.method with
  | .post =>
    match s.coll? r.url with
    | some c =>
      if c.kind = .outbox then postOutbox E C s r
      else if c.kind = .inbox ∨ c.kind = .sharedInbox then postInbox E C s r
      else (resp 405, [])
    | none => (resp 404, [])
  | .get => getResource E C s r
  | _ => (resp 405, [])

/-- A transition of the state machine. -/
def step (E : Env) (C : Config) (s : Server) (r : Request) : Server × Response :=
  let p := handle E C s r
  (s.apply p.2, p.1)

/-- Run a list of requests. -/
def run (E : Env) (C : Config) : Server → List Request → Server × List Response
  | s, [] => (s, [])
  | s, r :: rs =>
    let p := step E C s r
    let q := run E C p.1 rs
    (q.1, p.2 :: q.2)

end Owl2Verify.SemWeb.Full.ActivityPub
