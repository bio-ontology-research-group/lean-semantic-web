/-!
  LeanSemanticWeb.Specs.ActivityPub.Base

  ActivityPub (W3C Recommendation, 23 January 2018): the shared basis.

  * A small JSON model (`Json`, `JList`, `JObj`, one mutual inductive so that functions over it
    are structurally recursive and `decide +kernel` can evaluate them).  ActivityStreams 2.0
    documents are handled as compacted JSON-LD, i.e. as plain JSON, as the document allows
    ("JSON-LD documents and ActivityStreams can be understood as plain old simple JSON", 1).
  * The small part of the Activity Streams 2.0 data model that ActivityPub needs, defined here
    (the ActivityStreams translation is a separate module and is NOT imported): the `id`,
    `type`, `actor`, `object`, `target`, audience and collection properties, the Activity /
    Actor / Collection type names of the Activity Vocabulary core, and the special Public
    collection (5.6).
  * HTTP as an explicit data model: a request and a response are records whose header section
    is a list of name/value pairs (names compared case-insensitively) and whose body is the
    parsed JSON document.  Byte-level serialisation, media-type grammar, content negotiation,
    authentication and URI syntax are parameters (see `State.Env`).

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.ActivityPub

/-- An IRI / URI, kept as a string (URI syntax is a parameter, `Env.isValidUri`). -/
abbrev IRI := String

/-! ## Small string helpers (structural, kernel-reducible) -/

/-- ASCII lower case of a character list. -/
def lowerL (l : List Char) : List Char := l.map Char.toLower

/-- ASCII lower case (HTTP header names are case-insensitive). -/
def lower (s : String) : String := String.ofList (lowerL s.toList)

/-- `l` starts with `p`. -/
def startsWithL : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithL xs ys

/-- `s` starts with `p`. -/
def startsWith (s p : String) : Bool := startsWithL s.toList p.toList

/-! ## JSON (RFC 8259 data model; numbers are integers in this model) -/

mutual
/-- A JSON value.  Numbers are restricted to integers (floating point is not needed by any
ActivityPub rule). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : JList)
  | obj (kvs : JObj)
/-- A JSON array. -/
inductive JList where
  | nil
  | cons (x : Json) (xs : JList)
/-- A JSON object: an ordered list of members. -/
inductive JObj where
  | nil
  | cons (k : String) (v : Json) (rest : JObj)
end

deriving instance DecidableEq for Json

instance : Inhabited Json := ⟨.null⟩

/-- Build an array from a list. -/
def JList.ofList : List Json → JList
  | [] => .nil
  | x :: xs => .cons x (JList.ofList xs)

/-- The elements of an array. -/
def JList.toList : JList → List Json
  | .nil => []
  | .cons x xs => x :: xs.toList

/-- Build an object from a member list. -/
def JObj.ofList : List (String × Json) → JObj
  | [] => .nil
  | (k, v) :: xs => .cons k v (JObj.ofList xs)

/-- The members of an object. -/
def JObj.toList : JObj → List (String × Json)
  | .nil => []
  | .cons k v r => (k, v) :: r.toList

/-- Value of the first member named `k`. -/
def JObj.get? : JObj → String → Option Json
  | .nil, _ => none
  | .cons k v rest, k' => if k = k' then some v else rest.get? k'

/-- Remove every member named `k`. -/
def JObj.erase : JObj → String → JObj
  | .nil, _ => .nil
  | .cons k v rest, k' => if k = k' then rest.erase k' else .cons k v (rest.erase k')

/-- Set member `k` to `v`: replaces the first member named `k` (removing later duplicates), or
appends the member at the end. -/
def JObj.set : JObj → String → Json → JObj
  | .nil, k, v => .cons k v .nil
  | .cons k' v' rest, k, v => if k' = k then .cons k v (rest.erase k) else .cons k' v' (rest.set k v)

/-- The member names of an object. -/
def JObj.keys : JObj → List String
  | .nil => []
  | .cons k _ r => k :: r.keys

/-- Short constructors for writing documents. -/
def js (s : String) : Json := .str s
/-- Object from a member list. -/
def jo (l : List (String × Json)) : Json := .obj (JObj.ofList l)
/-- Array from a list. -/
def ja (l : List Json) : Json := .arr (JList.ofList l)
/-- Array of strings. -/
def jas (l : List String) : Json := .arr (JList.ofList (l.map Json.str))

/-- Member `k` of an object (none for non-objects). -/
def Json.get? : Json → String → Option Json
  | .obj kvs, k => kvs.get? k
  | _, _ => none

/-- Set member `k` of an object (non-objects are left unchanged). -/
def Json.set : Json → String → Json → Json
  | .obj kvs, k, v => .obj (kvs.set k v)
  | j, _, _ => j

/-- Remove member `k` of an object. -/
def Json.erase : Json → String → Json
  | .obj kvs, k => .obj (kvs.erase k)
  | j, _ => j

/-- Is the value an object? -/
def Json.isObj : Json → Bool
  | .obj _ => true
  | _ => false

/-- The member names of an object. -/
def Json.keys : Json → List String
  | .obj kvs => kvs.keys
  | _ => []

/-- A string value. -/
def Json.asStr? : Json → Option String
  | .str s => some s
  | _ => none

/-! ## ActivityStreams links: a property value is an IRI, an embedded object, or an array -/

mutual
/-- The IRIs a property value refers to: a string is an IRI; an embedded object contributes its
`id` (if it has a string `id`); an array contributes the IRIs of its elements (Activity
Streams 2.0, 2.2 and 4.4: a value may be a link, an object or an array of them). -/
def Json.refs : Json → List IRI
  | .str s => [s]
  | .arr xs => JList.refs xs
  | .obj kvs => JObj.idRef kvs
  | _ => []
/-- The IRIs of the elements of an array. -/
def JList.refs : JList → List IRI
  | .nil => []
  | .cons x xs => Json.refs x ++ JList.refs xs
/-- The string `id` member of an object, as a singleton list. -/
def JObj.idRef : JObj → List IRI
  | .nil => []
  | .cons k v rest => if k = "id" then (match v with | .str s => [s] | _ => []) else JObj.idRef rest
end

/-- The IRIs referred to by property `k` of `o` (empty if absent). -/
def Json.refsOf (o : Json) (k : String) : List IRI :=
  match o.get? k with
  | some v => v.refs
  | none => []

/-- The `id` of an object, or the IRI itself when the value is a link (3.1: "id: the object's
unique global identifier"). `none` when the id is absent or `null` (anonymous / transient). -/
def Json.idOf : Json → Option IRI
  | .str s => some s
  | .obj kvs => match kvs.get? "id" with
    | some (.str s) => some s
    | _ => none
  | _ => none

/-- The embedded objects of property `k` (array elements that are objects, or the object). -/
def Json.embedded (o : Json) (k : String) : List Json :=
  match o.get? k with
  | some (.obj kvs) => [.obj kvs]
  | some (.arr xs) => xs.toList.filter Json.isObj
  | _ => []

/-- The single value of property `k` (the first array element when it is an array). -/
def Json.first? (o : Json) (k : String) : Option Json :=
  match o.get? k with
  | some (.arr xs) => xs.toList.head?
  | v => v

/-- The `type` names of an object (3.1: "type: the type of the object"); a string or an array
of strings. -/
def Json.types (o : Json) : List String :=
  match o.get? "type" with
  | some (.str s) => [s]
  | some (.arr xs) => (xs.toList.filterMap Json.asStr?)
  | _ => []

/-- `o` has type name `t`. -/
def Json.hasType (o : Json) (t : String) : Bool := o.types.contains t

/-- The IRI of the single `actor` of an activity. -/
def Json.actorOf (o : Json) : Option IRI := (o.first? "actor").bind Json.idOf

/-- The IRI of the single `object` of an activity. -/
def Json.objectId (o : Json) : Option IRI := (o.first? "object").bind Json.idOf

/-- The IRI of the single `target` of an activity. -/
def Json.targetId (o : Json) : Option IRI := (o.first? "target").bind Json.idOf

/-! ## The Activity Vocabulary core types needed here (Activity Vocabulary 2, 3) -/

/-- Activity types of the Activity Vocabulary (3.1), with the core types `Activity` and
`IntransitiveActivity` (2). -/
def activityTypes : List String :=
  ["Activity", "IntransitiveActivity", "Accept", "Add", "Announce", "Arrive", "Block", "Create",
   "Delete", "Dislike", "Flag", "Follow", "Ignore", "Invite", "Join", "Leave", "Like", "Listen",
   "Move", "Offer", "Question", "Reject", "Read", "Remove", "TentativeReject", "TentativeAccept",
   "Travel", "Undo", "Update", "View"]

/-- Actor types of the Activity Vocabulary (3.2). -/
def actorTypes : List String := ["Application", "Group", "Organization", "Person", "Service"]

/-- Collection types (Activity Vocabulary 2). -/
def collectionTypes : List String :=
  ["Collection", "OrderedCollection", "CollectionPage", "OrderedCollectionPage"]

/-- The audience targeting properties (Activity Streams 2.0 5.1; ActivityPub 6.1, 7.1). -/
def audienceProps : List String := ["to", "bto", "cc", "bcc", "audience"]

/-- The properties used for inbox forwarding (7.1.2): `to`, `cc`, `audience`. -/
def forwardProps : List String := ["to", "cc", "audience"]

/-- The properties that link to other objects, inspected by 6.1 and 7.1.2. -/
def linkProps : List String := ["inReplyTo", "object", "target", "tag"]

/-- 6.1, 7: "MUST provide the object property in the activity: Create, Update, Delete, Follow,
Add, Remove, Like, Block, Undo". -/
def needsObject : List String :=
  ["Create", "Update", "Delete", "Follow", "Add", "Remove", "Like", "Block", "Undo"]

/-- 6.1, 7: "MUST also provide the target property: Add, Remove". -/
def needsTarget : List String := ["Add", "Remove"]

/-- 6.1 / 7: the activity carries every property the document requires for its type. -/
def hasRequiredProps (a : Json) : Bool :=
  (a.types.all fun t => !(needsObject.contains t) || (a.get? "object").isSome) &&
  (a.types.all fun t => !(needsTarget.contains t) || (a.get? "target").isSome)

/-- 5.6: "the special "public" collection, with the identifier
https://www.w3.org/ns/activitystreams#Public". -/
def asPublic : IRI := "https://www.w3.org/ns/activitystreams#Public"

/-- 5.6 Note: `Public` and `as:Public` are valid compacted representations of the Public
collection; implementations "should be prepared to accept all three representations". -/
def isPublicId (s : IRI) : Bool := s == asPublic || s == "Public" || s == "as:Public"

/-- The audience IRIs of an object (`to`, `bto`, `cc`, `bcc`, `audience`). -/
def Json.audience (o : Json) : List IRI := audienceProps.flatMap o.refsOf

/-- The object is addressed to the Public collection. -/
def Json.isPublic (o : Json) : Bool := o.audience.any isPublicId

/-- 6 / 7: remove `bto` and `bcc` ("The server MUST remove the bto and/or bcc properties, if
they exist, from the ActivityStreams object before delivery"). -/
def Json.stripBlind (o : Json) : Json := (o.erase "bto").erase "bcc"

/-! ## Media types (3.2, 6, 7) -/

/-- `application/ld+json; profile="https://www.w3.org/ns/activitystreams"`. -/
def asMediaType : String := "application/ld+json; profile=\"https://www.w3.org/ns/activitystreams\""

/-- `application/activity+json`. -/
def activityJson : String := "application/activity+json"

/-! ## HTTP as data (RFC 7231) -/

/-- HTTP request methods. -/
inductive Method where
  | get | head | post | put | delete | options
  | other (s : String)
  deriving DecidableEq, Repr

/-- A header section: name/value pairs. -/
abbrev Headers := List (String × String)

/-- The first value of header `n` (names compared case-insensitively, RFC 7230 3.2). -/
def header? (h : Headers) (n : String) : Option String :=
  (h.find? (fun p => lower p.1 == lower n)).map Prod.snd

/-- An HTTP request: method, effective request URI, header section and the parsed body. -/
structure Request where
  method : Method
  url : IRI
  headers : Headers
  body : Option Json
  deriving DecidableEq

/-- An HTTP response: status code, header section and the parsed body. -/
structure Response where
  status : Nat
  headers : Headers
  body : Option Json
  deriving DecidableEq

/-- A response without body. -/
def resp (n : Nat) : Response := ⟨n, [], none⟩

/-- The `Location` header of a response. -/
def Response.location (r : Response) : Option String := header? r.headers "Location"

end LeanSemanticWeb.Specs.ActivityPub
