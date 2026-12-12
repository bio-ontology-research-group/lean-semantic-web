import Owl2Verify.SemWeb.Full.Lws.Clauses
/-!
  Owl2Verify.SemWeb.Full.Lws.Notify

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026), Sections 9 to 11:
  notification discovery (9.1), the notification envelope and activities (9.2), batching
  (9.2.4), subscriptions with their scope, authorization and response (9.3), subscription type
  identifiers (9.3.5); the LWS media type and profile (10.1, 10.1.1), content negotiation
  (10.1.2), the pagination model (10.1.3); the JSON-LD context (11).

  Modelling notes.
  * Delivery channels (notification suites) are outside the document; a subscription is the
    record of its subscriber, type and topics.
  * The Activity Streams 2.0 activity types are copied from Activity Vocabulary 3.1 (saved
    `as2-vocab.html`); the rest of the AS2 data model is a parameter (`as2Valid`).
  * JSON-LD compaction (10.1.1 "in compacted document form") is a parameter.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## Section 9.1: notification discovery -/

/-- 9.1: "The service object MUST include a serviceEndpoint property whose value is the URI of
the subscription endpoint. The service object MUST include a subscriptionType property whose
value is an array of strings". -/
def validNotificationService (U : UriSyntax) (svc : Json) : Bool :=
  serviceHasType svc "NotificationService" &&
    (match svc.get? "serviceEndpoint" with | some (.str e) => U.isUri e | _ => false) &&
    (match svc.get? "subscriptionType" with | some v => v.isStrSet | none => false)

/-- 9.1: "A storage that supports notifications MUST advertise a service object in the service
array of its storage description resource with type equal to NotificationService", well formed
as above. -/
def c9_1_advertised (U : UriSyntax) (supportsNotifications : Bool) (d : Json) : Bool :=
  !supportsNotifications ||
    ((servicesOfType d "NotificationService").any (validNotificationService U))

/-- The subscription types a description advertises (9.1 "The subscriptionType array advertises
exactly which types are available"). -/
def advertisedSubscriptionTypes (d : Json) : List String :=
  (servicesOfType d "NotificationService").flatMap (fun s => match s.get? "subscriptionType" with
    | some v => v.strs
    | none => [])

/-! ## Section 9.2: notification data model -/

/-- Activity Vocabulary 3.1 "Activity Types", together with the core types Activity and
IntransitiveActivity (2.1 of the vocabulary): the values 9.2.2 accepts as "Activity Streams 2.0
activity type". -/
def as2ActivityTypes : List String :=
  ["Activity", "IntransitiveActivity", "Accept", "TentativeAccept", "Add", "Arrive", "Create",
   "Delete", "Follow", "Ignore", "Join", "Leave", "Like", "Offer", "Invite", "Reject",
   "TentativeReject", "Remove", "Undo", "Update", "View", "Listen", "Read", "Move", "Travel",
   "Announce", "Block", "Flag", "Dislike", "Question"]

/-- An optional property whose value, if present, MUST be a URI. -/
def optUri (U : UriSyntax) (j : Json) (k : String) : Bool :=
  match j.get? k with
  | none => true
  | some (.str u) => U.isUri u
  | some _ => false

/-- 9.2.2 `object`: "A JSON object identifying the resource ... id — REQUIRED. The URI of the
resource. type — REQUIRED. An array of strings containing at least one resource type". -/
def validActivityObject (U : UriSyntax) (o : Json) : Bool :=
  o.isObj && (match o.get? "id" with | some (.str u) => U.isUri u | _ => false) &&
    (match o.get? "type" with
     | some (.arr (x :: xs)) => (x :: xs).all Json.isStr
     | _ => false)

/-- 9.2.2: "Each activity object ... MUST conform to the Activity Streams 2.0 data model
[`as2Valid`, parameter] and MUST include: id — REQUIRED. A string uniquely identifying the
activity. type — REQUIRED. An array of strings containing at least one Activity Streams 2.0
activity type. object — REQUIRED ... published — REQUIRED. A datetime value conforming to
[RFC3339]"; "OPTIONAL: actor — a URI ...; target — a URI ...; origin — a URI". -/
def validActivity (U : UriSyntax) (as2Valid : Json → Bool) (a : Json) : Bool :=
  a.isObj && as2Valid a &&
    (match a.get? "id" with | some (.str _) => true | _ => false) &&
    (match a.get? "type" with
     | some (.arr xs) => xs.all Json.isStr && xs.any (fun x => match x with
         | .str t => strIn t as2ActivityTypes
         | _ => false)
     | _ => false) &&
    (match a.get? "object" with | some o => validActivityObject U o | none => false) &&
    (match a.get? "published" with | some (.str t) => isRfc3339 t | _ => false) &&
    optUri U a "actor" && optUri U a "target" && optUri U a "origin"

/-- 9.2.1: "type — REQUIRED. The value MUST be the string Notification. storage — REQUIRED. A
URI identifying the LWS storage ... activity — REQUIRED. A JSON object or an array of JSON
objects, each conforming to the Activity Streams 2.0 data model"; 9.2.4 "providing an array of
activity objects as the value of the activity property". -/
def validNotification (U : UriSyntax) (as2Valid : Json → Bool) (n : Json) : Bool :=
  n.isObj &&
    (match n.get? "type" with | some (.str t) => strEq t "Notification" | _ => false) &&
    (match n.get? "storage" with | some (.str u) => U.isUri u | _ => false) &&
    (match n.get? "activity" with
     | some (.arr xs) => xs.all (validActivity U as2Valid)
     | some a => a.isObj && validActivity U as2Valid a
     | none => false)

/-- 9.2.3: "A server MUST support the following Activity Streams 2.0 activity types ...: Create —
... The target field indicates the container to which the resource was added. Update ...
Delete — ... The origin field indicates the container from which the resource was removed";
"Move — ... The origin field indicates the container from which the resource was removed, and
the target field indicates the container into which it was added".  A server event is
well-described when it carries those fields. -/
def eventWellFormed (e : Event) : Bool :=
  if strEq e.kind "Create" then e.target.isSome
  else if strEq e.kind "Delete" then e.origin.isSome
  else if strEq e.kind "Move" then e.origin.isSome && e.target.isSome
  else true

/-- 9.2.3 against the state after the event: Create's target and Move's target are the parent
of the object, Move's object is the resource "as it exists after the move". -/
def eventConsistent (s' : Store) (e : Event) : Bool :=
  eventWellFormed e &&
    (if strEq e.kind "Create" || strEq e.kind "Move" then
       s'.parentOf e.object == e.target
     else true)

/-- 9.2.1 / 9.2.2: the activity a server event becomes (`actor` omitted by default, 15.1 "The
actor property SHOULD be omitted by default"). -/
def activityOf (e : Event) (id published : String) : Json :=
  .obj ([("id", .str id), ("type", .arr [.str e.kind]),
    ("object", .obj [("id", .str e.object), ("type", .arr [.str e.objKind.name])])] ++
    (match e.target with | some t => [("target", .str t)] | none => []) ++
    (match e.origin with | some o => [("origin", .str o)] | none => []) ++
    [("published", .str published)])

/-- 9.2.1 / 9.2.4: a notification envelope with one activity or a batch of activities. -/
def notificationOf (storage : String) (acts : List Json) : Json :=
  .obj [("@context", .arr [.str lwsProfile, .str "https://www.w3.org/ns/activitystreams"]),
    ("type", .str "Notification"), ("storage", .str storage),
    ("activity", match acts with | [a] => a | _ => .arr acts)]

/-! ## Section 9.3: subscriptions -/

/-- 9.3.1: "type — REQUIRED. A string identifying the subscription type. The value MUST be one
of the types listed in the subscriptionType array of the NotificationService. topic — REQUIRED.
An array of URIs identifying the resources included in the subscription"; "MAY contain
additional fields". -/
def validSubscriptionRequest (U : UriSyntax) (types : List String) (j : Json) : Bool :=
  j.isObj &&
    (match j.get? "type" with | some (.str t) => strIn t types | _ => false) &&
    (match j.get? "topic" with
     | some (.arr xs) => xs.all (fun x => match x with | .str u => U.isUri u | _ => false)
     | _ => false)

/-- The topics of a subscription request. -/
def topicsOf (j : Json) : List String := (j.getArr "topic").filterMap Json.asStr?

/-- A subscription held by the server. -/
structure Subscription where
  subscriber : Agent
  type : String
  topics : List String
  uri : String
  deriving Repr

/-- 9.3.2: "A subscription to a container is recursive: the subscriber receives notifications
for the container itself and for all resources transitively contained in that container. A
subscription to a data resource applies only to that individual resource." -/
def inScope (s : Store) (topic r : String) : Bool :=
  strEq r topic || (s.isContainer topic && s.isDescendant r topic)

/-- 9.3 / 9.3.3 / 9.3.4: handle a subscription request at the notification endpoint: "The request
body MUST use the application/ld+json; profile=... media type"; "If a subscriber does not have
the equivalent of read access to all resources listed in the topic array, the server MUST reject
the subscription request"; the successful response "MUST use the application/ld+json;
profile=... media type ... and MUST contain ... type — ... equal to the subscription type from
the request. subscription — ... A URL representing the subscription".  The status of a
successful creation is not stated; 201 is the model's choice. -/
def subscribe (U : UriSyntax) (types : List String) (auth : Option Agent → Operation → String → Bool)
    (agent : Option Agent) (ct : MediaType) (body : Json) (subUri : String) :
    Resp × Option Subscription :=
  if !ct.beq lwsJsonLd || !validSubscriptionRequest U types body then ({ status := 400 }, none)
  else match agent with
    | none => ({ status := 401, wwwAuthenticate := true }, none)
    | some a =>
      if !(topicsOf body).all (fun t => auth agent .read t) then ({ status := 403 }, none)
      else
        let t := (body.getStr? "type").getD ""
        ({ status := 201, contentType := some lwsJsonLd,
           body := .json (.obj [("@context", .arr [.str lwsProfile]), ("type", .str t),
             ("subscription", .str subUri)]) }, some ⟨a, t, topicsOf body, subUri⟩)

/-- 9.3.4: a subscription response is valid for a request. -/
def validSubscriptionResponse (U : UriSyntax) (req : Json) (p : Resp) : Bool :=
  p.contentType.any (fun m => m.beq lwsJsonLd) &&
    match p.body with
    | .json j => j.getStr? "type" == req.getStr? "type" &&
        (match j.get? "subscription" with | some (.str u) => U.isUri u | _ => false)
    | _ => false

/-- 9.3.3: "A server MUST NOT deliver a notification about a resource that the subscriber is
not authorized to read at the time the event occurs. This applies to all resources within the
scope of a subscription"; with 9.3.2 for the scope (computed in the state `s` in which the
event's object exists: before a deletion, after a creation or move). -/
def deliverable (s : Store) (auth : Option Agent → Operation → String → Bool)
    (sub : Subscription) (e : Event) : Bool :=
  sub.topics.any (fun t => inScope s t e.object) && auth (some sub.subscriber) .read e.object

/-- 9.3.3: "If the subscriber's access to a resource ... is revoked after the subscription is
created, the server MUST stop delivering notifications for the affected resources. The server
SHOULD NOT terminate the entire subscription unless the subscriber has lost access to all
resources in the topic array": the termination condition. -/
def mayTerminate (auth : Option Agent → Operation → String → Bool) (sub : Subscription) : Bool :=
  sub.topics.all (fun t => !auth (some sub.subscriber) .read t)

/-- 9.3.3 as a clause over a delivery decision: every delivered notification is deliverable. -/
def c9_3_3_delivery (s : Store) (auth : Option Agent → Operation → String → Bool)
    (sub : Subscription) (delivered : List Event) : Bool :=
  delivered.all (deliverable s auth sub)

/-- 9.3.5: "Each notification suite MUST be associated with a subscription type string" (a
field), "used in the subscriptionType array of a NotificationService and in the type field of a
subscription request". -/
structure NotificationSuite where
  name : String
  subscriptionType : String
  deriving Repr

/-- 9.3.5: a request uses a suite's subscription type that the service advertises. -/
def requestUsesSuite (d : Json) (suite : NotificationSuite) (req : Json) : Bool :=
  strIn suite.subscriptionType (advertisedSubscriptionTypes d) &&
    req.getStr? "type" == some suite.subscriptionType

/-! ## Section 10: the LWS media type -/

/-- 10.1.2: "RDF media types that define this parameter include application/ld+json,
text/turtle, application/trig, application/n-triples, and application/n-quads". -/
def rdfProfileMediaTypes : List String :=
  ["application/ld+json", "text/turtle", "application/trig", "application/n-triples",
   "application/n-quads"]

/-- 10.1.1: "A JSON-LD document conforms to the LWS profile if it is in compacted document form
using the LWS JSON-LD context (https://www.w3.org/ns/lws/v1) and it satisfies all applicable
requirements of this specification, such as those defined for a container representation".
Compaction is a parameter (`compacted`); the context check reads `@context` as the LWS context
URL or an array containing it. -/
def conformsLwsProfileJson (U : UriSyntax) (compacted : Json → Bool) (j : Json) : Bool :=
  compacted j &&
    (match j.get? "@context" with
     | some (.str c) => strEq c lwsProfile
     | some (.arr cs) => cs.any (fun c => match c with | .str x => strEq x lwsProfile | _ => false)
     | _ => false) &&
    validContainerRep U false j

/-- 10.1.1: "A representation of a container in any other RDF media type conforms to the LWS
profile if it is RDF isomorphic to the JSON-LD representation in the LWS profile of the same
container state and page", with the blank node bijection `m` as witness and the RDF reading
of the JSON-LD representation `toTriples`. -/
def conformsLwsProfileRdf (U : UriSyntax) (base : String) (jsonRep : Json) (g : List Triple)
    (m : List (String × String)) : Bool :=
  isomorphicVia m (toTriples U base jsonRep) g

/-- 10.1.2: the server's choice of media type for a container: the first acceptable media type
it can produce in the LWS profile.  "If the server selects such a media type, the response MUST
conform to the LWS profile, and its Content-Type MUST include the same profile parameter. A
server MUST NOT select such a media type if it cannot produce a representation in the LWS
profile in it." (`canProduce` is the server's set of LWS-profile serialisations.) -/
def selectMedia (canProduce : String → Bool) (acc : List MediaType) : Option MediaType :=
  if acc.isEmpty then some lwsJsonLd
  else
    (acc.find? (fun m => strIn m.type rdfProfileMediaTypes &&
      m.profile.any (fun p => strEq p lwsProfile) && canProduce m.type)).orElse
      (fun _ => if acc.any (fun m => m.beq lwsJsonLd || strEq m.type "*/*") then some lwsJsonLd
        else none)

/-- 10.1.2 clause on a selection: when the selected media type is an RDF media type that the
request asked for with the LWS profile, its Content-Type carries the same profile; a media type
selected with the LWS profile is one the server can produce in that profile. -/
def c10_1_2_selection (canProduce : String → Bool) (acc : List MediaType) (sel : Option MediaType) :
    Bool :=
  match sel with
  | none => true
  | some m =>
    (!(strIn m.type rdfProfileMediaTypes &&
        acc.any (fun a => strEq a.type m.type && a.profile.any (fun p => strEq p lwsProfile))) ||
      m.profile.any (fun p => strEq p lwsProfile)) &&
    (!m.profile.any (fun p => strEq p lwsProfile) || canProduce m.type)

/-- Turtle in the LWS profile is selected only by a server that can produce it (10.1.2). -/
theorem selectMedia_turtle :
    let acc := [(⟨"text/turtle", some lwsProfile⟩ : MediaType), lwsJsonLd]
    (selectMedia (fun t => strEq t "application/ld+json") acc).any (·.beq lwsJsonLd) = true ∧
    c10_1_2_selection (fun t => strEq t "application/ld+json") acc
      (selectMedia (fun t => strEq t "application/ld+json") acc) = true ∧
    (selectMedia (fun _ => true) acc).any (fun m => strEq m.type "text/turtle") = true ∧
    c10_1_2_selection (fun _ => true) acc (selectMedia (fun _ => true) acc) = true := by
  decide

/-- 10.1.2: "Servers MUST honor requests for application/ld+json;
profile="https://www.w3.org/ns/lws/v1" on containers". -/
theorem selectMedia_honors_lws (canProduce : String → Bool) (h : canProduce "application/ld+json" = true) :
    selectMedia canProduce [lwsJsonLd] = some lwsJsonLd := by
  simp [selectMedia, List.find?, lwsJsonLd, rdfProfileMediaTypes, strIn, strEq, h]

/-! ## Section 10.1.3: pagination model -/

/-- 10.1.3.1: page `i` (0-based) of a listing with page size `k`: "the response body contains
only the current page of items". -/
def pageOf (items : List String) (k i : Nat) : List String := (items.drop (i * k)).take k

/-- All pages of a listing, in order. -/
def pagesOf (items : List String) (k : Nat) : List (List String) :=
  (List.range (numPages items.length k)).map (pageOf items k)

/-! ## Section 11: JSON-LD context -/

/-- 11: "The LWS JSON-LD context is identified by the URL https://www.w3.org/ns/lws/v1."  The
SHA2-256 digest is "TODO" in the draft; the context document and the hash function are
parameters of `ContextCheck`. -/
def lwsContextUrl : String := lwsProfile

/-- 11: verification of the context document against the published digest (both parameters:
the draft has no digest yet). -/
structure ContextCheck where
  sha256 : String → String
  digest : Option String

/-- The context document passes the check (vacuously while the digest is unpublished). -/
def ContextCheck.ok (c : ContextCheck) (doc : String) : Bool :=
  match c.digest with
  | some d => strEq (c.sha256 doc) d
  | none => true

/-! ## Document examples of Section 9 -/

/-- Example 4: Storage description with notification service. -/
def example4 : Json :=
  .obj [("@context", .arr [.str lwsProfile]), ("id", .str "https://storage.example/"),
    ("type", .str "Storage"),
    ("service", .arr [.obj [("type", .str "NotificationService"),
      ("serviceEndpoint", .str "https://notification.example/subscriptions"),
      ("subscriptionType", .arr [.str "WebhookSubscription"])]])]

/-- Example 4 advertises a valid notification service ... -/
theorem example4_notification : c9_1_advertised toyUri true example4 = true := by decide

/-- ... but it is not a conforming storage description: its `@context` lacks the CID context
(5.1.5) and it has no `StorageRoot` service (5.1.1, 5.1.4).  Observation 1. -/
theorem example4_not_storage_description :
    contextOk example4 = false ∧
    validStorageDescription toyUri anyCid "https://storage.example/" example4 = false := by
  decide

/-- Example 5: Notification envelope. -/
def example5 : Json :=
  .obj [("@context", .arr [.str lwsProfile, .str "https://www.w3.org/ns/activitystreams"]),
    ("type", .str "Notification"), ("storage", .str "https://storage.example/"),
    ("activity", .obj [("id", .str "ec4dcc48-6581-4232-81c9-584525a98693"),
      ("type", .arr [.str "Delete"]),
      ("object", .obj [("id", .str "https://storage.example/alice/notes/shopping.txt"),
        ("type", .arr [.str "DataResource"])]),
      ("origin", .str "https://storage.example/alice/notes/"),
      ("published", .str "2026-03-26T10:30:00Z")])]

theorem example5_valid : validNotification toyUri (fun _ => true) example5 = true := by decide

/-- Example 6: Batched notification. -/
def example6 : Json :=
  .obj [("@context", .arr [.str lwsProfile, .str "https://www.w3.org/ns/activitystreams"]),
    ("type", .str "Notification"), ("storage", .str "https://storage.example/"),
    ("activity", .arr [
      .obj [("id", .str "a1b2c3d4-5678-9abc-def0-1234567890ab"), ("type", .arr [.str "Create"]),
        ("object", .obj [("id", .str "https://storage.example/alice/notes/meeting.txt"),
          ("type", .arr [.str "DataResource"])]),
        ("target", .str "https://storage.example/alice/notes/"),
        ("published", .str "2026-03-26T10:30:00Z")],
      .obj [("id", .str "b2c3d4e5-6789-abcd-ef01-234567890abc"), ("type", .arr [.str "Update"]),
        ("object", .obj [("id", .str "https://storage.example/alice/profile"),
          ("type", .arr [.str "DataResource"])]),
        ("published", .str "2026-03-26T10:30:01Z")]])]

theorem example6_valid : validNotification toyUri (fun _ => true) example6 = true := by decide

/-- A notification whose activity type is not an AS2 activity type is rejected (9.2.2). -/
theorem activity_type_checked :
    validNotification toyUri (fun _ => true)
      (example5.set "activity" (.obj [("id", .str "x"), ("type", .arr [.str "Deleted"]),
        ("object", .obj [("id", .str "https://storage.example/a"), ("type", .arr [.str "DataResource"])]),
        ("published", .str "2026-03-26T10:30:00Z")])) = false := by decide

/-- Example 7: Subscription request (body). -/
def example7 : Json :=
  .obj [("@context", .arr [.str lwsProfile]), ("type", .str "WebhookSubscription"),
    ("topic", .arr [.str "https://storage.example/alice/notes/",
      .str "https://storage.example/alice/profile"]),
    ("inbox", .str "https://receiver.example/hooks/lws")]

theorem example7_valid :
    validSubscriptionRequest toyUri (advertisedSubscriptionTypes example4) example7 = true := by
  decide

/-- A request for a type the service does not advertise is invalid (9.3.1). -/
theorem example7_wrong_type :
    validSubscriptionRequest toyUri (advertisedSubscriptionTypes example4)
      (example7.set "type" (.str "StreamingHTTPSubscription")) = false := by decide

end Owl2Verify.SemWeb.Full.Lws
