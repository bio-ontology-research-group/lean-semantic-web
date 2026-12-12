import Owl2Verify.SemWeb.Full.Ldn.Discovery
/-!
  Owl2Verify.SemWeb.Full.Ldn.Protocol

  LDN Sections 2.1, 3.2 (Sender), 3.3 (Receiver), 3.4 (Consumer), 4 (Payload) and the
  checkable statements of Section 5: one `Prop` per MUST / MUST NOT clause (and per SHOULD
  clause with checkable content), stated over ANY receiver given as a state machine
  (`ReceiverSys`), over any sender request or consumer request.  `Ldn.Receiver` gives one
  executable receiver and proves it satisfies every receiver clause.
-/

namespace Owl2Verify.SemWeb.Full.Ldn

/-! ## 2.1 Conformance classes -/

/-- 2.1: "LDN implementations may be senders, receivers or consumers." -/
inductive ConformanceClass where
  | sender | receiver | consumer
  deriving DecidableEq, Repr

/-! ## 3.2 Sender -/

/-- 3.2 MUST: "senders who want to send notifications MUST deliver them through a POST request
to the Inbox URL." -/
def SenderPostsToInbox (inbox : String) (req : Request) : Prop :=
  req.method = .POST ∧ req.url = inbox

/-- The media types listed in an `Accept-Post` header value (LDP 7.1), by essence. -/
def Env.acceptPostTypes (E : Env) (hs : Headers) : List String :=
  ((hs.getAll "Accept-Post").flatMap parseCommaList).filterMap
    (fun s => (E.parseMediaType s).map (·.essence))

/-- 3.2 (and 4): "The sender MAY use an OPTIONS request to determine the RDF content types
accepted by the server, and serialize the notification in the request body according to the
value of the Accept-Post header returned.  Otherwise, the body of the POST request MUST contain
the notification payload in JSON-LD with header Content-Type: application/ld+json.  The
Content-Type header MAY include a profile URI."  `acceptPost` is the list obtained from an
OPTIONS response, if the sender made one.  The body must parse in the declared syntax
(base: the Inbox URL). -/
def SenderBody (E : Env) (acceptPost : Option (List String)) (req : Request) : Prop :=
  ∃ m, E.contentType req.headers = some m ∧
    (match acceptPost with
     | none => m.essence = jsonLd
     | some l => m.essence ∈ l) ∧
    ∃ b g, req.body = some b ∧ E.parseRdf m req.url b = some g

/-- 3.2 SHOULD NOT: "Senders SHOULD NOT make POST requests to the Inbox that are localhost or
a loopback IP address." -/
def SenderAvoidsLoopback (E : Env) (req : Request) : Prop :=
  req.method = .POST → E.isLoopback req.url = false

/-- 3.2: "Senders can expect a 201 Created (with a Location Link header) or a 202 Accepted in
response to a successful request." (What a successful response looks like to the sender.) -/
def SenderSuccess (resp : Response) : Prop :=
  (resp.status = 201 ∧ resp.headers.has "Location" = true) ∨ resp.status = 202

/-- 3.2: a conforming sender's delivery request (after discovering `inbox`). -/
def SenderConforms (E : Env) (inbox : String) (acceptPost : Option (List String))
    (req : Request) : Prop :=
  SenderPostsToInbox inbox req ∧ SenderBody E acceptPost req

/-! ## 3.3 Receiver: a receiver as a state machine -/

/-- What the receiver did with a request.  The text speaks about whether "the notification
resource was processed successfully" or "the request was queued to be processed
asynchronously"; that is internal to the receiver, so it is returned next to the response. -/
inductive Outcome where
  /-- Processed successfully; the notification can be retrieved from this URL. -/
  | created (url : String)
  /-- Queued to be processed asynchronously. -/
  | queued
  /-- Not processed (constraints, syntax, access). -/
  | rejected
  /-- The request was not a notification delivery. -/
  | other
  deriving DecidableEq, Repr

/-- Any receiver: its Inboxes, the notifications each Inbox holds, its access control, and its
transition function. -/
structure ReceiverSys (σ : Type) where
  /-- The Inbox URLs the receiver hosts. -/
  inboxes : σ → List String
  /-- The notifications of an Inbox: URL and RDF graph ("Each notification MUST be an RDF
  source", so every notification is a graph by typing). -/
  notifications : σ → String → List (String × Graph)
  /-- Whether the requester may read a resource ("subject to the requester's access"). -/
  canRead : σ → Request → String → Bool
  /-- Whether the requester may write to the Inbox (3.3.3, 3.3.4). -/
  canWrite : σ → Request → Bool
  /-- The receiver's constraints on notifications for an Inbox (3.3.1, 5.1). -/
  constraintsOk : σ → String → Graph → Bool
  /-- The base URL the receiver resolves relative references of a POSTed body against.  The
  document does not say which (Observation 4); a receiver that mints the notification URL
  first may use it, as LDP does. -/
  postBase : σ → Request → String
  /-- One request: response, next state, outcome. -/
  step : σ → Request → Response × σ × Outcome

variable {σ : Type}

/-- A POST to one of the receiver's Inboxes. -/
def ReceiverSys.isInboxPost (R : ReceiverSys σ) (st : σ) (req : Request) : Prop :=
  req.method = .POST ∧ req.url ∈ R.inboxes st

/-- 3.3 MUST: "Receivers MUST support GET and POST requests on the Inbox URL."  Read as: a GET
or POST on an Inbox is never answered 405 (Method Not Allowed) or 501 (Not Implemented). -/
def R_SupportsGetPost (R : ReceiverSys σ) : Prop :=
  ∀ st req, req.url ∈ R.inboxes st → (req.method = .GET ∨ req.method = .POST) →
    (R.step st req).1.status ≠ 405 ∧ (R.step st req).1.status ≠ 501

/-- 3.3.1 MUST: "if the notification resource was processed successfully, receivers MUST
respond with status code 201 Created and the Location header set to the URL from which the
notification data can be retrieved". -/
def R_Created (R : ReceiverSys σ) : Prop :=
  ∀ st req u, (R.step st req).2.2 = .created u →
    R.isInboxPost st req ∧
    (R.step st req).1.status = 201 ∧ (R.step st req).1.headers.get? "Location" = some u ∧
    ∃ g, (u, g) ∈ R.notifications (R.step st req).2.1 req.url

/-- 3.3.1 MUST: "If the request was queued to be processed asynchronously, the receiver MUST
respond with a status code of 202 Accepted and include information about the status of the
request in the body of the response."  "Information" is read as a non-empty body. -/
def R_Queued (R : ReceiverSys σ) : Prop :=
  ∀ st req, (R.step st req).2.2 = .queued →
    R.isInboxPost st req ∧
    (R.step st req).1.status = 202 ∧ ∃ b, (R.step st req).1.body = some b ∧ b ≠ ""

/-- 3.3.1 SHOULD: "Receivers which enforce constraints on the notifications ... SHOULD fail to
process the notification if the constraints are not met and return the appropriate 4xx error
code."  The posted graph is read with the request's `Content-Type` against `postBase`. -/
def R_ConstraintsReject (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req g, R.isInboxPost st req → R.canWrite st req = true →
    E.bodyGraph (R.postBase st req) req.headers req.body = some g →
    R.constraintsOk st req.url g = false →
    (R.step st req).2.2 = .rejected ∧ is4xx (R.step st req).1.status = true

/-- 3.3.1 MUST: "Receivers MUST accept notifications where the request body is JSON-LD, with
the Content-Type: application/ld+json, which MAY include a profile URI."  Weak reading: such a
request is never answered 415 (Unsupported Media Type). -/
def R_AcceptsJsonLd (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req m, R.isInboxPost st req → E.contentType req.headers = some m → m.essence = jsonLd →
    (R.step st req).1.status ≠ 415

/-- 3.3.1 MUST, strong reading: a JSON-LD notification that parses, from a requester with
write access, meeting the constraints, is created or queued. -/
def R_AcceptsJsonLdStrong (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req m g, R.isInboxPost st req → R.canWrite st req = true →
    E.contentType req.headers = some m → m.essence = jsonLd →
    E.bodyGraph (R.postBase st req) req.headers req.body = some g →
    R.constraintsOk st req.url g = true →
    (∃ u, (R.step st req).2.2 = .created u) ∨ (R.step st req).2.2 = .queued

/-- The OPTIONS request on an Inbox. -/
def optionsReq (inbox : String) : Request := { method := .OPTIONS, url := inbox }

/-- 3.3.1 MAY / SHOULD: "Receivers MAY accept other RDF content types (e.g., text/turtle,
text/html), and if so, SHOULD advertise the content types they accept with an Accept-Post
header in response to an OPTIONS request on the Inbox URL."  Accepting a type is read as
creating or queuing a notification sent in it. -/
def R_AdvertisesAcceptPost (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req m, R.isInboxPost st req → E.contentType req.headers = some m →
    ((∃ u, (R.step st req).2.2 = .created u) ∨ (R.step st req).2.2 = .queued) →
    m.essence ∈ E.acceptPostTypes (R.step st (optionsReq req.url)).1.headers

/-- A GET on a URL. -/
def ReceiverSys.isGet (_R : ReceiverSys σ) (req : Request) : Prop := req.method = .GET

/-- 3.3.2 MUST: "A successful GET request on the Inbox MUST return a HTTP 200 OK with the URIs
of notifications, subject to the requester's access ... Receivers MAY list only URIs of
notifications in the Inbox that the consumer is able to access.  The Inbox URL MUST use the
http://www.w3.org/ns/ldp#contains predicate to refer to the notifications."  Read as: the
response body is RDF; every readable notification of the Inbox is listed with
`<inbox> ldp:contains <n>`; and only notifications of the Inbox are so listed. -/
def R_InboxListing (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req, req.method = .GET → req.url ∈ R.inboxes st →
    is2xx (R.step st req).1.status = true →
    (R.step st req).1.status = 200 ∧
    ∃ g, E.bodyGraph req.url (R.step st req).1.headers (R.step st req).1.body = some g ∧
      (∀ n gn, (n, gn) ∈ R.notifications st req.url → R.canRead st req n = true →
        tri req.url ldpContains n ∈ g) ∧
      (∀ n, tri req.url ldpContains n ∈ g → ∃ gn, (n, gn) ∈ R.notifications st req.url)

/-- 3.3.2 "(returning 4xx error codes as applicable)": a requester without read access gets a
4xx answer on the Inbox. -/
def R_InboxDenied (R : ReceiverSys σ) : Prop :=
  ∀ st req, req.method = .GET → req.url ∈ R.inboxes st → R.canRead st req req.url = false →
    is4xx (R.step st req).1.status = true

/-- 3.3.2 MUST: "A successful GET request on the notification URI MUST return a HTTP 200 OK
subject to the requester's access (returning 4xx error codes as applicable)." -/
def R_NotificationGet (R : ReceiverSys σ) : Prop :=
  ∀ st req i n g, req.method = .GET → req.url = n → (n, g) ∈ R.notifications st i →
    (is2xx (R.step st req).1.status = true → (R.step st req).1.status = 200) ∧
    (R.canRead st req n = false → is4xx (R.step st req).1.status = true)

/-- 3.3.2 and 4.1: a successful GET on a notification returns its RDF ("any format which
faithfully conveys the same information"; 4.1, non-normative: "The receiver is expected to
return all triples that were initially sent"). -/
def R_NotificationFaithful (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req i n g, req.method = .GET → req.url = n → (n, g) ∈ R.notifications st i →
    (R.step st req).1.status = 200 →
    ∃ g', E.bodyGraph n (R.step st req).1.headers (R.step st req).1.body = some g' ∧ g'.Eqv g

/-- 3.3.2 MUST: "The JSON-LD content type MUST be available for all resources".  Read as: a
GET with `Accept: application/ld+json` on an Inbox or a notification that succeeds is
answered in JSON-LD. -/
def R_JsonLdAvailable (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req, req.method = .GET → req.headers.get? "Accept" = some jsonLd →
    (req.url ∈ R.inboxes st ∨ ∃ i g, (req.url, g) ∈ R.notifications st i) →
    (R.step st req).1.status = 200 →
    ((E.contentType (R.step st req).1.headers).map (·.essence)) = some jsonLd

/-- 3.3.4 SHOULD: "Receivers SHOULD use constraints to filter unwarranted notifications from
being created on the server and exposed by the Inbox."  A created notification meets the
constraints of its Inbox. -/
def R_CreatedMeetsConstraints (E : Env) (R : ReceiverSys σ) : Prop :=
  ∀ st req u, (R.step st req).2.2 = .created u →
    ∃ g, E.bodyGraph (R.postBase st req) req.headers req.body = some g ∧
      R.constraintsOk st req.url g = true

/-- 3.3.3 SHOULD: "Receivers SHOULD verify the sender of the notification."  The mechanism is
open ("For example: ... whitelist ... authentication ... retrieving a copy ... digital
signature"); its verdict is `canWrite`.  A notification is only created or queued for a
verified sender. -/
def R_VerifiesSender (R : ReceiverSys σ) : Prop :=
  ∀ st req, ((∃ u, (R.step st req).2.2 = .created u) ∨ (R.step st req).2.2 = .queued) →
    R.canWrite st req = true

/-- The MUST clauses of 3.3 for receivers. -/
structure ReceiverConforms (E : Env) (R : ReceiverSys σ) : Prop where
  supportsGetPost : R_SupportsGetPost R
  created : R_Created R
  queued : R_Queued R
  acceptsJsonLd : R_AcceptsJsonLd E R
  inboxListing : R_InboxListing E R
  inboxDenied : R_InboxDenied R
  notificationGet : R_NotificationGet R
  jsonLdAvailable : R_JsonLdAvailable E R

/-- The SHOULD clauses of 3.3 with checkable content, and the faithful-content expectation. -/
structure ReceiverShould (E : Env) (R : ReceiverSys σ) : Prop where
  constraintsReject : R_ConstraintsReject E R
  acceptsJsonLdStrong : R_AcceptsJsonLdStrong E R
  advertisesAcceptPost : R_AdvertisesAcceptPost E R
  notificationFaithful : R_NotificationFaithful E R
  createdMeetsConstraints : R_CreatedMeetsConstraints E R
  verifiesSender : R_VerifiesSender R

/-! ## 3.4 Consumer -/

/-- 3.4: "Consumers retrieve the URIs of notifications in an Inbox through making a GET request
on the Inbox URL". -/
def ConsumerGetsInbox (inbox : String) (req : Request) : Prop :=
  req.method = .GET ∧ req.url = inbox

/-- 3.4 MUST: "The URIs of the notifications MUST be discoverable through the
http://www.w3.org/ns/ldp#contains predicate of the Inbox URL": the consumer's reading of a
listing. -/
def consumerListing (E : Env) (inbox : String) (resp : Response) : List String :=
  match E.bodyGraph inbox resp.headers resp.body with
  | some g => objIris g inbox ldpContains
  | none => []

/-- The media-type essences of an `Accept` header value (q-values ignored). -/
def Env.acceptTypes (E : Env) (hs : Headers) : List String :=
  ((hs.getAll "Accept").flatMap parseCommaList).filterMap
    (fun s => (E.parseMediaType s).map (·.essence))

/-- 3.4 SHOULD: "When retrieving the Inbox or the individual notifications, the consumer
SHOULD explicitly set the Accept header to indicate preferred content types, including for
JSON-LD." -/
def ConsumerSetsAccept (E : Env) (req : Request) : Prop :=
  jsonLd ∈ E.acceptTypes req.headers

/-- 3.4 Note: non-RDF resources "the consumer MAY ignore"; a consumer keeps the notifications
whose representation parses as RDF. -/
def consumerReadNotification (E : Env) (n : String) (resp : Response) : Option Graph :=
  if resp.status = 200 then E.bodyGraph n resp.headers resp.body else none

/-! ## 4 Payload -/

/-- 4 MUST: "The payload of the notification MUST be JSON-LD unless another RDF syntax has been
negotiated with the receiver."  Same content as `SenderBody`. -/
def PayloadConforms (E : Env) (negotiated : Option (List String)) (req : Request) : Prop :=
  SenderBody E negotiated req

/-! ## 5 Considerations (non-normative sections; checkable statements) -/

/-- 5.1: "Inbox URLs can announce their own constraints ... via an HTTP Link header or body of
the resource with a rel value of http://www.w3.org/ns/ldp#constrainedBy." -/
def constraintsOf (E : Env) (inbox : String) (resp : Response) : List String :=
  E.linkTargets inbox resp.headers ldpConstrainedBy ++
    (match E.bodyGraph inbox resp.headers resp.body with
     | some g => objIris g inbox ldpConstrainedBy
     | none => [])

/-- 5.6: "If a receiver expects senders or consumers to authenticate, it should check the
validity of their credentials before returning any other data, including other error codes."
An unauthenticated request gets 401 or 403 whatever its URL. -/
def AuthenticatesFirst (R : ReceiverSys σ) (authenticated : Request → Bool) : Prop :=
  ∀ st req, authenticated req = false →
    (R.step st req).1.status = 401 ∨ (R.step st req).1.status = 403

/-- 5.6: "Authentication involving token passing must be done over HTTPS." -/
def TokenOverHttps (E : Env) (req : Request) : Prop :=
  req.headers.has "Authorization" = true → E.isHttps req.url = true

end Owl2Verify.SemWeb.Full.Ldn
