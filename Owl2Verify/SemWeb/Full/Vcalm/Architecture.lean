import Owl2Verify.SemWeb.Full.Vcalm.Json
/-!
# VCALM v1.0: architecture, conformance, endpoint catalogue, authorization, options

* 1.2 / 2.1 / 2.2: roles and components.
* 3.1 "Component Overview": every row of the eight endpoint tables, as data.
* 1.3 "Conformance": the conformance classes and the interfaces each MUST provide.
* 2.4 "Configurations": base URL, authorization (use-case classes, forbidden authorization,
  ZCAP `read` / `write` actions, the OAuth 2.0 scope grammar and its prefix rule), options,
  content serialization, payload sizes.
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

/-! ## 1.2, 2.1, 2.2: roles and components -/

/-- 1.2: "three fundamental roles, the issuer, the verifier, and the holder". -/
inductive Role | issuer | verifier | holder
  deriving DecidableEq, Repr

/-- 2.1 / 2.2: the components ("Each role associates with a role-specific Coordinator, Service,
and Admin as well as their own dedicated Storage Service"; status and workflow services). -/
inductive Component
  | coordinator (r : Role)
  | service (r : Role)
  | admin (r : Role)
  | storage (r : Role)
  | statusService
  | workflowService
  deriving DecidableEq, Repr

/-- 2.1: "With the exception of the status service, all role-to-role communication is between
coordinators".  A role-to-role message is allowed between two components of different roles
only if both are coordinators, or one of them is the status service. -/
def roleOf : Component → Option Role
  | .coordinator r | .service r | .admin r | .storage r => some r
  | _ => none

def RoleToRoleAllowed (a b : Component) : Prop :=
  (∃ r s, a = .coordinator r ∧ b = .coordinator s) ∨ a = .statusService ∨ b = .statusService

/-! ## 3.1: the endpoint catalogue -/

inductive Method | get | post | delete
  deriving DecidableEq, Repr

/-- The components that expose endpoints in 3.1 (the status service and the workflow service
are not tied to one role there). -/
inductive Exposer
  | issuerCoordinator | issuerService | verifierCoordinator | verifierService
  | holderCoordinator | holderService | statusService | workflowService
  deriving DecidableEq, Repr

/-- One row of a 3.1 table: endpoint, expected callers (verbatim), defining section. -/
structure EndpointRow where
  exposer : Exposer
  method : Method
  path : String
  callers : List String
  section_ : String
  deriving Repr

/-- All rows of the eight tables of 3.1, in document order. -/
def componentOverview : List EndpointRow :=
  [ ⟨.issuerCoordinator, .get, "/interactions/{interactionId}", ["Anyone with provided URL"], "3.7.1"⟩
  , ⟨.issuerCoordinator, .post, "/callbacks/{localCallbackId}", ["Workflow Service"], "3.6.8"⟩
  , ⟨.issuerService, .post, "/credentials/issue", ["Issuer Coordinator", "Workflow Service"], "3.2.1"⟩
  , ⟨.issuerService, .get, "/credentials/{id}", ["Issuer Coordinator", "Holder Coordinator", "Workflow Service"], "3.2.2"⟩
  , ⟨.issuerService, .delete, "/credentials/{id}", ["Issuer Coordinator", "Holder Coordinator"], "3.2.3"⟩
  , ⟨.verifierCoordinator, .get, "/interactions/{interactionId}", ["Anyone with provided URL"], "3.7.1"⟩
  , ⟨.verifierCoordinator, .post, "/callbacks/{localCallbackId}", ["Workflow Service"], "3.6.8"⟩
  , ⟨.verifierService, .post, "/credentials/verify", ["Verifier Coordinator", "Workflow Service"], "3.3.1"⟩
  , ⟨.verifierService, .post, "/presentations/verify", ["Verifier Coordinator", "Workflow Service"], "3.3.2"⟩
  , ⟨.verifierService, .post, "/challenges", ["Verifier Coordinator", "Workflow Service"], "3.3.3"⟩
  , ⟨.holderCoordinator, .get, "/interactions/{interactionId}", ["Anyone with provided URL"], "3.7.1"⟩
  , ⟨.holderCoordinator, .post, "/callbacks/{localCallbackId}", ["Workflow Service"], "3.6.8"⟩
  , ⟨.holderService, .post, "/credentials/derive", ["Holder Coordinator", "Workflow Service"], "3.5.1"⟩
  , ⟨.holderService, .get, "/credentials/{id}", ["Issuer Coordinator", "Holder Coordinator", "Workflow Service"], "3.2.2"⟩
  , ⟨.holderService, .delete, "/credentials/{id}", ["Issuer Coordinator", "Holder Coordinator"], "3.2.3"⟩
  , ⟨.holderService, .get, "/presentations", ["Holder Coordinator", "Workflow Service"], "3.5.3"⟩
  , ⟨.holderService, .post, "/presentations", ["Holder Coordinator", "Workflow Service"], "3.5.2"⟩
  , ⟨.holderService, .get, "/presentations/{id}", ["Holder Coordinator", "Workflow Service"], "3.5.4"⟩
  , ⟨.holderService, .delete, "/presentations/{id}", ["Holder Coordinator"], "3.5.5"⟩
  , ⟨.statusService, .post, "/status-lists", ["Issuer Service"], "E.1"⟩
  , ⟨.statusService, .get, "/status-lists/{id}", ["Public"], "E.2"⟩
  , ⟨.statusService, .post, "/credentials/status", ["Issuer Service"], "E.3"⟩
  , ⟨.workflowService, .post, "/workflows", ["Administrators"], "3.6.1"⟩
  , ⟨.workflowService, .get, "/workflows/{localWorkflowId}", ["Administrators"], "3.6.2"⟩
  , ⟨.workflowService, .post, "/workflows/{localWorkflowId}/exchanges", ["Coordinator"], "3.6.3"⟩
  , ⟨.workflowService, .get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}", ["Coordinator"], "3.6.7"⟩
  , ⟨.workflowService, .post, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}", ["Anyone"], "3.6.6"⟩
  , ⟨.workflowService, .get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/protocols", ["Verifier Coordinator", "Holder Coordinator"], "3.6.4"⟩
  , ⟨.workflowService, .post, "/{inviteId}/invite-request/response", ["Whoever POSTed to the URL containing /interactions/{interactionId}"], "3.7.4"⟩ ]

/-- An endpoint as an HTTP method and a path template. -/
abbrev Endpoint := Method × String

/-- Every endpoint the specification defines in its sections (3.2 to 3.7 and E), with the
section that defines it.  This includes `GET .../request` (3.6.5), which no table of 3.1
lists (Observation). -/
def definedEndpoints : List (Endpoint × String) :=
  [ ((.post, "/credentials/issue"), "3.2.1")
  , ((.get, "/credentials/{id}"), "3.2.2")
  , ((.delete, "/credentials/{id}"), "3.2.3")
  , ((.post, "/credentials/verify"), "3.3.1")
  , ((.post, "/presentations/verify"), "3.3.2")
  , ((.post, "/challenges"), "3.3.3")
  , ((.post, "/credentials/derive"), "3.5.1")
  , ((.post, "/presentations"), "3.5.2")
  , ((.get, "/presentations"), "3.5.3")
  , ((.get, "/presentations/{id}"), "3.5.4")
  , ((.delete, "/presentations/{id}"), "3.5.5")
  , ((.post, "/workflows"), "3.6.1")
  , ((.get, "/workflows/{localWorkflowId}"), "3.6.2")
  , ((.post, "/workflows/{localWorkflowId}/exchanges"), "3.6.3")
  , ((.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/protocols"), "3.6.4")
  , ((.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/request"), "3.6.5")
  , ((.post, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}"), "3.6.6")
  , ((.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}"), "3.6.7")
  , ((.post, "/callbacks/{localCallbackId}"), "3.6.8")
  , ((.get, "/interactions/{interactionId}"), "3.7.1")
  , ((.post, "/status-lists"), "E.1")
  , ((.get, "/status-lists/{id}"), "E.2")
  , ((.post, "/credentials/status"), "E.3") ]

/-- The endpoints a component exposes according to 3.1. -/
def exposedBy (x : Exposer) : List Endpoint :=
  (componentOverview.filter (fun r => r.exposer == x)).map (fun r => (r.method, r.path))

/-- 1.3: "As well as sections marked as non-normative, all authoring guidelines, diagrams,
examples, and notes in this specification are non-normative."  Sections whose text marks them
non-normative ("This section is non-normative", or for E "The status list operations
described in this specification (create list, get list, and set status) are non-normative"). -/
def nonNormativeSections : List String := ["1", "1.1", "1.2", "1.4", "B", "E.1", "E.2", "E.3"]

/-! ## 1.3: conformance classes -/

/-- 1.3: the conformance classes with formal content. -/
inductive ConformanceClass
  | issuerService | verifierService | holderService | statusService | workflowService
  deriving DecidableEq, Repr

/-- 1.3: the interfaces each class MUST provide.
* issuer service: 3.2.1;  verifier service: 3.3.1 and 3.3.2;
* holder service: "3.6.4 Get Exchange Protocols and Section 3.6.6 Participate in an Exchange";
* status service: "E.3 Update Status";
* workflow service: "all interfaces Section 3.6 Workflows and Exchanges" (every endpoint
  defined in 3.6.x, read literally; this includes the 3.6.8 callback endpoint, which 3.1
  places on coordinators). -/
def requiredEndpoints : ConformanceClass → List Endpoint
  | .issuerService => [(.post, "/credentials/issue")]
  | .verifierService => [(.post, "/credentials/verify"), (.post, "/presentations/verify")]
  | .holderService =>
    [ (.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/protocols")
    , (.post, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}") ]
  | .statusService => [(.post, "/credentials/status")]
  | .workflowService =>
    (definedEndpoints.filter (fun e => startsWith e.2 "3.6")).map (·.1)

/-- An implementation, for conformance purposes, is the set of endpoints it provides (it "MAY
provide functionality beyond this specification"). -/
abbrev Implementation := List Endpoint

/-- 1.3: an implementation conforms to a class if it provides every required interface; any
other interface "MAY also be provided". -/
def Conforms (c : ConformanceClass) (impl : Implementation) : Prop :=
  ∀ e ∈ requiredEndpoints c, e ∈ impl

instance (c : ConformanceClass) (impl : Implementation) : Decidable (Conforms c impl) := by
  unfold Conforms; exact inferInstance

/-- 1.3: "A conforming service client implementation MUST provide the means to communicate
with all REQUIRED interfaces provided by the corresponding service implementation." -/
def ClientConforms (c : ConformanceClass) (canCall : Implementation) : Prop :=
  ∀ e ∈ requiredEndpoints c, e ∈ canCall

/-- Extra endpoints never break conformance ("All implementations MAY provide functionality
beyond this specification"). -/
theorem conforms_mono (c : ConformanceClass) (i j : Implementation) (h : ∀ e ∈ i, e ∈ j)
    (hc : Conforms c i) : Conforms c j := fun e he => h e (hc e he)

/-! ## 2.4 Base URL -/

/-- 2.4: "their base URL MAY be the host name of the server (e.g., website.example), a
subdomain ..., or a path within that domain".  The full URL of an endpoint is the base URL
followed by the absolute path; no restriction is put on the base. -/
def endpointUrl (base path : String) : String := base ++ path

/-! ## 2.4 Authorization -/

/-- 2.4: "implementers are advised to consider the following classifications of use cases". -/
inductive AuthClass | publicApi | permissioned | bound
  deriving DecidableEq, Repr

/-- The parts of an authorization protocol that 2.4 "Forbidden Authorization" talks about. -/
structure AuthProtocol where
  name : String
  /-- the protocol carries long-lived static credentials (usernames and passwords or similar)
  in the requests -/
  longLivedStaticCredentials : Bool

/-- 2.4: "Requests to this API MUST NOT utilize any authorization protocol that includes
long-lived static credentials such as usernames and passwords". -/
def AuthAllowed (p : AuthProtocol) : Prop := p.longLivedStaticCredentials = false

/-- 2.4: "An example of such a forbidden protocol is HTTP Basic Authentication [RFC7617]". -/
def httpBasic : AuthProtocol := ⟨"HTTP Basic Authentication", true⟩

theorem httpBasic_forbidden : ¬ AuthAllowed httpBasic := by
  unfold AuthAllowed httpBasic; decide

/-- The two actions / operations of 2.4 ("read", "write"). -/
inductive Action | read | write
  deriving DecidableEq, Repr

/-- What an operation does to resources (the property the 2.4 definitions of `read` and
`write` are stated in). -/
structure OpEffect where
  creates : Bool
  updates : Bool
  deletes : Bool

/-- 2.4: "The read action enables operations that do not create or update resources ... The
write action enables operations that create and/or update resources".  Read literally: an
operation needs `write` exactly when it creates or updates, otherwise `read` suffices. -/
def neededAction (e : OpEffect) : Action :=
  if e.creates || e.updates then .write else .read

/-- 2.4: "based on the HTTP method (e.g., GET -> read, POST -> write)". -/
def methodAction : Method → Option Action
  | .get => some .read
  | .post => some .write
  | .delete => none    -- the document gives no mapping for DELETE (Observation)

/-- The effect of DELETE on the resource it names (3.2.3 / 3.5.5: "Deletes a credential"). -/
def deleteEffect : OpEffect := ⟨false, false, true⟩

/-- Under the literal 2.4 definitions, a DELETE needs only the `read` action, since it neither
creates nor updates (Observation). -/
theorem delete_needs_only_read : neededAction deleteEffect = .read := by decide

/-- 2.4 prefix rule, shared by ZCAPs and OAuth 2.0 scopes: an action granted on a path covers
"the provided path, or ... any path containing the provided path as a prefix".  Read as a
string prefix (the text does not say segment-wise; Observation). -/
def pathCovers (granted requested : String) : Bool := startsWith requested granted

/-- A delegated ZCAP, the members 2.4 relies on ("controller, invocation target, and allowed
actions, among other important properties"); the rest is delegated to [ZCAP]. -/
structure Zcap where
  controller : String
  invocationTarget : String
  allowedAction : List Action
  deriving Repr

/-- 2.4: a ZCAP authorizes `client` to perform an operation needing `act` on the full URL
`url` if the client is its controller, the action is allowed and the invocation target is a
prefix of the URL.  Signature and delegation-chain verification are delegated to [ZCAP] (the
parameter `chainValid`). -/
def zcapPermits (chainValid : Zcap → Bool) (z : Zcap) (client : String) (act : Action)
    (url : String) : Bool :=
  chainValid z && z.controller == client && z.allowedAction.contains act &&
    pathCovers z.invocationTarget url

/-- 2.4 OAuth 2.0: `scope = operation ":" path-absolute`, `operation = "read" / "write"`. -/
structure Scope where
  op : Action
  path : String
  deriving DecidableEq, Repr

/-- Parse a scope string by the grammar of 2.4 (split at the first `:`). -/
def parseScope (s : String) : Option Scope :=
  match splitFirst ':' s.toList with
  | (op, some rest) =>
    let p := String.ofList rest
    if !isPathAbsolute p then none
    else if op == "read".toList then some ⟨.read, p⟩
    else if op == "write".toList then some ⟨.write, p⟩
    else none
  | _ => none

/-- An access token as 2.4 describes it: an audience naming the instance, and scopes whose
paths exclude "the domain and component instance, which are captured in aud". -/
structure AccessToken where
  aud : String
  scopes : List String

/-- 2.4: the token authorizes an operation needing `act` on instance `inst`, path `path`
(relative to the instance), if the audience is the instance and some scope with that operation
covers the path. -/
def tokenPermits (t : AccessToken) (inst : String) (act : Action) (path : String) : Bool :=
  t.aud == inst &&
    t.scopes.any (fun s => match parseScope s with
      | some sc => sc.op == act && pathCovers sc.path path
      | none => false)

/-! ## 2.4 Options -/

/-- 2.4 "Options": the instance configuration of options.  "any given instance configuration
MAY prohibit client use of some options properties ... an instance configuration MAY require
that clients include some options properties"; implementations "MAY extend an options object
with additional properties" (the `understood` list includes them). -/
structure OptionsConfig where
  understood : List String
  prohibited : List String
  required : List String

/-- The outcome of checking a request's `options`. -/
inductive OptionsVerdict
  | ok
  /-- `UNKNOWN_OPTION_PROVIDED` (3.8) -/
  | unknownOption (k : String)
  | prohibitedOption (k : String)
  | missingOption (k : String)
  deriving DecidableEq, Repr

/-- Reference check of the options object of a request. -/
def checkOptions (cfg : OptionsConfig) (opts : Json) : OptionsVerdict :=
  match opts.keys.find? (fun k => !cfg.understood.contains k) with
  | some k => .unknownOption k
  | none =>
    match opts.keys.find? (fun k => cfg.prohibited.contains k) with
    | some k => .prohibitedOption k
    | none =>
      match cfg.required.find? (fun k => !opts.keys.contains k) with
      | some k => .missingOption k
      | none => .ok

/-- 2.4: "Implementations MUST throw an error if an endpoint receives data, options, or option
values that it does not understand or know how to process" (for option names). -/
def OptionsMust (check : Json → OptionsVerdict) (understood : List String) : Prop :=
  ∀ opts k, k ∈ opts.keys → k ∉ understood → check opts ≠ .ok

theorem find?_none_all {α : Type} (p : α → Bool) (l : List α) (h : l.find? p = none) :
    ∀ x ∈ l, p x = false := by
  intro x hx
  have := List.find?_eq_none.mp h x hx
  simpa using this

/-- The reference check meets the MUST. -/
theorem checkOptions_must (cfg : OptionsConfig) :
    OptionsMust (checkOptions cfg) cfg.understood := by
  intro opts k hk hnot heq
  unfold checkOptions at heq
  cases h : opts.keys.find? (fun k => !cfg.understood.contains k) with
  | some k' => rw [h] at heq; cases heq
  | none =>
    have := find?_none_all _ _ h k hk
    simp at this
    exact hnot this

/-! ## 2.4 Content serialization and payload sizes -/

/-- An HTTP entity body as the API exchanges it. -/
structure Entity where
  contentType : Option String
  body : Json

/-- 2.4: "All entity bodies ... MUST be serialized as JSON and include the Content-Type header
with a media type value of application/json."  (JSON serialization is by typing.) -/
def EntityOk (e : Entity) : Prop := e.contentType = some "application/json"

/-- 2.4: "A default maximum size of 10MB per verifiable credential is RECOMMENDED"
(10 * 1024 * 1024 bytes; the text does not say whether MB is 10^6 or 2^20, Observation). -/
def defaultMaxCredentialBytes : Nat := 10 * 1024 * 1024

def SizeRecommended (credentialBytes : Nat) (limit : Nat := defaultMaxCredentialBytes) : Prop :=
  credentialBytes ≤ limit

end Owl2Verify.SemWeb.Full.Vcalm
