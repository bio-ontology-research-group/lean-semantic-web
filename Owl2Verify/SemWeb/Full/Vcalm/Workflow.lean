import Owl2Verify.SemWeb.Full.Vcalm.Query
/-!
# VCALM v1.0: workflows and exchanges (3.6)

* 3.6.1 the workflow configuration: steps (step data or a step template, "but not both"),
  credential templates, issue requests (`credentialTemplateId` / `credentialTemplateIndex`,
  `variables`, `result`), `nextStep`, `openId`; well-formedness of a workflow.
* 3.6.3 creating an exchange (`expires`, `variables`); 3.6.7 the exchange state
  (`sequence` 0 and `state` "pending" on creation).
* 3.6 / 3.6.6 the exchange messages (`verifiablePresentation`,
  `verifiablePresentationRequest`, `redirectUrl`, `referenceId`, `done`) and what a response
  means; a reference workflow engine (`participate`) that runs the steps of a workflow.
* 3.6.5 the current VPR of an exchange (no side effects; `{}` when the step has none).
* 3.6.8 step callbacks (notifications that never block the exchange).

The template language (the examples use JSONata), the issuer and verifier services, JSON
Schema validation, the challenge source and date-time parsing are parameters (`EngineEnv`).
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

/-! ## 3.6.1 Workflow configuration -/

/-- An issue request object: "identifies a credential template to use, either by its identifier
(credentialTemplateId) or by its index (credentialTemplateIndex) ... MAY also include a
variables property ... MAY include an optional result property". -/
structure IssueReq where
  templateId : Option String := none
  templateIndex : Option Nat := none
  variables : Option Json := none
  result : Option String := none

/-- The step data of 3.6.1 ("Step data to be included if a template is not used"). -/
structure StepData where
  createChallenge : Bool := false
  vpr : Option Json := none
  vp : Option Json := none
  redirectUrl : Option String := none
  callback : Option String := none
  issueRequests : List IssueReq := []
  presentationSchema : Option Json := none
  verifyResponseSchema : Option Json := none
  nextStep : Option String := none
  openId : Option Json := none

/-- A step configuration: step data, or "stepTemplate ... A template for a workflow step". -/
inductive StepConfig
  | data (d : StepData)
  | template (type_ template : String)

/-- A credential template: "id ... type ... template". -/
structure CredTemplate where
  id : Option String
  type_ : String
  template : String

/-- The workflow configuration of 3.6.1. -/
structure Workflow where
  id : Option String
  initialStep : String
  controller : Option String
  credentialTemplates : List CredTemplate
  steps : List (String × StepConfig)

/-- The keys that make up "the other step data". -/
def stepDataKeys : List String :=
  [ "createChallenge", "verifiablePresentationRequest", "verifiablePresentation", "redirectUrl"
  , "callback", "issueRequests", "presentationSchema", "verifyPresentationResponseSchema"
  , "nextStep", "openId" ]

/-- 3.6.1 `stepTemplate`: "Either this must be present or the other step data must be present,
but not both sets." -/
def stepExclusive (j : Json) : Bool :=
  j.has "stepTemplate" != stepDataKeys.any j.has

/-- 3.6.1 `openId.createAuthorizationRequest`: "Either this or authorizationRequest MUST be
present, but not both." -/
def openIdExclusive (j : Json) : Bool :=
  j.has "createAuthorizationRequest" != j.has "authorizationRequest"

/-- 3.6.1 issue request `result` (and `createAuthorizationRequest`): "MUST be either the name of
a top-level variable in the exchange's variables object or a JSON pointer". -/
def varRefOk (s : String) : Bool :=
  if s.toList.head? == some '/' then isJsonPointer s else !s.isEmpty

def IssueReq.ofJson (j : Json) : IssueReq :=
  { templateId := j.str? "credentialTemplateId"
    templateIndex := match j.get? "credentialTemplateIndex" with
      | some (.num n) => if 0 ≤ n then some n.toNat else none
      | some (.str s) => indexTok? s
      | _ => none
    variables := j.get? "variables"
    result := j.str? "result" }

def StepData.ofJson (j : Json) : StepData :=
  { createChallenge := (j.bool? "createChallenge").getD false
    vpr := j.get? "verifiablePresentationRequest"
    vp := j.get? "verifiablePresentation"
    redirectUrl := j.str? "redirectUrl"
    callback := (j.get? "callback").bind (fun c => c.str? "url")
    issueRequests := ((j.get? "issueRequests").map (fun x => x.items.map IssueReq.ofJson)).getD []
    presentationSchema := j.get? "presentationSchema"
    verifyResponseSchema := j.get? "verifyPresentationResponseSchema"
    nextStep := j.str? "nextStep"
    openId := j.get? "openId" }

def StepConfig.ofJson (j : Json) : StepConfig :=
  match j.get? "stepTemplate" with
  | some t => .template ((t.str? "type").getD "") ((t.str? "template").getD "")
  | none => .data (StepData.ofJson j)

def Workflow.ofJson (j : Json) : Workflow :=
  { id := j.str? "id"
    initialStep := (j.str? "initialStep").getD ""
    controller := j.str? "controller"
    credentialTemplates := ((j.get? "credentialTemplates").map (fun x => x.items.map (fun t =>
      ⟨t.str? "id", (t.str? "type").getD "", (t.str? "template").getD ""⟩))).getD []
    steps := match j.get? "steps" with
      | some (.obj kvs) => kvs.map (fun p => (p.1, StepConfig.ofJson p.2))
      | _ => [] }

def Workflow.stepNames (w : Workflow) : List String := w.steps.map (·.1)

def Workflow.step? (w : Workflow) (n : String) : Option StepConfig := lookupKV w.steps n

/-- The credential template an issue request names. -/
def Workflow.template? (w : Workflow) (ir : IssueReq) : Option CredTemplate :=
  match ir.templateId, ir.templateIndex with
  | some i, _ => w.credentialTemplates.find? (fun t => t.id == some i)
  | none, some k => w.credentialTemplates[k]?
  | none, none => none

/-- Well-formedness of a workflow configuration (3.6.1): `initialStep` is "The step from the
above set that the exchange starts on"; step names are the keys of an object (distinct);
every `nextStep` and every issue request refers to an existing step / template; every
`result` is a variable reference. -/
def Workflow.wf (w : Workflow) : Bool :=
  w.stepNames.contains w.initialStep &&
  (w.stepNames.length == w.stepNames.eraseDups.length) &&
  w.steps.all (fun p => match p.2 with
    | .data d =>
      (match d.nextStep with | some n => w.stepNames.contains n | none => true) &&
      d.issueRequests.all (fun ir => (w.template? ir).isSome &&
        (match ir.result with | some r => varRefOk r | none => true))
    | .template _ _ => true)

/-- 3.6.1 `nextStep`: "This field MUST NOT be present on the final step configuration."  Which
step is final is not otherwise defined (Observation); `isFinal` is a parameter. -/
def FinalStepRule (isFinal : String → Bool) (w : Workflow) : Prop :=
  ∀ n d, isFinal n = true → w.step? n = some (.data d) → d.nextStep = none

/-- The Json-level checks of a create-workflow request: the schema of 3.6.1, every step
exclusive, every `openId` exclusive. -/
def workflowJsonOk (j : Json) : Bool :=
  createWorkflowRequestOk j &&
  (match j.get? "steps" with
   | some (.obj kvs) => kvs.all (fun p => stepExclusive p.2 &&
       (match p.2.get? "openId" with | some o => openIdExclusive o | none => true))
   | _ => false)

/-- 3.6.1 reference handler: 201 and the stored workflow, or 400 ("Invalid input"). -/
def createWorkflow (j : Json) : Nat × Option Workflow :=
  if workflowJsonOk j && (Workflow.ofJson j).wf then (201, some (Workflow.ofJson j)) else (400, none)

theorem createWorkflow_wf (j : Json) (w : Workflow) (h : (createWorkflow j).2 = some w) :
    w.wf = true := by
  unfold createWorkflow at h
  split at h
  · rename_i hc; simp at h; subst h; simp at hc; exact hc.2
  · simp at h

/-! ## 3.6.3, 3.6.7 Exchanges -/

/-- 3.6.7: "The status ("pending" | "active" | "complete" | "invalid") of the exchange". -/
inductive XState | pending | active | complete | invalid
  deriving DecidableEq, Repr

def XState.str : XState → String
  | .pending => "pending" | .active => "active" | .complete => "complete" | .invalid => "invalid"

/-- The state the workflow service stores about an exchange (3.6: "such as whether the exchange
is pending, active, or complete, as well as the current step in the workflow, any
workflow-specific variables and data, and any verifiable presentations and credentials
received").  Times are numbers of seconds. -/
structure Exchange where
  id : String
  sequence : Nat
  expires : Nat
  step : String
  state : XState
  variables : Json
  lastError : Option ProblemDetails := none
  challenge : Option String := none

/-- 3.6.3 reference handler.  "expires [string] The date and time (expressed as an XML Schema
dateTimeStamp)" is parsed by the parameter `parseTime`; `localId` is the new local exchange
id. -/
def createExchange (parseTime : String → Option Nat) (localId : String) (w : Workflow) (req : Json) :
    Nat × Option Exchange :=
  if !createExchangeRequestS.ok req then (400, none) else
  match (req.str? "expires").bind parseTime with
  | none => (400, none)
  | some t =>
    (201, some { id := localId, sequence := 0, expires := t, step := w.initialStep
                 state := .pending, variables := (req.get? "variables").getD Json.empty })

/-- 3.6.7: "sequence ... Set to 0 on creation", "state ... set to "pending" on creation". -/
theorem createExchange_initial (pt : String → Option Nat) (lid : String) (w : Workflow) (req : Json)
    (x : Exchange) (h : (createExchange pt lid w req).2 = some x) :
    x.sequence = 0 ∧ x.state = .pending ∧ x.step = w.initialStep := by
  unfold createExchange at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp at h; subst h; simp

/-- 3.6: "an exchangeId or workflowId refers to a fully qualified URL, while a localExchangeId or
localWorkflowId refers to a specific element in the URL path". -/
def exchangeUrl (base localWorkflowId localExchangeId : String) : String :=
  base ++ "/workflows/" ++ localWorkflowId ++ "/exchanges/" ++ localExchangeId

/-- `variables.results.STEP_NAME.verifiablePresentation` (3.6.7). -/
def recordResult (vars : Json) (step : String) (vp : Json) : Json :=
  let results := (vars.get? "results").getD Json.empty
  vars.set "results" (results.set step (.obj [("verifiablePresentation", vp)]))

/-- The 3.6.7 state document of an exchange. -/
def Exchange.toJson (x : Exchange) (expiresStr : String) : Json :=
  .obj ([ ("id", .str x.id), ("sequence", .num x.sequence), ("expires", .str expiresStr)
        , ("step", .str x.step), ("state", .str x.state.str), ("variables", x.variables) ] ++
        (match x.lastError with | some e => [("lastError", e.toJson)] | none => []))

/-! ## 3.6 / 3.6.6 Exchange messages -/

/-- 3.6: "If that response object is empty, the exchange is complete ... If the object includes
verifiablePresentationRequest, then the exchange is not yet complete ... If the object includes
redirectUrl, the exchange is complete"; 3.6.6 `done`: "when omitted in the absence of other
termination signals ... it should be interpreted as false". -/
def responseSaysComplete (m : Json) : Bool :=
  m.keys.isEmpty || m.has "redirectUrl" || m.bool? "done" == some true

def responseSaysIncomplete (m : Json) : Bool := m.has "verifiablePresentationRequest"

/-- Both rules apply to a response carrying a `redirectUrl` and a VPR (Observation). -/
theorem response_rules_overlap :
    let m := Json.obj [("verifiablePresentationRequest", .obj [("query", .arr [])]),
                       ("redirectUrl", .str "https://app.example/next")]
    responseSaysComplete m = true ∧ responseSaysIncomplete m = true := by decide +kernel

/-- 3.6 / 3.6.6 `referenceId`: "A server MAY include this value; if present, the client SHOULD
include it in its next message. The value SHOULD be a urn:uuid value." -/
def ClientEchoesReference (serverMsg clientNext : Json) : Prop :=
  ∀ r, serverMsg.str? "referenceId" = some r → clientNext.str? "referenceId" = some r

def ReferenceIdShould (m : Json) : Prop :=
  ∀ r, m.str? "referenceId" = some r → isUrnUuid r = true

/-! ## The reference workflow engine -/

/-- The parameters of the engine: template evaluation (JSONata in the examples), the issuer
service (`POST /credentials/issue` on a rendered template), the verifier service
(`POST /presentations/verify`, returning `verified` and the response), JSON Schema validation
of `presentationSchema` / `verifyPresentationResponseSchema`, the challenge source
(`createChallenge` "via a VCALM verifier service"), the answer to a client's own VPR
(3.6.6), and `referenceId` generation. -/
structure EngineEnv where
  evalTemplate : String → String → Json → Option Json
  issue : Json → Option Json
  verifyVp : Json → Json → Bool × Json
  schemaCheck : Json → Json → Bool
  newChallenge : Nat → String
  answerClientVpr : Json → Option Json
  referenceId : Nat → Option String

/-- The step data of a named step, after template evaluation with the exchange's variables
("The steps that define the workflow might also be templates"). -/
def resolveStep (env : EngineEnv) (w : Workflow) (x : Exchange) (n : String) : Option StepData :=
  match w.step? n with
  | some (.data d) => some d
  | some (.template ty t) => (env.evalTemplate ty t x.variables).map StepData.ofJson
  | none => none

/-- The VPR sent for a step: with `createChallenge`, the exchange's challenge is put in. -/
def stepVpr (d : StepData) (x : Exchange) : Option Json :=
  d.vpr.map (fun v => match d.createChallenge, x.challenge with
    | true, some c => v.set "challenge" (.str c)
    | _, _ => v)

/-- What a run of steps produces for the response. -/
structure Out where
  issued : List Json := []
  vps : List Json := []
  redirect : Option String := none
  vpr : Option Json := none
  callbacks : List String := []

/-- Execute the issue requests of a step: render each template ("An issue request object MAY
also include a variables property to provide values to be used when evaluating the credential
template"), issue it; results with a `result` reference are stored in the variables, the
others go into the response ("By default, the result of each issue request is included in the
verifiable presentation that is sent to the exchange client in the same step"; reading:
`result` replaces inclusion, Observation). -/
def runIssue (env : EngineEnv) (w : Workflow) (vars : Json) :
    List IssueReq → Option (List Json × Json)
  | [] => some ([], vars)
  | ir :: rest =>
    match w.template? ir with
    | none => none
    | some t =>
      let tv := match ir.variables with
        | some (.obj kvs) => Json.obj ((vars.asObj?.getD []) ++ kvs)
        | some (.str name) => (vars.get? name).getD vars
        | _ => vars
      match (env.evalTemplate t.type_ t.template tv).bind env.issue with
      | none => none
      | some vc =>
        match ir.result with
        | some ref =>
          let vars' := if ref.toList.head? == some '/' then vars else vars.set ref vc
          (runIssue env w vars' rest)
        | none => (runIssue env w vars rest).map (fun r => (vc :: r.1, r.2))

/-- Run steps from step `n` until a step that requests a presentation, or the end.  `fuel`
bounds the number of steps run in one request (modelling note: the reference uses the number
of steps of the workflow; 3.6 "implementers might want to enforce a default maximum number of
steps"). -/
def runFrom (env : EngineEnv) (w : Workflow) : Nat → Exchange → String → Out → Option (Exchange × Out)
  | 0, _, _, _ => none
  | fuel + 1, x, n, out =>
    match resolveStep env w { x with step := n } n with
    | none => none
    | some d =>
      let x1 := { x with step := n }
      match stepVpr d x1 with
      | some v =>
        -- the step asks for a presentation: stop here and send the VPR
        let ch := if d.createChallenge then some (env.newChallenge x.sequence) else x.challenge
        let x2 := { x1 with challenge := ch, state := .active }
        some (x2, { out with vpr := stepVpr d x2 |>.orElse (fun _ => some v) })
      | none =>
        match runIssue env w x1.variables d.issueRequests with
        | none => none
        | some (vcs, vars) =>
          let out' := { out with
            issued := out.issued ++ vcs
            vps := out.vps ++ d.vp.toList
            redirect := d.redirectUrl.orElse (fun _ => out.redirect)
            callbacks := out.callbacks ++ d.callback.toList }
          let x2 := { x1 with variables := vars }
          match d.nextStep with
          | none => some ({ x2 with state := .complete }, out')
          | some m => runFrom env w fuel x2 m out'

/-- The presentation the server sends: the step's own `verifiablePresentation`, "augmented with
any additional verifiable credentials that might be issued during the step", or a new one. -/
def deliveryVp (out : Out) : Option Json :=
  match out.vps, out.issued with
  | [], [] => none
  | [], vcs => some (.obj [("@context", .arr [.str "https://www.w3.org/ns/credentials/v2"]),
      ("type", .arr [.str "VerifiablePresentation"]), ("verifiableCredential", .arr vcs)])
  | vp :: _, vcs =>
    let old := ((vp.get? "verifiableCredential").map Json.items).getD []
    some (if vcs.isEmpty then vp else vp.set "verifiableCredential" (.arr (old ++ vcs)))

/-- The response body built from an `Out`. -/
def responseOf (env : EngineEnv) (x : Exchange) (out : Out) : Json :=
  .obj ((match out.vpr with | some v => [("verifiablePresentationRequest", v)] | none => []) ++
        (match deliveryVp out with | some vp => [("verifiablePresentation", vp)] | none => []) ++
        (match out.redirect with | some u => [("redirectUrl", .str u)] | none => []) ++
        (match env.referenceId x.sequence with | some r => [("referenceId", .str r)] | none => []))

def problemJson (t : String) : Json := ({ type_ := "https://www.w3.org/TR/vcalm#" ++ t, title := some t } : ProblemDetails).toJson

/-- The result of one POST to an exchange: status, body, new exchange state, and the callback
URLs to notify (3.6.8). -/
structure PostResult where
  code : Nat
  body : Json
  exchange : Exchange
  callbacks : List String

/-- 3.6.6 reference handler ("Participate in an exchange").  Behaviour:
* a complete or invalid exchange, or an expired one, answers 400 (the expired exchange becomes
  `invalid`; the text does not say what happens at expiry, Observation);
* `done: true` from the client ends the exchange;
* a client VPR is answered by `answerClientVpr` ("will result in either a 4xx error or ...
  one or more Verifiable Presentations or ... a Verifiable Presentation Request");
* a step that requests a presentation answers an empty body (or any body without a
  presentation) with its VPR ("Posting an empty body will start the exchange or return what
  the exchange is expecting to complete the next step");
* a presentation is checked (`presentationSchema`, the verifier service,
  `verifyPresentationResponseSchema`); on failure "it raises an error by responding with a 4xx
  HTTP status"; on success it is stored as `results.STEP.verifiablePresentation`, the step's
  callback is queued, and the run continues with `nextStep`;
* a step without a VPR is executed directly (issuance, `redirectUrl`).
Every accepted message increases `sequence` by one. -/
def participate (env : EngineEnv) (w : Workflow) (now : Nat) (x : Exchange) (msg : Json) : PostResult :=
  let fuel := w.steps.length
  if x.state == .complete || x.state == .invalid then ⟨400, problemJson "EXCHANGE_ENDED", x, []⟩
  else if !Nat.blt now x.expires then
    ⟨400, problemJson "EXCHANGE_EXPIRED", { x with state := .invalid }, []⟩
  else if msg.bool? "done" == some true then
    ⟨200, Json.empty, { x with state := .complete, sequence := x.sequence + 1 }, []⟩
  else
  match msg.get? "verifiablePresentationRequest" with
  | some cv =>
    match env.answerClientVpr cv with
    | some ans => ⟨200, ans, { x with sequence := x.sequence + 1, state := .active }, []⟩
    | none => ⟨400, problemJson "CLIENT_REQUEST_REFUSED", x, []⟩
  | none =>
  match resolveStep env w x x.step with
  | none => ⟨500, problemJson "STEP_UNAVAILABLE", x, []⟩
  | some d =>
    let fail (t : String) : PostResult :=
      ⟨400, problemJson t, { x with lastError := some { type_ := "https://www.w3.org/TR/vcalm#" ++ t } }, []⟩
    match stepVpr d x, msg.get? "verifiablePresentation" with
    | some _, none =>
      -- (re)send the request of the current step
      match runFrom env w fuel { x with sequence := x.sequence + 1 } x.step {} with
      | some (x', out) => ⟨200, responseOf env x' out, x', out.callbacks⟩
      | none => fail "STEP_FAILED"
    | some v, some vp =>
      let schemaOk := match d.presentationSchema with
        | some s => env.schemaCheck s vp | none => true
      let (ok, resp) := env.verifyVp v vp
      let respOk := match d.verifyResponseSchema with
        | some s => env.schemaCheck s resp | none => true
      if !(schemaOk && ok && respOk) then fail "PRESENTATION_REJECTED" else
      let x1 := { x with variables := recordResult x.variables x.step vp, sequence := x.sequence + 1 }
      let cbs := d.callback.toList
      match d.nextStep with
      | none =>
        let x2 := { x1 with state := .complete }
        let out : Out := { redirect := d.redirectUrl, callbacks := cbs }
        ⟨200, responseOf env x2 out, x2, cbs⟩
      | some m =>
        match runFrom env w fuel x1 m { callbacks := cbs } with
        | some (x', out) => ⟨200, responseOf env x' out, x', out.callbacks⟩
        | none => fail "STEP_FAILED"
    | none, _ =>
      match runFrom env w fuel { x with sequence := x.sequence + 1 } x.step {} with
      | some (x', out) => ⟨200, responseOf env x' out, x', out.callbacks⟩
      | none => fail "STEP_FAILED"

/-- `runFrom` keeps the sequence number. -/
theorem runFrom_sequence (env : EngineEnv) (w : Workflow) :
    ∀ (fuel : Nat) (x : Exchange) (n : String) (o : Out) (x' : Exchange) (o' : Out),
      runFrom env w fuel x n o = some (x', o') → x'.sequence = x.sequence
  | 0, _, _, _, _, _, h => by simp [runFrom] at h
  | fuel + 1, x, n, o, x', o', h => by
    simp only [runFrom] at h
    split at h
    · simp at h
    · split at h
      · simp at h; rw [← h.1]
      · split at h
        · simp at h
        · split at h
          · simp at h; rw [← h.1]
          · exact (runFrom_sequence env w fuel _ _ _ _ _ h).trans rfl

/-- A finished exchange is never changed by a POST: the answer is 400 and the state stays. -/
theorem participate_ended (env : EngineEnv) (w : Workflow) (now : Nat) (x : Exchange) (msg : Json)
    (h : x.state = .complete ∨ x.state = .invalid) :
    (participate env w now x msg).code = 400 ∧ (participate env w now x msg).exchange = x := by
  rcases h with h | h <;> simp [participate, h]

/-- Accepted messages (status 200) increase the sequence number by exactly one. -/
theorem participate_sequence (env : EngineEnv) (w : Workflow) (now : Nat) (x : Exchange) (msg : Json)
    (h : (participate env w now x msg).code = 200) :
    (participate env w now x msg).exchange.sequence = x.sequence + 1 := by
  unfold participate at h ⊢
  simp only at h ⊢
  repeat' (first
    | (rename_i x' out hr; exact (runFrom_sequence env w _ _ _ _ _ _ hr).trans rfl)
    | split)
  all_goals first | rfl | simp_all

/-! ## 3.6.5 Get current exchange VPR -/

/-- 3.6.5: "This endpoint MUST return the current verifiable presentation request ... Processing
this request SHOULD NOT advance the exchange to a new step nor perform any state-changing side
effects ... If there is no verifiable presentation request available for the exchange in the
current step, the value of the verifiablePresentationRequest property returned by this endpoint
MUST be an empty JSON object."  The reference returns only a body (no new exchange state), so
it has no side effects by construction. -/
def currentVpr (env : EngineEnv) (w : Workflow) (x : Exchange) : Json :=
  let v := ((resolveStep env w x x.step).bind (fun d => stepVpr d x)).getD Json.empty
  .obj [("verifiablePresentationRequest", v)]

theorem currentVpr_empty (env : EngineEnv) (w : Workflow) (x : Exchange)
    (h : (resolveStep env w x x.step).bind (fun d => stepVpr d x) = none) :
    (currentVpr env w x).get? "verifiablePresentationRequest" = some Json.empty := by
  simp [currentVpr, h, Json.get?, lookupKV]

/-! ## 3.6.8 Exchange step callbacks -/

/-- 3.6.8 callback body: `event.data.exchangeId`, "A URL to the exchange state". -/
def callbackBody (exchangeId : String) : Json :=
  .obj [("event", .obj [("data", .obj [("exchangeId", .str exchangeId)])])]

theorem callbackBody_valid (e : String) : callbackRequestS.ok (callbackBody e) = true := by
  simp [callbackBody, callbackRequestS, Schema.ok, Schema.valid, lookupKV, Json.isStr]

/-- 3.6.8: "If the suggested URL format with "localCallbackId" is used, then the
"localCallbackId" value must express at least 128-bits of random information".  The amount of
randomness of a value is a parameter (it is a property of how the value was generated). -/
def CallbackIdOk (randomBits : String → Nat) (localCallbackId : String) : Prop :=
  128 ≤ randomBits localCallbackId

/-- 3.6.8: "A callback is a notification.  It is not a step that the exchange waits on." The
reference engine returns the callbacks to send next to the response; the response and the new
exchange state are computed without any callback outcome (there is no such input), so a slow
or failing callback cannot delay or change them. -/
def callbacksOf (r : PostResult) : List String := r.callbacks

/-- 3.6 `redirectUrl` from a step goes into the response. -/
theorem responseOf_redirect (env : EngineEnv) (x : Exchange) (o : Out) (u : String)
    (h : o.redirect = some u) : (responseOf env x o).get? "redirectUrl" = some (.str u) := by
  unfold responseOf
  simp only [h]
  cases hv : o.vpr <;> cases hd : deliveryVp o <;> simp [Json.get?, lookupKV]

end Owl2Verify.SemWeb.Full.Vcalm
