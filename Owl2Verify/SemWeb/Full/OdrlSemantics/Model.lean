/-!
# ODRL Formal Semantics (W3C ODRL Community Group draft): the data model

Lean translation of the inputs and outputs of an ODRL Evaluator as described in
https://w3c.github.io/odrl/formal-semantics/ (Community Group draft, `CG-DRAFT`, last changed
2 December 2026, saved 12 December 2026).  Section names below are the headings of that document
(it has no section numbers): "Terminology", "ODRL Evaluator", "State of the World", "Evaluation
Request", "Behaviour", "Evaluation Report", "Semantics of Policies", "Semantics of Permissions",
"Semantics of Condition (Duty)", "Semantics of Prohibitions", "Sematics of Obligations".

The document reads ODRL policies through the ODRL Information Model, which is translated
elsewhere (module `Odrl`).  This module does not import it: it carries its own small policy
model containing exactly what the evaluator semantics refers to (rules, actions, targets,
assignees, constraints, refinements, duties).  Text inside HTML comments of the source is not
rendered and is not translated.
-/

namespace Owl2Verify.SemWeb.Full.OdrlSemantics

/-- IRIs are strings (IRI syntax is not checked; the document never needs it). -/
abbrev Iri := String

/-! ## Document Conventions -/

/-- "Document Conventions": the namespace prefix bindings, as data.  `odrl-fs` is "to be
defined" in the document and is left empty here. -/
def prefixes : List (String × String) :=
  [ ("odrl", "http://www.w3.org/ns/odrl/2/"),
    ("odrl-fs", ""),
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#"),
    ("skos", "http://www.w3.org/2004/02/skos/core#"),
    ("dcterms", "http://purl.org/dc/terms/"),
    ("vcard", "http://www.w3.org/2006/vcard/ns#"),
    ("foaf", "http://xmlns.com/foaf/0.1/"),
    ("schema", "http://schema.org/"),
    ("cc", "https://creativecommons.org/ns#"),
    ("ex", "http://example.com/ns#") ]

/-- Expand a prefixed name `p:local` with `prefixes`; other strings are returned unchanged. -/
def expand (s : String) : String :=
  match s.splitOn ":" with
  | p :: rest@(_ :: _) =>
    match prefixes.lookup p with
    | some ns => if ns.isEmpty then s else ns ++ ":".intercalate rest
    | none => s
  | _ => s

/-! ## Values, operators, constraints -/

/-- Literal and IRI values used as right operands, request parameter values and features of
performed actions.  Numbers (integers, decimals scaled by a fixed factor, dates and date-times
encoded as numbers) are `num`; the encoding is fixed by whoever builds the data (see the
examples file).  XSD value spaces are not modelled (they belong to XML Schema). -/
inductive Value where
  | num (n : Int)
  | str (s : String)
  | iri (i : Iri)
  deriving DecidableEq, Repr, Inhabited

/-- Constraint operators of ODRL (IM 2.5.1 / VOC 3.19); the document uses `eq`, `lt` and
`lteq` in its examples.  `other` carries any further operator IRI (set-based operators,
profile operators), whose meaning is left to the satisfaction parameter. -/
inductive Operator where
  | eq | neq | lt | lteq | gt | gteq
  | other (iri : Iri)
  deriving DecidableEq, Repr, Inhabited

/-- An ODRL Constraint as used by the document: identifier, left operand, operator, right
operand, optional unit.  Logical constraints (IM 2.5.2) are not mentioned by the document and are
not modelled (their satisfaction would be part of the satisfaction parameter). -/
structure Constraint where
  id : Iri
  leftOperand : Iri
  operator : Operator
  rightOperand : Value
  unit : Option Iri := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Terminology -/

/-- "Terminology": the four meanings an instance of `odrl:Duty` may have, by the property that
refers to it. -/
inductive DutyRole where
  /-- "Condition. An instance of the class odrl:Duty represents a Condition for a
  odrl:Permission when the odrl:Permission refers to it by means of the odrl:duty property." -/
  | condition
  /-- "Consequence. ... for a odrl:Duty when the odrl:Duty refers to it by means of the
  odrl:consequence property." -/
  | consequence
  /-- "Obligation. ... of a odrl:Policy when the odrl:Policy refers to it by means of the
  odrl:obligation property." -/
  | obligation
  /-- "Remedy. ... for a odrl:Prohibition when the odrl:Prohibition refers to it by means of the
  odrl:remedy property." -/
  | remedy
  deriving DecidableEq, Repr

/-- "Terminology": the two meanings of an instance of `odrl:Constraint`. -/
inductive ConstraintRole where
  /-- "Constraint. An instance of the class odrl:Constraint is a Constraint of a odrl:Rule when
  the rule refers to it by means of the odrl:constraint property." -/
  | constraint
  /-- "Refinement. An instance of the class odrl:Constraint is a Refinement when an odrl:Action,
  odrl:AssetCollection or odrl:PartyCollection refers to it by means of the odrl:refinement
  property." -/
  | refinement
  deriving DecidableEq, Repr

/-- "Terminology": the property by which a Duty is referred to determines its role. -/
def DutyRole.ofProperty : String → Option DutyRole
  | "odrl:duty" => some .condition
  | "odrl:consequence" => some .consequence
  | "odrl:obligation" => some .obligation
  | "odrl:remedy" => some .remedy
  | _ => none

/-- "Terminology": the property by which a Constraint is referred to determines its role. -/
def ConstraintRole.ofProperty : String → Option ConstraintRole
  | "odrl:constraint" => some .constraint
  | "odrl:refinement" => some .refinement
  | _ => none

/-! ## The policy model the evaluator reads -/

/-- The action of a rule: the action IRI (`rdf:value`, or the action name itself in compact
form) and its refinements ("the definition of the permitted action ... can be refined with
Refinements"). -/
structure ActionSpec where
  id : Option Iri := none
  value : Iri
  refinement : List Constraint := []
  deriving DecidableEq, Repr, Inhabited

/-- A target or an assignee of a rule: either one asset/party (`collection = false`) or an
AssetCollection/PartyCollection with its refinements. -/
structure EntitySpec where
  uid : Iri
  collection : Bool := false
  refinement : List Constraint := []
  deriving DecidableEq, Repr, Inhabited

/-- The common part of a Duty (used for Conditions, Obligations, Remedies and Consequences). -/
structure DutyBody where
  id : Iri
  action : ActionSpec
  target : Option EntitySpec := none
  assignee : Option EntitySpec := none
  assigner : Option Iri := none
  constraint : List Constraint := []
  deriving DecidableEq, Repr, Inhabited

/-- An `odrl:Duty` with its consequences ("A Condition (Duty) may include a odrl:consequence";
"An obligation may include an odrl:consequence of not fulfilling that obligation").
Consequences are kept one level deep: the document gives them no semantics. -/
structure Duty extends DutyBody where
  consequence : List DutyBody := []
  deriving DecidableEq, Repr, Inhabited

/-- An `odrl:Permission`: action, target, optional assignee and assigner, Constraints and
Conditions (the duties referred to by `odrl:duty`). -/
structure Permission where
  id : Iri
  action : ActionSpec
  target : EntitySpec
  assignee : Option EntitySpec := none
  assigner : Option Iri := none
  constraint : List Constraint := []
  duty : List Duty := []
  deriving DecidableEq, Repr, Inhabited

/-- An `odrl:Prohibition`: action, target, optional assignee and assigner, Constraints and
Remedies ("A Prohibition may include a odrl:remedy"). -/
structure Prohibition where
  id : Iri
  action : ActionSpec
  target : EntitySpec
  assignee : Option EntitySpec := none
  assigner : Option Iri := none
  constraint : List Constraint := []
  remedy : List DutyBody := []
  deriving DecidableEq, Repr, Inhabited

/-- "Semantics of Policies": "three ODRL Policy subclasses (Agreement, Offer, Set), plus four
non-normative ODRL Policy subclasses (Assertion, Privacy, Request, Ticket)", and direct instances
of `odrl:Policy` (`policy`). -/
inductive PolicyType where
  | set | offer | agreement
  | assertion | privacy | request | ticket
  | policy
  deriving DecidableEq, Repr, Inhabited

/-- "Direct instances of the odrl:Policy class must be understood as policy odrl:Set
policies." -/
def PolicyType.understood : PolicyType → PolicyType
  | .policy => .set
  | t => t

/-- "Pending to be written: ... a property “conflict” (with possible values perm, prohibit,
invalid (default))". -/
inductive ConflictStrategy where
  | perm | prohibit | invalid
  deriving DecidableEq, Repr, Inhabited

/-- An ODRL Policy as read by the evaluator.  "Constraints directly defined at policy level"
appear only in an HTML comment of the source and are not modelled. -/
structure Policy where
  uid : Iri
  type : PolicyType := .set
  permission : List Permission := []
  prohibition : List Prohibition := []
  obligation : List Duty := []
  conflict : ConflictStrategy := .invalid
  deriving DecidableEq, Repr, Inhabited

/-! ## State of the World -/

/-- A performed action represented in the state of the world: its type (an action IRI), the
parties that exercise it, the assets involved, the instant at which it was performed (a number,
larger is later) and further features (such as a paid amount). -/
structure PerformedAction where
  id : Iri
  type : Iri
  party : List Iri := []
  target : List Iri := []
  time : Int
  feature : List (Iri × Value) := []
  deriving DecidableEq, Repr, Inhabited

/-- "State of the World": "Payment: for representing payments."  Fields follow the test suite's
use of the payments ontology (payer, payee, net amount, currency, date); the amount is a number
in a fixed scale chosen by the data builder. -/
structure Payment where
  id : Iri
  payer : Iri
  payee : Iri
  netAmount : Int
  currency : Iri
  paymentDate : Int
  conditionId : Option Iri := none
  deriving DecidableEq, Repr, Inhabited

/-- "State of the World": "context: the contextual information related to the state of the
world".  A context item is a payment, another performed action, or a plain fact
(feature, value). -/
inductive ContextItem where
  | payment (p : Payment)
  | performed (a : PerformedAction)
  | fact (feature : Iri) (v : Value)
  deriving DecidableEq, Repr, Inhabited

/-- "State of the World": "SotW: knowledge representing real-world information aiding the
evaluation of ODRL Policies". -/
structure SotW where
  id : Iri
  context : List ContextItem := []
  deriving DecidableEq, Repr, Inhabited

/-- A payment is a performed `odrl:compensate` action by the payer, whose features are the paid
amount (`odrl:payAmount`), its unit (`odrl:unit`, the currency) and the compensated party
(`odrl:compensatedParty`, the payee). -/
def Payment.toAction (p : Payment) : PerformedAction :=
  { id := p.id, type := "http://www.w3.org/ns/odrl/2/compensate", party := [p.payer],
    target := [], time := p.paymentDate,
    feature := [("http://www.w3.org/ns/odrl/2/payAmount", .num p.netAmount),
                ("http://www.w3.org/ns/odrl/2/unit", .iri p.currency),
                ("http://www.w3.org/ns/odrl/2/compensatedParty", .iri p.payee)] }

/-- The performed actions represented in a state of the world. -/
def SotW.performed (s : SotW) : List PerformedAction :=
  s.context.filterMap fun
    | .payment p => some p.toAction
    | .performed a => some a
    | .fact _ _ => none

/-- The plain facts of a state of the world. -/
def SotW.facts (s : SotW) : List (Iri × Value) :=
  s.context.filterMap fun
    | .fact f v => some (f, v)
    | _ => none

/-! ## Evaluation Request -/

/-- "Evaluation Request": "describesFeature: Describe the data feature that is being assessed in
the request parameter. value: The concrete value attributed to the data feature." -/
structure RequestParameter where
  describesFeature : Iri
  value : Value
  deriving DecidableEq, Repr, Inhabited

/-- "Evaluation Request": evaluatedAction, evaluatedParty, evaluatedTarget and request
parameters.  Party and target are optional (the test suite's B1 requests have no party; the
draft SHACL shape has `sh:minCount 0` for both). -/
structure EvaluationRequest where
  id : Iri
  evaluatedAction : Iri
  evaluatedParty : Option Iri := none
  evaluatedTarget : Option Iri := none
  requestParameter : List RequestParameter := []
  deriving DecidableEq, Repr, Inhabited

/-- The value a request gives to a feature, if any. -/
def EvaluationRequest.param (r : EvaluationRequest) (f : Iri) : Option Value :=
  (r.requestParameter.find? (·.describesFeature == f)).map (·.value)

/-! ## Behaviour -/

/-- "Behaviour": "open: in case of an open system, anything that is not prohibited is
permitted; closed: in case of a closed system, anything that is not permitted is prohibited".
The text announces "three values" but lists two (see the coverage file). -/
inductive Behaviour where
  | «open» | closed
  deriving DecidableEq, Repr, Inhabited

/-- "the default value is closed". -/
def Behaviour.default : Behaviour := .closed

/-- The evaluator's optional behaviour input, defaulting to closed. -/
def Behaviour.ofOption : Option Behaviour → Behaviour
  | some b => b
  | none => .default

/-! ## The state values of the Evaluation Report -/

/-- `activationState`: "it can be inactive or active". -/
inductive ActivationState where
  | active | inactive
  deriving DecidableEq, Repr, Inhabited

/-- `satisfactionState`: "it can be satisfied or not-satisfied". -/
inductive SatisfactionState where
  | satisfied | notSatisfied
  deriving DecidableEq, Repr, Inhabited

/-- PermissionReport `controlState`: "permitted ... or not-permitted". -/
inductive PermissionControl where
  | permitted | notPermitted
  deriving DecidableEq, Repr, Inhabited

/-- ProhibitionReport `controlState`: "prohibited ... or not-prohibited". -/
inductive ProhibitionControl where
  | prohibited | notProhibited
  deriving DecidableEq, Repr, Inhabited

/-- ConditionReport `deonticState`: "fullfilled ... or not-set".  `violated` is used only by the
translation of the text marked "TO BE DELETED" for prohibitions and obligations. -/
inductive DeonticState where
  | fulfilled | notSet | violated
  deriving DecidableEq, Repr, Inhabited

/-- Bool to activation state. -/
def ActivationState.ofBool : Bool → ActivationState
  | true => .active
  | false => .inactive

/-- Bool to satisfaction state. -/
def SatisfactionState.ofBool : Bool → SatisfactionState
  | true => .satisfied
  | false => .notSatisfied

/-! ## Evaluation Report -/

/-- "The ConstraintReport has the following properties: constraint ...; action: a reference to
the action on which the constraint is evaluated; satisfactionState".  `action` is `none` when
there is no action to evaluate on (a Condition with no candidate action a2 in the state). -/
structure ConstraintReport where
  constraint : Iri
  action : Option Iri
  satisfactionState : SatisfactionState
  deriving DecidableEq, Repr, Inhabited

/-- "The ActionReport has the following properties: ruleAction, evaluatedAction, typeReport,
targetReport, partyReport, refinementReport".  The text says each report "can be true or
false"; the document's own tables also use "-" (not specified / not checked), and the test
suite uses `report:not-checked`.  `Option Bool` carries all three; `none` is "-". -/
structure ActionReport where
  ruleAction : Iri
  evaluatedAction : Option Iri
  typeReport : Option Bool
  targetReport : Option Bool
  partyReport : Option Bool
  refinementReport : List ConstraintReport
  deriving DecidableEq, Repr, Inhabited

/-- "The ConditionReport is a subclass of RuleReport.  ... fulfillingAction: the action a2 in
state S that fulfills the Condition (duty); deonticState". -/
structure ConditionReport where
  rule : Iri
  constraintReport : List ConstraintReport
  activationState : ActivationState
  actionReport : ActionReport
  fulfillingAction : Option Iri
  deonticState : DeonticState
  deriving DecidableEq, Repr, Inhabited

/-- The subclass-specific part of a RuleReport: "PermissionReport is a subclass of RuleReport
... conditionReport ... controlState"; "ProhibitionReport is a subclass of RuleReport ...
conditionReport ... controlState"; obligations get a plain RuleReport with their deontic state
(the document defines no ObligationReport). -/
inductive RuleReportKind where
  | permission (conditionReport : List ConditionReport) (controlState : PermissionControl)
  | prohibition (conditionReport : List ConditionReport) (controlState : ProhibitionControl)
  | obligation (deonticState : DeonticState)
  deriving DecidableEq, Repr, Inhabited

/-- "The RuleReport has the following properties: rule, constraintReport, activationState,
actionReport". -/
structure RuleReport where
  rule : Iri
  constraintReport : List ConstraintReport
  activationState : ActivationState
  actionReport : ActionReport
  kind : RuleReportKind
  deriving DecidableEq, Repr, Inhabited

/-- The policy-level result.  The document says "result: pending to be written"; this is the
translation's reading (see `policyResult`). -/
inductive PolicyResult where
  | permitted | prohibited | invalid | notApplicable
  deriving DecidableEq, Repr, Inhabited

/-- "The PolicyReport has the following properties: created, policy, evaluationRequest, sotw,
behaviour, result, ruleReport". -/
structure PolicyReport where
  created : String
  policy : Iri
  evaluationRequest : Iri
  sotw : Iri
  behaviour : Behaviour
  result : PolicyResult
  ruleReport : List RuleReport
  deriving DecidableEq, Repr, Inhabited

end Owl2Verify.SemWeb.Full.OdrlSemantics
