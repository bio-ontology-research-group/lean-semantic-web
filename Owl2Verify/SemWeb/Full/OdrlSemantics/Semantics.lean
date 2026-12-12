import Owl2Verify.SemWeb.Full.OdrlSemantics.Model

/-!
# ODRL Formal Semantics: the evaluator

Translation of "Semantics of Policies", "Semantics of Permissions", "Semantics of Condition
(Duty)", "Semantics of Prohibitions", "Sematics of Obligations", "Behaviour" and "Evaluation
Report" of https://w3c.github.io/odrl/formal-semantics/ (CG draft of 2 December 2026).

Everything the document delegates (whether an action belongs to the class of actions of a rule,
collection membership, the satisfaction of a constraint or refinement, the instant of the
evaluated action) is a field of `Oracle`.  The document says "The following semantics assumes
that all values required to calculate the conditions are known", so these fields are total
Boolean functions.
-/

namespace Owl2Verify.SemWeb.Full.OdrlSemantics

/-- The parameters of the evaluator semantics. -/
structure Oracle where
  /-- "Action a belongs to the permitted class of actions": `belongsTo a r` says that an action
  of type `a` belongs to the class of actions regulated by the rule action `r` (in ODRL this is
  given by `odrl:includedIn`, which this document does not restate). -/
  belongsTo : Iri → Iri → Bool
  /-- "contained in the collection of objects / parties": `inCollection x c`. -/
  inCollection : Iri → Iri → Bool
  /-- "All the existing Constraints ... are satisfied by the evaluated action a": satisfaction of
  a Constraint by the evaluated action of a request in a state of the world. -/
  constraintSat : Constraint → EvaluationRequest → SotW → Bool
  /-- "All the refinements ... related to the regulated action ... are satisfied by the action
  a": satisfaction of an action refinement by the evaluated action. -/
  refinementSat : Constraint → EvaluationRequest → SotW → Bool
  /-- "All the refinements ... related to the action specified in the Condition (duty) are
  satisfied by action a2": satisfaction of an action refinement by a performed action. -/
  refinementSatBy : Constraint → PerformedAction → SotW → Bool
  /-- Satisfaction of a refinement of an AssetCollection / PartyCollection by one asset or
  party ("satisfied by the action a, its target and its party"). -/
  entityRefinementSat : Constraint → Iri → SotW → Bool
  /-- The instant at which the evaluated action a takes place (from the request parameters or
  the state of the world), used for "Such an action, a2, is performed before the evaluated
  action a". -/
  requestTime : EvaluationRequest → SotW → Option Int
  /-- Whether the evaluator considers policies of the four non-normative subclasses; the
  document says nothing about them. -/
  considerNonNormative : PolicyType → Bool

variable (o : Oracle)

/-! ## Semantics of Policies -/

/-- "A odrl:Set policy must be considered by an ODRL Evaluator."  "An odrl:Offer policy must not
be considered by an ODRL Evaluator."  "An odrl:Agreement policy must be considered by an ODRL
Evaluator as any other odrl:Set policy."  Direct `odrl:Policy` instances are Sets.  The
non-normative subclasses are a parameter. -/
def considered (t : PolicyType) : Bool :=
  match t.understood with
  | .set => true
  | .agreement => true
  | .offer => false
  | t' => o.considerNonNormative t'

/-! ## Matching an action against a rule -/

/-- "The target of action a is equal to the target of the Permission or it is contained in the
collection of objects specified as target of the Permission". -/
def entityMatch (e : EntitySpec) : Option Iri → Bool
  | none => false
  | some x => x == e.uid || (e.collection && o.inCollection x e.uid)

/-- "When the assignee of the permission is specified, the party of action a is equal to the
assignee ... or it is contained in the collection of parties ...": `none` when no assignee is
specified (the condition then does not apply). -/
def assigneeMatch (a : Option EntitySpec) (party : Option Iri) : Option Bool :=
  a.map fun e => entityMatch o e party

/-- Refinements of a target or assignee, checked on the asset or party of action a. -/
def entityRefinementsOk (S : SotW) (e : EntitySpec) : Option Iri → Bool
  | none => e.refinement.isEmpty
  | some x => e.refinement.all fun c => o.entityRefinementSat c x S

/-- "All the refinements (when they are specified) related to the regulated action, to the
regulated target, and to the regulated assignee are satisfied by the action a, its target and its
party." -/
def refinementsOk (act : ActionSpec) (target : EntitySpec) (assignee : Option EntitySpec)
    (req : EvaluationRequest) (S : SotW) : Bool :=
  act.refinement.all (fun c => o.refinementSat c req S)
  && entityRefinementsOk o S target req.evaluatedTarget
  && (match assignee with
      | none => true
      | some e => entityRefinementsOk o S e req.evaluatedParty)

/-- The action-matching conditions shared by "permitted by" and "prohibited by": the class of
actions, the target, the assignee when specified, and all refinements. -/
def matchesRule (act : ActionSpec) (target : EntitySpec) (assignee : Option EntitySpec)
    (req : EvaluationRequest) (S : SotW) : Bool :=
  o.belongsTo req.evaluatedAction act.value
  && entityMatch o target req.evaluatedTarget
  && (assigneeMatch o assignee req.evaluatedParty).getD true
  && refinementsOk o act target assignee req S

/-! ## Semantics of Condition (Duty) -/

/-- "A Condition (duty) is active in state S with respect to the action a if and only if one of
the following conditions holds: The Condition (duty) has no Constraints; Every Constraint of the
Condition (duty) is satisfied by the action a ... otherwise the Condition is inactive." -/
def conditionActive (d : DutyBody) (req : EvaluationRequest) (S : SotW) : Bool :=
  d.constraint.isEmpty || d.constraint.all (fun c => o.constraintSat c req S)

/-- "If a target object of the Condition is specified, the assets involved in action a2 are
exactly those specified in the target of the Condition and its refinements" (and the same for
the assignee and the parties that exercise a2).  For a single asset or party: the list is exactly
that one; for a collection: a non-empty list of members that satisfy the refinements. -/
def exactlyMatches (S : SotW) : Option EntitySpec → List Iri → Bool
  | none, _ => true
  | some e, xs =>
    if e.collection then
      !xs.isEmpty && xs.all (fun x => o.inCollection x e.uid
        && e.refinement.all (fun c => o.entityRefinementSat c x S))
    else xs == [e.uid] && e.refinement.all (fun c => o.entityRefinementSat c e.uid S)

/-- "Such an action, a2, is performed before the evaluated action a". -/
def performedBefore (req : EvaluationRequest) (S : SotW) (a2 : PerformedAction) : Bool :=
  match o.requestTime req S with
  | some t => decide (a2.time < t)
  | none => false

/-- A candidate action a2 for a Condition: it belongs to the class of actions regulated by the
Condition and is performed before the evaluated action a. -/
def conditionCandidate (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (a2 : PerformedAction) : Bool :=
  o.belongsTo a2.type d.action.value && performedBefore o req S a2

/-- "A Condition (duty) is fulfilled by an action a2 in the state of the world S if and only if
all the following conditions hold: The Condition (duty) is active; There exist an action a2 in
the state of the world S that belongs the class of actions regulated by the Condition (duty);
Such an action, a2, is performed before the evaluated action a; [target exactly]; [assignee
exactly]; All the refinements ... related to the action specified in the Condition (duty) are
satisfied by action a2."  (Membership of a2 in S is checked by `conditionFulfilled`.) -/
def conditionFulfilledBy (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (a2 : PerformedAction) : Bool :=
  conditionActive o d req S
  && conditionCandidate o d req S a2
  && exactlyMatches o S d.target a2.target
  && exactlyMatches o S d.assignee a2.party
  && d.action.refinement.all (fun c => o.refinementSatBy c a2 S)

/-- The Condition is fulfilled by some action a2 represented in S. -/
def conditionFulfilled (d : DutyBody) (req : EvaluationRequest) (S : SotW) : Bool :=
  S.performed.any (conditionFulfilledBy o d req S)

/-- ConditionReport `fulfillingAction`: "the action a2 in state S that fulfills the Condition". -/
def fulfillingAction (d : DutyBody) (req : EvaluationRequest) (S : SotW) :
    Option PerformedAction :=
  S.performed.find? (conditionFulfilledBy o d req S)

/-- ConditionReport `deonticState`: fulfilled, or "An active Condition that is not fulfilled is
not-set".  The document does not give the deontic state of an inactive Condition; its tables
(C2-1) show not-set, which is used here. -/
def conditionDeontic (d : DutyBody) (req : EvaluationRequest) (S : SotW) : DeonticState :=
  if conditionFulfilled o d req S then .fulfilled else .notSet

/-! ## Semantics of Permissions -/

/-- "The ODRL Evaluator computes that a Permission is active on some evaluated action a ... if
and only if all the following conditions hold: All the existing Constraints of the Permission are
satisfied by the evaluated action a; All the existing Conditions (duties) of the Permission are
fulfilled or inactive in state S with respect to action a.  If one of those conditions is not
met, the Permission is inactive." -/
def permissionActive (p : Permission) (req : EvaluationRequest) (S : SotW) : Bool :=
  p.constraint.all (fun c => o.constraintSat c req S)
  && p.duty.all (fun d => conditionFulfilled o d.toDutyBody req S
                          || !conditionActive o d.toDutyBody req S)

/-- "The ODRL Evaluator computes that the action a represented in the Evaluation Request is
permitted by a Permission in the given State of the World S if and only if all the following
conditions hold: The Permission is active on action a in state S; Action a belongs to the
permitted class of actions; [target]; [assignee when specified]; [all refinements]." -/
def permittedBy (p : Permission) (req : EvaluationRequest) (S : SotW) : Bool :=
  permissionActive o p req S && matchesRule o p.action p.target p.assignee req S

/-- PermissionReport `controlState`. -/
def permissionControl (p : Permission) (req : EvaluationRequest) (S : SotW) :
    PermissionControl :=
  if permittedBy o p req S then .permitted else .notPermitted

/-! ## Semantics of Prohibitions -/

/-- "The ODRL Evaluator computes that a Prohibition is active on some evaluated action a ... if
and only if the following condition holds: All the existing Constraints of the Prohibition are
satisfied by the evaluated action a". -/
def prohibitionActive (p : Prohibition) (req : EvaluationRequest) (S : SotW) : Bool :=
  p.constraint.all (fun c => o.constraintSat c req S)

/-- "The ODRL Evaluator computes that the action a represented in the Evaluation Request is
prohibited by a Prohibition in the given State of the World S if and only if all the following
conditions hold: The Prohibition is active on action a in state S; Action a belongs to the
prohibited class of actions; [target]; [assignee when specified]; All the refinements ... are
satisfied by the action a." -/
def prohibitedBy (p : Prohibition) (req : EvaluationRequest) (S : SotW) : Bool :=
  prohibitionActive o p req S && matchesRule o p.action p.target p.assignee req S

/-- ProhibitionReport `controlState`. -/
def prohibitionControl (p : Prohibition) (req : EvaluationRequest) (S : SotW) :
    ProhibitionControl :=
  if prohibitedBy o p req S then .prohibited else .notProhibited

/-- Text marked "ODL VERSION TO BE DELETED" (still rendered): "An ODRL Evaluator will determine
that a violation has been produced if the action regulated by an active prohibition is performed
... not-set when the regulated action with all refinements satisfied has not been performed;
violated when the regulated action with all refinements satisfied has been performed".  A
performed action is regulated when it belongs to the class, involves the target, is exercised by
the assignee when specified, and satisfies the action refinements. -/
def prohibitionRegulates (p : Prohibition) (S : SotW) (a2 : PerformedAction) : Bool :=
  o.belongsTo a2.type p.action.value
  && a2.target.any (fun x => entityMatch o p.target (some x))
  && (match p.assignee with
      | none => true
      | some e => a2.party.any (fun x => entityMatch o e (some x)))
  && p.action.refinement.all (fun c => o.refinementSatBy c a2 S)

/-- The legacy deontic state of a prohibition (text "TO BE DELETED"); `none` when inactive (the
text gives deontic states only for active prohibitions). -/
def prohibitionDeonticLegacy (p : Prohibition) (req : EvaluationRequest) (S : SotW) :
    Option DeonticState :=
  if prohibitionActive o p req S then
    some (if S.performed.any (prohibitionRegulates o p S) then .violated else .notSet)
  else none

/-! ## Sematics of Obligations -/

/-- "An obligation, in order to be evaluated, MUST have one assignee property value of type
Party." -/
def obligationEvaluable (d : DutyBody) : Bool := d.assignee.isSome

/-- Activation of an obligation.  The live text gives no rule; the text "TO BE DELETED" says an
Obligation "is active ... if all constraints of the Rule are satisfied, otherwise it is
inactive", and the example E42 says an obligation without constraints "is always active". -/
def obligationActive (d : DutyBody) (req : EvaluationRequest) (S : SotW) : Bool :=
  d.constraint.all (fun c => o.constraintSat c req S)

/-- An obligation is fulfilled by a2 when it is active and a2 belongs to its class of actions, is
exercised by exactly the assignee, involves exactly the target when one is given, and satisfies
the action refinements (example E42: "compensate of 500 euro by party:44 to party:43 is
performed ... fulfilled by the performed action"). -/
def obligationFulfilledBy (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (a2 : PerformedAction) : Bool :=
  obligationActive o d req S
  && o.belongsTo a2.type d.action.value
  && exactlyMatches o S d.target a2.target
  && exactlyMatches o S d.assignee a2.party
  && d.action.refinement.all (fun c => o.refinementSatBy c a2 S)

/-- The obligation's deontic state: `none` if it cannot be evaluated (no assignee) or is
inactive; otherwise fulfilled or not-set.  The live text defines no violation of obligations. -/
def obligationDeontic (d : DutyBody) (req : EvaluationRequest) (S : SotW) :
    Option DeonticState :=
  if obligationEvaluable d && obligationActive o d req S then
    some (if S.performed.any (obligationFulfilledBy o d req S) then .fulfilled else .notSet)
  else none

/-- Text "TO BE DELETED": "An active Obligation becomes: fulfilled when the regulated action ...
is performed; violated when the regulated action ... can no longer be performed; not-set when the
regulated action ... can be performed but has not been so far."  Whether the action can still be
performed is a parameter (`stillPerformable`); the text does not say how to decide it ("Problem:
reasoning about deadline" appears in an HTML comment). -/
def obligationDeonticLegacy (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (stillPerformable : Bool) : Option DeonticState :=
  if obligationActive o d req S then
    some (if S.performed.any (obligationFulfilledBy o d req S) then .fulfilled
          else if stillPerformable then .notSet else .violated)
  else none

/-! ## Behaviour and the policy result -/

/-- Some considered Permission of the policy permits the evaluated action. -/
def policyPermits (P : Policy) (req : EvaluationRequest) (S : SotW) : Bool :=
  considered o P.type && P.permission.any (fun p => permittedBy o p req S)

/-- Some considered Prohibition of the policy prohibits the evaluated action. -/
def policyProhibits (P : Policy) (req : EvaluationRequest) (S : SotW) : Bool :=
  considered o P.type && P.prohibition.any (fun p => prohibitedBy o p req S)

/-- PolicyReport `result`.  The document says "result: pending to be written" and "Pending to be
written: the result of evaluating an ODRL policy which may contain one or more rules ... and a
property “conflict” (with possible values perm, prohibit, invalid (default))".  This reading:
an Offer (not considered) gives `notApplicable`; permitted only or prohibited only decide; both
are resolved by the conflict strategy; neither is decided by the Behaviour ("open: ... anything
that is not prohibited is permitted; closed: ... anything that is not permitted is
prohibited"). -/
def policyResult (P : Policy) (req : EvaluationRequest) (S : SotW) (b : Behaviour) :
    PolicyResult :=
  if !considered o P.type then .notApplicable else
  match policyPermits o P req S, policyProhibits o P req S with
  | true, false => .permitted
  | false, true => .prohibited
  | true, true =>
    match P.conflict with
    | .perm => .permitted
    | .prohibit => .prohibited
    | .invalid => .invalid
  | false, false =>
    match b with
    | .open => .permitted
    | .closed => .prohibited

/-! ## Evaluation Report -/

/-- A ConstraintReport for constraint `c` evaluated on action `act`. -/
def mkConstraintReport (c : Constraint) (act : Option Iri) (sat : Bool) : ConstraintReport :=
  { constraint := c.id, action := act, satisfactionState := .ofBool sat }

/-- The reference to a rule's action specification (its `@id` if it has one, else the action). -/
def ActionSpec.ref (a : ActionSpec) : Iri := a.id.getD a.value

/-- "constraintReport: a ConstraintReport for every constraint of the Rule" (evaluated on the
evaluated action a). -/
def constraintReports (cs : List Constraint) (req : EvaluationRequest) (S : SotW) :
    List ConstraintReport :=
  cs.map fun c => mkConstraintReport c (some req.evaluatedAction) (o.constraintSat c req S)

/-- The ActionReport of a Permission or Prohibition against the evaluated action a. -/
def requestActionReport (act : ActionSpec) (target : EntitySpec) (assignee : Option EntitySpec)
    (req : EvaluationRequest) (S : SotW) : ActionReport :=
  { ruleAction := act.ref
    evaluatedAction := some req.evaluatedAction
    typeReport := some (o.belongsTo req.evaluatedAction act.value)
    targetReport := some (entityMatch o target req.evaluatedTarget)
    partyReport := assigneeMatch o assignee req.evaluatedParty
    refinementReport := act.refinement.map fun c =>
      mkConstraintReport c (some req.evaluatedAction) (o.refinementSat c req S) }

/-- The ActionReport of a Condition or Obligation against a performed action a2 (`none`: there
is no candidate a2, reported as type `false`, the rest "-", refinements not satisfied). -/
def performedActionReport (d : DutyBody) (S : SotW) : Option PerformedAction → ActionReport
  | some a2 =>
    { ruleAction := d.action.ref
      evaluatedAction := some a2.id
      typeReport := some (o.belongsTo a2.type d.action.value)
      targetReport := d.target.map fun e => exactlyMatches o S (some e) a2.target
      partyReport := d.assignee.map fun e => exactlyMatches o S (some e) a2.party
      refinementReport := d.action.refinement.map fun c =>
        mkConstraintReport c (some a2.id) (o.refinementSatBy c a2 S) }
  | none =>
    { ruleAction := d.action.ref
      evaluatedAction := none
      typeReport := some false
      targetReport := none
      partyReport := none
      refinementReport := d.action.refinement.map fun c => mkConstraintReport c none false }

/-- The ActionReport of an inactive Condition: nothing is checked ("-, -, -" in table C2-1). -/
def uncheckedActionReport (d : DutyBody) : ActionReport :=
  { ruleAction := d.action.ref, evaluatedAction := none, typeReport := none,
    targetReport := none, partyReport := none, refinementReport := [] }

/-- The action a2 reported for a Condition: the fulfilling action if any, else the first
candidate (right class, performed before a). -/
def reportedAction (d : DutyBody) (req : EvaluationRequest) (S : SotW) :
    Option PerformedAction :=
  match fulfillingAction o d req S with
  | some a2 => some a2
  | none => S.performed.find? (conditionCandidate o d req S)

/-- "The ConditionReport ... fulfillingAction ... deonticState". -/
def conditionReport (d : DutyBody) (req : EvaluationRequest) (S : SotW) : ConditionReport :=
  let active := conditionActive o d req S
  { rule := d.id
    constraintReport := constraintReports o d.constraint req S
    activationState := .ofBool active
    actionReport := if active then performedActionReport o d S (reportedAction o d req S)
                    else uncheckedActionReport d
    fulfillingAction := (fulfillingAction o d req S).map (·.id)
    deonticState := conditionDeontic o d req S }

/-- PermissionReport: "conditionReport: a ConditionReport for every condition (duty) of the
Permission; controlState". -/
def permissionReport (p : Permission) (req : EvaluationRequest) (S : SotW) : RuleReport :=
  { rule := p.id
    constraintReport := constraintReports o p.constraint req S
    activationState := .ofBool (permissionActive o p req S)
    actionReport := requestActionReport o p.action p.target p.assignee req S
    kind := .permission (p.duty.map fun d => conditionReport o d.toDutyBody req S)
              (permissionControl o p req S) }

/-- ProhibitionReport.  The text gives it "conditionReport: a ConditionReport for every condition
(duty) of the Permission" (apparently copied from PermissionReport); a Prohibition has no
Conditions, so the list is empty. -/
def prohibitionReport (p : Prohibition) (req : EvaluationRequest) (S : SotW) : RuleReport :=
  { rule := p.id
    constraintReport := constraintReports o p.constraint req S
    activationState := .ofBool (prohibitionActive o p req S)
    actionReport := requestActionReport o p.action p.target p.assignee req S
    kind := .prohibition [] (prohibitionControl o p req S) }

/-- A plain RuleReport for an Obligation, with its deontic state (not-set when it cannot be
evaluated or is inactive). -/
def obligationReport (d : DutyBody) (req : EvaluationRequest) (S : SotW) : RuleReport :=
  { rule := d.id
    constraintReport := constraintReports o d.constraint req S
    activationState := .ofBool (obligationActive o d req S)
    actionReport := performedActionReport o d S
      (S.performed.find? (obligationFulfilledBy o d req S))
    kind := .obligation ((obligationDeontic o d req S).getD .notSet) }

/-- "ODRL Evaluator": input a Policy, a State of the World, an Evaluation Request and an optional
Behaviour; output an Evaluation Report with "a RuleReport for every rule inside the policy".  A
policy that is not considered (an Offer) gets no rule reports. -/
def evaluate (P : Policy) (S : SotW) (req : EvaluationRequest) (b : Option Behaviour)
    (created : String) : PolicyReport :=
  let beh := Behaviour.ofOption b
  { created := created
    policy := P.uid
    evaluationRequest := req.id
    sotw := S.id
    behaviour := beh
    result := policyResult o P req S beh
    ruleReport :=
      if considered o P.type then
        P.permission.map (fun p => permissionReport o p req S)
        ++ P.prohibition.map (fun p => prohibitionReport o p req S)
        ++ P.obligation.map (fun d => obligationReport o d.toDutyBody req S)
      else [] }

end Owl2Verify.SemWeb.Full.OdrlSemantics
