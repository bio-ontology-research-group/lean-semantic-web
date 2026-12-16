import Owl2Verify.SemWeb.Full.OdrlSemantics.Semantics

/-!
# ODRL Formal Semantics: structural facts

Small facts the document states in its explanations or plainly relies on, proved for every
`Oracle` (so for every choice of the delegated parameters).
-/

namespace Owl2Verify.SemWeb.Full.OdrlSemantics

variable (o : Oracle)

/-- Example C1 explanation: "condition:1 does not have Constraints, so it is never inactive." -/
theorem condition_no_constraints_active (d : DutyBody) (h : d.constraint = [])
    (req : EvaluationRequest) (S : SotW) : conditionActive o d req S = true := by
  simp [conditionActive, h]

/-- Example B1 explanation: "the Permission is always active because it has neither Constraints
nor Conditions (Duties)." -/
theorem permission_unconstrained_active (p : Permission) (h1 : p.constraint = [])
    (h2 : p.duty = []) (req : EvaluationRequest) (S : SotW) :
    permissionActive o p req S = true := by
  simp [permissionActive, h1, h2]

/-- A Prohibition without Constraints is always active. -/
theorem prohibition_unconstrained_active (p : Prohibition) (h : p.constraint = [])
    (req : EvaluationRequest) (S : SotW) : prohibitionActive o p req S = true := by
  simp [prohibitionActive, h]

/-- Example E42: "The Obligation is always active" when it has no Constraints. -/
theorem obligation_unconstrained_active (d : DutyBody) (h : d.constraint = [])
    (req : EvaluationRequest) (S : SotW) : obligationActive o d req S = true := by
  simp [obligationActive, h]

/-- "Example A1-2 ... the Permission is inactive and therefore cannot permit any action": being
permitted by a Permission requires the Permission to be active. -/
theorem permittedBy_active (p : Permission) (req : EvaluationRequest) (S : SotW)
    (h : permittedBy o p req S = true) : permissionActive o p req S = true := by
  simp only [permittedBy, Bool.and_eq_true] at h
  exact h.1

/-- Being prohibited by a Prohibition requires the Prohibition to be active. -/
theorem prohibitedBy_active (p : Prohibition) (req : EvaluationRequest) (S : SotW)
    (h : prohibitedBy o p req S = true) : prohibitionActive o p req S = true := by
  simp only [prohibitedBy, Bool.and_eq_true] at h
  exact h.1

/-- "A Condition (duty) is fulfilled ... if and only if ... The Condition (duty) is active". -/
theorem conditionFulfilledBy_active (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (a2 : PerformedAction) (h : conditionFulfilledBy o d req S a2 = true) :
    conditionActive o d req S = true := by
  simp only [conditionFulfilledBy, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- "Such an action, a2, is performed before the evaluated action a": a fulfilling action comes
strictly before the instant of the evaluated action. -/
theorem conditionFulfilledBy_before (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (a2 : PerformedAction) (h : conditionFulfilledBy o d req S a2 = true) :
    ∃ t, o.requestTime req S = some t ∧ a2.time < t := by
  simp only [conditionFulfilledBy, conditionCandidate, performedBefore, Bool.and_eq_true] at h
  have h' := h.1.1.1.2.2
  revert h'
  cases o.requestTime req S with
  | none => intro h'; cases h'
  | some t => intro h'; exact ⟨t, rfl, of_decide_eq_true h'⟩

/-- "There exist an action a2 in the state of the world S": fulfilment is existence of a
fulfilling action among the performed actions of S. -/
theorem conditionFulfilled_iff (d : DutyBody) (req : EvaluationRequest) (S : SotW) :
    conditionFulfilled o d req S = true ↔
      ∃ a2, a2 ∈ S.performed ∧ conditionFulfilledBy o d req S a2 = true := by
  simp [conditionFulfilled, List.any_eq_true]

/-- A fulfilled Condition is active. -/
theorem conditionFulfilled_active (d : DutyBody) (req : EvaluationRequest) (S : SotW)
    (h : conditionFulfilled o d req S = true) : conditionActive o d req S = true := by
  obtain ⟨a2, _, h2⟩ := (conditionFulfilled_iff o d req S).1 h
  exact conditionFulfilledBy_active o d req S a2 h2

/-- Example C2 explanation: "If the Condition is inactive (its Constraint is not satisfied), the
Permission is active" (when the Permission's own Constraints are satisfied): inactive Conditions
never block a Permission. -/
theorem inactive_conditions_do_not_block (p : Permission) (req : EvaluationRequest) (S : SotW)
    (hc : ∀ c ∈ p.constraint, o.constraintSat c req S = true)
    (hd : ∀ d ∈ p.duty, conditionActive o d.toDutyBody req S = false) :
    permissionActive o p req S = true := by
  simp only [permissionActive, Bool.and_eq_true, List.all_eq_true]
  refine ⟨hc, ?_⟩
  intro d hm
  simp [hd d hm]

/-- Example C2 explanation: "If the Condition is active but it is not fullfilled, the Permission
is inactive." -/
theorem active_unfulfilled_condition_blocks (p : Permission) (req : EvaluationRequest) (S : SotW)
    (d : Duty) (hm : d ∈ p.duty) (ha : conditionActive o d.toDutyBody req S = true)
    (hf : conditionFulfilled o d.toDutyBody req S = false) :
    permissionActive o p req S = false := by
  cases h : permissionActive o p req S with
  | false => rfl
  | true =>
    simp only [permissionActive, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 d hm
    simp [ha, hf] at this

/-- "An odrl:Offer policy must not be considered by an ODRL Evaluator." -/
theorem offer_not_considered : considered o .offer = false := rfl

/-- "Direct instances of the odrl:Policy class must be understood as policy odrl:Set
policies": they are considered, as Sets and Agreements are. -/
theorem set_agreement_policy_considered :
    considered o .set = true ∧ considered o .agreement = true ∧ considered o .policy = true :=
  ⟨rfl, rfl, rfl⟩

/-- An Offer yields no rule reports and the result `notApplicable`. -/
theorem offer_evaluation (P : Policy) (h : P.type = .offer) (S : SotW)
    (req : EvaluationRequest) (b : Option Behaviour) (c : String) :
    (evaluate o P S req b c).ruleReport = []
    ∧ (evaluate o P S req b c).result = .notApplicable := by
  simp [evaluate, policyResult, h, considered, PolicyType.understood]

/-- "the default value is closed". -/
theorem behaviour_default : Behaviour.ofOption none = .closed := rfl

/-- "closed: in case of a closed system, anything that is not permitted is prohibited". -/
theorem closed_not_permitted_prohibited (P : Policy) (req : EvaluationRequest) (S : SotW)
    (hc : considered o P.type = true) (h : policyPermits o P req S = false) :
    policyResult o P req S .closed = .prohibited := by
  unfold policyResult
  rw [hc, h]
  cases policyProhibits o P req S <;> rfl

/-- "open: in case of an open system, anything that is not prohibited is permitted". -/
theorem open_not_prohibited_permitted (P : Policy) (req : EvaluationRequest) (S : SotW)
    (hc : considered o P.type = true) (h : policyProhibits o P req S = false) :
    policyResult o P req S .open = .permitted := by
  unfold policyResult
  rw [hc, h]
  cases policyPermits o P req S <;> rfl

/-- The behaviour only matters when the action is neither permitted nor prohibited ("in case a
requested/attempted action is neither permitted nor prohibited by the Policy input"). -/
theorem behaviour_irrelevant_when_decided (P : Policy) (req : EvaluationRequest) (S : SotW)
    (h : policyPermits o P req S = true ∨ policyProhibits o P req S = true) :
    policyResult o P req S .open = policyResult o P req S .closed := by
  unfold policyResult
  cases considered o P.type <;> simp
  cases hp : policyPermits o P req S <;> cases hq : policyProhibits o P req S <;>
    simp_all

/-- "ruleReport: a RuleReport for every rule inside the policy". -/
theorem report_per_rule (P : Policy) (h : considered o P.type = true) (S : SotW)
    (req : EvaluationRequest) (b : Option Behaviour) (c : String) :
    (evaluate o P S req b c).ruleReport.length
      = P.permission.length + P.prohibition.length + P.obligation.length := by
  simp [evaluate, h]
  omega

/-- "PermissionReport ... conditionReport: a ConditionReport for every condition (duty) of the
Permission". -/
theorem permission_report_conditions (p : Permission) (req : EvaluationRequest) (S : SotW) :
    ∃ cs, (permissionReport o p req S).kind = .permission cs (permissionControl o p req S)
      ∧ cs.length = p.duty.length :=
  ⟨_, rfl, by simp⟩

/-- "An obligation, in order to be evaluated, MUST have one assignee": without an assignee it
gets no deontic state. -/
theorem obligation_needs_assignee (d : DutyBody) (h : d.assignee = none)
    (req : EvaluationRequest) (S : SotW) : obligationDeontic o d req S = none := by
  simp [obligationDeontic, obligationEvaluable, h]

/-- The legacy (text "TO BE DELETED") prohibition deontic state is defined only while the
prohibition is active. -/
theorem prohibition_legacy_only_active (p : Prohibition) (req : EvaluationRequest) (S : SotW)
    (h : prohibitionActive o p req S = false) : prohibitionDeonticLegacy o p req S = none := by
  simp [prohibitionDeonticLegacy, h]


/-! ## "ODRL Evaluator": other ontologies and expressions

"The ontologies used for representing the State of the World, the Evaluation Request, and the
Evaluation Report are only illustrative and other ontologies and expressions can be used, but in
order to ensure interoperability between different systems, the results of the evaluation must be
the same."  An evaluator over another representation of its inputs and outputs; it conforms when,
after decoding its output to the report of this document, the result is the same as `evaluate`. -/

structure AltEvaluator (I R : Type) where
  encodeInput : Policy → SotW → EvaluationRequest → Option Behaviour → String → I
  run : I → R
  decodeOutput : R → PolicyReport

def AltEvaluator.sameResults {I R : Type} (e : AltEvaluator I R) : Prop :=
  ∀ P S req b c, e.decodeOutput (e.run (e.encodeInput P S req b c)) = evaluate o P S req b c

/-- The evaluator of this translation, in its own representation, conforms. -/
def AltEvaluator.self : AltEvaluator (Policy × SotW × EvaluationRequest × Option Behaviour × String)
    PolicyReport where
  encodeInput P S req b c := (P, S, req, b, c)
  run x := evaluate o x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  decodeOutput := id

theorem AltEvaluator.self_sameResults : (AltEvaluator.self o).sameResults o := fun _ _ _ _ _ => rfl

/-- Two conforming evaluators over different representations give the same decoded results. -/
theorem AltEvaluator.agree {I R I' R' : Type} (e : AltEvaluator I R) (e' : AltEvaluator I' R')
    (h : e.sameResults o) (h' : e'.sameResults o) (P S req b c) :
    e.decodeOutput (e.run (e.encodeInput P S req b c))
      = e'.decodeOutput (e'.run (e'.encodeInput P S req b c)) := by
  rw [h, h']

end Owl2Verify.SemWeb.Full.OdrlSemantics
