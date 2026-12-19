import LeanSemanticWeb.Specs.RifPrd.Completion

/-!
# RIF-PRD: defect statements, second file (batch d10)

NRULE-18, NRULE-19, NRULE-21 and NRULE-25. NRULE-17 is the existing theorem
`LeanSemanticWeb.Specs.RifPrd.declsPartiallyOrderedLit_frame` (Completion.lean).
-/

namespace LeanSemanticWeb.Specs.RifPrd.DefectProofs2

variable (B : Builtins Nat)

/-- HELPER: an action block `Do((?0 New()) Assert(1(?0)))`: the predicate symbol is the constant 1. -/
def blkNew1 : ActionBlock Nat :=
  ⟨[(0, .new)], [.assert (.atom 1 [.var 0])]⟩

/-- NRULE-18 (a), PRD 4.2.3: the constant of `New()` only has to be absent from the facts of
the state, not from the rules. In the block `Do((?0 New()) Assert(1(?0)))` the constant 1 occurs
(as the predicate symbol); with the empty fact base the action instance in which `New()` gets
the constant 1 is allowed. -/
theorem nrule_18_new_constant_occurs_in_rule :
    ActionInst B (fun _ => true) [] (fun _ => none) blkNew1 [.assert (.atom 1 [.const 1])] := by
  refine ⟨fun x => if x = 0 then some (.const 1) else none, ?_, ?_, ?_⟩
  · intro x hx; simp [blkNew1] at hx; simp [hx]
  · intro d hd
    simp [blkNew1] at hd; subst hd
    simp [factsConsts]
  · rfl

/-- HELPER: `Do((?0 New()) (?1 New()) Assert(7(?0 ?1)))`. -/
def blkNew2 : ActionBlock Nat :=
  ⟨[(0, .new), (1, .new)], [.assert (.atom 7 [.var 0, .var 1])]⟩

/-- Instance of `blkNew2` where `?0` and `?1` get the constants `a` and `b`. -/
theorem blkNew2_inst (a b : Nat) :
    ActionInst B (fun _ => true) [] (fun _ => none) blkNew2 [.assert (.atom 7 [.const a, .const b])] := by
  refine ⟨fun x => if x = 0 then some (.const a) else if x = 1 then some (.const b) else none, ?_, ?_, ?_⟩
  · intro x hx; simp [blkNew2] at hx; simp [hx]
  · intro d hd
    simp [blkNew2] at hd
    rcases hd with rfl | rfl <;> simp [factsConsts]
  · rfl

/-- NRULE-18 (b), PRD 4.2.3: two `New()` declarations of one block are not required to receive
different constants: for `Do((?0 New()) (?1 New()) Assert(7(?0 ?1)))` there is an action instance
that asserts `7(5 5)` and one that asserts `7(5 6)`. -/
theorem nrule_18_two_new_same_constant :
    ActionInst B (fun _ => true) [] (fun _ => none) blkNew2 [.assert (.atom 7 [.const 5, .const 5])] ∧
    ActionInst B (fun _ => true) [] (fun _ => none) blkNew2 [.assert (.atom 7 [.const 5, .const 6])] :=
  ⟨blkNew2_inst B 5 5, blkNew2_inst B 5 6⟩

/-- NRULE-19, PRD 3.2 (Retract): `Retract(o s)` and `Retract(o)` are defined only when `o`
(and `s`) are constants. For a list term as the object, no fact base is related by the
transition relation to any successor (the action has no defined effect). -/
theorem nrule_19_retract_list_term (Φ Φ' : List (GAtom Nat)) (ts : List (GTerm Nat)) (s : GTerm Nat) :
    ¬ Transition B Φ (.retractSlot (.list ts) s) Φ' ∧ ¬ Transition B Φ (.retractObj (.list ts)) Φ' := by
  constructor
  · rintro ⟨_, _, ⟨co, cs, h, _⟩, _⟩; cases h
  · rintro ⟨_, _, ⟨co, h⟩, _⟩; cases h

/-- NRULE-19 (continued): the abstract syntax accepts such an action: `Retract(L s)` with a list
term `L = List(1)` as object and the constant 2 as slot is a well-formed action (for any schema
that does not constrain it). -/
theorem nrule_19_wellformed_retract_list (E : ExtSchemas Nat) :
    Action.wellFormed E (.retractSlot (.list [.const 1]) (.const 2) : Action Nat) = true := by
  rfl


/-- HELPER: a top-level group (no strategy, no priority) with one nested group that carries the
strategy `s` and one rule `r`. -/
def nestedG (s : Option Nat) (r : Rule Nat) : Group Nat := ⟨none, none, [.group s none [.rule r]]⟩

/-- HELPER: the document consisting of `nestedG s r` and no imports. -/
def nestedDoc (s : Option Nat) (r : Rule Nat) : Document Nat := ⟨[], some (nestedG s r)⟩

theorem assoc_nestedDoc (fc : Nat) (res : Resolver Nat) (s1 : Option Nat) (r : Rule Nat) (t : Nat) :
    AssocStrategy fc res (nestedDoc s1 r) t ↔ t = fc := by
  constructor
  · rintro (⟨g, hg, h⟩ | ⟨D', hi, _⟩)
    · simp [nestedDoc] at hg; subst hg; simpa [nestedG, Group.strategyOrDefault] using h.symm
    · exact (not_imported_of_nil res (D := nestedDoc s1 r) rfl D' hi).elim
  · intro h; exact Or.inl ⟨nestedG s1 r, rfl, by simp [nestedG, Group.strategyOrDefault, h]⟩

/-- NRULE-21, PRD 4.1.2 / 4.2.3: a group may carry a strategy and groups may be nested, but the
execution uses one strategy for the whole rule set. Two documents that differ only in the
strategy of a nested group have the same rule set (with priorities), the same associated
strategy, and exactly the same operational semantics: the nested strategy has no effect. -/
theorem nrule_21_nested_strategy_ignored (B : Builtins Nat) (isIri : Nat → Bool) (fc : Nat)
    (isLocal : Nat → Bool) (res : Resolver Nat) (r : Rule Nat) (w w' : List (GAtom Nat)) :
    (nestedG (some 1) r).ruleSet = (nestedG (some 2) r).ruleSet ∧
    (∀ t, AssocStrategy fc res (nestedDoc (some 1) r) t ↔ AssocStrategy fc res (nestedDoc (some 2) r) t) ∧
    (DocumentSemantics B isIri fc isLocal res (nestedDoc (some 1) r) w w' ↔
      DocumentSemantics B isIri fc isLocal res (nestedDoc (some 2) r) w w') := by
  have hr : (nestedG (some 1) r).ruleSet = (nestedG (some 2) r).ruleSet := rfl
  have ha : ∀ t, AssocStrategy fc res (nestedDoc (some 1) r) t ↔ AssocStrategy fc res (nestedDoc (some 2) r) t :=
    fun t => (assoc_nestedDoc fc res _ r t).trans (assoc_nestedDoc fc res _ r t).symm
  refine ⟨hr, ha, ?_⟩
  have hd : ∀ (ren : Nat → Nat → Nat) (imps : List (Document Nat)),
      documentRuleSet ren (nestedDoc (some 1) r :: imps) =
      documentRuleSet ren (nestedDoc (some 2) r :: imps) := by
    intro ren imps
    simp only [documentRuleSet, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
      List.flatMap_cons]
    rfl
  have hI : ∀ imps, ImportsAre res (nestedDoc (some 1) r) imps ↔ ImportsAre res (nestedDoc (some 2) r) imps :=
    fun imps => forall_congr' fun D' => by
      rw [iff_false_right (not_imported_of_nil res (D := nestedDoc (some 1) r) rfl D'),
        iff_false_right (not_imported_of_nil res (D := nestedDoc (some 2) r) rfl D')]
  unfold DocumentSemantics
  refine and_congr (forall_congr' fun t => imp_congr_left (ha t)) (exists_congr fun imps =>
    exists_congr fun ren => ?_)
  rw [hI imps]
  simp only [PRDFinalFacts, hd ren imps]


/-- HELPER: `Do((?0 (1[2 -> ?0])) Assert(3(?0)))`: `?0` is assigned the value of the slot `2` of
the object `1`. -/
def blkFrame : ActionBlock Nat :=
  ⟨[(0, .frame (.const 1) [(.const 2, .var 0)])], [.assert (.atom 3 [.var 0])]⟩

/-- NRULE-25, PRD 4.2.3 (erratum 13): with the fact base empty, no fact `1[2 -> v]` matches the
frame of the declaration `(?0 1[2 -> ?0])`, and then there is no action instance at all: the
definition of an action instance gives no result (and no error). -/
theorem nrule_25_no_action_instance (isIri : Nat → Bool) (σ : GSubst Nat) (acts : List (GAction Nat)) :
    ¬ ActionInst B isIri [] σ blkFrame acts := by
  rintro ⟨σ', _, hd, _⟩
  have h := hd (0, .frame (.const 1) [(.const 2, .var 0)]) (by simp [blkFrame])
  simp only [MatchV, MatchesU] at h
  obtain ⟨_, g, hg, hh⟩ := h
  cases hs : σ' 0 with
  | none => simp [Atomic.inst, Term.inst, slotsInst, hs] at hg
  | some t =>
    simp [Atomic.inst, Term.inst, slotsInst, hs] at hg
    subst hg
    cases hh with
    | mem hm => simp at hm
    | frameSplit i hi h1 => simp at h1


/-- HELPER: the rule set with the single unconditional rule `blkFrame`, priority 0. -/
def RSframe : List (RuleEntry Nat) := [⟨.uncond blkFrame, 0⟩]

/-- NRULE-25 (continued), PRD 4.2.3/4.2.6: in the production rule system with the rule `blkFrame`
and the empty initial fact base, the rule instance is in the conflict set, so the state is not
final, and yet no transition of the system exists (no action instance for the picked rule
instance): the system is stuck in a non-final state. -/
theorem nrule_25_stuck (isIri : Nat → Bool) :
    ¬ FCFinal (relCS B univ RSframe) (Hist.initial []) ∧
    ∀ (a : List (GAction Nat)) (h' : Hist Nat), ¬ FCStep B univ isIri RSframe (Hist.initial []) a h' := by
  have hcs : InCS B univ RSframe [] ((0, []) : RI Nat) := by
    refine ⟨⟨.uncond blkFrame, 0⟩, rfl, rfl, by simp, ?_⟩
    trivial
  have hrel : relCS B univ RSframe [] ((0, []) : RI Nat) = true := by
    unfold relCS
    exact @decide_eq_true _ (Classical.propDecidable _) hcs
  constructor
  · intro hf
    apply hf
    refine ⟨(0, []), hrel, ?_⟩
    simp [refracted, lastPicked, recency, Hist.initial]
  · intro a h' hs
    cases hs with
    | step hn hstrat hacts hrun =>
      obtain ⟨ri, hpk, hr3⟩ := hstrat
      subst hpk
      cases hacts with
      | cons hinst _ =>
        obtain ⟨e, he, hai⟩ := hinst
        obtain ⟨i, vs⟩ := ri
        cases i with
        | zero =>
          simp [RSframe] at he
          subst he
          exact nrule_25_no_action_instance B isIri _ _ hai
        | succ n => simp [RSframe] at he

end LeanSemanticWeb.Specs.RifPrd.DefectProofs2
