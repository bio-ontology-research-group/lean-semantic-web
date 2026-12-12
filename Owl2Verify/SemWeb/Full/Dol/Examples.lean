import Owl2Verify.SemWeb.Full.Dol.PropEnv
/-!
  Owl2Verify.SemWeb.Full.Dol.Examples

  Validation of the translation on the propositional examples of annex M (M.2, M.3), a
  propositional analogue of the minimization example (M.6), and theorems that make the
  specification findings precise (filtering, hiding, OMS equivalence, `%inconsistent`).

  The annex M checks are stated at the level of the institution of Definition 3 (valuations and
  truth tables), with the axioms as printed in annex M; the full semantic functions of
  clause 10 are not run on the parsed documents. Expected outcomes come from the comments of
  annex M ("only repair3 is a valid interpretation") and from the annotations (`%consistent`,
  `%inconsistent`, `%def`, `entails`).
-/

namespace Owl2Verify.SemWeb.Full.Dol

open PForm

/-! ## Reading the basic OMS of annex M.2 -/

/-- M.2 `oms Consistent = %consistent props A, B . A => B end`. -/
theorem m2_read_consistent :
    readProp "props A, B\n  . A => B" = some (["A", "B"], [.imp (.atom "A") (.atom "B")]) := by
  decide +kernel

/-- M.2 `oms Inconsistent = %inconsistent props A . A /\ not A end`. -/
theorem m2_read_inconsistent :
    readProp "props A\n  . A /\\ not A" = some (["A"], [.and (.atom "A") (.not (.atom "A"))]) := by
  decide +kernel

/-- M.2 `oms SingleRealization = %def props A, B . A /\ not B end`. -/
theorem m2_read_single :
    readProp "props A, B\n  . A /\\ not B" = some (["A", "B"], [.and (.atom "A") (.not (.atom "B"))]) := by
  decide +kernel

/-! ## M.2 Simple examples in propositional logic

  A realization over the signature `{A, B}` is a valuation that is `false` outside `{A, B}`
  (`PReal`), so it is determined by the two truth values `a`, `b`. -/

/-- The realization over `{A, B}` with `A = a`, `B = b`. -/
def val2 (a b : Bool) : String → Bool := fun s => if s = "A" then a else if s = "B" then b else false

/-- `%consistent`: the OMS `A => B` has a realization. -/
theorem m2_consistent : ∃ a b, (PForm.imp (.atom "A") (.atom "B")).eval (val2 a b) = true :=
  ⟨false, false, by decide⟩

/-- `%inconsistent`: the OMS `A /\ not A` has no realization. -/
theorem m2_inconsistent : ∀ a, (PForm.and (.atom "A") (.not (.atom "A"))).eval (val2 a false) = false := by
  decide

/-- `%def` (`SingleRealization`): `A /\ not B` has exactly one realization over `{A, B}`. -/
theorem m2_single : ∀ a b, (PForm.and (.atom "A") (.not (.atom "B"))).eval (val2 a b) = true ↔
    (a = true ∧ b = false) := by
  decide

/-- `entailment Ent = SingleRealization entails { . not ( A=>B ) }`. -/
theorem m2_ent : ∀ a b, (PForm.and (.atom "A") (.not (.atom "B"))).eval (val2 a b) = true →
    (PForm.not (.imp (.atom "A") (.atom "B"))).eval (val2 a b) = true := by
  decide

/-! ## M.3 Engine diagnosis and repair -/

/-- The axioms of `MyRepair = MyObservedSymptoms and EngineRepair` (diagnosis1-6,
    rule_replace_engine, rule_repair_engine, rule_replace_auxiliary, symptom_overheat,
    symptom_not_incorrect_timing), as printed in M.3. -/
def diag1 : PForm :=
  .imp (.and (.atom "overheat") (.not (.atom "incorrect_timing"))) (.atom "clogged_radiator")
def diag6 : PForm := .iff (.atom "low_compression") (.atom "worn_rings")
def ruleAux : PForm :=
  .imp (.or (.atom "clogged_filter") (.atom "clogged_radiator")) (.atom "replace_auxiliary")

def myRepair : List PForm :=
  [ diag1,
    .imp (.and (.atom "ping") (.not (.atom "incorrect_timing"))) (.atom "carbon_deposits"),
    .imp (.and (.atom "low_power") (.not (.atom "incorrect_timing")))
      (.or (.or (.atom "worn_rings") (.atom "defective_carburetor")) (.atom "clogged_filter")),
    .imp (.atom "black_exhaust") (.or (.atom "defective_carburetor") (.atom "clogged_filter")),
    .imp (.atom "blue_exhaust") (.or (.atom "worn_rings") (.atom "worn_seals")),
    diag6,
    .imp (.atom "worn_rings") (.atom "replace_engine"),
    .imp (.or (.or (.atom "carbon_deposits") (.atom "defective_carburetor")) (.atom "worn_seals"))
      (.atom "repair_engine"),
    ruleAux,
    .atom "overheat",
    .not (.atom "incorrect_timing") ]

/-- The sentences of `EngineDiagnosis` parse as printed (diagnosis1, diagnosis6). -/
theorem m3_read_diag :
    readProp ". overheat /\\ not incorrect_timing => clogged_radiator\n . low_compression <=> worn_rings" =
      some ([], [diag1, diag6]) := by
  decide +kernel

/-- A valuation is a model of a list of axioms. -/
def Models (Δ : List PForm) (M : String → Bool) : Prop := ∀ φ ∈ Δ, φ.eval M = true

/-- 10.3.4.2 the condition of `interpretation repairX : Repair to MyRepair` with
    `repair |-> target`: every realization of `MyRepair`, reduced along the symbol map, is a
    realization of `Repair = { . repair }`; by the satisfaction condition this is
    `MyRepair |= target`. -/
def RepairValid (target : String) : Prop := ∀ M, Models myRepair M → M target = true

/-- The counter-model: overheating, clogged radiator, auxiliary replaced, nothing else. -/
def engineCounter : String → Bool := fun s =>
  s = "overheat" || s = "clogged_radiator" || s = "replace_auxiliary"

theorem engineCounter_model : Models myRepair engineCounter := by
  intro φ hφ
  simp only [myRepair, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- "only repair3 is a valid interpretation": `repair |-> replace_auxiliary` is valid. -/
theorem m3_repair3_valid : RepairValid "replace_auxiliary" := by
  intro M hM
  have h1 := hM diag1 (by simp [myRepair])
  have h9 := hM ruleAux (by simp [myRepair])
  have h10 := hM (.atom "overheat") (by simp [myRepair])
  have h11 := hM (.not (.atom "incorrect_timing")) (by simp [myRepair])
  simp only [diag1, ruleAux, eval] at h1 h9 h10 h11
  revert h1 h9 h10 h11
  cases M "overheat" <;> cases M "incorrect_timing" <;> cases M "clogged_radiator" <;>
    cases M "clogged_filter" <;> cases M "replace_auxiliary" <;> decide

/-- `repair |-> replace_engine` (repair1) is not valid. -/
theorem m3_repair1_invalid : ¬ RepairValid "replace_engine" := fun h =>
  absurd (h _ engineCounter_model) (by decide)

/-- `repair |-> repair_engine` (repair2) is not valid. -/
theorem m3_repair2_invalid : ¬ RepairValid "repair_engine" := fun h =>
  absurd (h _ engineCounter_model) (by decide)

/-- The `%cons` (model-conservative) condition of repair3: the realization of `Repair`
    (`repair = true`) is the reduct of a realization of `MyRepair`. -/
theorem m3_repair3_cons : ∃ M, Models myRepair M ∧ M "replace_auxiliary" = true :=
  ⟨engineCounter, engineCounter_model, by decide⟩

/-! ## Minimization (10.3.3.5), a propositional analogue of M.6

  Over `Σ = {p, q}` realizations are ordered pointwise (realization morphisms of Definition 3
  as encoded here); `minimize { . p \/ q }` keeps the minimal models `{p}` and `{q}`. -/

/-- The universe `{p, q}`. -/
def uPQ : List String := ["p", "q"]

/-- The signature `{p, q}`. -/
def sPQ : PSig uPQ := ⟨fun s => s = "p" || s = "q", fun s h => by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl <;> simp [uPQ]⟩

/-- The realization with `p = a`, `q = b`. -/
def rPQ (a b : Bool) : (PL uPQ).Real sPQ :=
  ⟨fun s => if s = "p" then a else if s = "q" then b else false, fun s h => by
    simp only [sPQ, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp [h.1, h.2]⟩

/-- The realizations of `p \/ q`. -/
def cPQ (M : (PL uPQ).Real sPQ) : Prop := M.1 "p" = true ∨ M.1 "q" = true

theorem rPQ_ext (M : (PL uPQ).Real sPQ) : M = rPQ (M.1 "p") (M.1 "q") := by
  apply Subtype.ext; funext s
  show M.1 s = if s = "p" then M.1 "p" else if s = "q" then M.1 "q" else false
  by_cases hp : s = "p"
  · subst hp; simp
  · by_cases hq : s = "q"
    · subst hq; simp
    · simp only [hp, hq, ite_false]
      exact M.2 s (by simp [sPQ, hp, hq])

theorem minimize_p : closureSel .minimize cPQ (rPQ true false) := by
  refine ⟨Or.inl rfl, fun M' hM' ⟨le⟩ => ⟨⟨fun s hs => ?_⟩⟩⟩
  have hq : M'.1 "q" = false := by
    cases h : M'.1 "q"
    · rfl
    · have := le.down "q" h; simp [rPQ] at this
  rcases hM' with hp | hp
  · simp only [rPQ] at hs
    by_cases e : s = "p"
    · subst e; exact hp
    · by_cases e2 : s = "q" <;> simp [e, e2] at hs
  · rw [hq] at hp; cases hp

theorem minimize_not_pq : ¬ closureSel .minimize cPQ (rPQ true true) := by
  intro ⟨_, h⟩
  obtain ⟨⟨k⟩⟩ := h (rPQ true false) (Or.inl rfl) ⟨⟨fun s hs => by
    simp only [rPQ] at hs ⊢
    by_cases e : s = "p"
    · simp [e]
    · by_cases e2 : s = "q" <;> simp [e, e2] at hs ⊢⟩⟩
  have := k "q" (by simp [rPQ])
  simp [rPQ] at this

/-! ## Findings -/

/-- An inclusion `C ⊆ B` makes `C ∩ B = C`. -/
theorem Inclusive.inter_of_incl {I : Institution} (X : Inclusive I) {B C : I.Sig}
    (h : X.incl C B) : X.inter C B = C :=
  X.incl_antisymm (X.inter_lb1 C B) (X.inter_glb (X.incl_refl C) h)

/-- 10.3.3.17 `FilteringOMS` with `removalKind = remove` and a basic OMS: `semBasic` returns
    `Σ'` with `Σ ⊆ Σ'` ("It is required then that Σ ⊆ Σ'"), so `Σ'' = Σ \ Σ'` is the empty
    signature: `reject { basic }` always rejects the whole signature. -/
theorem Inclusive.diff_of_incl {I : Institution} (X : Inclusive I) {A B : I.Sig}
    (h : X.incl A B) : X.diff A B = X.empty := by
  have h1 : X.incl (X.diff A B) B := X.incl_trans (X.diff_sub A B) h
  have := X.diff_disj A B
  rw [X.inter_of_incl h1] at this
  exact this

/-- 10.3.3.12 `hide`: as printed, `Σ' = sem(Φ(Σ), O.reduction.symbolList)` is the smallest
    sub-signature containing the listed symbols, so the hidden symbols stay in the result
    signature. -/
theorem hide_keeps_listed {H : HetLogicEnv} (l : H.Logic) (S : (H.inst l).Sig)
    (syms : List (H.incl l).Sym) (S' : (H.inst l).Sig) (h : IsSmallestSubsig l S syms S') :
    ∀ s ∈ syms, (H.incl l).syms S' s := h.2.1

/-- Concretely, in propositional logic, `hide p` from `{p, q}` computes the signature `{p}`. -/
theorem hide_p_example :
    (plSubsigOf uPQ sPQ ["p"]).map (fun S' => (S'.1 "p", S'.1 "q")) = some (true, false) := by
  decide +kernel

/-- 10.3.3.20 `%inconsistent` (abstract strength not-consequence-conservative) imposes no
    condition on an OMS definition. -/
theorem inconsistent_vacuous {H : HetLogicEnv} (s : OMSSem H) :
    omsDefConsOK (some ConsAnnot.inconsistent.toAbstract) s := trivial

/-- 10.3.3.18 `%notmcons`, `%notccons`, `%mono`, `%wdef` impose no condition on an extension. -/
theorem ext_strengths_vacuous {H : HetLogicEnv} {a b : SigP H} (m : CoMor a b) C1 C2 :
    consOK (some ConsAnnot.notmcons.toAbstract) m C1 C2 ∧
    consOK (some ConsAnnot.notccons.toAbstract) m C1 C2 ∧
    consOK (some ConsAnnot.mono.toAbstract) m C1 C2 ∧
    consOK (some ConsAnnot.wdef.toAbstract) m C1 C2 :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- The universe `{p}` and the signature `{p}`. -/
def uP : List String := ["p"]
def sP : PSig uP := ⟨fun s => s = "p", fun s h => by
  simp only [decide_eq_true_eq] at h; subst h; simp [uP]⟩

/-- 10.3.4.11 `equivalence e : { . p } <-> { . not p } end`: with the empty mediating OMS
    (all realizations of `Sig(O1) ∪ Sig(O2) = {p}`), the printed condition holds for both sides,
    although the two OMS have no common realization (so they have no common definitional
    extension). -/
theorem equivalence_p_notp :
    let X := PLincl uP
    let U := X.union sP sP
    let h : X.incl sP U := X.union_ub1 sP sP
    UniqueExt X h (fun _ => True) (fun M => M.1 "p" = true) ∧
    UniqueExt X h (fun _ => True) (fun M => M.1 "p" = false) ∧
    ¬ ∃ M : (PL uP).Real sP, M.1 "p" = true ∧ M.1 "p" = false := by
  intro X U h
  have key : ∀ R : (PL uP).Real sP → Prop, UniqueExt X h (fun _ => True) R := by
    intro R Mi _
    refine ⟨⟨Mi.1, fun s hs => Mi.2 s (by
      have : (sP.1 s || sP.1 s) = false := hs
      simpa using this)⟩, ⟨trivial, ?_⟩, ?_⟩
    · apply Subtype.ext; funext s
      show (sP.1 s && Mi.1 s) = Mi.1 s
      cases hs : sP.1 s
      · simp [Mi.2 s hs]
      · simp
    · intro M' ⟨_, hM'⟩
      apply Subtype.ext; funext s
      have hx : (sP.1 s && M'.1 s) = Mi.1 s := congrArg (fun N : (PL uP).Real sP => N.1 s) hM'
      show M'.1 s = Mi.1 s
      rw [← hx]
      cases hs : sP.1 s
      · simp only [Bool.false_and]
        exact M'.2 s (show (sP.1 s || sP.1 s) = false by simp [hs])
      · simp
  exact ⟨key _, key _, fun ⟨M, h1, h2⟩ => by rw [h1] at h2; cases h2⟩

end Owl2Verify.SemWeb.Full.Dol
