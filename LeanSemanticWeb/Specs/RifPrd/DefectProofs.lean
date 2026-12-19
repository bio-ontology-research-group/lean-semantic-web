import LeanSemanticWeb.Specs.RifPrd.Completion

/-!
# RIF-PRD: defect statements (batch d7)

XRULE-8 and XRULE-11 (audit entries filed under module RifBldCore, but they concern the PRD
specification, so they live here).
-/

namespace LeanSemanticWeb.Specs.RifPrd.DefectProofs

variable {C : Type} [DecidableEq C]

omit [DecidableEq C] in
/-- XRULE-8 (PRD §4.2.3/§4.2.4): §4.2.3 defines the final states T of an LTTS as exactly the states
without transitions, while §4.2.4 leaves T to the halting test of the production rule system. A
production rule system whose conflict resolution strategy never picks anything and whose halting
test never fires (both allowed by §4.2.4, which fixes neither) is an LTTS in which the set of
final states is not the set of states without transitions. (HELPER instance: `strategy`/`halt`
are the constant-false predicates.) -/
theorem xrule_8_final_states_not_terminal (B : Builtins C)
    (actInst : List (GAtom C) → RI C → List (GAction C) → Prop) :
    ¬ LTTS.FinalIsTerminal
      (⟨PRSStep B (fun _ _ => False) (fun _ => False) actInst, fun _ => False⟩ :
        LTTS (Hist C) (List (GAction C))) := by
  intro h
  have := (h []).2 (by intro a c' hs; cases hs)
  exact this

/-- HELPER (second reading of §5.1.3): well-formedness of documents as a *greatest* fixed point,
i.e. the recursive clauses hold for some set `S` of documents closed under them. The module's
`DocWF` is the least fixed point. -/
def DocWFgfp (P : BindingPatterns C) (E : ExtSchemas C) (fc : C) (isLocal : C → Bool)
    (res : Resolver C) (D : Document C) : Prop :=
  ∃ S : Document C → Prop, S D ∧ ∀ D0, S D0 →
      (∀ i ∈ D0.imports, i.profile = none → (res i.locator).isSome = true) ∧
      (∀ i ∈ D0.imports, i.profile = none → ∀ D', res i.locator = some D' → S D') ∧
      (∀ g, D0.group = some g → g.wellFormed P E = true) ∧
      (∀ s1 s2, AssocStrategy fc res D0 s1 → AssocStrategy fc res D0 s2 → s1 = s2) ∧
      (∀ D1 D2, (D1 = D0 ∨ Imported res D0 D1) → (D2 = D0 ∨ Imported res D0 D2) →
        ∀ c k1 k2, isLocal c = false → (c, k1) ∈ D1.occ → (c, k2) ∈ D2.occ → k1 = k2)

/-- The document that imports itself and has no group. -/
def selfImporter (l : C) : Document C := ⟨[⟨l, none⟩], none⟩

/-- Everything imported by `selfImporter l` (with every locator resolving to it) is itself. -/
theorem imported_selfImporter (l : C) (D'' : Document C)
    (hi : Imported (fun _ => some (selfImporter l)) (selfImporter l) D'') :
    D'' = selfImporter l := by
  have key : ∀ D D'', Imported (fun _ => some (selfImporter l)) D D'' → D = selfImporter l →
      D'' = selfImporter l := by
    intro D D'' h
    induction h with
    | direct hm =>
      intro hD; subst hD
      simpa [Document.directImports, selfImporter] using hm
    | trans hm _ ih =>
      intro hD; subst hD
      apply ih
      simpa [Document.directImports, selfImporter] using hm
  exact key _ _ hi rfl

/-- XRULE-11 (PRD §5.1.2/§5.1.3): a document importing itself, with no group, is not well formed
under the module's inductive (least fixed point) reading of the recursive definition, but is
well formed under the greatest-fixed-point reading (HELPER `DocWFgfp`); the text does not say
which. -/
theorem xrule_11_self_import (P : BindingPatterns C) (E : ExtSchemas C) (fc : C)
    (isLocal : C → Bool) (l : C):
    ¬ DocWF P E fc isLocal (fun _ => some (selfImporter l)) (selfImporter l) ∧
    DocWFgfp P E fc isLocal (fun _ => some (selfImporter l)) (selfImporter l) := by
  constructor
  · intro h
    have key : ∀ D, DocWF P E fc isLocal (fun _ => some (selfImporter l)) D →
        D ≠ selfImporter l := by
      intro D hD
      induction hD with
      | mk _ h2 _ _ _ ih =>
        intro hEq
        subst hEq
        exact ih ⟨l, none⟩ (by simp [selfImporter]) rfl _ rfl rfl
    exact key _ h rfl
  · refine ⟨fun D => D = selfImporter l, rfl, ?_⟩
    intro D0 hD0
    subst hD0
    refine ⟨by simp [selfImporter], by simp [selfImporter], by simp [selfImporter], ?_, ?_⟩
    · intro s1 s2 h1 h2
      rcases h1 with ⟨g, hg, _⟩ | ⟨D', hi, g, hg, _⟩
      · simp [selfImporter] at hg
      · rw [imported_selfImporter l D' hi] at hg
        simp [selfImporter] at hg
    · intro D1 D2 h1 h2 c k1 k2 _ hk1 hk2
      have hD1 : D1 = selfImporter l := by
        rcases h1 with h | h
        · exact h
        · exact imported_selfImporter l D1 h
      subst hD1
      simp [Document.occ, selfImporter] at hk1

end LeanSemanticWeb.Specs.RifPrd.DefectProofs
