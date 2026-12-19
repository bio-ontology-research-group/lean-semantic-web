import LeanSemanticWeb.Specs.Swrl.Core
/-!
  Defect statements for SWRL (batch d13): NRULE-64.
  (NRULE-63 is not formalisable: OWL annotations are not in the translation.)
-/

namespace LeanSemanticWeb.Specs.Swrl.DefectProofs

open LeanSemanticWeb.Specs.Swrl

/-- Own helper: a binding of the example model `exModel` from any assignment of the i-variables to
elements below 10 (the individuals of that model); d-variables go to the literal value 10. -/
def mkB (f : IVariable → Nat) (h : ∀ v, f v < 10) : Binding (exModel false) where
  ivar := f
  dvar := fun _ => 10
  ivar_thing := fun v => ⟨rfl, h v⟩
  dvar_lv := fun _ => by show 10 ≤ 10; omega

/-- The atom `hasParent(?x, ?y)` of Section 3's table. -/
def parentAtom : Atom := .individualvaluedProperty "hasParent" (iv "x") (iv "y")

/-- NRULE-64, Section 3: the Interpretation Conditions Table is applied to the atom
`hasParent(?x,?y)`, which has variables, so "satisfied by an interpretation I" has no meaning: in
one and the same interpretation `exModel false` there are two bindings, one satisfying the atom
(x = John, y = Mary) and one not (both variables Mary).  Satisfaction depends on the binding
`B(I)`, not on `I` alone.  Uses only the module's `Binding.SatAtom` and `exModel`; the two
bindings are built with the own helper `mkB`. -/
theorem nrule_64_atom_needs_binding :
    ∃ B₁ B₂ : Binding (exModel false), B₁.SatAtom parentAtom ∧ ¬ B₂.SatAtom parentAtom := by
  refine ⟨mkB (fun v => if v.id = "x" then 0 else 1) ?_, mkB (fun _ => 1) ?_, ?_, ?_⟩
  · intro v; show (if v.id = "x" then 0 else 1) < 10; split <;> omega
  · intro v; omega
  · simp [Binding.SatAtom, Binding.S, parentAtom, iv, mkB, exModel]
  · simp [Binding.SatAtom, Binding.S, parentAtom, iv, mkB, exModel]

end LeanSemanticWeb.Specs.Swrl.DefectProofs
