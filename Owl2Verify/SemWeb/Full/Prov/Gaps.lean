import Owl2Verify.SemWeb.Full.Prov.Normalise
import Owl2Verify.SemWeb.Full.Prov.Ontology

/-!
# PROV: the normal form without fuel, and the SHOULD of PROV-DM section 7

* PROV-CONSTRAINTS 7.1: the normal form of an instance as the text defines it, an iteration
  without bound: apply the inferences, then the uniqueness and key constraints until none
  applies (failure fails the normalisation), and "if no definitions, inferences, or uniqueness
  constraints can be applied ..., then I3 is the normal form of I.  Otherwise, the normal form
  of I is the same as the normal form of I3".  `normaliseRounds` (with fuel) is shown to return
  only normal forms in this sense.
* PROV-DM 7: the constraints "SHOULD be used by developers to compose provenance descriptions
  that are valid": stated as the validity of the composed instance.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints.Norm

variable {C : Type} [DecidableEq C]

/-- Step 3 of 7.1 without fuel: apply uniqueness and key constraints until none applies. -/
inductive ConstraintsFix (R : Rules C) : Instance C → Instance C → Prop
  | stop {I : Instance C} : firstConstraintStep R.uniqueness R.keys I = .none → ConstraintsFix R I I
  | step {I I' J : Instance C} :
      firstConstraintStep R.uniqueness R.keys I = .changed I' → ConstraintsFix R I' J →
      ConstraintsFix R I J

/-- Some uniqueness or key constraint cannot be applied: "normalization fails". -/
inductive ConstraintsFail (R : Rules C) : Instance C → Prop
  | now {I : Instance C} : firstConstraintStep R.uniqueness R.keys I = .fail → ConstraintsFail R I
  | step {I I' : Instance C} :
      firstConstraintStep R.uniqueness R.keys I = .changed I' → ConstraintsFail R I' →
      ConstraintsFail R I

/-- 7.1: `NormalFormOf R I J`: J is the normal form of I (steps 2-5; step 1, the definitions, is
applied to the compact instance by `expandInstance`). -/
inductive NormalFormOf (R : Rules C) : Instance C → Instance C → Prop
  | done {I : Instance C} : isNormalB R I = true → NormalFormOf R I I
  | step {I I3 J : Instance C} :
      isNormalB R I = false → ConstraintsFix R (applyInferences R.inferences I) I3 →
      NormalFormOf R I3 J → NormalFormOf R I J

/-- 7.1: normalisation fails. -/
inductive NormalisationFails (R : Rules C) : Instance C → Prop
  | now {I : Instance C} : isNormalB R I = false →
      ConstraintsFail R (applyInferences R.inferences I) → NormalisationFails R I
  | step {I I3 : Instance C} :
      isNormalB R I = false → ConstraintsFix R (applyInferences R.inferences I) I3 →
      NormalisationFails R I3 → NormalisationFails R I

theorem applyConstraints_ok_fix (R : Rules C) :
    ∀ (n : Nat) (I J : Instance C),
      applyConstraints R.uniqueness R.keys n I = .ok J → ConstraintsFix R I J
  | 0, _, _, h => by simp [applyConstraints] at h
  | n + 1, I, J, h => by
    simp only [applyConstraints] at h
    split at h
    · rename_i hf
      cases h
      exact .stop hf
    · cases h
    · rename_i I' hf
      exact .step hf (applyConstraints_ok_fix R n I' J h)

theorem applyConstraints_fail (R : Rules C) :
    ∀ (n : Nat) (I : Instance C),
      applyConstraints R.uniqueness R.keys n I = .fail → ConstraintsFail R I
  | 0, _, h => by simp [applyConstraints] at h
  | n + 1, I, h => by
    simp only [applyConstraints] at h
    split at h
    · cases h
    · rename_i hf
      exact .now hf
    · rename_i I' hf
      exact .step hf (applyConstraints_fail R n I' h)

/-- The executable normaliser returns normal forms in the sense of 7.1, and reports failure only
when normalisation fails in that sense. -/
theorem normaliseRounds_normalFormOf (R : Rules C) (m : Nat) :
    ∀ (n : Nat) (I J : Instance C),
      normaliseRounds R m n I = .ok J → NormalFormOf R I J
  | 0, I, J, h => by
    simp only [normaliseRounds] at h
    split at h
    · rename_i hn
      cases h
      exact .done hn
    · cases h
  | n + 1, I, J, h => by
    simp only [normaliseRounds] at h
    split at h
    · rename_i hn
      cases h
      exact .done hn
    · rename_i hn
      have hn' : isNormalB R I = false := by simpa using hn
      split at h
      · rename_i I3 hc
        exact .step hn' (applyConstraints_ok_fix R _ _ _ hc) (normaliseRounds_normalFormOf R m n I3 J h)
      · cases h
      · cases h

theorem normaliseRounds_fails (R : Rules C) (m : Nat) :
    ∀ (n : Nat) (I : Instance C),
      normaliseRounds R m n I = .fail → NormalisationFails R I
  | 0, I, h => by
    simp only [normaliseRounds] at h
    split at h <;> cases h
  | n + 1, I, h => by
    simp only [normaliseRounds] at h
    split at h
    · cases h
    · rename_i hn
      have hn' : isNormalB R I = false := by simpa using hn
      split at h
      · rename_i I3 hc
        exact .step hn' (applyConstraints_ok_fix R _ _ _ hc) (normaliseRounds_fails R m n I3 h)
      · rename_i hc
        exact .now hn' (applyConstraints_fail R _ _ hc)
      · cases h

/-- PROV-DM 7: "A set of constraints have been defined for PROV ... They SHOULD be used by
developers to compose provenance descriptions that are valid": the instance a developer
composes is valid in the sense of PROV-CONSTRAINTS 7.1. -/
def ComposedValid (R : Rules C) (I : Instance C) : Prop := Valid R I

end Owl2Verify.SemWeb.Full.Prov.Constraints.Norm

namespace Owl2Verify.SemWeb.Full.Prov.Ontology

/-- Direct sub-properties of `q` in the axioms of PROV-O. -/
def directSubProps (q : Name) : List Name :=
  axioms.filterMap fun a => match a with
    | .subPropertyOf p q' => if q' == q then some p else none
    | _ => none

/-- Sub-properties of `q` reachable in at most `n` steps (the ontology has no cycles; 8 steps
suffice for its longest chain). -/
def subPropsUpTo : Nat → Name → List Name
  | 0, _ => []
  | n + 1, q => (directSubProps q).flatMap fun p => p :: subPropsUpTo n p

/-- PROV-O, editorial note of prov:wasInfluencedBy: "prov:wasInfluencedBy should not be used
without also using one of its subproperties": every `x prov:wasInfluencedBy y` of the graph comes
with `x p y` for some sub-property `p`. -/
def InfluencedByWithSubproperty (G : List Triple) : Bool :=
  G.all fun (x, p, y) =>
    p != .prov .«wasInfluencedBy» ||
      (subPropsUpTo 8 (.prov .«wasInfluencedBy»)).any fun q => G.contains (x, q, y)

theorem influencedBy_examples :
    InfluencedByWithSubproperty
      [(.ext ":a", .prov .«wasInfluencedBy», .ext ":b"), (.ext ":a", .prov .«used», .ext ":b")] = true ∧
    InfluencedByWithSubproperty [(.ext ":a", .prov .«wasInfluencedBy», .ext ":b")] = false := by
  decide

end Owl2Verify.SemWeb.Full.Prov.Ontology
