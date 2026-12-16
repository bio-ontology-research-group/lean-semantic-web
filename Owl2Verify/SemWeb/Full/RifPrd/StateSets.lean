import Owl2Verify.SemWeb.Full.RifPrd.Conditions

/-!
# RIF-PRD §2.2.2: states of the fact base for arbitrary sets of ground atomic formulas

`IsState` of `Conditions.lean` is stated for finite lists of facts, which is what the executable
parts need.  The Definition (State of the fact base) speaks of "every set of ground atomic
formulas": `IsStateSet` is the same five conditions for an arbitrary set (a predicate on ground
atomic formulas, possibly infinite), and `isState_iff_set` shows that on finite sets the two
agree.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false

variable {C : Type} (B : Builtins C)

/-- §2.2.2 Definition (State of the fact base) for an arbitrary set Φ of ground atomic
formulas: Φ "contains no frame with multiple slots" and satisfies the five conditions. -/
structure IsStateSet (Φ : GAtom C → Prop) : Prop where
  noMulti : ∀ o s, Φ (GAtom.frame o s) → s.length ≤ 1
  eqDt : ∀ a b, Φ (GAtom.equal (.const a) (.const b)) → B.isDatatype a = true →
    B.isDatatype b = true → B.sameValue a b = true
  eqNotDtList : ∀ a l, Φ (GAtom.equal (.const a) (.list l)) → B.isDatatype a = false
  eqSymm : ∀ a b, Φ (GAtom.equal (.const a) (.const b)) → Φ (GAtom.equal (.const b) (.const a))
  eqTrans : ∀ a b c, Φ (GAtom.equal (.const a) (.const b)) →
    Φ (GAtom.equal (.const b) (.const c)) → Φ (GAtom.equal (.const a) (.const c))
  subTrans : ∀ a b c, Φ (GAtom.subclass (.const a) (.const b)) →
    Φ (GAtom.subclass (.const b) (.const c)) → Φ (GAtom.subclass (.const a) (.const c))

/-- On a finite set (a list of facts) the two definitions agree. -/
theorem isState_iff_set (Φ : List (GAtom C)) : IsState B Φ ↔ IsStateSet B (fun a => a ∈ Φ) :=
  ⟨fun h => ⟨h.noMulti, h.eqDt, h.eqNotDtList, h.eqSymm, h.eqTrans, h.subTrans⟩,
   fun h => ⟨h.noMulti, h.eqDt, h.eqNotDtList, h.eqSymm, h.eqTrans, h.subTrans⟩⟩

/-- The empty set of facts is a state, and so is the set of all ground atomic formulas that are
single-slot frames, class memberships and nothing else (an infinite example when `C` is
infinite). -/
theorem isStateSet_empty : IsStateSet B (fun _ => False) :=
  ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim,
   fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩

theorem isStateSet_singleSlotFrames : IsStateSet B (fun a => ∃ o p v, a = GAtom.frame o [(p, v)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro o s ⟨o', p, v, h⟩
    cases h
    simp
  · rintro a b ⟨o, p, v, h⟩; cases h
  · rintro a l ⟨o, p, v, h⟩; cases h
  · rintro a b ⟨o, p, v, h⟩; cases h
  · rintro a b c ⟨o, p, v, h⟩; cases h
  · rintro a b c ⟨o, p, v, h⟩; cases h

end Owl2Verify.SemWeb.Full.RifPrd
