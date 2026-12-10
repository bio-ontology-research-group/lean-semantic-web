import Owl2Verify.SemWeb.Full.OwlTime.AllenTheory
/-!
# Time Ontology in OWL: composition facts, the link relation descriptions (Section 6), and models of time

* composition facts (derived; the document states no composition table, only the subset relations
  of 3.1/4.2, the transitivity of `before` in the file, and the derivation of Section 5.5);
* Section 6: each IANA description as a predicate, compared with the definition in 4.2;
* concrete time lines: the integers and the rationals (`Frac`).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

namespace Iv
variable {T : Type} [Timeline T] {x y z : PInterval T}

/-! ## Composition facts -/

theorem before_before : before x y → before y z → before x z :=
  fun h1 h2 => trans _ _ _ (trans _ _ _ h1 y.h) h2
theorem meets_meets : meets x y → meets y z → before x z :=
  fun h1 h2 => lt_of_co_of_lt h1 (lt_of_lt_of_co y.h h2)
theorem meets_before : meets x y → before y z → before x z :=
  fun h1 h2 => lt_of_co_of_lt h1 (trans _ _ _ y.h h2)
theorem before_meets : before x y → meets y z → before x z :=
  fun h1 h2 => trans _ _ _ h1 (lt_of_lt_of_co y.h h2)
theorem during_during : during x y → during y z → during x z :=
  fun h1 h2 => ⟨trans _ _ _ h2.1 h1.1, trans _ _ _ h1.2 h2.2⟩
theorem contains_contains : contains x y → contains y z → contains x z :=
  fun h1 h2 => ⟨trans _ _ _ h1.1 h2.1, trans _ _ _ h2.2 h1.2⟩
theorem starts_starts : starts x y → starts y z → starts x z :=
  fun h1 h2 => ⟨co_trans h1.1 h2.1, trans _ _ _ h1.2 h2.2⟩
theorem finishes_finishes : finishes x y → finishes y z → finishes x z :=
  fun h1 h2 => ⟨trans _ _ _ h2.1 h1.1, co_trans h1.2 h2.2⟩
theorem equals_trans : equals x y → equals y z → equals x z :=
  fun h1 h2 => ⟨co_trans h1.1 h2.1, co_trans h1.2 h2.2⟩
theorem starts_during : starts x y → during y z → during x z :=
  fun h1 h2 => ⟨lt_of_lt_of_co h2.1 (co_symm h1.1), trans _ _ _ h1.2 h2.2⟩
theorem finishes_during : finishes x y → during y z → during x z :=
  fun h1 h2 => ⟨trans _ _ _ h2.1 h1.1, lt_of_co_of_lt h1.2 h2.2⟩
theorem during_starts : during x y → starts y z → during x z :=
  fun h1 h2 => ⟨lt_of_co_of_lt (co_symm h2.1) h1.1, trans _ _ _ h1.2 h2.2⟩
theorem during_finishes : during x y → finishes y z → during x z :=
  fun h1 h2 => ⟨trans _ _ _ h2.1 h1.1, lt_of_lt_of_co h1.2 h2.2⟩
theorem starts_finishes : starts x y → finishes y z → during x z :=
  fun h1 h2 => ⟨lt_of_lt_of_co h2.1 (co_symm h1.1), lt_of_lt_of_co h1.2 h2.2⟩
theorem finishes_starts : finishes x y → starts y z → during x z :=
  fun h1 h2 => ⟨lt_of_co_of_lt (co_symm h2.1) h1.1, lt_of_co_of_lt h1.2 h2.2⟩

/-- `intervalIn` is transitive (the union of During, Starts, Finishes is closed under composition). -/
theorem in_trans : inside' x y → inside' y z → inside' x z := by
  intro h1 h2
  rcases (in_iff x y).1 h1 with a | a | a <;> rcases (in_iff y z).1 h2 with b | b | b
  · exact during_sub_in (during_during a b)
  · exact during_sub_in (during_starts a b)
  · exact during_sub_in (during_finishes a b)
  · exact during_sub_in (starts_during a b)
  · exact starts_sub_in (starts_starts a b)
  · exact during_sub_in (starts_finishes a b)
  · exact during_sub_in (finishes_during a b)
  · exact during_sub_in (finishes_starts a b)
  · exact finishes_sub_in (finishes_finishes a b)

/-- Section 5.5 and Figure 5: the geologic timescale is described using only `intervalMetBy`,
`intervalStartedBy`, `intervalFinishedBy` ("Many other interval relationships follow logically from the
ones shown (for example 'Neogene Period' :intervalDuring 'Cenozoic Era')").  Generic form: if `x`
is met by `p`, `c` is started by `p`, `c` is finished by `q`, and `x` meets `q`, then `x` is during `c`. -/
theorem during_of_between {c p q : PInterval T} (hx1 : metBy x p) (hx2 : meets x q)
    (hc1 : startedBy c p) (hc2 : finishedBy c q) : during x c := by
  refine ⟨?_, ?_⟩
  · exact lt_of_co_of_lt hc1.1 (lt_of_lt_of_co p.h (co_symm hx1))
  · exact lt_of_co_of_lt hx2 (lt_of_lt_of_co q.h (co_symm hc2.2))

end Iv

/-! ## Section 6: the link relation descriptions

Each description reads: "refers to a resource associated with a time interval that ..." relative to the
*context* interval `c` and the *resource* interval `r`.  For twelve of the fifteen relations it is exactly
the definition of 4.2 with `c` as T1 and `r` as T2; `intervalIn`, `intervalOverlappedBy`,
`intervalOverlaps` differ (see the Observations in the coverage file). -/

namespace Iana
variable {T : Type} [Timeline T] (c r : PInterval T)

/-- 6.1 intervalAfter: "ends before the beginning of the ... context". -/
def after : Prop := r.e ≺ c.b
/-- 6.2 intervalBefore: "begins after the end of the ... context". -/
def before : Prop := c.e ≺ r.b
/-- 6.3 intervalContains: "begins after the beginning of ... context, and ends before the end". -/
def contains : Prop := c.b ≺ r.b ∧ r.e ≺ c.e
/-- 6.4 intervalDisjoint: "begins after the end of ... context, or ends before the beginning". -/
def disjoint : Prop := c.e ≺ r.b ∨ r.e ≺ c.b
/-- 6.5 intervalDuring: "begins before the beginning of ... context, and ends after the end". -/
def during : Prop := r.b ≺ c.b ∧ c.e ≺ r.e
/-- 6.6 intervalEquals. -/
def equals : Prop := co c.b r.b ∧ co c.e r.e
/-- 6.7 intervalFinishedBy: "begins after the beginning of ... context, and whose end coincides". -/
def finishedBy : Prop := c.b ≺ r.b ∧ co c.e r.e
/-- 6.8 intervalFinishes: "begins before the beginning of ... context, and whose end coincides". -/
def finishes : Prop := r.b ≺ c.b ∧ co c.e r.e
/-- 6.9 intervalIn: "begins before or is coincident with the beginning of ... context, and ends after
or is coincident with the end of ... context". -/
def inside' : Prop := (r.b ≺ c.b ∨ co c.b r.b) ∧ (c.e ≺ r.e ∨ co c.e r.e)
/-- 6.10 intervalMeets: "whose beginning coincides with the end of ... context". -/
def meets : Prop := co c.e r.b
/-- 6.11 intervalMetBy: "whose end coincides with the beginning of ... context". -/
def metBy : Prop := co r.e c.b
/-- 6.12 intervalOverlappedBy: "begins before the beginning of ... context, and ends after the
beginning of ... context". -/
def overlappedBy : Prop := r.b ≺ c.b ∧ c.b ≺ r.e
/-- 6.13 intervalOverlaps: "begins before the end of ... context, and ends after the end of ... context". -/
def overlaps : Prop := r.b ≺ c.e ∧ c.e ≺ r.e
/-- 6.14 intervalStartedBy: "whose beginning coincides with the beginning of ... context, and ends
before the end of ... context". -/
def startedBy : Prop := co c.b r.b ∧ r.e ≺ c.e
/-- 6.15 intervalStarts: "whose beginning coincides with ..., and ends after the end of ... context". -/
def starts : Prop := co c.b r.b ∧ c.e ≺ r.e

theorem after_agrees : after c r ↔ Iv.after c r := Iff.rfl
theorem before_agrees : before c r ↔ Iv.before c r := Iff.rfl
theorem contains_agrees : contains c r ↔ Iv.contains c r := Iff.rfl
theorem disjoint_agrees : disjoint c r ↔ Iv.disjoint c r := or_comm
theorem during_agrees : during c r ↔ Iv.during c r := Iff.rfl
theorem equals_agrees : equals c r ↔ Iv.equals c r := Iff.rfl
theorem finishedBy_agrees : finishedBy c r ↔ Iv.finishedBy c r := Iff.rfl
theorem finishes_agrees : finishes c r ↔ Iv.finishes c r := Iff.rfl
theorem meets_agrees : meets c r ↔ Iv.meets c r := Iff.rfl
theorem metBy_agrees : metBy c r ↔ Iv.metBy c r := ⟨co_symm, co_symm⟩
theorem startedBy_agrees : startedBy c r ↔ Iv.startedBy c r := Iff.rfl
theorem starts_agrees : starts c r ↔ Iv.starts c r := Iff.rfl

/-- 4.2.29 implies 6.9. -/
theorem in_implies : Iv.inside' c r → inside' c r := fun h => ⟨h.1, h.2.1⟩
/-- 6.9 does not imply 4.2.29: an interval is "in" itself under the description of Section 6, but
`intervalIn` is disjoint with `intervalEquals` (4.2.29). -/
theorem in_not_implied (x : PInterval T) : inside' x x ∧ ¬ Iv.inside' x x :=
  ⟨⟨Or.inr (co_refl _), Or.inr (co_refl _)⟩, fun h => h.2.2 (co_refl _) (co_refl _)⟩
/-- 4.2.32 implies 6.12, and 4.2.33 implies 6.13. -/
theorem overlappedBy_implies : Iv.overlappedBy c r → overlappedBy c r := fun h => ⟨h.1, h.2.1⟩
theorem overlaps_implies : Iv.overlaps c r → overlaps c r := fun h => ⟨h.2.1, h.2.2⟩

end Iana

/-! ## Concrete time lines -/

/-- The integers as instants (discrete model). -/
instance : Timeline Int where
  lt a b := a < b
  irrefl := fun a => Int.lt_irrefl a
  trans := fun _ _ _ h1 h2 => Int.lt_trans h1 h2
  incomp_trans := fun a b c h1 h2 h3 h4 => by
    constructor <;> intro h <;> omega

/-- Rational instants: `num / den` with `0 < den` (not reduced; coincidence is equality of the values). -/
structure Frac where
  num : Int
  den : Nat
  pos : 0 < den

namespace Frac
def ofInt (n : Int) : Frac := ⟨n, 1, by decide⟩
/-- strict order by cross-multiplication -/
def lt (a b : Frac) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Frac) : Decidable (lt a b) := Int.decLt _ _

theorem den_pos (a : Frac) : (0 : Int) < (a.den : Int) := by have := a.pos; omega

theorem lt_trans {a b c : Frac} (h1 : lt a b) (h2 : lt b c) : lt a c := by
  unfold lt at *
  have e1 := Int.mul_lt_mul_of_pos_right h1 (den_pos c)
  have e2 := Int.mul_lt_mul_of_pos_right h2 (den_pos a)
  have e3 : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) := by
    have s1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) := e1
    have s2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) := e2
    have t : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int)]
    rw [t] at s1
    exact Int.lt_trans s1 s2
  have e4 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have l : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int)]
    have r : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int)]
    rw [l, r] at e3
    exact e3
  exact Int.lt_of_mul_lt_mul_right e4 (Int.le_of_lt (den_pos b))

theorem not_lt_eq {a b : Frac} (h1 : ¬ lt a b) (h2 : ¬ lt b a) :
    a.num * (b.den : Int) = b.num * (a.den : Int) := by
  unfold lt at *
  exact Int.le_antisymm (Int.not_lt.1 h2) (Int.not_lt.1 h1)

theorem eq_not_lt {a b : Frac} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    ¬ lt a b ∧ ¬ lt b a := by
  unfold lt
  constructor
  · intro h'; rw [h] at h'; exact Int.lt_irrefl _ h'
  · intro h'; rw [← h] at h'; exact Int.lt_irrefl _ h'

end Frac

/-- Rational instants form a time line. -/
instance : Timeline Frac where
  lt := Frac.lt
  irrefl := fun a h => Int.lt_irrefl _ h
  trans := fun _ _ _ h1 h2 => Frac.lt_trans h1 h2
  incomp_trans := fun a b c h1 h2 h3 h4 => by
    have e1 := Frac.not_lt_eq h1 h2
    have e2 := Frac.not_lt_eq h3 h4
    apply Frac.eq_not_lt
    have k : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
      calc (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (c.den : Int)]
        _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [e1]
        _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int)]
        _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [e2]
        _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int)]
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Frac.den_pos b)) k

instance (a b : Frac) : Decidable (Timeline.lt a b) := inferInstanceAs (Decidable (Frac.lt a b))
instance (a b : Int) : Decidable (Timeline.lt a b) := inferInstanceAs (Decidable (a < b))

end Owl2Verify.SemWeb.Full.OwlTime
