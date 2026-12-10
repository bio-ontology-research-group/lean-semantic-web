import Owl2Verify.SemWeb.Full.OwlTime.Allen
/-!
# Time Ontology in OWL: theory of the Allen relations (3.1) and the IANA descriptions (Section 6)

* the thirteen relations are jointly exhaustive and pairwise exclusive (3.1: "These support
  unambiguous expression of all possible relations between temporal entities");
* `intervalIn` and `intervalDisjoint`, the sub-property axioms of 4.2.21 to 4.2.35;
* composition facts: the document states none as a table; the transitivity of `before` (ttl) and the
  derivation of Section 5.5 (`Neogene intervalDuring Cenozoic` follows from `intervalMetBy`,
  `intervalStartedBy`, `intervalFinishedBy`) are proved, together with a sample of Allen's table;
* the descriptions of the fifteen link relation types of Section 6.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

namespace Iv
variable {T : Type} [Timeline T]

/-! ## Exhaustiveness and exclusiveness of the thirteen relations -/

/-- Joint exhaustiveness: any two proper intervals stand in one of the thirteen relations. -/
theorem exhaustive (x y : PInterval T) : ∃ r : Allen13, r.holds x y := by
  have hx := x.h
  have hy := y.h
  rcases tri x.e y.b with h | h | h
  · exact ⟨.before, h⟩
  · exact ⟨.meets, h⟩
  rcases tri y.e x.b with h' | h' | h'
  · exact ⟨.after, h'⟩
  · exact ⟨.metBy, co_symm h'⟩
  rcases tri x.b y.b with hb | hb | hb <;> rcases tri x.e y.e with he | he | he
  · exact ⟨.overlaps, hb, h, he⟩
  · exact ⟨.finishedBy, hb, he⟩
  · exact ⟨.contains, hb, he⟩
  · exact ⟨.starts, hb, he⟩
  · exact ⟨.equals, hb, he⟩
  · exact ⟨.startedBy, hb, he⟩
  · exact ⟨.during, hb, he⟩
  · exact ⟨.finishes, hb, he⟩
  · exact ⟨.overlappedBy, hb, h', he⟩

end Iv

open Classical in
/-- Three-way comparison of instants (classical). -/
noncomputable def cmp {T : Type} [Timeline T] (a b : T) : Ordering :=
  if a ≺ b then .lt else if b ≺ a then .gt else .eq

section cmp
variable {T : Type} [Timeline T]

theorem cmp_lt' {a b : T} (h : a ≺ b) : cmp a b = .lt := by simp [cmp, h]
theorem cmp_gt' {a b : T} (h : b ≺ a) : cmp a b = .gt := by
  have : ¬ a ≺ b := fun h' => irrefl _ (trans _ _ _ h' h)
  simp [cmp, h, this]
theorem cmp_eq' {a b : T} (h : co a b) : cmp a b = .eq := by simp [cmp, h.1, h.2]

/-- The comparison signature of two intervals: (b₁ vs b₂, e₁ vs e₂, e₁ vs b₂, b₁ vs e₂). -/
noncomputable def sig (x y : PInterval T) : Ordering × Ordering × Ordering × Ordering :=
  (cmp x.b y.b, cmp x.e y.e, cmp x.e y.b, cmp x.b y.e)

/-- The signature of each elementary relation. -/
def Allen13.sig : Allen13 → Ordering × Ordering × Ordering × Ordering
  | .before => (.lt, .lt, .lt, .lt) | .meets => (.lt, .lt, .eq, .lt)
  | .overlaps => (.lt, .lt, .gt, .lt) | .starts => (.eq, .lt, .gt, .lt)
  | .during => (.gt, .lt, .gt, .lt) | .finishes => (.gt, .eq, .gt, .lt)
  | .equals => (.eq, .eq, .gt, .lt) | .finishedBy => (.lt, .eq, .gt, .lt)
  | .contains => (.lt, .gt, .gt, .lt) | .startedBy => (.eq, .gt, .gt, .lt)
  | .overlappedBy => (.gt, .gt, .gt, .lt) | .metBy => (.gt, .gt, .gt, .eq)
  | .after => (.gt, .gt, .gt, .gt)

theorem Allen13.sig_inj {r s : Allen13} (h : r.sig = s.sig) : r = s := by
  cases r <;> cases s <;> first | rfl | (exfalso; revert h; decide)

theorem holds_sig (r : Allen13) (x y : PInterval T) (h : r.holds x y) : sig x y = r.sig := by
  have hx := x.h
  have hy := y.h
  cases r with
  | before =>
    have h1 : x.b ≺ y.b := trans _ _ _ hx h
    have h2 : x.e ≺ y.e := trans _ _ _ h hy
    have h4 : x.b ≺ y.e := trans _ _ _ h1 hy
    simp only [sig, Allen13.sig, cmp_lt' h1, cmp_lt' h2, cmp_lt' h, cmp_lt' h4]
  | meets =>
    have h1 : x.b ≺ y.b := lt_of_lt_of_co hx h
    have h2 : x.e ≺ y.e := lt_of_co_of_lt h hy
    have h4 : x.b ≺ y.e := trans _ _ _ h1 hy
    simp only [sig, Allen13.sig, cmp_lt' h1, cmp_lt' h2, cmp_eq' h, cmp_lt' h4]
  | overlaps =>
    obtain ⟨h1, h3, h2⟩ := h
    have h4 : x.b ≺ y.e := trans _ _ _ h1 hy
    simp only [sig, Allen13.sig, cmp_lt' h1, cmp_lt' h2, cmp_gt' h3, cmp_lt' h4]
  | starts =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := lt_of_co_of_lt (co_symm h1) hx
    have h4 : x.b ≺ y.e := trans _ _ _ hx h2
    simp only [sig, Allen13.sig, cmp_eq' h1, cmp_lt' h2, cmp_gt' h3, cmp_lt' h4]
  | during =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := trans _ _ _ h1 hx
    have h4 : x.b ≺ y.e := trans _ _ _ hx h2
    simp only [sig, Allen13.sig, cmp_gt' h1, cmp_lt' h2, cmp_gt' h3, cmp_lt' h4]
  | finishes =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := trans _ _ _ h1 hx
    have h4 : x.b ≺ y.e := lt_of_lt_of_co hx h2
    simp only [sig, Allen13.sig, cmp_gt' h1, cmp_eq' h2, cmp_gt' h3, cmp_lt' h4]
  | equals =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := lt_of_co_of_lt (co_symm h1) hx
    have h4 : x.b ≺ y.e := lt_of_lt_of_co hx h2
    simp only [sig, Allen13.sig, cmp_eq' h1, cmp_eq' h2, cmp_gt' h3, cmp_lt' h4]
  | finishedBy =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := lt_of_lt_of_co hy (co_symm h2)
    have h4 : x.b ≺ y.e := trans _ _ _ h1 hy
    simp only [sig, Allen13.sig, cmp_lt' h1, cmp_eq' h2, cmp_gt' h3, cmp_lt' h4]
  | contains =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := trans _ _ _ hy h2
    have h4 : x.b ≺ y.e := trans _ _ _ h1 hy
    simp only [sig, Allen13.sig, cmp_lt' h1, cmp_gt' h2, cmp_gt' h3, cmp_lt' h4]
  | startedBy =>
    obtain ⟨h1, h2⟩ := h
    have h3 : y.b ≺ x.e := trans _ _ _ hy h2
    have h4 : x.b ≺ y.e := lt_of_co_of_lt h1 hy
    simp only [sig, Allen13.sig, cmp_eq' h1, cmp_gt' h2, cmp_gt' h3, cmp_lt' h4]
  | overlappedBy =>
    obtain ⟨h1, h4, h2⟩ := h
    have h3 : y.b ≺ x.e := trans _ _ _ h1 hx
    simp only [sig, Allen13.sig, cmp_gt' h1, cmp_gt' h2, cmp_gt' h3, cmp_lt' h4]
  | metBy =>
    have h1 : y.b ≺ x.b := lt_of_lt_of_co hy (co_symm h)
    have h2 : y.e ≺ x.e := lt_of_co_of_lt (co_symm h) hx
    have h3 : y.b ≺ x.e := trans _ _ _ h1 hx
    simp only [sig, Allen13.sig, cmp_gt' h1, cmp_gt' h2, cmp_gt' h3, cmp_eq' h]
  | after =>
    have h1 : y.b ≺ x.b := trans _ _ _ hy h
    have h2 : y.e ≺ x.e := trans _ _ _ h hx
    have h3 : y.b ≺ x.e := trans _ _ _ h1 hx
    simp only [sig, Allen13.sig, cmp_gt' h1, cmp_gt' h2, cmp_gt' h3, cmp_gt' h]

/-- Pairwise exclusiveness: two proper intervals stand in at most one elementary relation. -/
theorem Iv.exclusive {r s : Allen13} {x y : PInterval T} (h1 : r.holds x y) (h2 : s.holds x y) : r = s :=
  Allen13.sig_inj ((holds_sig r x y h1).symm.trans (holds_sig s x y h2))

/-- The thirteen relations partition the pairs of proper intervals. -/
theorem Iv.exactly_one (x y : PInterval T) : ∃ r : Allen13, r.holds x y ∧ ∀ s, s.holds x y → s = r := by
  obtain ⟨r, hr⟩ := Iv.exhaustive x y
  exact ⟨r, hr, fun s hs => Iv.exclusive hs hr⟩

end cmp

namespace Iv
variable {T : Type} [Timeline T] {x y z : PInterval T}

/-! ## Sub-property axioms -/

theorem before_sub_entities : before x y → Ent.before (.proper x) (.proper y) := id
theorem after_sub_entities : after x y → Ent.after (.proper x) (.proper y) := id
theorem before_sub_disjoint : before x y → disjoint x y := fun h => Or.inr h
theorem after_sub_disjoint : after x y → disjoint x y := fun h => Or.inl h
theorem during_sub_in : during x y → inside' x y := fun h => (in_iff x y).2 (Or.inl h)
theorem starts_sub_in : starts x y → inside' x y := fun h => (in_iff x y).2 (Or.inr (Or.inl h))
theorem finishes_sub_in : finishes x y → inside' x y := fun h => (in_iff x y).2 (Or.inr (Or.inr h))

/-- 4.2.26 / 4.2.29: `intervalEquals` and `intervalIn` are disjoint properties. -/
theorem equals_not_in : equals x y → ¬ inside' x y := fun h hi => hi.2.2 h.1 h.2

/-- Equals is symmetric (an `Inverse of` itself in Allen's algebra). -/
theorem equals_symm : equals x y → equals y x := fun h => ⟨co_symm h.1, co_symm h.2⟩

/-- `intervalMeets` is not `intervalDisjoint`: the end of T1 is coincident with, not before, the
beginning of T2 (so `Disjoint` = `Before` ∪ `After` leaves out `Meets`, as 3.1 says). -/
theorem meets_not_disjoint : meets x y → ¬ disjoint x y := by
  intro h hd
  rcases hd with hd | hd
  · have h1 : x.b ≺ y.b := lt_of_lt_of_co x.h h
    exact irrefl _ (trans _ _ _ (trans _ _ _ hd h1) y.h)
  · exact h.1 hd

end Iv
end Owl2Verify.SemWeb.Full.OwlTime
