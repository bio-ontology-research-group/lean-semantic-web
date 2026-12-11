import Owl2Verify.SemWeb.Full.SosaSsn.Syntax

/-!
# SOSA / SSN full translation, part 10: models of the modules (Section 2, "logically consistent")

Section 2 (Vertical Segmentation): "Lower level modules are independent of their higher level
modules and logically consistent on their own."  Consistency of a set of axioms is
`Consistent` (part 1): some interpretation satisfies every axiom.  This file gives a family of
one-element interpretations `pointI S R D`: the domain has a single element, the named class `c`
contains it iff `S c`, the property `p` relates it to itself iff `R p`, and the data property `p`
holds iff `D p` (one data value; every datatype contains it).  Satisfaction of an axiom in such an
interpretation is decided by `Ax.ptB`, and `Ax.ptB_sound` proves that the decision is correct.
A set of axioms whose every axiom passes `Ax.ptB` for some `S R D` is therefore consistent, and every
class `c` with `S c` is satisfiable in that model (completion pass, December 2026).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

/-- The one-element interpretation selected by `S` (classes), `R` (object properties) and `D`
(data properties). -/
def pointI (S R D : Nm → Bool) : Interp where
  Δ := Unit
  DV := Unit
  cls := fun c _ => S c = true
  rel := fun p _ _ => R p = true
  drel := fun p _ _ => D p = true
  dtype := fun _ _ => True
  ind := fun _ => ()
  lit := fun _ => ()

/-- Truth of a class expression at the single element of `pointI S R D`. -/
def CE.ptB (S R D : Nm → Bool) : CE → Bool
  | .top => true
  | .bot => false
  | .atom n => S n
  | .inter a b => a.ptB S R D && b.ptB S R D
  | .union a b => a.ptB S R D || b.ptB S R D
  | .compl a => !a.ptB S R D
  | .allV r c => !R r.name || c.ptB S R D
  | .someV r c => R r.name && c.ptB S R D
  | .hasValue r _ => R r.name
  | .minC n r c => if R r.name && c.ptB S R D then decide (n ≤ 1) else decide (n = 0)
  | .maxC n r c => if R r.name && c.ptB S R D then decide (1 ≤ n) else true
  | .exactC n r c => if R r.name && c.ptB S R D then decide (n = 1) else decide (n = 0)
  | .dminC n p => if D p then decide (n ≤ 1) else decide (n = 0)
  | .dmaxC n p => if D p then decide (1 ≤ n) else true
  | .dexactC n p => if D p then decide (n = 1) else decide (n = 0)

/-- Pairwise disjointness of a list of class expressions at the single element. -/
def pwB (S R D : Nm → Bool) : List CE → Bool
  | [] => true
  | d :: ds => (!d.ptB S R D || ds.all (fun e => !e.ptB S R D)) && pwB S R D ds

/-- Truth of a chain of property expressions from the single element to itself. -/
def chainB (R : Nm → Bool) : List Role → Bool
  | [] => true
  | r :: rs => R r.name && chainB R rs

/-- Satisfaction of an axiom in `pointI S R D`, decided. -/
def Ax.ptB (S R D : Nm → Bool) : Ax → Bool
  | .subClass c d => !c.ptB S R D || d.ptB S R D
  | .equivClass c d => c.ptB S R D == d.ptB S R D
  | .disjointWith c d => !(c.ptB S R D && d.ptB S R D)
  | .disjointUnion c ds => (S c == ds.any (CE.ptB S R D)) && pwB S R D ds
  | .subRole r s => !R r.name || R s.name
  | .equivRole r s => R r.name == R s.name
  | .inverseOf p q => R p == R q
  | .chain rs s => !chainB R rs || R s.name
  | .domain r c => !R r.name || c.ptB S R D
  | .range r c => !R r.name || c.ptB S R D
  | .subData p q => !D p || D q
  | .equivData p q => D p == D q
  | _ => true

/-! ## Correctness of the decision -/

theorem pointI_rl (S R D : Nm → Bool) (r : Role) (x y : Unit) :
    (pointI S R D).rl r x y ↔ R r.name = true := by
  cases r <;> rfl

theorem unit_nodup_length (l : List Unit) (h : l.Nodup) : l.length ≤ 1 := by
  match l, h with
  | [], _ => exact Nat.zero_le _
  | [_], _ => exact Nat.le_refl _
  | a :: b :: t, h =>
    have hn : a ∉ b :: t := (List.nodup_cons.mp h).1
    exact absurd (by cases a; cases b; exact List.mem_cons_self) hn

theorem unit_list_eq_nil (l : List Unit) (P : Unit → Prop) (hP : ¬ P ()) (h : ∀ y ∈ l, P y) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a t => exact absurd (by cases a; exact h () List.mem_cons_self) hP

/-- Existence of a duplicate-free list of `n` copies of the element satisfying `P`. -/
theorem unit_exists_list (n : Nat) (P : Unit → Prop) :
    (∃ l : List Unit, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, P y) ↔
      (n = 0 ∨ (n = 1 ∧ P ())) := by
  constructor
  · rintro ⟨l, hnd, hlen, hall⟩
    have h1 := unit_nodup_length l hnd
    cases l with
    | nil => exact Or.inl hlen.symm
    | cons a t =>
      right
      cases t with
      | nil => exact ⟨hlen.symm, by cases a; exact hall () List.mem_cons_self⟩
      | cons b u => simp at h1
  · rintro (h | ⟨h, hp⟩)
    · exact ⟨[], List.nodup_nil, h.symm, fun _ h => absurd h List.not_mem_nil⟩
    · refine ⟨[()], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, h.symm, ?_⟩
      intro y hy
      cases y
      exact hp

/-- Every duplicate-free list of elements satisfying `P` has length at most `n`. -/
theorem unit_all_lists (n : Nat) (P : Unit → Prop) :
    (∀ l : List Unit, l.Nodup → (∀ y ∈ l, P y) → l.length ≤ n) ↔ (P () → 1 ≤ n) := by
  constructor
  · intro h hp
    exact h [()] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (fun y _ => by cases y; exact hp)
  · intro h l hnd hall
    cases l with
    | nil => exact Nat.zero_le _
    | cons a t =>
      have h1 := unit_nodup_length _ hnd
      exact Nat.le_trans h1 (h (by cases a; exact hall () List.mem_cons_self))

theorem CE.ptB_iff (S R D : Nm → Bool) (c : CE) :
    c.ev (pointI S R D) () ↔ c.ptB S R D = true := by
  induction c with
  | top => simp [CE.ev, CE.ptB]
  | bot => simp [CE.ev, CE.ptB]
  | atom n => simp [CE.ev, CE.ptB, pointI]
  | inter a b iha ihb => simp [CE.ev, CE.ptB, iha, ihb]
  | union a b iha ihb => simp [CE.ev, CE.ptB, iha, ihb]
  | compl a iha => simp [CE.ev, CE.ptB, iha]
  | allV r c ih =>
    simp only [CE.ev, CE.ptB]
    constructor
    · intro h
      cases hr : R r.name
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        exact ih.mp (h () ((pointI_rl S R D r () ()).mpr hr))
    · intro h y hy
      cases y
      have hr := (pointI_rl S R D r () ()).mp hy
      rw [hr] at h
      exact ih.mpr (by simpa using h)
  | someV r c ih =>
    simp only [CE.ev, CE.ptB]
    constructor
    · rintro ⟨y, hy, hc⟩
      cases y
      rw [(pointI_rl S R D r () ()).mp hy, ih.mp hc]; rfl
    · intro h
      have h' : R r.name = true ∧ c.ptB S R D = true := by simpa using h
      exact ⟨(), (pointI_rl S R D r () ()).mpr h'.1, ih.mpr h'.2⟩
  | hasValue r a =>
    simp only [CE.ev, CE.ptB]
    exact pointI_rl S R D r () _
  | minC n r c ih =>
    show (∃ l : List Unit, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y) ↔ _
    rw [unit_exists_list n (fun y => (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y)]
    simp only [CE.ptB, pointI_rl, ih]
    cases R r.name <;> cases c.ptB S R D <;> simp <;> omega
  | maxC n r c ih =>
    show (∀ l : List Unit, l.Nodup → (∀ y ∈ l, (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y) → l.length ≤ n) ↔ _
    rw [unit_all_lists n (fun y => (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y)]
    simp only [CE.ptB, pointI_rl, ih]
    cases R r.name <;> cases c.ptB S R D <;> simp
  | exactC n r c ih =>
    show ((∃ l : List Unit, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y) ∧ (∀ l : List Unit, l.Nodup → (∀ y ∈ l, (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y) → l.length ≤ n)) ↔ _
    rw [unit_exists_list n (fun y => (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y),
      unit_all_lists n (fun y => (pointI S R D).rl r () y ∧ c.ev (pointI S R D) y)]
    simp only [CE.ptB, pointI_rl, ih]
    cases R r.name <;> cases c.ptB S R D <;> simp <;> omega
  | dminC n p =>
    show (∃ l : List Unit, l.Nodup ∧ l.length = n ∧ ∀ v ∈ l, D p = true) ↔ _
    rw [unit_exists_list n (fun _ => D p = true)]
    simp only [CE.ptB]
    cases D p <;> simp <;> omega
  | dmaxC n p =>
    show (∀ l : List Unit, l.Nodup → (∀ v ∈ l, D p = true) → l.length ≤ n) ↔ _
    rw [unit_all_lists n (fun _ => D p = true)]
    simp only [CE.ptB]
    cases D p <;> simp
  | dexactC n p =>
    show ((∃ l : List Unit, l.Nodup ∧ l.length = n ∧ ∀ v ∈ l, D p = true) ∧ (∀ l : List Unit, l.Nodup → (∀ v ∈ l, D p = true) → l.length ≤ n)) ↔ _
    rw [unit_exists_list n (fun _ => D p = true), unit_all_lists n (fun _ => D p = true)]
    simp only [CE.ptB]
    cases D p <;> simp <;> omega

theorem chainB_iff (S R D : Nm → Bool) (rs : List Role) :
    (pointI S R D).chainRel rs () () ↔ chainB R rs = true := by
  induction rs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons r rs ih =>
    simp only [Interp.chainRel, chainB, Bool.and_eq_true]
    constructor
    · rintro ⟨z, hz, hrest⟩
      cases z
      exact ⟨(pointI_rl S R D r () ()).mp hz, ih.mp hrest⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(), (pointI_rl S R D r () ()).mpr h1, ih.mpr h2⟩

theorem pwB_sound (S R D : Nm → Bool) (ds : List CE) (h : pwB S R D ds = true) :
    ds.Pairwise (fun d e => ∀ x, ¬ (d.ev (pointI S R D) x ∧ e.ev (pointI S R D) x)) := by
  induction ds with
  | nil => exact List.Pairwise.nil
  | cons d ds ih =>
    simp only [pwB, Bool.and_eq_true] at h
    refine List.pairwise_cons.mpr ⟨?_, ih h.2⟩
    intro e he x hx
    cases x
    have hd := (CE.ptB_iff S R D d).mp hx.1
    have he' := (CE.ptB_iff S R D e).mp hx.2
    have h1 := h.1
    rw [hd] at h1
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have := h1 e he
    rw [he'] at this
    exact absurd this (by decide)

/-- The decision `Ax.ptB` is sound: a `true` answer means the axiom holds in `pointI S R D`. -/
theorem Ax.ptB_sound (S R D : Nm → Bool) (ax : Ax) (h : ax.ptB S R D = true) :
    ax.sat (pointI S R D) := by
  have ev := CE.ptB_iff S R D
  cases ax with
  | decl => trivial
  | subClass c d =>
    intro x hx; cases x
    simp only [Ax.ptB, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact absurd ((ev c).mp hx) (by rw [h]; decide)
    · exact (ev d).mpr h
  | equivClass c d =>
    intro x; cases x
    simp only [Ax.ptB, beq_iff_eq] at h
    rw [ev c, ev d, h]
  | disjointWith c d =>
    intro x hx; cases x
    simp only [Ax.ptB, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact absurd ((ev c).mp hx.1) (by rw [h]; decide)
    · exact absurd ((ev d).mp hx.2) (by rw [h]; decide)
  | disjointUnion c ds =>
    simp only [Ax.ptB, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, pwB_sound S R D ds h.2⟩
    intro x; cases x
    show S c = true ↔ _
    rw [h.1, List.any_eq_true]
    constructor
    · rintro ⟨d, hd, hd'⟩; exact ⟨d, hd, (ev d).mpr hd'⟩
    · rintro ⟨d, hd, hd'⟩; exact ⟨d, hd, (ev d).mp hd'⟩
  | subRole r s =>
    intro x y hr; cases x; cases y
    simp only [Ax.ptB, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hr' := (pointI_rl S R D r () ()).mp hr
    rcases h with h | h
    · rw [h] at hr'; exact absurd hr' (by decide)
    · exact (pointI_rl S R D s () ()).mpr h
  | equivRole r s =>
    intro x y; cases x; cases y
    simp only [Ax.ptB, beq_iff_eq] at h
    rw [pointI_rl, pointI_rl, h]
  | inverseOf p q =>
    intro x y; cases x; cases y
    simp only [Ax.ptB, beq_iff_eq] at h
    show R p = true ↔ R q = true
    rw [h]
  | chain rs s =>
    intro x y hc; cases x; cases y
    simp only [Ax.ptB, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hc' := (chainB_iff S R D rs).mp hc
    rcases h with h | h
    · rw [h] at hc'; exact absurd hc' (by decide)
    · exact (pointI_rl S R D s () ()).mpr h
  | domain r c =>
    intro x y hr; cases x; cases y
    simp only [Ax.ptB, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hr' := (pointI_rl S R D r () ()).mp hr
    rcases h with h | h
    · rw [h] at hr'; exact absurd hr' (by decide)
    · exact (ev c).mpr h
  | range r c =>
    intro x y hr; cases x; cases y
    simp only [Ax.ptB, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hr' := (pointI_rl S R D r () ()).mp hr
    rcases h with h | h
    · rw [h] at hr'; exact absurd hr' (by decide)
    · exact (ev c).mpr h
  | functional r => intro x y z _ _; cases y; cases z; rfl
  | invFunctional r => intro x y z _ _; cases y; cases z; rfl
  | transitive r => intro x y z h1 _; cases x; cases z; exact h1
  | subData p q =>
    intro x v hv; cases x; cases v
    simp only [Ax.ptB, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hv' : D p = true := hv
    rcases h with h | h
    · rw [h] at hv'; exact absurd hv' (by decide)
    · exact h
  | equivData p q =>
    intro x v; cases x; cases v
    simp only [Ax.ptB, beq_iff_eq] at h
    show D p = true ↔ D q = true
    rw [h]
  | dataRange p dt => intro _ _ _; trivial
  | domainIncludes => trivial
  | rangeIncludes => trivial
  | annot => trivial

/-- A set of axioms that passes the decision for some `S R D` is consistent. -/
theorem consistent_of_ptB (S R D : Nm → Bool) (axs : List Ax)
    (h : axs.all (Ax.ptB S R D) = true) : Consistent axs :=
  ⟨pointI S R D, fun ax hax => Ax.ptB_sound S R D ax (List.all_eq_true.mp h ax hax)⟩

/-- A class is satisfiable with respect to a set of axioms: some model has an instance of it. -/
def ClassSatisfiable (axs : List Ax) (c : Nm) : Prop :=
  ∃ I : Interp, I.Models axs ∧ ∃ x, I.cls c x

/-- In the model `pointI S R D`, every class `c` with `S c` is satisfiable. -/
theorem satisfiable_of_ptB (S R D : Nm → Bool) (axs : List Ax)
    (h : axs.all (Ax.ptB S R D) = true) (c : Nm) (hc : S c = true) : ClassSatisfiable axs c :=
  ⟨pointI S R D, fun ax hax => Ax.ptB_sound S R D ax (List.all_eq_true.mp h ax hax), (), hc⟩

/-- The everything-true choice. -/
def allT : Nm → Bool := fun _ => true

end Owl2Verify.SemWeb.Full.SosaSsn
