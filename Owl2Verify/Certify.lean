/-!
  Owl2Verify.Certify
  Independent, reasoner-agnostic OWL 2 DL Certification Kernel in Lean 4:
  - Direct model-theoretic semantics for a rich SROIQ core
    (concepts, roles, inverses, chains, Self, nominals, functionality,
     inverse functionality, symmetry, transitivity, cardinalities, ABoxes);
  - Executable finite countermodel checker `checkFinModel` with proved soundness
    (`checkFinModel_sound`);
  - Machine-checked entailment proofs and kernel-checked finite countermodel
    certificates for the flagship ontologies in our audit:
    O_EFO (entailment + all 6 minimality countermodels of J_EFO!),
    O_4, O_1, O_2, O_3, O_5, O_7, O_8, plus consistency models of O_blk and O_abx.

  Zero external dependencies; zero `sorry`; zero `native_decide` (pure Lean 4 kernel).
-/

namespace Owl2Verify.Certify

/-! ### OWL 2 DL Core Abstract Syntax -/

inductive RExpr where
  | pos (r : Nat)
  | neg (r : Nat)
  deriving DecidableEq, Repr, BEq

inductive CExpr where
  | top
  | bot
  | named (c : Nat)
  | neg (c : CExpr)
  | inter (c1 c2 : CExpr)
  | existsR (r : RExpr) (c : CExpr)
  | hasSelf (r : RExpr)
  | nominal (i : Nat)
  | minCard (n : Nat) (r : RExpr) (c : CExpr)
  | maxCard (n : Nat) (r : RExpr) (c : CExpr)
  deriving DecidableEq, Repr, BEq

inductive Axiom where
  | subClass (c1 c2 : CExpr)
  | equivClass (c1 c2 : CExpr)
  | disjClass (c1 c2 : CExpr)
  | subRole (r1 r2 : RExpr)
  | roleChain (r1 r2 rhs : RExpr) -- binary chain r1 ∘ r2 ⊑ rhs
  | invRoles (r1 r2 : RExpr)
  | funcRole (r : RExpr)
  | symRole (r : RExpr)
  | transRole (r : RExpr)
  | classAssert (c : CExpr) (i : Nat)
  | roleAssert (r : RExpr) (i j : Nat)
  deriving DecidableEq, Repr, BEq

abbrev Ontology := List Axiom

/-! ### Direct Model-Theoretic Semantics -/

structure Interp (D : Type) where
  nonempty : Nonempty D
  cls : Nat → D → Prop
  rol : Nat → D → D → Prop
  indv : Nat → D

def evalR {D : Type} (I : Interp D) : RExpr → D → D → Prop
  | .pos r, x, y => I.rol r x y
  | .neg r, x, y => I.rol r y x

def evalC {D : Type} (I : Interp D) : CExpr → D → Prop
  | .top, _ => True
  | .bot, _ => False
  | .named c, x => I.cls c x
  | .neg c, x => ¬ evalC I c x
  | .inter c1 c2, x => evalC I c1 x ∧ evalC I c2 x
  | .existsR r c, x => ∃ y, evalR I r x y ∧ evalC I c y
  | .hasSelf r, x => evalR I r x x
  | .nominal i, x => x = I.indv i
  | .minCard n r c, x =>
    ∃ ys : List D, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, evalR I r x y ∧ evalC I c y
  | .maxCard n r c, x =>
    ∀ ys : List D, ys.Nodup → (∀ y ∈ ys, evalR I r x y ∧ evalC I c y) → ys.length ≤ n

def satAx {D : Type} (I : Interp D) : Axiom → Prop
  | .subClass c1 c2 => ∀ x, evalC I c1 x → evalC I c2 x
  | .equivClass c1 c2 => ∀ x, evalC I c1 x ↔ evalC I c2 x
  | .disjClass c1 c2 => ∀ x, ¬ (evalC I c1 x ∧ evalC I c2 x)
  | .subRole r1 r2 => ∀ x y, evalR I r1 x y → evalR I r2 x y
  | .roleChain r1 r2 rhs => ∀ x y z, evalR I r1 x y → evalR I r2 y z → evalR I rhs x z
  | .invRoles r1 r2 => ∀ x y, evalR I r1 x y ↔ evalR I r2 y x
  | .funcRole r => ∀ x y1 y2, evalR I r x y1 → evalR I r x y2 → y1 = y2
  | .symRole r => ∀ x y, evalR I r x y → evalR I r y x
  | .transRole r => ∀ x y z, evalR I r x y → evalR I r y z → evalR I r x z
  | .classAssert c i => evalC I c (I.indv i)
  | .roleAssert r i j => evalR I r (I.indv i) (I.indv j)

def Models {D : Type} (I : Interp D) (O : Ontology) : Prop :=
  ∀ ax ∈ O, satAx I ax

def Entails (O : Ontology) (ax : Axiom) : Prop :=
  ∀ (D : Type) (I : Interp D), Models I O → satAx I ax

def Consistent (O : Ontology) : Prop :=
  ∃ (D : Type) (I : Interp D), Models I O

/-! ### Executable Proved-Sound Finite Countermodel Checker -/

/-- A finite candidate model over domain `Fin (domSize + 1)` (always non-empty). -/
structure FinModel where
  domSize : Nat -- domain is `Fin (domSize + 1)`
  cls : Nat → Nat → Bool
  rol : Nat → Nat → Nat → Bool
  indv : Nat → Nat

def FinModel.toInterp (M : FinModel) : Interp (Fin (M.domSize + 1)) where
  nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  cls c x := M.cls c x.val = true
  rol r x y := M.rol r x.val y.val = true
  indv i := ⟨M.indv i % (M.domSize + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def domList (n : Nat) : List (Fin (n + 1)) :=
  List.finRange (n + 1)

theorem mem_domList {n : Nat} (x : Fin (n + 1)) : x ∈ domList n :=
  List.mem_finRange x

def evalRBool (M : FinModel) : RExpr → Fin (M.domSize + 1) → Fin (M.domSize + 1) → Bool
  | .pos r, x, y => M.rol r x.val y.val
  | .neg r, x, y => M.rol r y.val x.val

theorem evalRBool_iff (M : FinModel) (r : RExpr) (x y : Fin (M.domSize + 1)) :
    evalRBool M r x y = true ↔ evalR M.toInterp r x y := by
  cases r <;> rfl

def evalCBool (M : FinModel) : CExpr → Fin (M.domSize + 1) → Bool
  | .top, _ => true
  | .bot, _ => false
  | .named c, x => M.cls c x.val
  | .neg c, x => !evalCBool M c x
  | .inter c1 c2, x => evalCBool M c1 x && evalCBool M c2 x
  | .existsR r c, x => (domList M.domSize).any (fun y => evalRBool M r x y && evalCBool M c y)
  | .hasSelf r, x => evalRBool M r x x
  | .nominal i, x => x.val == M.indv i % (M.domSize + 1)
  | .minCard n r c, x =>
    let ys := (domList M.domSize).filter (fun y => evalRBool M r x y && evalCBool M c y)
    decide (ys.length ≥ n)
  | .maxCard n r c, x =>
    let ys := (domList M.domSize).filter (fun y => evalRBool M r x y && evalCBool M c y)
    decide (ys.length ≤ n)

private theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  exact List.nodup_finRange n

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := length_le_of_nodup_subset t (l2.erase a) hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem evalCBool_iff (M : FinModel) (c : CExpr) (x : Fin (M.domSize + 1)) :
    evalCBool M c x = true ↔ evalC M.toInterp c x := by
  induction c generalizing x with
  | top => simp [evalCBool, evalC]
  | bot => simp [evalCBool, evalC]
  | named c => rfl
  | neg c ih =>
    simp [evalCBool, evalC, ← ih]
  | inter c1 c2 ih1 ih2 =>
    simp [evalCBool, evalC, ih1, ih2]
  | existsR r c ih =>
    simp only [evalCBool, evalC, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨y, _, h1, h2⟩
      exact ⟨y, (evalRBool_iff M r x y).mp h1, (ih y).mp h2⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨y, mem_domList y, (evalRBool_iff M r x y).mpr h1, (ih y).mpr h2⟩
  | hasSelf r =>
    exact evalRBool_iff M r x x
  | nominal i =>
    simp only [evalCBool, evalC, FinModel.toInterp, beq_iff_eq]
    constructor
    · intro h; exact Fin.ext h
    · intro h; exact congrArg Fin.val h
  | minCard n r c ih =>
    simp only [evalCBool, evalC, decide_eq_true_eq]
    constructor
    · intro hlen
      refine ⟨(domList M.domSize).filter (fun y => evalRBool M r x y && evalCBool M c y),
        (nodup_finRange _).filter _, hlen, ?_⟩
      intro y hy
      rw [List.mem_filter] at hy
      simp only [Bool.and_eq_true] at hy
      exact ⟨(evalRBool_iff M r x y).mp hy.2.1, (ih y).mp hy.2.2⟩
    · rintro ⟨ys, hnd, hlen, hmem⟩
      have hsub : ∀ y ∈ ys,
          y ∈ (domList M.domSize).filter (fun y => evalRBool M r x y && evalCBool M c y) := by
        intro y hy
        rw [List.mem_filter]
        refine ⟨mem_domList y, ?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨(evalRBool_iff M r x y).mpr (hmem y hy).1, (ih y).mpr (hmem y hy).2⟩
      exact Nat.le_trans hlen (length_le_of_nodup_subset ys _ hnd hsub)
  | maxCard n r c ih =>
    simp only [evalCBool, evalC, decide_eq_true_eq]
    constructor
    · intro hlen ys hnd hmem
      have hsub : ∀ y ∈ ys,
          y ∈ (domList M.domSize).filter (fun y => evalRBool M r x y && evalCBool M c y) := by
        intro y hy
        rw [List.mem_filter]
        refine ⟨mem_domList y, ?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨(evalRBool_iff M r x y).mpr (hmem y hy).1, (ih y).mpr (hmem y hy).2⟩
      exact Nat.le_trans (length_le_of_nodup_subset ys _ hnd hsub) hlen
    · intro hall
      apply hall
      · exact (nodup_finRange _).filter _
      · intro y hy
        rw [List.mem_filter] at hy
        simp only [Bool.and_eq_true] at hy
        exact ⟨(evalRBool_iff M r x y).mp hy.2.1, (ih y).mp hy.2.2⟩

def satAxBool (M : FinModel) : Axiom → Bool
  | .subClass c1 c2 =>
    (domList M.domSize).all (fun x => !evalCBool M c1 x || evalCBool M c2 x)
  | .equivClass c1 c2 =>
    (domList M.domSize).all (fun x => evalCBool M c1 x == evalCBool M c2 x)
  | .disjClass c1 c2 =>
    (domList M.domSize).all (fun x => !(evalCBool M c1 x && evalCBool M c2 x))
  | .subRole r1 r2 =>
    (domList M.domSize).all (fun x =>
      (domList M.domSize).all (fun y => !evalRBool M r1 x y || evalRBool M r2 x y))
  | .roleChain r1 r2 rhs =>
    (domList M.domSize).all (fun x =>
      (domList M.domSize).all (fun y =>
        (domList M.domSize).all (fun z =>
          !(evalRBool M r1 x y && evalRBool M r2 y z) || evalRBool M rhs x z)))
  | .invRoles r1 r2 =>
    (domList M.domSize).all (fun x =>
      (domList M.domSize).all (fun y => evalRBool M r1 x y == evalRBool M r2 y x))
  | .funcRole r =>
    (domList M.domSize).all (fun x =>
      (domList M.domSize).all (fun y1 =>
        (domList M.domSize).all (fun y2 =>
          !(evalRBool M r x y1 && evalRBool M r x y2) || (y1 == y2))))
  | .symRole r =>
    (domList M.domSize).all (fun x =>
      (domList M.domSize).all (fun y => !evalRBool M r x y || evalRBool M r y x))
  | .transRole r =>
    (domList M.domSize).all (fun x =>
      (domList M.domSize).all (fun y =>
        (domList M.domSize).all (fun z =>
          !(evalRBool M r x y && evalRBool M r y z) || evalRBool M r x z)))
  | .classAssert c i =>
    evalCBool M c (M.toInterp.indv i)
  | .roleAssert r i j =>
    evalRBool M r (M.toInterp.indv i) (M.toInterp.indv j)

def checkFinModel (O : Ontology) (M : FinModel) : Bool :=
  O.all (satAxBool M)

theorem satAxBool_sound (M : FinModel) (ax : Axiom) (h : satAxBool M ax = true) :
    satAx M.toInterp ax := by
  cases ax with
  | subClass c1 c2 =>
    intro x hx
    have h1 := List.all_eq_true.mp h x (mem_domList x)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with h1 | h2
    · exact absurd ((evalCBool_iff M c1 x).mpr hx) (by simp [h1])
    · exact (evalCBool_iff M c2 x).mp h2
  | equivClass c1 c2 =>
    intro x
    have h1 := List.all_eq_true.mp h x (mem_domList x)
    simp only [beq_iff_eq] at h1
    rw [← evalCBool_iff M c1 x, ← evalCBool_iff M c2 x, h1]
  | disjClass c1 c2 =>
    intro x ⟨hx1, hx2⟩
    have h1 := List.all_eq_true.mp h x (mem_domList x)
    have b1 := (evalCBool_iff M c1 x).mpr hx1
    have b2 := (evalCBool_iff M c2 x).mpr hx2
    simp [b1, b2] at h1
  | subRole r1 r2 =>
    intro x y hxy
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (mem_domList x)) y (mem_domList y)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with h1 | h2
    · exact absurd ((evalRBool_iff M r1 x y).mpr hxy) (by simp [h1])
    · exact (evalRBool_iff M r2 x y).mp h2
  | roleChain r1 r2 rhs =>
    intro x y z hxy hyz
    have h1 := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h x (mem_domList x)) y (mem_domList y))
      z (mem_domList z)
    have b1 := (evalRBool_iff M r1 x y).mpr hxy
    have b2 := (evalRBool_iff M r2 y z).mpr hyz
    simp only [b1, b2, Bool.and_self, Bool.not_true, Bool.false_or] at h1
    exact (evalRBool_iff M rhs x z).mp h1
  | invRoles r1 r2 =>
    intro x y
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (mem_domList x)) y (mem_domList y)
    simp only [beq_iff_eq] at h1
    rw [← evalRBool_iff M r1 x y, ← evalRBool_iff M r2 y x, h1]
  | funcRole r =>
    intro x y1 y2 h1 h2
    have ha := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h x (mem_domList x)) y1 (mem_domList y1))
      y2 (mem_domList y2)
    have b1 := (evalRBool_iff M r x y1).mpr h1
    have b2 := (evalRBool_iff M r x y2).mpr h2
    simp only [b1, b2, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at ha
    exact ha
  | symRole r =>
    intro x y hxy
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (mem_domList x)) y (mem_domList y)
    have b1 := (evalRBool_iff M r x y).mpr hxy
    simp only [b1, Bool.not_true, Bool.false_or] at h1
    exact (evalRBool_iff M r y x).mp h1
  | transRole r =>
    intro x y z hxy hyz
    have h1 := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h x (mem_domList x)) y (mem_domList y))
      z (mem_domList z)
    have b1 := (evalRBool_iff M r x y).mpr hxy
    have b2 := (evalRBool_iff M r y z).mpr hyz
    simp only [b1, b2, Bool.and_self, Bool.not_true, Bool.false_or] at h1
    exact (evalRBool_iff M r x z).mp h1
  | classAssert c i =>
    exact (evalCBool_iff M c _).mp h
  | roleAssert r i j =>
    exact (evalRBool_iff M r _ _).mp h

/-- Soundness of the finite countermodel certification kernel:
    if `checkFinModel O M = true`, then `O` is consistent under OWL 2 direct semantics. -/
theorem checkFinModel_sound (O : Ontology) (M : FinModel)
    (h : checkFinModel O M = true) : Consistent O :=
  ⟨Fin (M.domSize + 1), M.toInterp, fun ax hax =>
    satAxBool_sound M ax (List.all_eq_true.mp h ax hax)⟩

/-- Soundness of non-entailment certification: if `checkFinModel O M = true`
    and `M` falsifies `A ⊑ B` at witness element `w`, then `¬ Entails O (A ⊑ B)`. -/
theorem checkNonEntail_sound (O : Ontology) (A B : CExpr) (M : FinModel)
    (w : Fin (M.domSize + 1))
    (hM : checkFinModel O M = true)
    (hA : evalCBool M A w = true)
    (hB : evalCBool M B w = false) :
    ¬ Entails O (.subClass A B) := by
  intro hEnt
  have hMod : Models M.toInterp O :=
    fun ax hax => satAxBool_sound M ax (List.all_eq_true.mp hM ax hax)
  have hwB := hEnt _ M.toInterp hMod w ((evalCBool_iff M A w).mp hA)
  have hb := (evalCBool_iff M B w).mpr hwB
  rw [hB] at hb; cases hb

/-! ### Machine-Certified Entailments & Minimality Countermodels for Flagship Cases -/

-- 1. Live EFO (Proposition 4):
-- Classes: 0=labyrinthitis, 1=internal_ear, 2=ear, 3=head, 4=head_neck_dis
-- Roles: 0=p (part_of), 1=r (disease_has_inflammation_site), 2=s (has_disease_location), 3=sbar
def axEFO1 : Axiom := .subClass (.named 0) (.existsR (.pos 1) (.named 1))
def axEFO2 : Axiom := .subClass (.named 1) (.existsR (.pos 0) (.named 2))
def axEFO3 : Axiom := .roleChain (.pos 1) (.pos 0) (.pos 1)
def axEFO4 : Axiom := .subClass (.named 2) (.existsR (.pos 0) (.named 3))
def axEFO5 : Axiom := .equivClass (.named 4) (.existsR (.pos 2) (.named 3))
def axEFO6 : Axiom := .subRole (.pos 1) (.pos 2)
def axEFO7 : Axiom := .invRoles (.pos 3) (.pos 2)

def J_EFO : Ontology := [axEFO1, axEFO2, axEFO3, axEFO4, axEFO5, axEFO6]
def O_EFO : Ontology := J_EFO ++ [axEFO7]

theorem cert_EFO_entails : Entails O_EFO (.subClass (.named 0) (.named 4)) := by
  intro D I hM x hx
  have h1 := hM axEFO1 (by simp [O_EFO, J_EFO])
  have h2 := hM axEFO2 (by simp [O_EFO, J_EFO])
  have h3 := hM axEFO3 (by simp [O_EFO, J_EFO])
  have h4 := hM axEFO4 (by simp [O_EFO, J_EFO])
  have h5 := hM axEFO5 (by simp [O_EFO, J_EFO])
  have h6 := hM axEFO6 (by simp [O_EFO, J_EFO])
  rcases h1 x hx with ⟨y1, hr1, hy1⟩
  rcases h2 y1 hy1 with ⟨y2, hp1, hy2⟩
  rcases h4 y2 hy2 with ⟨y3, hp2, hy3⟩
  have hr2 := h3 x y1 y2 hr1 hp1
  have hr3 := h3 x y2 y3 hr2 hp2
  have hs := h6 x y3 hr3
  exact (h5 x).mpr ⟨y3, hs, hy3⟩

-- Verified finite countermodels proving ALL 6 axioms of J_EFO are strictly necessary!
private def dropAt (O : Ontology) (k : Nat) : Ontology :=
  O.eraseIdx k

-- Drop axEFO1 (labyrinthitis ⊑ ∃r.internal_ear): 1-element model, 0 ∈ lab, empty roles
private def mEFO_drop1 : FinModel :=
  { domSize := 0, cls := fun c _ => c == 0, rol := fun _ _ _ => false, indv := fun _ => 0 }
theorem cert_EFO_min1 : ¬ Entails (dropAt J_EFO 0) (.subClass (.named 0) (.named 4)) :=
  checkNonEntail_sound _ _ _ mEFO_drop1 ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- Drop axEFO2 (internal_ear ⊑ ∃p.ear): 2-element model, 0∈lab, 1∈internal_ear, r(0,1), s(0,1)
private def mEFO_drop2 : FinModel :=
  { domSize := 1,
    cls := fun c x => (c == 0 && x == 0) || (c == 1 && x == 1),
    rol := fun r x y => (r == 1 || r == 2) && x == 0 && y == 1,
    indv := fun _ => 0 }
theorem cert_EFO_min2 : ¬ Entails (dropAt J_EFO 1) (.subClass (.named 0) (.named 4)) :=
  checkNonEntail_sound _ _ _ mEFO_drop2 ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- Drop axEFO3 (r ∘ p ⊑ r): 4-element chain 0-r->1-p->2-p->3, s=r, no head_neck_dis
private def mEFO_drop3 : FinModel :=
  { domSize := 3,
    cls := fun c x => c == x && c ≤ 3,
    rol := fun r x y =>
      ((r == 1 || r == 2) && x == 0 && y == 1) ||
      (r == 0 && ((x == 1 && y == 2) || (x == 2 && y == 3))),
    indv := fun _ => 0 }
theorem cert_EFO_min3 : ¬ Entails (dropAt J_EFO 2) (.subClass (.named 0) (.named 4)) :=
  checkNonEntail_sound _ _ _ mEFO_drop3 ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- Drop axEFO4 (ear ⊑ ∃p.head): 3-element chain 0-r->1-p->2, r(0,2), s(0,1), s(0,2), no head
private def mEFO_drop4 : FinModel :=
  { domSize := 2,
    cls := fun c x => c == x && c ≤ 2,
    rol := fun r x y =>
      ((r == 1 || r == 2) && x == 0 && (y == 1 || y == 2)) ||
      (r == 0 && x == 1 && y == 2),
    indv := fun _ => 0 }
theorem cert_EFO_min4 : ¬ Entails (dropAt J_EFO 3) (.subClass (.named 0) (.named 4)) :=
  checkNonEntail_sound _ _ _ mEFO_drop4 ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- Drop axEFO5 (head_neck_dis ≡ ∃s.head): 1-element total model with head_neck_dis = ∅
private def mEFO_drop5 : FinModel :=
  { domSize := 0, cls := fun c _ => c != 4, rol := fun _ _ _ => true, indv := fun _ => 0 }
theorem cert_EFO_min5 : ¬ Entails (dropAt J_EFO 4) (.subClass (.named 0) (.named 4)) :=
  checkNonEntail_sound _ _ _ mEFO_drop5 ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- Drop axEFO6 (r ⊑ s): 1-element model with r,p total, s empty, head_neck_dis empty
private def mEFO_drop6 : FinModel :=
  { domSize := 0, cls := fun c _ => c != 4, rol := fun r _ _ => r != 2, indv := fun _ => 0 }
theorem cert_EFO_min6 : ¬ Entails (dropAt J_EFO 5) (.subClass (.named 0) (.named 4)) :=
  checkNonEntail_sound _ _ _ mEFO_drop6 ⟨0, by decide⟩ (by decide) (by decide) (by decide)

-- 2. O_4 (HermiT / Openllet equivalent-role transitivity failure):
-- Classes: 0=A, 1=C, 2=D; Roles: 0=P, 1=Q, 2=R, 3=S
def O_4 : Ontology :=
  [ .subRole (.pos 2) (.pos 3),
    .subRole (.pos 3) (.pos 2),
    .transRole (.pos 3),
    .roleChain (.pos 0) (.pos 1) (.pos 2),
    .subClass (.named 0)
      (.existsR (.pos 0) (.existsR (.pos 1) (.existsR (.pos 0) (.existsR (.pos 1) (.named 1))))),
    .subClass (.existsR (.pos 2) (.named 1)) (.named 2) ]

theorem cert_O4_entails : Entails O_4 (.subClass (.named 0) (.named 2)) := by
  intro D I hM x hx
  have hRS := hM _ (by simp [O_4] : Axiom.subRole (.pos 2) (.pos 3) ∈ O_4)
  have hSR := hM _ (by simp [O_4] : Axiom.subRole (.pos 3) (.pos 2) ∈ O_4)
  have hTr := hM _ (by simp [O_4] : Axiom.transRole (.pos 3) ∈ O_4)
  have hCh := hM _ (by simp [O_4] : Axiom.roleChain (.pos 0) (.pos 1) (.pos 2) ∈ O_4)
  have hA  := hM _ (by simp [O_4] : Axiom.subClass (.named 0)
      (.existsR (.pos 0) (.existsR (.pos 1) (.existsR (.pos 0) (.existsR (.pos 1) (.named 1))))) ∈ O_4)
  have hD  := hM _ (by simp [O_4] : Axiom.subClass (.existsR (.pos 2) (.named 1)) (.named 2) ∈ O_4)
  rcases hA x hx with ⟨y1, hp1, y2, hq1, y3, hp2, y4, hq2, hc⟩
  have hS1 := hRS _ _ (hCh _ _ _ hp1 hq1)
  have hS2 := hRS _ _ (hCh _ _ _ hp2 hq2)
  exact hD x ⟨y4, hSR _ _ (hTr _ _ _ hS1 hS2), hc⟩

-- 3. O_1 (Konclude v0.7.0 Self + inverse-functional):
-- Classes: 0=B, 1=D; Role: 0=r
def O_1 : Ontology :=
  [ .funcRole (.neg 0),
    .subClass (.named 0) (.hasSelf (.pos 0)),
    .subClass (.named 1) (.existsR (.pos 0) (.named 0)) ]

theorem cert_O1_entails : Entails O_1 (.subClass (.named 1) (.named 0)) := by
  intro D I hM x hx
  have hf := hM _ (by simp [O_1] : Axiom.funcRole (.neg 0) ∈ O_1)
  have hs := hM _ (by simp [O_1] : Axiom.subClass (.named 0) (.hasSelf (.pos 0)) ∈ O_1)
  have hd := hM _ (by simp [O_1] : Axiom.subClass (.named 1) (.existsR (.pos 0) (.named 0)) ∈ O_1)
  rcases hd x hx with ⟨y, hxy, hyB⟩
  have hyy := hs y hyB
  have hxeq : x = y := hf y x y hxy hyy
  exact hxeq ▸ hyB

-- 4. O_2 (Konclude builds Self + functional chain):
-- Classes: 0=A, 1=C, 2=E; Role: 0=r
def O_2 : Ontology :=
  [ .funcRole (.pos 0),
    .subClass (.named 0) (.hasSelf (.pos 0)),
    .subClass (.named 1) (.existsR (.neg 0) (.named 0)),
    .subClass (.named 2) (.existsR (.neg 0) (.named 1)),
    .disjClass (.named 1) (.named 2) ]

theorem cert_O2_entails : Entails O_2 (.subClass (.named 2) .bot) := by
  intro D I hM x hxE
  have hf := hM _ (by simp [O_2] : Axiom.funcRole (.pos 0) ∈ O_2)
  have hA := hM _ (by simp [O_2] : Axiom.subClass (.named 0) (.hasSelf (.pos 0)) ∈ O_2)
  have hC := hM _ (by simp [O_2] : Axiom.subClass (.named 1) (.existsR (.neg 0) (.named 0)) ∈ O_2)
  have hE := hM _ (by simp [O_2] : Axiom.subClass (.named 2) (.existsR (.neg 0) (.named 1)) ∈ O_2)
  have hD := hM _ (by simp [O_2] : Axiom.disjClass (.named 1) (.named 2) ∈ O_2)
  rcases hE x hxE with ⟨y, hyx, hyC⟩
  rcases hC y hyC with ⟨z, hzy, hzA⟩
  have hzz := hA z hzA
  have hyz : y = z := hf z y z hzy hzz
  subst hyz
  have hxy : x = y := hf y x y hyx hzz
  subst hxy
  exact hD x ⟨hyC, hxE⟩

-- 5. O_3 (Konclude-dev equivalent-role functionality):
-- Classes: 0=A, 1=B, 2=C; Roles: 0=q, 1=r, 2=s
def O_3 : Ontology :=
  [ .subRole (.pos 0) (.pos 1),
    .subRole (.pos 1) (.pos 0),
    .funcRole (.pos 1),
    .subRole (.pos 2) (.pos 0),
    .subClass (.named 0) (.inter (.existsR (.pos 2) (.named 1)) (.existsR (.pos 2) (.named 2))),
    .disjClass (.named 1) (.named 2) ]

theorem cert_O3_entails : Entails O_3 (.subClass (.named 0) .bot) := by
  intro D I hM x hxA
  have hqr := hM _ (by simp [O_3] : Axiom.subRole (.pos 0) (.pos 1) ∈ O_3)
  have hfr := hM _ (by simp [O_3] : Axiom.funcRole (.pos 1) ∈ O_3)
  have hsq := hM _ (by simp [O_3] : Axiom.subRole (.pos 2) (.pos 0) ∈ O_3)
  have hA  := hM _ (by simp [O_3] : Axiom.subClass (.named 0)
      (.inter (.existsR (.pos 2) (.named 1)) (.existsR (.pos 2) (.named 2))) ∈ O_3)
  have hBC := hM _ (by simp [O_3] : Axiom.disjClass (.named 1) (.named 2) ∈ O_3)
  rcases hA x hxA with ⟨⟨y1, hs1, hB⟩, ⟨y2, hs2, hC⟩⟩
  have heq : y1 = y2 := hfr x y1 y2 (hqr _ _ (hsq _ _ hs1)) (hqr _ _ (hsq _ _ hs2))
  subst heq
  exact hBC y1 ⟨hB, hC⟩

-- 6. O_5 (Openllet inverse-functional + at-least):
-- Classes: 0=A, 1=B, 2=C, 3=G; Roles: 0=r, 1=s
def O_5 : Ontology :=
  [ .funcRole (.neg 0),
    .subRole (.pos 1) (.pos 0),
    .subClass (.named 1) (.minCard 3 (.pos 1) (.named 2)),
    .subClass (.named 2) (.inter (.existsR (.neg 0) (.named 0)) (.existsR (.neg 0) (.named 3))) ]

theorem cert_O5_entails : Entails O_5 (.subClass (.named 1) (.named 0)) := by
  intro D I hM x hxB
  have hf := hM _ (by simp [O_5] : Axiom.funcRole (.neg 0) ∈ O_5)
  have hsr := hM _ (by simp [O_5] : Axiom.subRole (.pos 1) (.pos 0) ∈ O_5)
  have hB := hM _ (by simp [O_5] : Axiom.subClass (.named 1) (.minCard 3 (.pos 1) (.named 2)) ∈ O_5)
  have hC := hM _ (by simp [O_5] : Axiom.subClass (.named 2)
      (.inter (.existsR (.neg 0) (.named 0)) (.existsR (.neg 0) (.named 3))) ∈ O_5)
  rcases hB x hxB with ⟨ys, _, hlen, hmem⟩
  cases ys with
  | nil => simp at hlen
  | cons y _ =>
    have ⟨hsy, hyC⟩ := hmem y (by simp)
    rcases (hC y hyC).1 with ⟨z, hzy, hzA⟩
    have hxz : x = z := hf y x z (hsr _ _ hsy) hzy
    exact hxz ▸ hzA

-- 7. O_7 (Sequoia functional + symmetric):
-- Classes: 0=D, 1=E; Roles: 0=r, 1=s
def O_7 : Ontology :=
  [ .funcRole (.pos 0),
    .symRole (.pos 0),
    .subRole (.pos 1) (.pos 0),
    .subClass (.named 0) (.existsR (.pos 1) (.named 1)),
    .subClass (.named 1) (.existsR (.pos 1) (.named 1)) ]

theorem cert_O7_entails : Entails O_7 (.subClass (.named 0) (.named 1)) := by
  intro D I hM x hxD
  have hf := hM _ (by simp [O_7] : Axiom.funcRole (.pos 0) ∈ O_7)
  have hsym := hM _ (by simp [O_7] : Axiom.symRole (.pos 0) ∈ O_7)
  have hsr := hM _ (by simp [O_7] : Axiom.subRole (.pos 1) (.pos 0) ∈ O_7)
  have hD := hM _ (by simp [O_7] : Axiom.subClass (.named 0) (.existsR (.pos 1) (.named 1)) ∈ O_7)
  have hE := hM _ (by simp [O_7] : Axiom.subClass (.named 1) (.existsR (.pos 1) (.named 1)) ∈ O_7)
  rcases hD x hxD with ⟨y, hsxy, hyE⟩
  rcases hE y hyE with ⟨z, hsyz, hzE⟩
  have hryx := hsym x y (hsr x y hsxy)
  have hryz := hsr y z hsyz
  have hxz : x = z := hf y x z hryx hryz
  exact hxz ▸ hzE

-- 8. O_8 (KM pre-release cached self-edge bug; Konclude v0.7.0 60s timeout):
-- Classes: 0=A, 1=C, 2=D; Role: 0=r; Individual: 0=a
def O_8 : Ontology :=
  [ .funcRole (.pos 0),
    .funcRole (.neg 0),
    .subClass (.named 0) (.existsR (.pos 0) (.nominal 0)),
    .subClass (.named 1) (.inter (.existsR (.neg 0) (.named 0)) (.existsR (.neg 0) (.named 2))),
    .roleAssert (.pos 0) 0 0 ]

theorem cert_O8_entails : Entails O_8 (.subClass (.named 1) (.inter (.named 0) (.named 2))) := by
  intro D I hM x hxC
  have hf  := hM _ (by simp [O_8] : Axiom.funcRole (.pos 0) ∈ O_8)
  have hfi := hM _ (by simp [O_8] : Axiom.funcRole (.neg 0) ∈ O_8)
  have hA  := hM _ (by simp [O_8] : Axiom.subClass (.named 0) (.existsR (.pos 0) (.nominal 0)) ∈ O_8)
  have hC  := hM _ (by simp [O_8] : Axiom.subClass (.named 1)
      (.inter (.existsR (.neg 0) (.named 0)) (.existsR (.neg 0) (.named 2))) ∈ O_8)
  have hra := hM _ (by simp [O_8] : Axiom.roleAssert (.pos 0) 0 0 ∈ O_8)
  rcases hC x hxC with ⟨⟨y, hryx, hyA⟩, ⟨z, hrzx, hzD⟩⟩
  rcases hA y hyA with ⟨w, hryw, rfl⟩
  have hya : y = I.indv 0 := hfi (I.indv 0) y (I.indv 0) hryw hra
  subst hya
  have hxa : x = I.indv 0 := hf (I.indv 0) x (I.indv 0) hryx hra
  subst hxa
  have hza : z = I.indv 0 := hfi (I.indv 0) z (I.indv 0) hrzx hra
  subst hza
  exact ⟨hyA, hzD⟩

-- 9. Finite consistency certificates for both blocking-loop ontologies O_blk & O_abx (Prop. 3)!
-- O_blk = {C ⊑ ≥2 R.C, C ⊑ ∃Q.C, Q ⊑ R} + C(a) (Class 0=C; Roles 0=R, 1=Q)
def O_blk : Ontology :=
  [ .classAssert (.named 0) 0,
    .subClass (.named 0) (.minCard 2 (.pos 0) (.named 0)),
    .subClass (.named 0) (.existsR (.pos 1) (.named 0)),
    .subRole (.pos 1) (.pos 0) ]

private def mOblk : FinModel :=
  { domSize := 1, cls := fun _ _ => true, rol := fun _ _ _ => true, indv := fun _ => 0 }

theorem cert_Oblk_consistent : Consistent O_blk :=
  checkFinModel_sound O_blk mOblk (by decide)

-- O_abx = {C(a), C ⊑ F, C ⊑ ∃R.C, C ⊑ ∃R⁻.G, C ⊑ ≤1 R⁻.F, G ⊑ F}
-- Classes: 0=C, 1=F, 2=G; Role: 0=R
def O_abx : Ontology :=
  [ .classAssert (.named 0) 0,
    .subClass (.named 0) (.named 1),
    .subClass (.named 0) (.existsR (.pos 0) (.named 0)),
    .subClass (.named 0) (.existsR (.neg 0) (.named 2)),
    .subClass (.named 0) (.maxCard 1 (.neg 0) (.named 1)),
    .subClass (.named 2) (.named 1) ]

private def mOabx : FinModel :=
  { domSize := 0, cls := fun _ _ => true, rol := fun _ _ _ => true, indv := fun _ => 0 }

theorem cert_Oabx_consistent : Consistent O_abx :=
  checkFinModel_sound O_abx mOabx (by decide)

end Owl2Verify.Certify
