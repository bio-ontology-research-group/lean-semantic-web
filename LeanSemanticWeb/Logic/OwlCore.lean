/-!
  LeanSemanticWeb.Certify
  Reasoner-independent direct model-theoretic semantics for a SROIQ core in Lean 4
  (concepts, roles, inverses, chains, Self, nominals, functionality, inverse
  functionality, symmetry, transitivity, cardinalities, ABoxes), with an executable
  finite countermodel checker `checkFinModel` and its soundness proof
  (`checkFinModel_sound`, `checkNonEntail_sound`). Used by the OWL 2 Direct Semantics
  and SPARQL entailment translations.
-/

namespace LeanSemanticWeb.Certify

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

end LeanSemanticWeb.Certify
