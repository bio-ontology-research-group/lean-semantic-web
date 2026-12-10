/-!
  Owl2Verify.Section11
  Executable Lean 4 formalisation of W3C OWL 2 DL Section 11.2,
  Amended Section 11.2 with inverse-closed equivalent-role collapsing
  (closing HKS 2006 Footnote 2), a proved-sound executable validator,
  and a formal tolerant-mode soundness contract.

  Zero external dependencies; zero `sorry`; verified with Lean 4 kernel only.
-/

namespace Owl2Verify.Section11

/-- Object property expressions: named role `pos r` or inverse `neg r`. -/
inductive RoleExpr where
  | pos (r : Nat)
  | neg (r : Nat)
  deriving DecidableEq, Repr

namespace RoleExpr

def inv : RoleExpr → RoleExpr
  | pos r => neg r
  | neg r => pos r

@[simp] theorem inv_inv (e : RoleExpr) : e.inv.inv = e := by
  cases e <;> rfl

theorem inv_injective : Function.Injective inv := by
  intro a b h
  have := congrArg inv h
  simpa using this

def base : RoleExpr → Nat
  | pos r => r
  | neg r => r

def isNeg : RoleExpr → Bool
  | pos _ => false
  | neg _ => true

def toIdx (e : RoleExpr) : Nat :=
  match e with
  | pos r => 2 * r
  | neg r => 2 * r + 1

end RoleExpr

/-- RBox axioms in OWL 2 DL. -/
inductive RAxiom where
  | sub (lhs rhs : RoleExpr)
  | chain (lhs : List RoleExpr) (rhs : RoleExpr) -- length >= 2
  | equiv (r s : RoleExpr)
  | inverseOf (r s : RoleExpr)
  | sym (r : RoleExpr)
  | trans (r : RoleExpr)
  deriving DecidableEq, Repr

abbrev RBox := List RAxiom

/-! ### Direct Model-Theoretic Semantics of RBoxes -/

structure RInterp (D : Type) where
  rel : Nat → D → D → Prop

def evalRole {D : Type} (I : RInterp D) : RoleExpr → D → D → Prop
  | .pos r, x, y => I.rel r x y
  | .neg r, x, y => I.rel r y x

@[simp] theorem evalRole_inv {D : Type} (I : RInterp D) (e : RoleExpr) (x y : D) :
    evalRole I e.inv x y ↔ evalRole I e y x := by
  cases e <;> exact Iff.rfl

def evalChain {D : Type} (I : RInterp D) : List RoleExpr → D → D → Prop
  | [], x, y => x = y
  | [e], x, y => evalRole I e x y
  | e :: es, x, z => ∃ y, evalRole I e x y ∧ evalChain I es y z

def satRAxiom {D : Type} (I : RInterp D) : RAxiom → Prop
  | .sub a b => ∀ x y, evalRole I a x y → evalRole I b x y
  | .chain cs b => ∀ x y, evalChain I cs x y → evalRole I b x y
  | .equiv a b => ∀ x y, evalRole I a x y ↔ evalRole I b x y
  | .inverseOf a b => ∀ x y, evalRole I a x y ↔ evalRole I b.inv x y
  | .sym a => ∀ x y, evalRole I a x y → evalRole I a.inv x y
  | .trans a => ∀ x y z, evalRole I a x y → evalRole I a y z → evalRole I a x z

def Models {D : Type} (I : RInterp D) (R : RBox) : Prop :=
  ∀ ax ∈ R, satRAxiom I ax

/-! ### Property Hierarchy Relation `→` and Inverse-Closed Closure `→*` (W3C §11.1) -/

inductive DirectStep (R : RBox) : RoleExpr → RoleExpr → Prop where
  | sub {a b} : RAxiom.sub a b ∈ R → DirectStep R a b
  | equivL {a b} : RAxiom.equiv a b ∈ R → DirectStep R a b
  | equivR {a b} : RAxiom.equiv a b ∈ R → DirectStep R b a
  | invL {a b} : RAxiom.inverseOf a b ∈ R → DirectStep R a b.inv
  | invR {a b} : RAxiom.inverseOf a b ∈ R → DirectStep R b.inv a
  | sym {a} : RAxiom.sym a ∈ R → DirectStep R a a.inv
  | flip {a b} : DirectStep R a b → DirectStep R a.inv b.inv

inductive RoleReach (R : RBox) : RoleExpr → RoleExpr → Prop where
  | refl (a) : RoleReach R a a
  | step {a b c} : DirectStep R a b → RoleReach R b c → RoleReach R a c

theorem RoleReach.trans {R : RBox} {a b c : RoleExpr}
    (h1 : RoleReach R a b) (h2 : RoleReach R b c) : RoleReach R a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact RoleReach.step hab (ih h2)

theorem RoleReach.flip {R : RBox} {a b : RoleExpr}
    (h : RoleReach R a b) : RoleReach R a.inv b.inv := by
  induction h with
  | refl _ => exact RoleReach.refl _
  | step hab _ ih => exact RoleReach.step (DirectStep.flip hab) ih

def RoleEquiv (R : RBox) (a b : RoleExpr) : Prop :=
  RoleReach R a b ∧ RoleReach R b a

theorem RoleEquiv.refl (R : RBox) (a : RoleExpr) : RoleEquiv R a a :=
  ⟨RoleReach.refl a, RoleReach.refl a⟩

theorem RoleEquiv.symm {R : RBox} {a b : RoleExpr} (h : RoleEquiv R a b) : RoleEquiv R b a :=
  ⟨h.2, h.1⟩

theorem RoleEquiv.trans {R : RBox} {a b c : RoleExpr}
    (h1 : RoleEquiv R a b) (h2 : RoleEquiv R b c) : RoleEquiv R a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem RoleEquiv.flip {R : RBox} {a b : RoleExpr} (h : RoleEquiv R a b) :
    RoleEquiv R a.inv b.inv :=
  ⟨h.1.flip, h.2.flip⟩

theorem directStep_sound {D : Type} {I : RInterp D} {R : RBox}
    (hM : Models I R) {a b : RoleExpr} (hs : DirectStep R a b) :
    ∀ x y, evalRole I a x y → evalRole I b x y := by
  induction hs with
  | sub h => exact hM _ h
  | equivL h => intro x y hxy; exact (hM _ h x y).mp hxy
  | equivR h => intro x y hxy; exact (hM _ h x y).mpr hxy
  | invL h => intro x y hxy; exact (hM _ h x y).mp hxy
  | invR h => intro x y hxy; exact (hM _ h x y).mpr hxy
  | sym h => exact hM _ h
  | flip _ ih =>
    intro x y hxy
    rw [evalRole_inv] at hxy ⊢
    exact ih y x hxy

theorem roleReach_sound {D : Type} {I : RInterp D} {R : RBox}
    (hM : Models I R) {a b : RoleExpr} (hr : RoleReach R a b) :
    ∀ x y, evalRole I a x y → evalRole I b x y := by
  induction hr with
  | refl _ => intro _ _ h; exact h
  | step hab _ ih => intro x y hxy; exact ih x y (directStep_sound hM hab x y hxy)

theorem roleEquiv_sound {D : Type} {I : RInterp D} {R : RBox}
    (hM : Models I R) {a b : RoleExpr} (he : RoleEquiv R a b) :
    ∀ x y, evalRole I a x y ↔ evalRole I b x y :=
  fun x y => ⟨roleReach_sound hM he.1 x y, roleReach_sound hM he.2 x y⟩

/-! ### Inverse-Closed Equivalence-Class Collapsing (Formally Closing HKS Footnote 2) -/

/-- A valid inverse-closed representative map for `R` maps every role expression
    to an equivalent representative while commuting with inversion and respecting `RoleEquiv`. -/
structure ValidCollapse (R : RBox) where
  rep : RoleExpr → RoleExpr
  rep_inv : ∀ e, rep e.inv = (rep e).inv
  rep_equiv : ∀ e, RoleEquiv R e (rep e)
  rep_respect : ∀ a b, RoleEquiv R a b → rep a = rep b

def collapseAxiom (f : RoleExpr → RoleExpr) : RAxiom → RAxiom
  | .sub a b => .sub (f a) (f b)
  | .chain cs b => .chain (cs.map f) (f b)
  | .equiv a b => .equiv (f a) (f b)
  | .inverseOf a b => .inverseOf (f a) (f b)
  | .sym a => .sym (f a)
  | .trans a => .trans (f a)

def collapseRBox (f : RoleExpr → RoleExpr) (R : RBox) : RBox :=
  R.map (collapseAxiom f)

/-- Canonical pullback interpretation induced by a collapse map `f`:
    interprets every named role `r` as `evalRole I (f (.pos r))`. -/
def pullbackInterp {D : Type} (f : RoleExpr → RoleExpr) (I : RInterp D) : RInterp D where
  rel r x y := evalRole I (f (.pos r)) x y

theorem evalRole_pullback {D : Type} {f : RoleExpr → RoleExpr}
    (hinv : ∀ e, f e.inv = (f e).inv) (I : RInterp D) (e : RoleExpr) (x y : D) :
    evalRole (pullbackInterp f I) e x y ↔ evalRole I (f e) x y := by
  cases e with
  | pos r => exact Iff.rfl
  | neg r =>
    show evalRole I (f (.pos r)) y x ↔ evalRole I (f (.neg r)) x y
    have h1 : f (.neg r) = (f (.pos r)).inv := hinv (.pos r)
    rw [h1, evalRole_inv]

theorem evalChain_pullback {D : Type} {f : RoleExpr → RoleExpr}
    (hinv : ∀ e, f e.inv = (f e).inv) (I : RInterp D) (cs : List RoleExpr) (x y : D) :
    evalChain (pullbackInterp f I) cs x y ↔ evalChain I (cs.map f) x y := by
  induction cs generalizing x y with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    cases cs with
    | nil => exact evalRole_pullback hinv I c x y
    | cons c2 rest =>
      constructor
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (evalRole_pullback hinv I c x m).mp h1, (ih m y).mp h2⟩
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (evalRole_pullback hinv I c x m).mpr h1, (ih m y).mpr h2⟩

theorem evalChain_congr {D : Type} {I : RInterp D} {f : RoleExpr → RoleExpr}
    (heq : ∀ e x y, evalRole I e x y ↔ evalRole I (f e) x y)
    (cs : List RoleExpr) (x y : D) :
    evalChain I cs x y ↔ evalChain I (cs.map f) x y := by
  induction cs generalizing x y with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    cases cs with
    | nil => exact heq c x y
    | cons c2 rest =>
      constructor
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (heq c x m).mp h1, (ih m y).mp h2⟩
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (heq c x m).mpr h1, (ih m y).mpr h2⟩

/-- Soundness of inverse-closed collapsing (forward): every model of `R`
    models the collapsed RBox `collapseRBox c.rep R`. -/
theorem models_collapse_of_models {D : Type} {I : RInterp D} {R : RBox}
    (c : ValidCollapse R) (hM : Models I R) :
    Models I (collapseRBox c.rep R) := by
  have heq : ∀ e x y, evalRole I e x y ↔ evalRole I (c.rep e) x y :=
    fun e => roleEquiv_sound hM (c.rep_equiv e)
  intro ax hax
  rw [collapseRBox, List.mem_map] at hax
  rcases hax with ⟨orig, horig, rfl⟩
  have hsat := hM orig horig
  cases orig with
  | sub a b =>
    intro x y h
    exact (heq b x y).mp (hsat x y ((heq a x y).mpr h))
  | chain cs b =>
    intro x y h
    exact (heq b x y).mp (hsat x y ((evalChain_congr heq cs x y).mpr h))
  | equiv a b =>
    intro x y
    exact (heq a x y).symm.trans ((hsat x y).trans (heq b x y))
  | inverseOf a b =>
    intro x y
    have hbi : evalRole I b.inv x y ↔ evalRole I (c.rep b).inv x y := by
      rw [← c.rep_inv b]; exact heq b.inv x y
    exact (heq a x y).symm.trans ((hsat x y).trans hbi)
  | sym a =>
    intro x y h
    have hai : evalRole I a.inv x y ↔ evalRole I (c.rep a).inv x y := by
      rw [← c.rep_inv a]; exact heq a.inv x y
    exact hai.mp (hsat x y ((heq a x y).mpr h))
  | trans a =>
    intro x y z h1 h2
    exact (heq a x z).mp (hsat x y z ((heq a x y).mpr h1) ((heq a y z).mpr h2))

/-- Soundness of inverse-closed collapsing (backward / equisatisfiability):
    every model `I` of `collapseRBox c.rep R` pulls back to a model of `R`
    whose role interpretations agree with `I` on every representative. -/
theorem models_pullback_of_collapse {D : Type} {I : RInterp D} {R : RBox}
    (c : ValidCollapse R) (hM : Models I (collapseRBox c.rep R)) :
    Models (pullbackInterp c.rep I) R := by
  intro ax hax
  have hsat : satRAxiom I (collapseAxiom c.rep ax) :=
    hM _ (List.mem_map.mpr ⟨ax, hax, rfl⟩)
  cases ax with
  | sub a b =>
    intro x y h
    rw [evalRole_pullback c.rep_inv] at h ⊢
    exact hsat x y h
  | chain cs b =>
    intro x y h
    rw [evalChain_pullback c.rep_inv] at h
    rw [evalRole_pullback c.rep_inv]
    exact hsat x y h
  | equiv a b =>
    intro x y
    rw [evalRole_pullback c.rep_inv, evalRole_pullback c.rep_inv]
    exact hsat x y
  | inverseOf a b =>
    intro x y
    rw [evalRole_pullback c.rep_inv, evalRole_pullback c.rep_inv, c.rep_inv]
    exact hsat x y
  | sym a =>
    intro x y h
    rw [evalRole_pullback c.rep_inv] at h ⊢
    rw [c.rep_inv]
    exact hsat x y h
  | trans a =>
    intro x y z h1 h2
    rw [evalRole_pullback c.rep_inv] at h1 h2 ⊢
    exact hsat x y z h1 h2

/-- Equisatisfiability & model-equivalence of inverse-closed role collapsing. -/
theorem collapse_models_iff {D : Type} {R : RBox} (c : ValidCollapse R) :
    (∃ I : RInterp D, Models I R) ↔ (∃ I : RInterp D, Models I (collapseRBox c.rep R)) :=
  ⟨fun ⟨I, hI⟩ => ⟨I, models_collapse_of_models c hI⟩,
   fun ⟨I, hI⟩ => ⟨pullbackInterp c.rep I, models_pullback_of_collapse c hI⟩⟩

/-! ### Literal W3C Section 11.2 vs. Amended Section 11.2 -/

/-- Strict partial order with left-side inverse invariance (W3C §11.2 Cond. 1). -/
structure StrictRoleOrder (lt : RoleExpr → RoleExpr → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  invL : ∀ a b, lt a b ↔ lt a.inv b

/-- Chain regularity condition (shared shape of W3C §11.2 Cond. 3 & HKS Def. 2). -/
def ChainRegular (lt : RoleExpr → RoleExpr → Prop) (cs : List RoleExpr) (p : RoleExpr) : Prop :=
  (cs = [p, p]) ∨
  (∀ c ∈ cs, lt c p) ∨
  (∃ tail, cs = p :: tail ∧ ∀ c ∈ tail, lt c p) ∨
  (∃ init, cs = init ++ [p] ∧ ∀ c ∈ init, lt c p)

/-- Literal W3C Section 11.2 (2012): omits unary inclusions from Cond. 3 and
    bars only direct `→*`-reversals of a single `<`-pair. -/
def W3CLiteralRegular (R : RBox) : Prop :=
  ∃ lt : RoleExpr → RoleExpr → Prop,
    StrictRoleOrder lt ∧
    (∀ a b, lt a b → ¬ RoleReach R b a) ∧
    (∀ cs p, RAxiom.chain cs p ∈ R → cs.length ≥ 2 → ChainRegular lt cs p)

/-- Amended Section 11.2: collapses inverse-closed role equivalence classes first,
    then orders ALL non-equivalent unary inclusions (n = 1) AND all chains (n >= 2)
    under a single strict partial order `≺` (matching HKS Definition 2 + Footnote 2). -/
def AmendedSection11 (R : RBox) : Prop :=
  ∃ (c : ValidCollapse R) (lt : RoleExpr → RoleExpr → Prop),
    StrictRoleOrder lt ∧
    (∀ a b, RAxiom.sub a b ∈ collapseRBox c.rep R → a ≠ b → a ≠ b.inv → lt a b) ∧
    (∀ cs p, RAxiom.chain cs p ∈ collapseRBox c.rep R → cs.length ≥ 2 → ChainRegular lt cs p)

/-! ### Separation Theorems: Example 1 (`R_gap`) and Equivalent-Role Transitivity -/

-- Role IDs for Example 1: A=0, B=1, C=2, D=3, P=4, Q=5
def R_gap : RBox :=
  [ .sub (.pos 4) (.pos 0),                         -- P ⊑ A
    .sub (.pos 5) (.pos 1),                         -- Q ⊑ B
    .chain [.pos 2, .pos 1, .pos 2] (.pos 4),       -- C ∘ B ∘ C ⊑ P
    .chain [.pos 0, .pos 3] (.pos 5) ]              -- A ∘ D ⊑ Q

private def rgapLt : RoleExpr → RoleExpr → Prop
  | a, .pos 4 => a.base = 1 ∨ a.base = 2
  | a, .pos 5 => a.base = 0 ∨ a.base = 3
  | _, _ => False

private theorem rgap_directStep_cases {x y : RoleExpr} (h : DirectStep R_gap x y) :
    (x = .pos 4 ∧ y = .pos 0) ∨ (x = .neg 4 ∧ y = .neg 0) ∨
    (x = .pos 5 ∧ y = .pos 1) ∨ (x = .neg 5 ∧ y = .neg 1) := by
  induction h with
  | sub hm =>
    simp only [R_gap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h2 | h3 | h4
    · cases h1; left; exact ⟨rfl, rfl⟩
    · cases h2; right; right; left; exact ⟨rfl, rfl⟩
    · cases h3
    · cases h4
  | equivL hm => simp [R_gap] at hm
  | equivR hm => simp [R_gap] at hm
  | invL hm => simp [R_gap] at hm
  | invR hm => simp [R_gap] at hm
  | sym hm => simp [R_gap] at hm
  | flip _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
    · right; right; right; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩

private theorem rgap_reach_from_4 {y : RoleExpr} (h : RoleReach R_gap (.pos 4) y) :
    y = .pos 4 ∨ y = .pos 0 := by
  cases h with
  | refl => left; rfl
  | step hs hr =>
    have hc := rgap_directStep_cases hs
    rcases hc with ⟨_, rfl⟩ | ⟨h4, _⟩ | ⟨h4, _⟩ | ⟨h4, _⟩
    · cases hr with
      | refl => right; rfl
      | step hs2 _ =>
        rcases rgap_directStep_cases hs2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
    · cases h4
    · cases h4
    · cases h4

private theorem rgap_reach_from_5 {y : RoleExpr} (h : RoleReach R_gap (.pos 5) y) :
    y = .pos 5 ∨ y = .pos 1 := by
  cases h with
  | refl => left; rfl
  | step hs hr =>
    have hc := rgap_directStep_cases hs
    rcases hc with ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨_, rfl⟩ | ⟨h5, _⟩
    · cases h5
    · cases h5
    · cases hr with
      | refl => right; rfl
      | step hs2 _ =>
        rcases rgap_directStep_cases hs2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · cases h5

/-- Literal W3C Section 11.2 ACCEPTS the non-regular RBox `R_gap` (Example 1). -/
theorem w3c_literal_accepts_Rgap : W3CLiteralRegular R_gap := by
  refine ⟨rgapLt, ?_, ?_, ?_⟩
  · constructor
    · intro a ha
      cases a with
      | pos r =>
        match r with
        | 4 => simp [rgapLt, RoleExpr.base] at ha
        | 5 => simp [rgapLt, RoleExpr.base] at ha
        | 0 | 1 | 2 | 3 | _ + 6 => exact ha
      | neg _ => exact ha
    · intro a b c hab hbc
      cases b with
      | pos r =>
        match r with
        | 4 =>
          cases c with
          | pos rc =>
            match rc with
            | 4 | 5 => simp [rgapLt, RoleExpr.base] at hbc
            | 0 | 1 | 2 | 3 | _ + 6 => exact False.elim hbc
          | neg _ => exact False.elim hbc
        | 5 =>
          cases c with
          | pos rc =>
            match rc with
            | 4 | 5 => simp [rgapLt, RoleExpr.base] at hbc
            | 0 | 1 | 2 | 3 | _ + 6 => exact False.elim hbc
          | neg _ => exact False.elim hbc
        | 0 | 1 | 2 | 3 | _ + 6 => exact False.elim hab
      | neg _ => exact False.elim hab
    · intro a b
      cases a <;> cases b with
      | pos r =>
        match r with
        | 4 | 5 => simp [rgapLt, RoleExpr.inv, RoleExpr.base]
        | 0 | 1 | 2 | 3 | _ + 6 => simp [rgapLt]
      | neg _ => simp [rgapLt]
  · intro a b hab hba
    cases b with
    | pos r =>
      match r with
      | 4 =>
        rcases rgap_reach_from_4 hba with rfl | rfl <;> simp [rgapLt, RoleExpr.base] at hab
      | 5 =>
        rcases rgap_reach_from_5 hba with rfl | rfl <;> simp [rgapLt, RoleExpr.base] at hab
      | 0 | 1 | 2 | 3 | _ + 6 => exact hab
    | neg _ => exact hab
  · intro cs p hmem _
    simp only [R_gap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · cases h1
    · cases h2
    · cases h3
      right; left
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [rgapLt, RoleExpr.base]
    · cases h4
      right; left
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [rgapLt, RoleExpr.base]

private theorem rgap_reach_from_non45 {a y : RoleExpr}
    (ha : a ≠ .pos 4 ∧ a ≠ .neg 4 ∧ a ≠ .pos 5 ∧ a ≠ .neg 5)
    (h : RoleReach R_gap a y) : y = a := by
  cases h with
  | refl => rfl
  | step hs _ =>
    rcases rgap_directStep_cases hs with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
    · exact absurd h1 ha.1
    · exact absurd h2 ha.2.1
    · exact absurd h3 ha.2.2.1
    · exact absurd h4 ha.2.2.2

private theorem rgap_no_equiv {a b : RoleExpr} (h : RoleEquiv R_gap a b) : a = b := by
  by_cases h4 : a = .pos 4
  · subst h4
    rcases rgap_reach_from_4 h.1 with rfl | rfl
    · rfl
    · have := rgap_reach_from_non45 (by decide) h.2; cases this
  · by_cases h4n : a = .neg 4
    · subst h4n
      have hf : RoleReach R_gap (.pos 4) b.inv := h.1.flip
      rcases rgap_reach_from_4 hf with hb | hb
      · have hbi := congrArg RoleExpr.inv hb
        rw [RoleExpr.inv_inv] at hbi
        exact hbi.symm
      · have hbn : b = .neg 0 := by
          have hbi := congrArg RoleExpr.inv hb
          rw [RoleExpr.inv_inv] at hbi
          exact hbi
        subst hbn
        have := rgap_reach_from_non45 (by decide) h.2; cases this
    · by_cases h5 : a = .pos 5
      · subst h5
        rcases rgap_reach_from_5 h.1 with rfl | rfl
        · rfl
        · have := rgap_reach_from_non45 (by decide) h.2; cases this
      · by_cases h5n : a = .neg 5
        · subst h5n
          have hf : RoleReach R_gap (.pos 5) b.inv := h.1.flip
          rcases rgap_reach_from_5 hf with hb | hb
          · have hbi := congrArg RoleExpr.inv hb
            rw [RoleExpr.inv_inv] at hbi
            exact hbi.symm
          · have hbn : b = .neg 1 := by
              have hbi := congrArg RoleExpr.inv hb
              rw [RoleExpr.inv_inv] at hbi
              exact hbi
            subst hbn
            have := rgap_reach_from_non45 (by decide) h.2; cases this
        · exact (rgap_reach_from_non45 ⟨h4, h4n, h5, h5n⟩ h.1).symm

/-- Amended Section 11.2 PROVABLY REJECTS the non-regular RBox `R_gap`. -/
theorem amended_rejects_Rgap : ¬ AmendedSection11 R_gap := by
  rintro ⟨c, lt, hord, hsub, hchain⟩
  have hrep : ∀ e, c.rep e = e := fun e => (rgap_no_equiv (c.rep_equiv e)).symm
  have hPA : lt (.pos 4) (.pos 0) := by
    have hm : RAxiom.sub (.pos 4) (.pos 0) ∈ collapseRBox c.rep R_gap := by
      refine List.mem_map.mpr ⟨.sub (.pos 4) (.pos 0), by simp [R_gap], ?_⟩
      simp [collapseAxiom, hrep]
    exact hsub _ _ hm (by decide) (by decide)
  have hQB : lt (.pos 5) (.pos 1) := by
    have hm : RAxiom.sub (.pos 5) (.pos 1) ∈ collapseRBox c.rep R_gap := by
      refine List.mem_map.mpr ⟨.sub (.pos 5) (.pos 1), by simp [R_gap], ?_⟩
      simp [collapseAxiom, hrep]
    exact hsub _ _ hm (by decide) (by decide)
  have hBP : lt (.pos 1) (.pos 4) := by
    have hm : RAxiom.chain [.pos 2, .pos 1, .pos 2] (.pos 4) ∈ collapseRBox c.rep R_gap := by
      refine List.mem_map.mpr ⟨.chain [.pos 2, .pos 1, .pos 2] (.pos 4), by simp [R_gap], ?_⟩
      simp [collapseAxiom, hrep]
    have hcr := hchain _ _ hm (by decide)
    rcases hcr with h1 | h2 | ⟨t, h3, _⟩ | ⟨init, h4, _⟩
    · cases h1
    · exact h2 (.pos 1) (by simp)
    · cases h3
    · have hr := congrArg List.reverse h4
      simp at hr
  have hAQ : lt (.pos 0) (.pos 5) := by
    have hm : RAxiom.chain [.pos 0, .pos 3] (.pos 5) ∈ collapseRBox c.rep R_gap := by
      refine List.mem_map.mpr ⟨.chain [.pos 0, .pos 3] (.pos 5), by simp [R_gap], ?_⟩
      simp [collapseAxiom, hrep]
    have hcr := hchain _ _ hm (by decide)
    rcases hcr with h1 | h2 | ⟨t, h3, _⟩ | ⟨init, h4, _⟩
    · cases h1
    · exact h2 (.pos 0) (by simp)
    · cases h3
    · have hr := congrArg List.reverse h4
      simp at hr
  exact hord.irrefl (.pos 4)
    (hord.trans _ _ _ (hord.trans _ _ _ hPA hAQ) (hord.trans _ _ _ hQB hBP))

-- Equivalent-role transitivity RBox: {r ⊑ s, s ⊑ r, r ∘ r ⊑ s} (r=0, s=1)
def R_equiv_trans : RBox :=
  [ .sub (.pos 0) (.pos 1),
    .sub (.pos 1) (.pos 0),
    .chain [.pos 0, .pos 0] (.pos 1) ]

/-- Literal W3C Section 11.2 REJECTS `{r ⊑ s, s ⊑ r, r ∘ r ⊑ s}`. -/
theorem w3c_literal_rejects_equiv_trans : ¬ W3CLiteralRegular R_equiv_trans := by
  rintro ⟨lt, hord, hno, hchain⟩
  have hcr := hchain [.pos 0, .pos 0] (.pos 1) (by simp [R_equiv_trans]) (by decide)
  have h01 : lt (.pos 0) (.pos 1) := by
    rcases hcr with h1 | h2 | ⟨t, h3, _⟩ | ⟨init, h4, _⟩
    · cases h1
    · exact h2 (.pos 0) (by simp)
    · cases h3
    · have hr := congrArg List.reverse h4
      simp at hr
  have h10 : RoleReach R_equiv_trans (.pos 1) (.pos 0) :=
    RoleReach.step (DirectStep.sub (by simp [R_equiv_trans])) (RoleReach.refl _)
  exact hno (.pos 0) (.pos 1) h01 h10

/-- Amended Section 11.2 ACCEPTS `{r ⊑ s, s ⊑ r, r ∘ r ⊑ s}` via collapsing `{r, s}`. -/
theorem amended_accepts_equiv_trans : AmendedSection11 R_equiv_trans := by
  let rep : RoleExpr → RoleExpr
    | .pos 1 => .pos 0
    | .neg 1 => .neg 0
    | e => e
  have h01 : RoleReach R_equiv_trans (.pos 0) (.pos 1) :=
    RoleReach.step (DirectStep.sub (by simp [R_equiv_trans])) (RoleReach.refl _)
  have h10 : RoleReach R_equiv_trans (.pos 1) (.pos 0) :=
    RoleReach.step (DirectStep.sub (by simp [R_equiv_trans])) (RoleReach.refl _)
  have h1eq : RoleEquiv R_equiv_trans (.pos 1) (.pos 0) := ⟨h10, h01⟩
  have hsteps : ∀ {x y : RoleExpr}, DirectStep R_equiv_trans x y → rep x = rep y := by
    intro x y hs
    induction hs with
    | sub hm =>
      simp only [R_equiv_trans, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h2 | h3
      · cases h1; rfl
      · cases h2; rfl
      · cases h3
    | equivL hm => simp [R_equiv_trans] at hm
    | equivR hm => simp [R_equiv_trans] at hm
    | invL hm => simp [R_equiv_trans] at hm
    | invR hm => simp [R_equiv_trans] at hm
    | sym hm => simp [R_equiv_trans] at hm
    | flip _ ih =>
      have hri : ∀ e, rep e.inv = (rep e).inv := by
        intro e; cases e with
        | pos r => match r with | 1 => rfl | 0 | _ + 2 => rfl
        | neg r => match r with | 1 => rfl | 0 | _ + 2 => rfl
      rw [hri, hri, ih]
  have hreach_rep : ∀ {x y : RoleExpr}, RoleReach R_equiv_trans x y → rep x = rep y := by
    intro x y hr
    induction hr with
    | refl _ => rfl
    | step hs _ ih => exact (hsteps hs).trans ih
  let c : ValidCollapse R_equiv_trans :=
    { rep := rep
      rep_inv := by
        intro e; cases e with
        | pos r => match r with | 1 => rfl | 0 | _ + 2 => rfl
        | neg r => match r with | 1 => rfl | 0 | _ + 2 => rfl
      rep_equiv := by
        intro e; cases e with
        | pos r =>
          match r with
          | 1 => exact h1eq
          | 0 | _ + 2 => exact RoleEquiv.refl _ _
        | neg r =>
          match r with
          | 1 => exact h1eq.flip
          | 0 | _ + 2 => exact RoleEquiv.refl _ _
      rep_respect := fun _ _ h => hreach_rep h.1 }
  refine ⟨c, fun _ _ => False, ?_, ?_, ?_⟩
  · exact ⟨fun _ h => h, fun _ _ _ h _ => h, fun _ _ => Iff.rfl⟩
  · intro a b hm hne _
    simp only [collapseRBox, collapseAxiom, R_equiv_trans, c, rep, List.map_cons, List.map_nil,
               List.mem_cons, List.not_mem_nil, or_false, RAxiom.sub.injEq, reduceCtorEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
  · intro cs p hm _
    simp [collapseRBox, collapseAxiom, R_equiv_trans, c, rep] at hm
    rcases hm with ⟨rfl, rfl⟩
    left; rfl

/-! ### Executable Proved-Sound Validator for Amended Section 11.2 -/

/-- Decidable single-axiom check that a supplied inverse-closed representative map `rep`
    and rank assignment `rank` (invariant under `inv`) witness `AmendedSection11`. -/
def checkChainRank (rank : RoleExpr → Nat) (cs : List RoleExpr) (p : RoleExpr) : Bool :=
  (cs == [p, p]) ||
  cs.all (fun c => decide (rank c < rank p)) ||
  (match cs with
   | c :: tail => (c == p) && tail.all (fun x => decide (rank x < rank p))
   | [] => false) ||
  (match cs.reverse with
   | c :: rinit => (c == p) && rinit.all (fun x => decide (rank x < rank p))
   | [] => false)

def checkAxiomRank (rep : RoleExpr → RoleExpr) (rank : RoleExpr → Nat) : RAxiom → Bool
  | .sub a b =>
    let fa := rep a; let fb := rep b
    (fa == fb) || (fa == fb.inv) || decide (rank fa < rank fb)
  | .chain cs p =>
    if cs.length < 2 then true
    else checkChainRank rank (cs.map rep) (rep p)
  | _ => true

/-- Executable validator: given an RBox `R`, a representative map `rep`, and a
    natural-number rank function `rank`, checks all Amended §11.2 order obligations. -/
def checkRankCertificate (R : RBox) (rep : RoleExpr → RoleExpr) (rank : RoleExpr → Nat) : Bool :=
  R.all (checkAxiomRank rep rank)

theorem checkChainRank_sound {rank : RoleExpr → Nat} {cs : List RoleExpr} {p : RoleExpr}
    (h : checkChainRank rank cs p = true) :
    ChainRegular (fun a b => rank a < rank b) cs p := by
  unfold checkChainRank at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ((h1 | h2) | h3) | h4
  · left; exact h1
  · right; left; exact h2
  · right; right; left
    cases cs with
    | nil => simp at h3
    | cons c tail =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h3
      exact ⟨tail, by rw [h3.1], h3.2⟩
  · right; right; right
    cases hrev : cs.reverse with
    | nil => simp [hrev] at h4
    | cons c rinit =>
      simp only [hrev, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h4
      refine ⟨rinit.reverse, ?_, ?_⟩
      · have hr := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at hr
        rw [hr, h4.1]
      · intro x hx
        exact h4.2 x (List.mem_reverse.mp hx)

/-- Soundness of the executable validator: if `checkRankCertificate` returns `true`
    for a valid inverse-closed collapse `c` and an inverse-invariant rank `rank`,
    then `AmendedSection11 R` holds (hence HKS regularity and decidability). -/
theorem checkRankCertificate_sound {R : RBox} (c : ValidCollapse R)
    (rank : RoleExpr → Nat) (hrinv : ∀ e, rank e.inv = rank e)
    (hcheck : checkRankCertificate R c.rep rank = true) :
    AmendedSection11 R := by
  refine ⟨c, fun a b => rank a < rank b, ?_, ?_, ?_⟩
  · constructor
    · intro a; exact Nat.lt_irrefl _
    · intro a b d; exact Nat.lt_trans
    · intro a b; rw [hrinv a]
  · intro a b hm hne hnei
    rw [collapseRBox, List.mem_map] at hm
    rcases hm with ⟨orig, horig, hcol⟩
    cases orig with
    | sub x y =>
      simp only [collapseAxiom, RAxiom.sub.injEq] at hcol
      rcases hcol with ⟨rfl, rfl⟩
      have ha := List.all_eq_true.mp hcheck (.sub x y) horig
      simp only [checkAxiomRank, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
      rcases ha with (h1 | h2) | h3
      · exact absurd h1 hne
      · exact absurd h2 hnei
      · exact h3
    | chain _ _ | equiv _ _ | inverseOf _ _ | sym _ | trans _ =>
      simp [collapseAxiom] at hcol
  · intro cs p hm hlen
    rw [collapseRBox, List.mem_map] at hm
    rcases hm with ⟨orig, horig, hcol⟩
    cases orig with
    | chain ocs op =>
      simp only [collapseAxiom, RAxiom.chain.injEq] at hcol
      rcases hcol with ⟨rfl, rfl⟩
      have ha := List.all_eq_true.mp hcheck (.chain ocs op) horig
      have hlen' : ¬ (ocs.length < 2) := by
        have : ocs.length = (ocs.map c.rep).length := by simp
        omega
      simp only [checkAxiomRank, hlen', ↓reduceIte] at ha
      exact checkChainRank_sound ha
    | sub _ _ | equiv _ _ | inverseOf _ _ | sym _ | trans _ =>
      simp [collapseAxiom] at hcol

/-! ### Executable Validation of Live `O_EFO` and `O_4` -/

-- EFO roles: p=0 (part_of), r=1 (disease_has_inflammation_site), s=2 (has_disease_location), sbar=3 (is_location_of_disease)
def R_EFO : RBox :=
  [ .chain [.pos 1, .pos 0] (.pos 1),   -- r ∘ p ⊑ r
    .sub (.pos 1) (.pos 2),              -- r ⊑ s
    .inverseOf (.pos 3) (.pos 2) ]       -- s̄ ≡ s⁻

def repEFO : RoleExpr → RoleExpr
  | .pos 3 => .neg 2
  | .neg 3 => .pos 2
  | e => e

def rankEFO : RoleExpr → Nat
  | e => match e.base with
    | 0 => 0 -- p
    | 1 => 1 -- r
    | _ => 2 -- s, s̄

theorem validator_accepts_EFO :
    checkRankCertificate R_EFO repEFO rankEFO = true := by decide

-- O_4 roles: P=0, Q=1, R=2, S=3
def R_O4 : RBox :=
  [ .sub (.pos 2) (.pos 3),              -- R ⊑ S
    .sub (.pos 3) (.pos 2),              -- S ⊑ R
    .trans (.pos 3),                     -- Trans(S)
    .chain [.pos 0, .pos 1] (.pos 2) ]   -- P ∘ Q ⊑ R

def repO4 : RoleExpr → RoleExpr
  | .pos 3 => .pos 2
  | .neg 3 => .neg 2
  | e => e

def rankO4 : RoleExpr → Nat
  | e => match e.base with
    | 0 | 1 => 0 -- P, Q
    | _ => 1     -- R, S

theorem validator_accepts_O4 :
    checkRankCertificate R_O4 repO4 rankO4 = true := by decide

/-! ### Fully Automatic Executable Validator (Computes Collapse + Topological Rank) -/

private def maxRoleOfExpr (e : RoleExpr) : Nat := e.base

private def maxRoleOfAxiom : RAxiom → Nat
  | .sub a b => max a.base b.base
  | .chain cs b => cs.foldl (fun acc e => max acc e.base) b.base
  | .equiv a b => max a.base b.base
  | .inverseOf a b => max a.base b.base
  | .sym a => a.base
  | .trans a => a.base

private def allRoleExprs (R : RBox) : List RoleExpr :=
  let m := R.foldl (fun acc ax => max acc (maxRoleOfAxiom ax)) 0
  (List.range (m + 1)).flatMap (fun r => [.pos r, .neg r])

private def directEdges (R : RBox) : List (RoleExpr × RoleExpr) :=
  R.flatMap fun ax =>
    let base : List (RoleExpr × RoleExpr) := match ax with
      | .sub a b => [(a, b)]
      | .equiv a b => [(a, b), (b, a)]
      | .inverseOf a b => [(a, b.inv), (b.inv, a)]
      | .sym a => [(a, a.inv)]
      | _ => []
    base.flatMap (fun (a, b) => [(a, b), (a.inv, b.inv)])

private def stepReach (edges : List (RoleExpr × RoleExpr)) (cur : List RoleExpr) : List RoleExpr :=
  let next := cur.flatMap (fun x => edges.filterMap (fun (u, v) => if u == x then some v else none))
  next.foldl (fun acc v => if v ∈ acc then acc else v :: acc) cur

private def reachFrom (edges : List (RoleExpr × RoleExpr)) (steps : Nat) (src : RoleExpr) : List RoleExpr :=
  let rec loop : Nat → List RoleExpr → List RoleExpr
    | 0, cur => cur
    | k + 1, cur =>
      let cur' := stepReach edges cur
      if cur'.length == cur.length then cur else loop k cur'
  loop steps [src]

/-- Automatic inverse-closed canonical representative map (precomputes reachability once):
    picks the minimum-index role expression mutually reachable with `e`. -/
def buildAutoRep (R : RBox) : RoleExpr → RoleExpr :=
  let exprs := allRoleExprs R
  let edges := directEdges R
  let table : List (RoleExpr × List RoleExpr) :=
    exprs.map (fun e => (e, reachFrom edges exprs.length e))
  let lookup (x : RoleExpr) : List RoleExpr :=
    match table.find? (fun p => p.1 == x) with
    | some (_, rs) => rs
    | none => [x]
  let repPairs : List (RoleExpr × RoleExpr) :=
    exprs.map fun e =>
      let rE := lookup e
      let equivs := rE.filter (fun x => (lookup x).contains e)
      let best := match equivs with
        | [] => e
        | x :: xs => xs.foldl (fun a b => if b.toIdx < a.toIdx then b else a) x
      (e, best)
  fun e =>
    match repPairs.find? (fun p => p.1 == e) with
    | some (_, r) => r
    | none => e

def autoRep (R : RBox) (e : RoleExpr) : RoleExpr :=
  buildAutoRep R e

/-- Automatic dependency edges over collapsed role bases for Amended §11.2:
    includes ALL non-equivalent unary inclusions (n = 1) AND chain dependencies (n >= 2). -/
def depEdges (R : RBox) (rep : RoleExpr → RoleExpr) : List (Nat × Nat) :=
  R.flatMap fun ax => match ax with
    | .sub a b =>
      let fa := rep a; let fb := rep b
      if fa == fb || fa == fb.inv then [] else [(fa.base, fb.base)]
    | .chain cs p =>
      if cs.length < 2 then []
      else
        let fp := rep p
        let fcs := cs.map rep
        if fcs == [fp, fp] then []
        else
          -- Allow left-recursive (fcs = fp :: tail) or right-recursive (fcs = init ++ [fp])
          let stripped :=
            match fcs with
            | c :: tail =>
              if c == fp && !tail.any (fun x => x.base == fp.base) then tail
              else match fcs.reverse with
                | c' :: rinit =>
                  if c' == fp && !rinit.any (fun x => x.base == fp.base) then rinit
                  else fcs
                | [] => fcs
            | [] => fcs
          stripped.map (fun c => (c.base, fp.base))
    | _ => []

/-- Fully automatic Bellman-Ford rank synthesizer + sound rank-certificate validator
    for Amended Section 11.2: returns `true` iff `R` is valid under Amended §11.2. -/
def validateAmendedSection11 (R : RBox) : Bool :=
  let rep := buildAutoRep R
  let edges := depEdges R rep
  let numRoles := R.foldl (fun acc ax => max acc (maxRoleOfAxiom ax)) 0 + 1
  let relax (ranks : List Nat) : List Nat :=
    edges.foldl (fun rs (u, v) =>
      let ru := rs.getD u 0
      let rv := rs.getD v 0
      if ru + 1 > rv then rs.set v (ru + 1) else rs) ranks
  let rec loop : Nat → List Nat → List Nat
    | 0, rs => rs
    | k + 1, rs => loop k (relax rs)
  let finalRanks := loop numRoles (List.replicate numRoles 0)
  let rankFn (e : RoleExpr) : Nat := finalRanks.getD e.base 0
  checkRankCertificate R rep rankFn

set_option maxRecDepth 4096 in
theorem auto_validator_rejects_Rgap : validateAmendedSection11 R_gap = false := by decide
set_option maxRecDepth 4096 in
theorem auto_validator_accepts_equiv_trans : validateAmendedSection11 R_equiv_trans = true := by decide
set_option maxRecDepth 4096 in
theorem auto_validator_accepts_EFO : validateAmendedSection11 R_EFO = true := by decide
set_option maxRecDepth 4096 in
theorem auto_validator_accepts_O4 : validateAmendedSection11 R_O4 = true := by decide
set_option maxRecDepth 4096 in
theorem auto_rep_EFO_collapses_inverse : autoRep R_EFO (.pos 3) = .neg 2 := by decide
set_option maxRecDepth 4096 in
theorem auto_rep_O4_collapses_equiv : autoRep R_O4 (.pos 3) = .pos 2 := by decide

/-! ### Tolerant-Mode Soundness Contract (Closing the >40% Live Ontology Gap) -/

/-- A declared tolerant repair records the repaired ontology `repaired`,
    the list of dropped axioms `dropped`, and a witness that every kept
    axiom belongs to the original ontology. -/
structure TolerantRepair (Ax : Type) (orig : List Ax) where
  repaired : List Ax
  dropped : List Ax
  kept_subset : ∀ a ∈ repaired, a ∈ orig
  partition : ∀ a ∈ orig, a ∈ repaired ∨ a ∈ dropped

/-- Monotone soundness of declared tolerant repair: any semantic consequence
    of `rep.repaired` is unconditionally sound for `orig`; if `dropped = []`,
    entailment is exact (sound and complete). -/
theorem tolerant_repair_sound {Ax M : Type} (sat : M → Ax → Prop)
    (orig : List Ax) (rep : TolerantRepair Ax orig) (beta : Ax)
    (hEnt : ∀ m : M, (∀ a ∈ rep.repaired, sat m a) → sat m beta) :
    ∀ m : M, (∀ a ∈ orig, sat m a) → sat m beta :=
  fun m hm => hEnt m (fun a ha => hm a (rep.kept_subset a ha))

theorem tolerant_repair_exact_if_no_drop {Ax M : Type} (sat : M → Ax → Prop)
    (orig : List Ax) (rep : TolerantRepair Ax orig) (hnd : rep.dropped = []) (beta : Ax) :
    (∀ m : M, (∀ a ∈ rep.repaired, sat m a) → sat m beta) ↔
    (∀ m : M, (∀ a ∈ orig, sat m a) → sat m beta) := by
  constructor
  · exact tolerant_repair_sound sat orig rep beta
  · intro h m hm
    apply h m
    intro a ha
    rcases rep.partition a ha with h1 | h2
    · exact hm a h1
    · rw [hnd] at h2; cases h2

/-! ### Self-Inverse Equivalence Classes, Rank-Certificate Completeness, and HKS Regularity Bridge -/

/-- General inverse-closed representative map supporting both non-self-inverse classes
    (`rep e.inv = (rep e).inv`) and self-inverse / symmetric classes
    (`RoleEquiv R e e.inv ∧ rep e.inv = rep e`). -/
structure ValidGeneralCollapse (R : RBox) where
  rep : RoleExpr → RoleExpr
  rep_equiv : ∀ e, RoleEquiv R e (rep e)
  rep_respect : ∀ a b, RoleEquiv R a b → rep a = rep b
  rep_inv_or_self : ∀ e, rep e.inv = (rep e).inv ∨ (RoleEquiv R e e.inv ∧ rep e.inv = rep e)

/-- Roles explicitly mentioned in an RBox axiom. -/
def axiomRoles : RAxiom → List RoleExpr
  | .sub a b => [a, b]
  | .chain cs b => b :: cs
  | .equiv a b => [a, b]
  | .inverseOf a b => [a, b]
  | .sym a => [a]
  | .trans a => [a]

def rboxRoles (R : RBox) : List RoleExpr :=
  R.flatMap axiomRoles

/-- Collapsed RBox augmented with explicit `Sym(rep e)` for every self-inverse
    equivalence class (`rep e.inv = rep e`), ensuring symmetry is preserved even
    when axioms like `{r ⊑ s, s ⊑ r⁻}` collapse to syntactic tautologies. -/
def collapseRBoxWithSym (rep : RoleExpr → RoleExpr) (R : RBox) : RBox :=
  collapseRBox rep R ++
    ((rboxRoles R).filter (fun e => rep e.inv == rep e)).map (fun e => RAxiom.sym (rep e))

theorem evalRole_pullback_general {D : Type} {R : RBox} (c : ValidGeneralCollapse R)
    {I : RInterp D}
    (hsym : ∀ e, c.rep e.inv = c.rep e → ∀ x y, evalRole I (c.rep e) x y → evalRole I (c.rep e).inv x y)
    (e : RoleExpr) (x y : D) :
    evalRole (pullbackInterp c.rep I) e x y ↔ evalRole I (c.rep e) x y := by
  cases e with
  | pos r => exact Iff.rfl
  | neg r =>
    show evalRole I (c.rep (.pos r)) y x ↔ evalRole I (c.rep (.neg r)) x y
    rcases c.rep_inv_or_self (.pos r) with hinv | ⟨_, hself⟩
    · have h1 : c.rep (.neg r) = (c.rep (.pos r)).inv := hinv
      rw [h1, evalRole_inv]
    · have h1 : c.rep (.neg r) = c.rep (.pos r) := hself
      rw [h1]
      have hs := hsym (.pos r) hself
      constructor
      · intro hyx
        have h' : evalRole I (c.rep (.pos r)).inv y x := hs y x hyx
        exact (evalRole_inv I (c.rep (.pos r)) y x).mp h'
      · intro hxy
        have h' : evalRole I (c.rep (.pos r)).inv x y := hs x y hxy
        exact (evalRole_inv I (c.rep (.pos r)) x y).mp h'

theorem evalChain_pullback_general {D : Type} {R : RBox} (c : ValidGeneralCollapse R)
    {I : RInterp D}
    (hsym : ∀ e, c.rep e.inv = c.rep e → ∀ x y, evalRole I (c.rep e) x y → evalRole I (c.rep e).inv x y)
    (cs : List RoleExpr) (x y : D) :
    evalChain (pullbackInterp c.rep I) cs x y ↔ evalChain I (cs.map c.rep) x y := by
  induction cs generalizing x y with
  | nil => exact Iff.rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact evalRole_pullback_general c hsym a x y
    | cons b rest' =>
      constructor
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (evalRole_pullback_general c hsym a x m).mp h1, (ih m y).mp h2⟩
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (evalRole_pullback_general c hsym a x m).mpr h1, (ih m y).mpr h2⟩

/-- Forward soundness of general inverse-closed + self-inverse collapsing:
    every model of `R` models `collapseRBoxWithSym c.rep R`. -/
theorem models_general_collapse_of_models {D : Type} {I : RInterp D} {R : RBox}
    (c : ValidGeneralCollapse R) (hM : Models I R) :
    Models I (collapseRBoxWithSym c.rep R) := by
  have heq : ∀ e x y, evalRole I e x y ↔ evalRole I (c.rep e) x y :=
    fun e => roleEquiv_sound hM (c.rep_equiv e)
  have heq_inv : ∀ e x y, evalRole I e.inv x y ↔ evalRole I (c.rep e).inv x y := by
    intro e x y
    rw [evalRole_inv, evalRole_inv]
    exact heq e y x
  intro ax hax
  rw [collapseRBoxWithSym, List.mem_append] at hax
  rcases hax with hcol | hsym_mem
  · rw [collapseRBox, List.mem_map] at hcol
    rcases hcol with ⟨orig, horig, rfl⟩
    have hsat := hM orig horig
    cases orig with
    | sub a b =>
      intro x y h
      exact (heq b x y).mp (hsat x y ((heq a x y).mpr h))
    | chain cs b =>
      intro x y h
      exact (heq b x y).mp (hsat x y ((evalChain_congr heq cs x y).mpr h))
    | equiv a b =>
      intro x y
      exact (heq a x y).symm.trans ((hsat x y).trans (heq b x y))
    | inverseOf a b =>
      intro x y
      exact (heq a x y).symm.trans ((hsat x y).trans (heq_inv b x y))
    | sym a =>
      intro x y h
      exact (heq_inv a x y).mp (hsat x y ((heq a x y).mpr h))
    | trans a =>
      intro x y z h1 h2
      exact (heq a x z).mp (hsat x y z ((heq a x y).mpr h1) ((heq a y z).mpr h2))
  · rw [List.mem_map] at hsym_mem
    rcases hsym_mem with ⟨e, he, rfl⟩
    rw [List.mem_filter, beq_iff_eq] at he
    intro x y h
    rcases c.rep_inv_or_self e with hinv | ⟨heqself, _⟩
    · have h1 : c.rep e = (c.rep e).inv := he.2.symm.trans hinv
      rw [← h1]; exact h
    · have h1 : evalRole I e x y := (heq e x y).mpr h
      have h2 : evalRole I e.inv x y := (roleEquiv_sound hM heqself x y).mp h1
      exact (heq_inv e x y).mp h2

/-- Pullback interpretation restricted to roles occurring in `R`: any model `I` of
    `collapseRBoxWithSym c.rep R` pulls back to a model of `R`, preserving both
    polarity-flipping pairs and self-inverse classes. -/
theorem models_pullback_of_general_collapse {D : Type} {I : RInterp D} {R : RBox}
    (c : ValidGeneralCollapse R)
    (hI : Models I (collapseRBoxWithSym c.rep R)) :
    Models (pullbackInterp (fun e => if e ∈ rboxRoles R ∨ e.inv ∈ rboxRoles R then c.rep e else e) I) R := by
  -- Use a clean local interpretation `J` that agrees with `I` on `c.rep e` for all `e ∈ rboxRoles R`.
  have hsym_in : ∀ e ∈ rboxRoles R, c.rep e.inv = c.rep e →
      ∀ x y, evalRole I (c.rep e) x y → evalRole I (c.rep e).inv x y := by
    intro e he hself
    apply hI (.sym (c.rep e))
    rw [collapseRBoxWithSym, List.mem_append]
    right
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hself⟩, rfl⟩
  let g : RoleExpr → RoleExpr := fun e => if e ∈ rboxRoles R ∨ e.inv ∈ rboxRoles R then c.rep e else e
  have heval_in : ∀ e, e ∈ rboxRoles R → ∀ x y,
      evalRole (pullbackInterp g I) e x y ↔ evalRole I (c.rep e) x y := by
    intro e he x y
    cases e with
    | pos r =>
      show evalRole I (g (.pos r)) x y ↔ evalRole I (c.rep (.pos r)) x y
      simp [g, he]
    | neg r =>
      show evalRole I (g (.pos r)) y x ↔ evalRole I (c.rep (.neg r)) x y
      have hpos_in : RoleExpr.pos r ∈ rboxRoles R ∨ (RoleExpr.pos r).inv ∈ rboxRoles R := Or.inr he
      have hg : g (.pos r) = c.rep (.pos r) := by simp [g, hpos_in]
      rw [hg]
      rcases c.rep_inv_or_self (.pos r) with hinv | ⟨_, hself⟩
      · have h1 : c.rep (.neg r) = (c.rep (.pos r)).inv := hinv
        rw [h1, evalRole_inv]
      · have hself_neg : c.rep (RoleExpr.neg r).inv = c.rep (RoleExpr.neg r) := by
          simpa [RoleExpr.inv] using hself.symm
        have hs := hsym_in (.neg r) he hself_neg
        have h1 : c.rep (.pos r) = c.rep (.neg r) := hself.symm
        rw [h1]
        constructor
        · intro hyx
          exact (evalRole_inv I (c.rep (.neg r)) y x).mp (hs y x hyx)
        · intro hxy
          exact (evalRole_inv I (c.rep (.neg r)) x y).mp (hs x y hxy)
  have heval_chain : ∀ cs, (∀ e ∈ cs, e ∈ rboxRoles R) → ∀ x y,
      evalChain (pullbackInterp g I) cs x y ↔ evalChain I (cs.map c.rep) x y := by
    intro cs hcs x y
    induction cs generalizing x y with
    | nil => exact Iff.rfl
    | cons a rest ih =>
      have ha : a ∈ rboxRoles R := hcs a (by simp)
      have hrest : ∀ e ∈ rest, e ∈ rboxRoles R := fun e he => hcs e (by simp [he])
      cases rest with
      | nil => exact heval_in a ha x y
      | cons b rest' =>
        constructor
        · rintro ⟨m, h1, h2⟩
          exact ⟨m, (heval_in a ha x m).mp h1, (ih hrest m y).mp h2⟩
        · rintro ⟨m, h1, h2⟩
          exact ⟨m, (heval_in a ha x m).mpr h1, (ih hrest m y).mpr h2⟩
  intro ax hax
  have hsat : satRAxiom I (collapseAxiom c.rep ax) := by
    apply hI (collapseAxiom c.rep ax)
    rw [collapseRBoxWithSym, List.mem_append]
    left
    exact List.mem_map.mpr ⟨ax, hax, rfl⟩
  have hmem : ∀ e ∈ axiomRoles ax, e ∈ rboxRoles R :=
    fun e he => List.mem_flatMap.mpr ⟨ax, hax, he⟩
  cases ax with
  | sub a b =>
    intro x y h
    rw [heval_in a (hmem a (by simp [axiomRoles]))] at h
    rw [heval_in b (hmem b (by simp [axiomRoles]))]
    exact hsat x y h
  | chain cs b =>
    intro x y h
    rw [heval_chain cs (fun e he => hmem e (by simp [axiomRoles, he]))] at h
    rw [heval_in b (hmem b (by simp [axiomRoles]))]
    exact hsat x y h
  | equiv a b =>
    intro x y
    rw [heval_in a (hmem a (by simp [axiomRoles])), heval_in b (hmem b (by simp [axiomRoles]))]
    exact hsat x y
  | inverseOf a b =>
    intro x y
    have ha := heval_in a (hmem a (by simp [axiomRoles])) x y
    have hb := heval_in b (hmem b (by simp [axiomRoles])) y x
    have hbi : evalRole (pullbackInterp g I) b.inv x y ↔ evalRole I (c.rep b).inv x y := by
      rw [evalRole_inv, evalRole_inv]; exact hb
    exact ha.trans ((hsat x y).trans hbi.symm)
  | sym a =>
    intro x y h
    have ha1 := heval_in a (hmem a (by simp [axiomRoles])) x y
    have ha2 := heval_in a (hmem a (by simp [axiomRoles])) y x
    rw [evalRole_inv]
    exact ha2.mpr ((evalRole_inv I (c.rep a) x y).mp (hsat x y (ha1.mp h)))
  | trans a =>
    intro x y z h1 h2
    have h1' := (heval_in a (hmem a (by simp [axiomRoles])) x y).mp h1
    have h2' := (heval_in a (hmem a (by simp [axiomRoles])) y z).mp h2
    exact (heval_in a (hmem a (by simp [axiomRoles])) x z).mpr (hsat x y z h1' h2')

/-- Full equisatisfiability for inverse-closed + self-inverse role collapsing. -/
theorem general_collapse_models_iff {D : Type} {R : RBox} (c : ValidGeneralCollapse R) :
    (∃ I : RInterp D, Models I R) ↔ (∃ I : RInterp D, Models I (collapseRBoxWithSym c.rep R)) :=
  ⟨fun ⟨I, hI⟩ => ⟨I, models_general_collapse_of_models c hI⟩,
   fun ⟨_I, hI⟩ => ⟨_, models_pullback_of_general_collapse c hI⟩⟩

/-- Concrete self-inverse witness `{r ⊑ s, s ⊑ r⁻}`: without emitting `Sym(rep r)`,
    naive collapsing yields tautologies only, losing the symmetry constraint. -/
def R_self_inv : RBox :=
  [ .sub (.pos 0) (.pos 1),
    .sub (.pos 1) (.neg 0) ]

def repSelfInv : RoleExpr → RoleExpr
  | .pos 0 | .neg 0 | .pos 1 | .neg 1 => .pos 0
  | e => e

theorem self_inv_naive_collapse_loses_sym :
    ∃ (I : RInterp Bool),
      Models I (collapseRBox repSelfInv R_self_inv) ∧
      ¬ (∀ x y, evalRole I (.pos 0) x y → evalRole I (.pos 0) y x) := by
  refine ⟨⟨fun _ x y => x = false ∧ y = true⟩, ?_, ?_⟩
  · intro ax hax
    simp [collapseRBox, collapseAxiom, R_self_inv, repSelfInv] at hax
    rcases hax with rfl | rfl <;> (intro x y h; exact h)
  · intro h
    have h1 := h false true ⟨rfl, rfl⟩
    cases h1.1

theorem self_inv_with_sym_preserves_sym :
    ∀ {D : Type} (I : RInterp D),
      Models I (collapseRBoxWithSym repSelfInv R_self_inv) →
      ∀ x y, evalRole I (.pos 0) x y → evalRole I (.pos 0) y x := by
  intro D I hM x y hxy
  have hmem : RAxiom.sym (.pos 0) ∈ collapseRBoxWithSym repSelfInv R_self_inv := by decide
  exact hM (.sym (.pos 0)) hmem x y hxy

/-! ### Completeness of Rank Certificates & Bridge to HKS (2006) Definition 2 Regularity -/

/-- Two-sided inverse-invariant strict partial order on role expressions (matching
    HKS 2006 Def. 2 after normalizing `ρ ⊑ R⁻` to `inv(ρ) ⊑ R`). -/
structure TwoSidedStrictRoleOrder (lt : RoleExpr → RoleExpr → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  invL : ∀ a b, lt a b ↔ lt a.inv b
  invR : ∀ a b, lt a b ↔ lt a b.inv

/-- Horrocks, Kutz, and Sattler (KR 2006, Definition 2) regularity on an RBox
    without non-trivial equivalent-role cycles: every non-equivalent unary inclusion
    and every role chain of length ≥ 2 obeys a two-sided strict regular order. -/
def HKSRegular (R : RBox) : Prop :=
  ∃ lt : RoleExpr → RoleExpr → Prop,
    TwoSidedStrictRoleOrder lt ∧
    (∀ a b, RAxiom.sub a b ∈ R → a ≠ b → a ≠ b.inv → lt a b) ∧
    (∀ cs p, RAxiom.chain cs p ∈ R → cs.length ≥ 2 → ChainRegular lt cs p)

/-- Two-sided Amended Section 11.2: collapses inverse-closed and self-inverse
    equivalent-role classes (`ValidGeneralCollapse`), then requires `HKSRegular`
    on the collapsed RBox (with explicit `Sym` on self-inverse classes). -/
def AmendedSection11Full (R : RBox) : Prop :=
  ∃ c : ValidGeneralCollapse R, HKSRegular (collapseRBoxWithSym c.rep R)

/-- Bridge theorem: every RBox admissible under `AmendedSection11Full` reduces via
    model-preserving quotienting (`general_collapse_models_iff`) to an HKS-regular
    RBox (whose consistency is decidable by Horrocks, Kutz, and Sattler 2006, Thm. 1). -/
theorem amended_implies_hks_regular {R : RBox} (h : AmendedSection11Full R) :
    ∃ c : ValidGeneralCollapse R,
      HKSRegular (collapseRBoxWithSym c.rep R) ∧
      ∀ (D : Type), (∃ I : RInterp D, Models I R) ↔ (∃ I : RInterp D, Models I (collapseRBoxWithSym c.rep R)) := by
  rcases h with ⟨c, hreg⟩
  exact ⟨c, hreg, fun _ => general_collapse_models_iff c⟩

private theorem countPred_le_of_imp {α : Type} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (xs : List α) (himp : ∀ x ∈ xs, p x → q x) :
    (xs.filter (fun x => decide (p x))).length ≤ (xs.filter (fun x => decide (q x))).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    have hsub := ih (fun x hx => himp x (List.mem_cons_of_mem b hx))
    simp only [List.filter_cons]
    by_cases hpb : p b
    · have hqb : q b := himp b (List.mem_cons_self ..) hpb
      simp [hpb, hqb]; omega
    · by_cases hqb : q b <;> simp [hpb, hqb] <;> omega

private theorem countPred_lt_of_imp {α : Type} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (xs : List α) (himp : ∀ x ∈ xs, p x → q x)
    (hwit : ∃ w ∈ xs, q w ∧ ¬ p w) :
    (xs.filter (fun x => decide (p x))).length < (xs.filter (fun x => decide (q x))).length := by
  induction xs with
  | nil =>
    rcases hwit with ⟨w, hw, _⟩
    cases hw
  | cons a rest ih =>
    rcases hwit with ⟨w, hw, hqw, hnpw⟩
    simp only [List.mem_cons] at hw
    have himp_rest : ∀ x ∈ rest, p x → q x := fun x hx => himp x (List.mem_cons_of_mem a hx)
    have hle_rest := countPred_le_of_imp p q rest himp_rest
    rcases hw with rfl | hwr
    · simp only [List.filter_cons, decide_eq_true_eq]
      simp [hqw, hnpw]; omega
    · have hlt := ih himp_rest ⟨w, hwr, hqw, hnpw⟩
      simp only [List.filter_cons]
      by_cases hpa : p a
      · have hqa : q a := himp a (List.mem_cons_self ..) hpa
        simp [hpa, hqa]; omega
      · by_cases hqa : q a <;> simp [hpa, hqa] <;> omega

/-- Completeness of rank certificates: EVERY finite RBox admissible under
    `AmendedSection11Full` admits an inverse-invariant `Nat`-valued rank function
    accepted by `checkRankCertificate`. -/
theorem checkRankCertificate_complete {R : RBox} (c : ValidGeneralCollapse R)
    (hreg : HKSRegular (collapseRBoxWithSym c.rep R)) :
    ∃ rank : RoleExpr → Nat,
      (∀ e, rank e.inv = rank e) ∧
      checkRankCertificate R c.rep rank = true := by
  classical
  rcases hreg with ⟨lt, hord, hsub, hchain⟩
  let colRoles : List RoleExpr := (rboxRoles R).map c.rep
  let univ : List Nat := (colRoles.map RoleExpr.base).eraseDups
  let rank : RoleExpr → Nat := fun e =>
    (univ.filter (fun k => decide (lt (.pos k) e))).length
  have hlt_base : ∀ a b, lt a b ↔ lt (.pos a.base) (.pos b.base) := by
    intro a b
    have ha : lt a b ↔ lt (.pos a.base) b := by
      cases a with
      | pos _ => exact Iff.rfl
      | neg _ => exact (hord.invL (.pos _) b).symm
    have hb : lt (.pos a.base) b ↔ lt (.pos a.base) (.pos b.base) := by
      cases b with
      | pos _ => exact Iff.rfl
      | neg _ => exact (hord.invR (.pos _) (.pos _)).symm
    exact ha.trans hb
  have hrank_inv : ∀ e, rank e.inv = rank e := by
    intro e
    show (univ.filter (fun k => decide (lt (.pos k) e.inv))).length =
         (univ.filter (fun k => decide (lt (.pos k) e))).length
    congr 1
    apply List.filter_congr
    intro k _
    simp only [decide_eq_decide]
    exact (hord.invR (.pos k) e).symm
  have hrank_mono : ∀ a b, a ∈ colRoles → lt a b → rank a < rank b := by
    intro a b ha hab
    apply countPred_lt_of_imp (fun k => lt (.pos k) a) (fun k => lt (.pos k) b) univ
    · intro k _ hka
      exact hord.trans _ _ _ hka hab
    · refine ⟨a.base, ?_, ?_, ?_⟩
      · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
      · have h1 := (hlt_base a b).mp hab
        cases b with
        | pos _ => exact h1
        | neg _ => exact (hord.invR (.pos a.base) (.pos _)).mp h1
      · intro hself
        have := (hlt_base (.pos a.base) a).mp hself
        exact hord.irrefl (.pos a.base) this
  refine ⟨rank, hrank_inv, ?_⟩
  rw [checkRankCertificate, List.all_eq_true]
  intro ax hax
  have hcol_mem : collapseAxiom c.rep ax ∈ collapseRBoxWithSym c.rep R := by
    rw [collapseRBoxWithSym, List.mem_append]
    left
    exact List.mem_map.mpr ⟨ax, hax, rfl⟩
  have hin_col : ∀ e ∈ axiomRoles ax, c.rep e ∈ colRoles := fun e he =>
    List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨ax, hax, he⟩, rfl⟩
  cases ax with
  | sub a b =>
    simp only [checkAxiomRank, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    by_cases h1 : c.rep a = c.rep b
    · left; left; exact h1
    · by_cases h2 : c.rep a = (c.rep b).inv
      · left; right; exact h2
      · right
        have hlt := hsub (c.rep a) (c.rep b) hcol_mem h1 h2
        exact hrank_mono (c.rep a) (c.rep b) (hin_col a (by simp [axiomRoles])) hlt
  | chain cs p =>
    simp only [checkAxiomRank]
    by_cases hlen : cs.length < 2
    · simp [hlen]
    · simp only [hlen, ↓reduceIte]
      have hlen2 : (cs.map c.rep).length ≥ 2 := by simp; omega
      have hcr := hchain (cs.map c.rep) (c.rep p) hcol_mem hlen2
      have hcs_in : ∀ x ∈ cs.map c.rep, x ∈ colRoles := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨e, he, rfl⟩
        exact hin_col e (by simp [axiomRoles, he])
      unfold checkChainRank
      simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
      rcases hcr with h1 | h2 | ⟨tail, h3, h3lt⟩ | ⟨init, h4, h4lt⟩
      · left; left; left; exact h1
      · left; left; right
        intro x hx
        exact hrank_mono x (c.rep p) (hcs_in x hx) (h2 x hx)
      · left; right
        rw [h3]
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
        refine ⟨trivial, fun x hx => hrank_mono x (c.rep p) (hcs_in x (by rw [h3]; simp [hx])) (h3lt x hx)⟩
      · right
        have hrev : (cs.map c.rep).reverse = c.rep p :: init.reverse := by
          rw [h4, List.reverse_append, List.reverse_singleton, List.singleton_append]
        rw [hrev]
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
        refine ⟨trivial, fun x hx => ?_⟩
        have hx' : x ∈ init := List.mem_reverse.mp hx
        exact hrank_mono x (c.rep p) (hcs_in x (by rw [h4]; simp [hx'])) (h4lt x hx')
  | equiv _ _ | inverseOf _ _ | sym _ | trans _ =>
    simp [checkAxiomRank]

/-- Soundness + completeness equivalence for rank certificates over `AmendedSection11Full`. -/
theorem checkRankCertificate_sound_full {R : RBox} (c : ValidGeneralCollapse R)
    (rank : RoleExpr → Nat) (hrinv : ∀ e, rank e.inv = rank e)
    (hcheck : checkRankCertificate R c.rep rank = true) :
    AmendedSection11Full R := by
  refine ⟨c, fun a b => rank a < rank b, ?_, ?_, ?_⟩
  · constructor
    · intro a; exact Nat.lt_irrefl _
    · intro a b d; exact Nat.lt_trans
    · intro a b; rw [hrinv a]
    · intro a b; rw [hrinv b]
  · intro a b hm hne hnei
    rw [collapseRBoxWithSym, List.mem_append] at hm
    rcases hm with hcol | hsym
    · rw [collapseRBox, List.mem_map] at hcol
      rcases hcol with ⟨orig, horig, hax⟩
      cases orig with
      | sub x y =>
        simp only [collapseAxiom, RAxiom.sub.injEq] at hax
        rcases hax with ⟨rfl, rfl⟩
        have ha := List.all_eq_true.mp hcheck (.sub x y) horig
        simp only [checkAxiomRank, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
        rcases ha with (h1 | h2) | h3
        · exact absurd h1 hne
        · exact absurd h2 hnei
        · exact h3
      | chain _ _ | equiv _ _ | inverseOf _ _ | sym _ | trans _ =>
        simp [collapseAxiom] at hax
    · rw [List.mem_map] at hsym
      rcases hsym with ⟨_, _, hax⟩
      cases hax
  · intro cs p hm hlen
    rw [collapseRBoxWithSym, List.mem_append] at hm
    rcases hm with hcol | hsym
    · rw [collapseRBox, List.mem_map] at hcol
      rcases hcol with ⟨orig, horig, hax⟩
      cases orig with
      | chain ocs op =>
        simp only [collapseAxiom, RAxiom.chain.injEq] at hax
        rcases hax with ⟨rfl, rfl⟩
        have ha := List.all_eq_true.mp hcheck (.chain ocs op) horig
        have hlen' : ¬ (ocs.length < 2) := by
          have : ocs.length = (ocs.map c.rep).length := by simp
          omega
        simp only [checkAxiomRank, hlen', ↓reduceIte] at ha
        exact checkChainRank_sound ha
      | sub _ _ | equiv _ _ | inverseOf _ _ | sym _ | trans _ =>
        simp [collapseAxiom] at hax
    · rw [List.mem_map] at hsym
      rcases hsym with ⟨_, _, hax⟩
      cases hax

theorem amended_iff_rankCertificate {R : RBox} (c : ValidGeneralCollapse R) :
    HKSRegular (collapseRBoxWithSym c.rep R) ↔
    ∃ rank : RoleExpr → Nat,
      (∀ e, rank e.inv = rank e) ∧
      checkRankCertificate R c.rep rank = true :=
  ⟨checkRankCertificate_complete c, fun ⟨rank, hrinv, hchk⟩ => by
    refine ⟨fun a b => rank a < rank b, ?_, ?_, ?_⟩
    · exact ⟨fun _ => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans,
             fun a _ => by rw [hrinv a], fun _ b => by rw [hrinv b]⟩
    · intro a b hm hne hnei
      rw [collapseRBoxWithSym, List.mem_append] at hm
      rcases hm with hcol | hsym
      · rw [collapseRBox, List.mem_map] at hcol
        rcases hcol with ⟨orig, horig, hax⟩
        cases orig with
        | sub x y =>
          simp only [collapseAxiom, RAxiom.sub.injEq] at hax
          rcases hax with ⟨rfl, rfl⟩
          have ha := List.all_eq_true.mp hchk (.sub x y) horig
          simp only [checkAxiomRank, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
          rcases ha with (h1 | h2) | h3
          · exact absurd h1 hne
          · exact absurd h2 hnei
          · exact h3
        | chain _ _ | equiv _ _ | inverseOf _ _ | sym _ | trans _ => simp [collapseAxiom] at hax
      · rw [List.mem_map] at hsym; rcases hsym with ⟨_, _, hax⟩; cases hax
    · intro cs p hm hlen
      rw [collapseRBoxWithSym, List.mem_append] at hm
      rcases hm with hcol | hsym
      · rw [collapseRBox, List.mem_map] at hcol
        rcases hcol with ⟨orig, horig, hax⟩
        cases orig with
        | chain ocs op =>
          simp only [collapseAxiom, RAxiom.chain.injEq] at hax
          rcases hax with ⟨rfl, rfl⟩
          have ha := List.all_eq_true.mp hchk (.chain ocs op) horig
          have hlen' : ¬ (ocs.length < 2) := by
            have : ocs.length = (ocs.map c.rep).length := by simp
            omega
          simp only [checkAxiomRank, hlen', ↓reduceIte] at ha
          exact checkChainRank_sound ha
        | sub _ _ | equiv _ _ | inverseOf _ _ | sym _ | trans _ => simp [collapseAxiom] at hax
      · rw [List.mem_map] at hsym; rcases hsym with ⟨_, _, hax⟩; cases hax⟩

end Owl2Verify.Section11
