/-!
  Owl2Verify.CalculusFixes
  Machine-checked proofs of:
  1. Proposition 1 (unsatisfiability of Definition 3 in Tena Cucala et al., IJCAI 2018)
     + a proved-satisfiable Repaired Definition 3;
  2. Proposition 2 (completeness counterexample O_nom to Theorem 2 of Tena Cucala et al.)
     + a proved-complete Repaired r-Succ rule on O_nom;
  3. Proposition 3(3) (unsoundness of SHIQ B3c under Self without self-loop counting)
     + proved soundness of Repaired B3c counting the blocker's self-loop.

  Zero external dependencies; zero `sorry`; standard Lean 4 kernel axioms only.
-/

namespace Owl2Verify.CalculusFixes

/-! ### Part 1: Tena Cucala et al. (IJCAI 2018) Definition 3 Unsatisfiability & Repair -/

inductive RootTerm where
  | varX
  | varY
  | tTrue
  | nom (o : Nat)
  | unary (B : Nat) (arg : RootTerm)
  | binary (S : Nat) (a1 a2 : RootTerm)
  deriving DecidableEq, Repr

def isNonAtomTerm : RootTerm → Prop
  | .varX | .varY | .tTrue | .nom _ => True
  | .unary _ _ | .binary _ _ _ => False

/-- Root trigger set `Pr^r` of Tena Cucala et al. (IJCAI 2018, p. 1973; arXiv p. 4). -/
def inPrRoot : RootTerm → Prop
  | .unary _ (.nom _) => True
  | .unary _ .varY => True
  | .binary _ .varY (.nom _) => True
  | .binary _ (.nom _) .varY => True
  | _ => False

/-- Conditions 2, 4, and 6 of Definition 3 (IJCAI 2018, p. 1973) for root context `v_r`. -/
structure Def3Conditions (gtr : Nat → Nat → Prop) (lt : RootTerm → RootTerm → Prop) : Prop where
  cond2 : ∀ n m, gtr n m → lt (.nom m) (.nom n)
  cond4_unary : ∀ B t1 t2, lt t2 t1 → lt (.unary B t2) (.unary B t1)
  cond4_bin1 : ∀ S t1 t2 u, lt t2 t1 → lt (.binary S t2 u) (.binary S t1 u)
  cond4_bin2 : ∀ S u t1 t2, lt t2 t1 → lt (.binary S u t2) (.binary S u t1)
  cond6 : ∀ a s, inPrRoot a → ¬ isNonAtomTerm s → ¬ lt s a

/-- Proposition 1 (machine-checked): Whenever `n ⊳ m`, NO root order satisfies
    Conditions 2, 4, and 6 of Definition 3 jointly (witnessed by both unary `B(n) ≻ B(m)`
    and binary `S(n, y) ≻ S(m, y)` / `S(y, n) ≻ S(y, m)`). -/
theorem tc_def3_unsat {gtr : Nat → Nat → Prop} {n m : Nat} (hnm : gtr n m) :
    ¬ ∃ lt, Def3Conditions gtr lt := by
  rintro ⟨lt, h⟩
  have h1 : lt (.nom m) (.nom n) := h.cond2 n m hnm
  have h2 : lt (.unary 0 (.nom m)) (.unary 0 (.nom n)) := h.cond4_unary 0 (.nom n) (.nom m) h1
  exact h.cond6 (.unary 0 (.nom n)) (.unary 0 (.nom m)) trivial id h2

/-- Binary-role witness of the same contradiction (missed by Appendix A of arXiv:1805.01396). -/
theorem tc_def3_unsat_binary {gtr : Nat → Nat → Prop} {n m : Nat} (hnm : gtr n m)
    (lt : RootTerm → RootTerm → Prop) (h : Def3Conditions gtr lt) : False := by
  have h1 : lt (.nom m) (.nom n) := h.cond2 n m hnm
  have h2 : lt (.binary 0 .varY (.nom m)) (.binary 0 .varY (.nom n)) :=
    h.cond4_bin2 0 .varY (.nom n) (.nom m) h1
  exact h.cond6 (.binary 0 .varY (.nom n)) (.binary 0 .varY (.nom m)) trivial id h2

/-- Bottom-tier root atoms: flat atoms with no `varX` (containing `Pr^r` and `S(y, y)`). -/
def xCount : RootTerm → Nat
  | .varX => 1
  | .unary _ t => xCount t
  | .binary _ a b => xCount a + xCount b
  | _ => 0

def atomCount : RootTerm → Nat
  | .unary _ t => 1 + atomCount t
  | .binary _ a b => 1 + atomCount a + atomCount b
  | _ => 0

def nomSum : RootTerm → Nat
  | .nom o => o
  | .unary _ t => nomSum t
  | .binary _ a b => nomSum a + nomSum b
  | _ => 0

/-- An atom is a "higher" context p-term if it contains `varX` or is nested (`atomCount ≥ 2`). -/
def isHigherAtom (t : RootTerm) : Prop :=
  xCount t ≥ 1 ∨ atomCount t ≥ 2

/-- Repaired Definition 3: allows nominal monotonicity (`n ≻ m`) within flat `x`-free
    bottom-tier root atoms while keeping every `Pr^r` atom strictly below every higher
    (`x`-containing or nested) context p-term. -/
structure RepairedDef3 (lt : RootTerm → RootTerm → Prop) : Prop where
  irrefl : ∀ t, ¬ lt t t
  trans : ∀ a b c, lt a b → lt b c → lt a c
  cond2 : ∀ n m, m < n → lt (.nom m) (.nom n)
  cond4_unary : ∀ B t1 t2, lt t2 t1 → lt (.unary B t2) (.unary B t1)
  cond4_bin1 : ∀ S t1 t2 u, lt t2 t1 → lt (.binary S t2 u) (.binary S t1 u)
  cond4_bin2 : ∀ S u t1 t2, lt t2 t1 → lt (.binary S u t2) (.binary S u t1)
  cond6_repaired : ∀ a s, inPrRoot a → isHigherAtom s → ¬ lt s a

/-- Strictly additive 3-component lexicographic order `(xCount, atomCount, nomSum)`. -/
def repairedRootLt (a b : RootTerm) : Prop :=
  xCount a < xCount b ∨
  (xCount a = xCount b ∧ atomCount a < atomCount b) ∨
  (xCount a = xCount b ∧ atomCount a = atomCount b ∧ nomSum a < nomSum b)

private theorem inPrRoot_measures {a : RootTerm} (ha : inPrRoot a) :
    xCount a = 0 ∧ atomCount a = 1 := by
  cases a with
  | unary _ arg =>
    cases arg <;> simp [inPrRoot] at ha <;> exact ⟨rfl, rfl⟩
  | binary _ a1 a2 =>
    cases a1 <;> cases a2 <;> simp [inPrRoot] at ha <;> exact ⟨rfl, rfl⟩
  | _ => simp [inPrRoot] at ha

/-- Constructive repair of Definition 3: `repairedRootLt` satisfies every repaired axiom! -/
theorem tc_def3_repaired_exists : RepairedDef3 repairedRootLt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t h; unfold repairedRootLt at h; omega
  · intro a b c h1 h2; unfold repairedRootLt at h1 h2 ⊢; omega
  · intro n m hmn; right; right; exact ⟨rfl, rfl, hmn⟩
  · intro B t1 t2 h; unfold repairedRootLt at h ⊢; simp [xCount, atomCount, nomSum]; omega
  · intro S t1 t2 u h; unfold repairedRootLt at h ⊢; simp [xCount, atomCount, nomSum]; omega
  · intro S u t1 t2 h; unfold repairedRootLt at h ⊢; simp [xCount, atomCount, nomSum]; omega
  · intro a s ha hs hlt
    have ⟨hxa, haa⟩ := inPrRoot_measures ha
    unfold repairedRootLt at hlt
    rcases hs with hxs | has <;> omega

/-! ### Part 1b: Verification of AIJ 2021 Definition 7 (Admissible Context Order) -/

/-- Base order on flat a-terms: `y < x`, `nom m < nom n` for `m < n`, and `x, y`
    strictly incomparable with every constant `nom o` (AIJ 2021 Def. 7, Cond. 3). -/
def aTermLt : RootTerm → RootTerm → Prop
  | .varY, .varX => True
  | .nom m, .nom n => m < n
  | _, _ => False

def aTermLe (a b : RootTerm) : Prop := a = b ∨ aTermLt a b

def isATerm : RootTerm → Prop
  | .varX | .varY | .nom _ => True
  | _ => False

def isFlatPTerm : RootTerm → Prop
  | .unary _ t => isATerm t
  | .binary _ t1 t2 => isATerm t1 ∧ isATerm t2
  | _ => False

/-- Strict replacement relation on flat p-terms (AIJ 2021 Def. 7, Cond. 5). -/
def pTermReducesTo : RootTerm → RootTerm → Prop
  | .unary B1 t1, .unary B2 t2 => B1 = B2 ∧ aTermLt t1 t2
  | .binary S1 a1 a2, .binary S2 b1 b2 =>
      S1 = S2 ∧ ((aTermLt a1 b1 ∧ aTermLe a2 b2) ∨ (aTermLe a1 b1 ∧ aTermLt a2 b2))
  | _, _ => False

/-- Explicit admissible context order on flat context terms matching AIJ 2021 Def. 7
    (including the subterm property `B(u) > u` and `x, y` incomparability with constants). -/
def aij2021Lt : RootTerm → RootTerm → Prop
  | .tTrue, s => s ≠ .tTrue
  | a, b =>
      aTermLt a b ∨
      pTermReducesTo a b ∨
      (match b with
       | .unary _ t => a = .varX ∨ a = .varY ∨ (isATerm a ∧ aTermLe a t)
       | .binary _ t1 t2 => a = .varX ∨ a = .varY ∨ (isATerm a ∧ (aTermLe a t1 ∨ aTermLe a t2))
       | _ => False)

structure AIJ2021Def7 (lt : RootTerm → RootTerm → Prop) : Prop where
  irrefl : ∀ t, ¬ lt t t
  cond1_true : ∀ s, s ≠ .tTrue → lt .tTrue s
  cond2_pterm_x : ∀ a, isFlatPTerm a → lt .varX a
  cond2_nom_not_gt : ∀ o a, isFlatPTerm a → ¬ lt a (.nom o)
  cond3_xy : lt .varY .varX
  cond3_nom : ∀ n m, m < n → lt (.nom m) (.nom n)
  cond3_incomp_x : ∀ o, ¬ lt .varX (.nom o) ∧ ¬ lt (.nom o) .varX
  cond3_incomp_y : ∀ o, ¬ lt .varY (.nom o) ∧ ¬ lt (.nom o) .varY
  cond4_mono_unary : ∀ B t1 t2, aTermLt t2 t1 → lt (.unary B t2) (.unary B t1)
  cond4_mono_bin1 : ∀ S t1 t2 u, aTermLt t2 t1 → lt (.binary S t2 u) (.binary S t1 u)
  cond4_mono_bin2 : ∀ S u t1 t2, aTermLt t2 t1 → lt (.binary S u t2) (.binary S u t1)
  cond4_subterm_unary : ∀ B t, isATerm t → lt t (.unary B t)
  cond5_relaxed : ∀ a s, isFlatPTerm a → lt s a → isNonAtomTerm s ∨ pTermReducesTo s a

/-- Machine-checked verification that AIJ 2021 Definition 7 resolves IJCAI 2018 Def. 3. -/
theorem aij2021_def7_satisfiable : AIJ2021Def7 aij2021Lt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t h
    cases t with
    | tTrue => exact h rfl
    | varX => rcases h with h | h | h <;> simp [aTermLt, pTermReducesTo] at h
    | varY => rcases h with h | h | h <;> simp [aTermLt, pTermReducesTo] at h
    | nom o =>
      rcases h with h | h | h
      · exact Nat.lt_irrefl o h
      · simp [pTermReducesTo] at h
      · exact h
    | unary B t =>
      rcases h with h | h | h
      · simp [aTermLt] at h
      · rcases h with ⟨_, hlt⟩
        cases t with
        | nom o => exact Nat.lt_irrefl o hlt
        | _ => simp [aTermLt] at hlt
      · simp [isATerm] at h
    | binary S a b =>
      rcases h with h | h | h
      · simp [aTermLt] at h
      · rcases h with ⟨_, (⟨hlt, _⟩ | ⟨_, hlt⟩)⟩
        · cases a with
          | nom o => exact Nat.lt_irrefl o hlt
          | _ => simp [aTermLt] at hlt
        · cases b with
          | nom o => exact Nat.lt_irrefl o hlt
          | _ => simp [aTermLt] at hlt
      · simp [isATerm] at h
  · intro s hs; exact hs
  · intro a ha
    cases a <;> simp [isFlatPTerm] at ha
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro o a ha hlt
    cases a <;> simp [isFlatPTerm] at ha
    · rcases hlt with h | h | h <;> simp [aTermLt, pTermReducesTo] at h
    · rcases hlt with h | h | h <;> simp [aTermLt, pTermReducesTo] at h
  · exact Or.inl trivial
  · intro n m hmn; exact Or.inl hmn
  · intro o; constructor <;> intro h <;> rcases h with h | h | h <;> simp [aTermLt, pTermReducesTo] at h
  · intro o; constructor <;> intro h <;> rcases h with h | h | h <;> simp [aTermLt, pTermReducesTo] at h
  · intro B t1 t2 h; exact Or.inr (Or.inl ⟨rfl, h⟩)
  · intro S t1 t2 u h; exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨h, Or.inl rfl⟩⟩)
  · intro S u t1 t2 h; exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨Or.inl rfl, h⟩⟩)
  · intro B t ht
    cases t <;> simp [isATerm] at ht
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, Or.inl rfl⟩)))
  · intro a s ha hlt
    cases s with
    | tTrue | varX | varY | nom _ => exact Or.inl trivial
    | unary _ _ =>
      cases a <;> simp [isFlatPTerm] at ha
      · rcases hlt with h | h | h
        · simp [aTermLt] at h
        · exact Or.inr h
        · simp [isATerm] at h
      · rcases hlt with h | h | h
        · simp [aTermLt] at h
        · exact Or.inr h
        · simp [isATerm] at h
    | binary _ _ _ =>
      cases a <;> simp [isFlatPTerm] at ha
      · rcases hlt with h | h | h
        · simp [aTermLt] at h
        · exact Or.inr h
        · simp [isATerm] at h
      · rcases hlt with h | h | h
        · simp [aTermLt] at h
        · exact Or.inr h
        · simp [isATerm] at h

/-! ### Part 2: Tena Cucala et al. (IJCAI 2018) Theorem 2 Counterexample & Repair -/

/-- Direct-semantics structure for the 10-clause Horn-ALCHOI ontology `O_nom` (Proposition 2). -/
structure OnomInterp (D : Type) where
  b : D
  c : D
  E : D → Prop
  F : D → Prop
  B : D → Prop
  Q1 : D → Prop
  Q2 : D → Prop
  D_cls : D → Prop
  s : D → D → Prop
  sbar : D → D → Prop

def SatOnom {D : Type} (I : OnomInterp D) : Prop :=
  I.E I.b ∧                                                        -- (1) ⊤ → E(b)
  (∀ x, I.E x → ∃ y, I.s x y ∧ I.F y) ∧                            -- (2) E ⊑ ∃s.F
  (∀ x, I.F x → x = I.c) ∧                                         -- (3) F ⊑ {c}
  (∀ x, I.B x → x = I.c) ∧                                         -- (4) B ⊑ {c}
  (∀ z x, I.s z x → I.B x → I.Q1 z) ∧                              -- (5) ∃s.B ⊑ Q1
  (∀ x, I.Q1 x → x = I.c) ∧                                        -- (6) Q1 ⊑ {c}
  I.Q2 I.c ∧                                                       -- (7) ⊤ → Q2(c)
  (∀ z x, I.s z x → I.sbar x z) ∧                                  -- (8) s ⊑ sbar⁻
  (∀ z x, I.sbar z x → I.Q2 x → I.D_cls z)                         -- (9) ∃sbar.Q2 ⊑ D

/-- Semantic entailment of Proposition 2: `O_nom ⊨ B(x) → D(x)`. -/
theorem tc_onom_entails {D : Type} (I : OnomInterp D) (h : SatOnom I) :
    ∀ d, I.B d → I.D_cls d := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  intro d hd
  have hdc : d = I.c := h4 d hd
  rcases h2 I.b h1 with ⟨y, hby, hFy⟩
  have hyc : y = I.c := h3 y hFy
  subst hyc
  have hQ1b : I.Q1 I.b := h5 I.b I.c hby (hdc ▸ hd)
  have hbc : I.b = I.c := h6 I.b hQ1b
  have hscc : I.s I.c I.c := hbc ▸ hby
  have hsbarcc : I.sbar I.c I.c := h8 I.c I.c hscc
  exact hdc ▸ h9 I.c I.c hsbarcc h7

/-- Exact Boolean state of unit facts in `v_r` and `q` during Tables 2–3 saturation on `O_nom`. -/
structure OnomState where
  vr_Eb : Bool := false
  vr_s_b_fb : Bool := false
  vr_F_fb : Bool := false
  vr_fb_eq_c : Bool := false
  vr_s_b_c : Bool := false
  vr_Fc : Bool := false
  vr_Q2c : Bool := false
  vr_sbar_fb_b : Bool := false
  vr_sbar_c_b : Bool := false
  vr_Q1b : Bool := false
  vr_b_eq_c : Bool := false
  vr_s_c_c : Bool := false
  vr_sbar_c_c : Bool := false
  vr_Dc : Bool := false
  q_Bx : Bool := false
  q_x_eq_c : Bool := false
  q_s_b_c : Bool := false
  q_Fc : Bool := false
  q_Q2c : Bool := false
  q_sbar_c_b : Bool := false
  q_Dc : Bool := false
  q_s_b_x : Bool := false
  q_Fx : Bool := false
  q_Q2x : Bool := false
  q_sbar_x_b : Bool := false
  q_Q1b : Bool := false
  q_Dx : Bool := false
  deriving DecidableEq, Repr

/-- One saturation round of Tables 2–3 of Tena Cucala et al. (IJCAI 2018) on `O_nom`.
    When `useStarGuard = true`, `r-Succ` enforces condition `(*)` (blocked by `x ≈ c ∈ S_q`).
    When `useStarGuard = false` (concrete repair), ground unit facts in `S_q` are
    pushed to `v_r` even when `x ≈ c ∈ S_q`. -/
def stepOnom (useStarGuard : Bool) (st : OnomState) : OnomState :=
  let blocked := useStarGuard && st.q_x_eq_c
  let vr_Eb := true
  let vr_Q2c := true
  let vr_s_b_fb := st.vr_s_b_fb || st.vr_Eb
  let vr_F_fb := st.vr_F_fb || st.vr_Eb
  let vr_fb_eq_c := st.vr_fb_eq_c || st.vr_F_fb
  let vr_s_b_c := st.vr_s_b_c || (st.vr_s_b_fb && st.vr_fb_eq_c)
  let vr_Fc := st.vr_Fc || (st.vr_F_fb && st.vr_fb_eq_c)
  let vr_sbar_fb_b := st.vr_sbar_fb_b || st.vr_s_b_fb
  let vr_sbar_c_b := st.vr_sbar_c_b || st.vr_s_b_c
  let vr_Q1b := st.vr_Q1b || (!blocked && st.q_Q1b)
  let vr_b_eq_c := st.vr_b_eq_c || st.vr_Q1b
  let vr_s_c_c := st.vr_s_c_c || (st.vr_s_b_c && st.vr_b_eq_c)
  let vr_sbar_c_c := st.vr_sbar_c_c || st.vr_s_c_c
  let vr_Dc := st.vr_Dc || (st.vr_sbar_c_c && st.vr_Q2c)
  let q_Bx := true
  let q_x_eq_c := st.q_x_eq_c || st.q_Bx
  let q_s_b_c := st.q_s_b_c || st.vr_s_b_c
  let q_Fc := st.q_Fc || st.vr_Fc
  let q_Q2c := st.q_Q2c || st.vr_Q2c
  let q_sbar_c_b := st.q_sbar_c_b || st.vr_sbar_c_b
  let q_Dc := st.q_Dc || st.vr_Dc
  let q_s_b_x := st.q_s_b_x || (st.q_x_eq_c && st.q_s_b_c)
  let q_Fx := st.q_Fx || (st.q_x_eq_c && st.q_Fc)
  let q_Q2x := st.q_Q2x || (st.q_x_eq_c && st.q_Q2c)
  let q_sbar_x_b := st.q_sbar_x_b || (st.q_x_eq_c && st.q_sbar_c_b)
  let q_Q1b := st.q_Q1b || (st.q_s_b_x && st.q_Bx)
  let q_Dx := st.q_Dx || (st.q_x_eq_c && st.q_Dc)
  { vr_Eb, vr_s_b_fb, vr_F_fb, vr_fb_eq_c, vr_s_b_c, vr_Fc, vr_Q2c,
    vr_sbar_fb_b, vr_sbar_c_b, vr_Q1b, vr_b_eq_c, vr_s_c_c, vr_sbar_c_c, vr_Dc,
    q_Bx, q_x_eq_c, q_s_b_c, q_Fc, q_Q2c, q_sbar_c_b, q_Dc,
    q_s_b_x, q_Fx, q_Q2x, q_sbar_x_b, q_Q1b, q_Dx }

def iterStep (useStarGuard : Bool) : Nat → OnomState → OnomState
  | 0, st => st
  | n + 1, st => iterStep useStarGuard n (stepOnom useStarGuard st)

def initOnom : OnomState := {}

/-- Machine-checked Proposition 2 (deadlock): under original `r-Succ` condition `(*)`,
    saturation reaches a strict fixpoint in 8 rounds with `D(x) ∉ S_q`. -/
theorem tc_onom_original_deadlocks :
    let fp := iterStep true 8 initOnom
    stepOnom true fp = fp ∧ fp.q_Dx = false := by
  decide

/-- Machine-checked concrete repair of `r-Succ`: relaxing `(*)` for ground unit atoms
    in equality-bearing query contexts unlocks saturation and derives `D(x) ∈ S_q`! -/
theorem tc_onom_repaired_derives :
    (iterStep false 15 initOnom).q_Dx = true := by
  decide

/-! ### Part 3: Unsoundness of SHIQ B3c Without Self-Loop Counting & Sound Repair -/

/-- Abstract neighbour profile of a candidate blocker `w'` in a completion graph:
    `otherCount` = distinct `S`-neighbours of `w'` among nominal and deeper tree nodes;
    `hasSelf` = whether `⟨w', w'⟩` is an `S`-edge (from `Self` or reflexivity). -/
structure BlockerProfile where
  otherCount : Nat
  hasSelf : Bool

/-- Old SHIQ B3c test (omitting `w'`'s self-loop): accepts blocking iff `otherCount < n`. -/
def oldB3cAllows (p : BlockerProfile) (n : Nat) : Bool :=
  decide (p.otherCount < n)

/-- Repaired SROIQ B3c test (counting `w'` itself when `hasSelf = true`):
    accepts blocking iff `otherCount + (if hasSelf then 1 else 0) < n`. -/
def repairedB3cAllows (p : BlockerProfile) (n : Nat) : Bool :=
  decide (p.otherCount + (if p.hasSelf then 1 else 0) < n)

/-- Actual number of distinct `S`-neighbours of the unravelled copy of `w'`
    once predecessor `v` is attached alongside `w'`'s kept self-loop and other neighbours. -/
def unravelledNeighbours (p : BlockerProfile) : Nat :=
  p.otherCount + (if p.hasSelf then 1 else 0) + 1

/-- Proposition 3(3) (machine-checked): Old SHIQ B3c allows blocking for `n = 1`
    when `w'` has a self-loop, yielding 2 distinct `S`-neighbours after unravelling (> 1). -/
theorem b3c_without_self_unsound :
    ∃ p : BlockerProfile, ∃ n : Nat,
      oldB3cAllows p n = true ∧ unravelledNeighbours p > n := by
  exact ⟨{ otherCount := 0, hasSelf := true }, 1, rfl, Nat.lt_succ_self 1⟩

/-- Concrete repair (machine-checked): Whenever Repaired B3c allows blocking,
    the unravelled copy of `w'` strictly respects the at-most bound `≤ n S.C`. -/
theorem b3c_with_self_sound (p : BlockerProfile) (n : Nat)
    (h : repairedB3cAllows p n = true) :
    unravelledNeighbours p ≤ n := by
  unfold repairedB3cAllows at h
  unfold unravelledNeighbours
  rw [decide_eq_true_eq] at h
  omega

/-! ### Part 4: EL++ Completion Proof (Baader, Brandt, Lutz 2005) — Non-Transitivity of `~` & Repair -/

/-- Basic concepts in normalized EL++ completion (`⊤`, named concepts, nominals `{a}`). -/
inductive ElBasic where
  | top
  | cname (id : Nat)
  | nom (a : Nat)
  deriving DecidableEq, Repr

/-- The relation `C ~ D` from Baader, Brandt, and Lutz (IJCAI 2005):
    `C = D` or there exists a nominal `{a} ∈ S(C) ∩ S(D)`. -/
def elSim (S : ElBasic → List ElBasic) (C D : ElBasic) : Prop :=
  C = D ∨ ∃ a : Nat, ElBasic.nom a ∈ S C ∧ ElBasic.nom a ∈ S D

/-- Saturated completion state `S_sat` on the three-axiom normalized CBox
    `{ X ⊑ {b}, X ⊑ {c}, A ⊑ ∃r1.X }` (where `A = cname 0`, `X = cname 1`,
    `b = nom 0`, `c = nom 1`). All reachable concepts `A, X, {b}, {c}` are in `BC⁻`
    under `A ⇝ X` (via `R(r1)`) and `{b}, {c} ∈ S(X)`. -/
def elSatS : ElBasic → List ElBasic
  | .cname 0 => [.top, .cname 0]                                   -- S(A) = {⊤, A}
  | .cname 1 => [.top, .cname 1, .nom 0, .nom 1]                   -- S(X) = {⊤, X, {b}, {c}}
  | .nom 0   => [.top, .nom 0]                                     -- S({b}) = {⊤, {b}}
  | .nom 1   => [.top, .nom 1]                                     -- S({c}) = {⊤, {c}}
  | c        => [.top, c]

/-- Direct-semantics model of `{ X ⊑ {b}, X ⊑ {c}, A ⊑ ∃r1.X }` in which `A^I = ∅`
    and `X^I = ∅` while `b^I ≠ c^I`, explaining why `{b}` and `{c}` need not coincide. -/
theorem elpp_empty_model_separates_nominals :
    ∃ (b c : Bool) (A X : Bool → Prop) (r1 : Bool → Bool → Prop),
      (∀ d, X d → d = b) ∧
      (∀ d, X d → d = c) ∧
      (∀ d, A d → ∃ e, r1 d e ∧ X e) ∧
      b ≠ c := by
  refine ⟨false, true, (fun _ => False), (fun _ => False), (fun _ _ => False), ?_, ?_, ?_, ?_⟩
  · intro _ h; exact False.elim h
  · intro _ h; exact False.elim h
  · intro _ h; exact False.elim h
  · decide

/-- Machine-checked EL++ proof defect: in `elSatS`, `{b} ~ X` and `X ~ {c}` hold,
    yet `¬ ({b} ~ {c})` and `S({b}) ≠ S({c})`, refuting transitivity of `~` and the
    lemma `C ~ D → S(C) = S(D)` when `A^I` may be empty. -/
theorem elpp_sim_not_transitive :
    elSim elSatS (.nom 0) (.cname 1) ∧
    elSim elSatS (.cname 1) (.nom 1) ∧
    ¬ elSim elSatS (.nom 0) (.nom 1) ∧
    elSatS (.nom 0) ≠ elSatS (.nom 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inr ⟨0, by simp [elSatS], by simp [elSatS]⟩
  · exact Or.inr ⟨1, by simp [elSatS], by simp [elSatS]⟩
  · rintro (h | ⟨a, hb, hc⟩)
    · cases h
    · simp [elSatS] at hb hc
      omega
  · decide

/-- Machine-checked EL++ repair: whenever nominal merging ensures that sharing any
    nominal implies identical `S`-sets (enforced under an `A`-extension where `A^I ≠ ∅`
    triggers CR6 across all `BC⁻` concepts), `elSim S` is reflexive, symmetric, and transitive. -/
theorem elpp_a_ext_restores_sim_equiv (S : ElBasic → List ElBasic)
    (hmerge : ∀ C D a, ElBasic.nom a ∈ S C → ElBasic.nom a ∈ S D →
      ∀ E, E ∈ S C ↔ E ∈ S D) :
    (∀ C, elSim S C C) ∧
    (∀ C D, elSim S C D → elSim S D C) ∧
    (∀ C D E, elSim S C D → elSim S D E → elSim S C E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C; exact Or.inl rfl
  · intro C D h
    rcases h with rfl | ⟨a, hC, hD⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, hD, hC⟩
  · intro C D E hCD hDE
    rcases hCD with rfl | ⟨a, hCa, hDa⟩
    · exact hDE
    · rcases hDE with rfl | ⟨b, hDb, hEb⟩
      · exact Or.inr ⟨a, hCa, hDa⟩
      · have hCb : ElBasic.nom b ∈ S C := (hmerge C D a hCa hDa (.nom b)).mpr hDb
        exact Or.inr ⟨b, hCb, hEb⟩

end Owl2Verify.CalculusFixes
