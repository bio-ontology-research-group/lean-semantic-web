import Owl2Verify.SemWeb.Full.Dol.SemDoc
/-!
  Owl2Verify.SemWeb.Full.Dol.PropLogic

  DOL 1.0, clause 10.2, Definition 3 (Propositional Logic) as an `Institution`, with all its
  laws and the satisfaction condition proved, plus the inclusive structure that 10.3 requires
  (inclusions, ∅, ∩, ∪, differences, symbols, decidability).

  Signatures are finite sets of propositional symbols drawn from a fixed finite universe `U`
  (so that equality and inclusion of signatures are decidable); signature morphisms are maps of
  symbols that are the identity outside the source signature (so that each morphism is
  determined by its action on symbols, Definition 14 "faithful"); a Σ-realization is a valuation
  that is `false` outside Σ (so that each realization is determined by its values on Σ);
  realization morphisms are pointwise implications `M1 ≤ M2` (at most one between two
  realizations), which makes minimization in 10.3.3.5 the usual circumscription.

  Also: a reader for the propositional basic OMS syntax of the annex M examples
  (`props A, B . A => B`, Hets syntax), and a heterogeneous logical environment with this single
  logic, used in `Examples`.
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-- Propositional formulas (Definition 3: "built from the propositional symbols with the usual
    connectives"). -/
inductive PForm where
  | atom (p : String)
  | top
  | bot
  | not (φ : PForm)
  | and (φ ψ : PForm)
  | or (φ ψ : PForm)
  | imp (φ ψ : PForm)
  | iff (φ ψ : PForm)
  deriving DecidableEq, Repr

namespace PForm

/-- All atoms satisfy `A`. -/
def allAtoms (A : String → Bool) : PForm → Bool
  | atom p => A p
  | top | bot => true
  | not φ => φ.allAtoms A
  | and φ ψ | or φ ψ | imp φ ψ | iff φ ψ => φ.allAtoms A && ψ.allAtoms A

/-- Replacing the propositional symbols along a map. -/
def rename (g : String → String) : PForm → PForm
  | atom p => atom (g p)
  | top => top
  | bot => bot
  | not φ => not (φ.rename g)
  | and φ ψ => and (φ.rename g) (ψ.rename g)
  | or φ ψ => or (φ.rename g) (ψ.rename g)
  | imp φ ψ => imp (φ.rename g) (ψ.rename g)
  | iff φ ψ => iff (φ.rename g) (ψ.rename g)

/-- "the standard truth-tables semantics". -/
def eval (M : String → Bool) : PForm → Bool
  | atom p => M p
  | top => true
  | bot => false
  | not φ => !φ.eval M
  | and φ ψ => φ.eval M && ψ.eval M
  | or φ ψ => φ.eval M || ψ.eval M
  | imp φ ψ => !φ.eval M || ψ.eval M
  | iff φ ψ => φ.eval M == ψ.eval M

theorem rename_id (φ : PForm) : φ.rename (fun p => p) = φ := by
  induction φ <;> simp [rename, *]

theorem rename_congr (A : String → Bool) (g1 g2 : String → String)
    (h : ∀ p, A p = true → g1 p = g2 p) : ∀ φ : PForm, φ.allAtoms A = true →
    φ.rename g1 = φ.rename g2 := by
  intro φ
  induction φ <;> simp_all [allAtoms, rename]

theorem rename_rename (f g : String → String) (φ : PForm) :
    (φ.rename f).rename g = φ.rename (fun p => g (f p)) := by
  induction φ <;> simp [rename, *]

theorem allAtoms_rename (A B : String → Bool) (g : String → String)
    (h : ∀ p, A p = true → B (g p) = true) : ∀ φ : PForm, φ.allAtoms A = true →
    (φ.rename g).allAtoms B = true := by
  intro φ
  induction φ <;> simp_all [allAtoms, rename]

theorem allAtoms_mono (A B : String → Bool) (h : ∀ p, A p = true → B p = true) :
    ∀ φ : PForm, φ.allAtoms A = true → φ.allAtoms B = true := by
  intro φ
  induction φ <;> simp_all [allAtoms]

theorem eval_rename (M : String → Bool) (g : String → String) (φ : PForm) :
    (φ.rename g).eval M = φ.eval (fun p => M (g p)) := by
  induction φ <;> simp [rename, eval, *]

theorem eval_congr (A : String → Bool) (M1 M2 : String → Bool)
    (h : ∀ p, A p = true → M1 p = M2 p) : ∀ φ : PForm, φ.allAtoms A = true →
    φ.eval M1 = φ.eval M2 := by
  intro φ
  induction φ <;> simp_all [allAtoms, eval]

end PForm

section PL
variable (U : List String)

/-- PL signatures over the universe `U`. -/
abbrev PSig := { f : String → Bool // ∀ s, f s = true → s ∈ U }

/-- PL signature morphisms: symbol maps from `A` into `B`, identity outside `A`. -/
abbrev PMor (A B : PSig U) :=
  { g : String → String // (∀ p, A.1 p = true → B.1 (g p) = true) ∧ ∀ p, A.1 p = false → g p = p }

/-- PL Σ-realizations: valuations, `false` outside Σ. -/
abbrev PReal (A : PSig U) := { M : String → Bool // ∀ p, A.1 p = false → M p = false }

/-- Definition 3: the institution of propositional logic. -/
def PL : Institution where
  Sig := PSig U
  Mor := PMor U
  idM := fun _ => ⟨fun p => p, fun _ h => h, fun _ _ => rfl⟩
  compM := fun {A _ _} f g => ⟨fun p => if A.1 p then g.1 (f.1 p) else p,
    fun p h => by simp only [h, ↓reduceIte]; exact g.2.1 _ (f.2.1 p h),
    fun p h => by simp [h]⟩
  id_comp := fun {A _} f => by
    apply Subtype.ext; funext p
    cases h : A.1 p <;> simp [h, f.2.2 p]
  comp_id := fun {A _} f => by
    apply Subtype.ext; funext p
    cases h : A.1 p <;> simp [h, f.2.2 p]
  assoc := fun {A _ _ _} f g h => by
    apply Subtype.ext; funext p
    cases hp : A.1 p <;> simp [hp, f.2.1 p]
  Sen := fun A => { φ : PForm // φ.allAtoms A.1 = true }
  senMap := fun f φ => ⟨φ.1.rename f.1, PForm.allAtoms_rename _ _ _ f.2.1 φ.1 φ.2⟩
  senMap_id := fun φ => Subtype.ext (PForm.rename_id φ.1)
  senMap_comp := fun {A _ _} f g φ => by
    apply Subtype.ext
    show φ.1.rename _ = (φ.1.rename f.1).rename g.1
    rw [PForm.rename_rename]
    exact PForm.rename_congr A.1 _ _ (fun p hp => by simp [hp]) φ.1 φ.2
  Real := PReal U
  RHom := fun M1 M2 => PLift (∀ p, M1.1 p = true → M2.1 p = true)
  rid := fun _ => ⟨fun _ h => h⟩
  rcomp := fun f g => ⟨fun p h => g.down p (f.down p h)⟩
  rid_comp := fun _ => rfl
  rcomp_id := fun _ => rfl
  reduct := fun {A _} f M => ⟨fun p => A.1 p && M.1 (f.1 p), fun p h => by simp [h]⟩
  reduct_id := fun {A} M => by
    apply Subtype.ext; funext p
    cases h : A.1 p <;> simp [h, M.2 p]
  reduct_comp := fun {A _ _} f g M => by
    apply Subtype.ext; funext p
    cases h : A.1 p <;> simp [h, f.2.1 p]
  sat := fun M φ => φ.1.eval M.1 = true
  satCond := fun {A _} f M φ => by
    show (φ.1.rename f.1).eval M.1 = true ↔ φ.1.eval (fun p => A.1 p && M.1 (f.1 p)) = true
    rw [PForm.eval_rename]
    rw [PForm.eval_congr A.1 (fun p => M.1 (f.1 p)) (fun p => A.1 p && M.1 (f.1 p))
      (fun p hp => by simp [hp]) φ.1 φ.2]

/-- Equality of PL signatures is decided on the universe. -/
def psigDecEq (A B : PSig U) : Decidable (A = B) :=
  if h : U.all (fun s => A.1 s == B.1 s) = true then
    isTrue (by
      apply Subtype.ext; funext s
      rw [List.all_eq_true] at h
      cases ha : A.1 s <;> cases hb : B.1 s
      · rfl
      · have := h s (B.2 s hb); simp [ha, hb] at this
      · have := h s (A.2 s ha); simp [ha, hb] at this
      · rfl)
  else
    isFalse (fun e => h (by subst e; simp))

/-- Inclusion of PL signatures is decided on the universe. -/
def psigDecIncl (A B : PSig U) : Decidable (∀ s, A.1 s = true → B.1 s = true) :=
  if h : U.all (fun s => !A.1 s || B.1 s) = true then
    isTrue (fun s hs => by
      rw [List.all_eq_true] at h
      have := h s (A.2 s hs); simp [hs] at this; exact this)
  else
    isFalse (fun hi => h (by rw [List.all_eq_true]; intro s _; cases ha : A.1 s <;> simp [ha, hi s]))

/-- The inclusive structure of PL (Definitions 12-14, differences, symbols). -/
def PLincl : Inclusive (PL U) where
  incl := fun A B => ∀ s, A.1 s = true → B.1 s = true
  incl_refl := fun _ _ h => h
  incl_trans := fun h1 h2 s h => h2 s (h1 s h)
  incl_antisymm := fun {A B} h1 h2 => by
    apply Subtype.ext; funext s
    cases ha : A.1 s <;> cases hb : B.1 s
    · rfl
    · have := h2 s hb; simp [ha] at this
    · have := h1 s ha; simp [hb] at this
    · rfl
  inclMor := fun h => ⟨fun p => p, fun p hp => h p hp, fun _ _ => rfl⟩
  inclMor_refl := fun _ => rfl
  inclMor_trans := fun {A _ _} _ _ => by
    apply Subtype.ext; funext p
    show p = (if A.1 p then p else p)
    cases A.1 p <;> rfl
  empty := ⟨fun _ => false, fun _ h => by cases h⟩
  empty_least := fun _ _ h => by cases h
  emptyMor_unique := fun f g => by
    apply Subtype.ext; funext p
    rw [f.2.2 p rfl, g.2.2 p rfl]
  inter := fun A B => ⟨fun s => A.1 s && B.1 s, fun s h => A.2 s (by simp_all)⟩
  inter_lb1 := fun _ _ s h => by simp_all
  inter_lb2 := fun _ _ s h => by simp_all
  inter_glb := fun h1 h2 s h => by simp [h1 s h, h2 s h]
  union := fun A B => ⟨fun s => A.1 s || B.1 s, fun s h => by
    cases ha : A.1 s
    · simp [ha] at h; exact B.2 s h
    · exact A.2 s ha⟩
  union_ub1 := fun _ _ s h => by simp [h]
  union_ub2 := fun _ _ s h => by simp [h]
  union_lub := fun {A B _} h1 h2 s h => by
    cases ha : A.1 s
    · simp [ha] at h; exact h2 s h
    · exact h1 s ha
  senIncl_inj := fun _ φ ψ h => by
    apply Subtype.ext
    have := congrArg Subtype.val h
    simpa [PL, PForm.rename_id] using this
  diff := fun A B => ⟨fun s => A.1 s && !B.1 s, fun s h => A.2 s (by simp_all)⟩
  diff_sub := fun _ _ s h => by simp_all
  diff_disj := fun A B => by
    apply Subtype.ext; funext s
    show (A.1 s && !B.1 s && B.1 s) = false
    cases B.1 s <;> simp
  diff_greatest := fun {A B C} h1 h2 s h => by
    have := congrArg (fun X : PSig U => X.1 s) h2
    simp only at this
    show (A.1 s && !B.1 s) = true
    simp [h1 s h]
    simpa [h] using this
  Sym := String
  decSym := inferInstance
  syms := fun A s => A.1 s = true
  symMap := fun f s => f.1 s
  symMap_mem := fun f s h => f.2.1 s h
  syms_incl := fun h s hs => h s hs
  symMap_incl := fun _ _ _ => rfl
  symMap_faithful := fun f g h => by
    apply Subtype.ext; funext s
    cases hs : (Subtype.val _ : String → Bool) s
    · rw [f.2.2 s hs, g.2.2 s hs]
    · exact h s hs
  decSig := psigDecEq U
  decIncl := psigDecIncl U

end PL

/-! ## Reading the propositional basic OMS of annex M (Hets syntax) -/

/-- Tokens of the propositional basic OMS syntax. -/
inductive PTok where
  | ident (s : String)
  | dot | comma | lp | rp | andT | orT | impT | iffT | notT | trueT | falseT
  deriving DecidableEq, Repr

/-- An identifier character. -/
def isIdChar (c : Char) : Bool := isLetterOrDigit c || c == '_'

/-- Tokenize (structural on the character list with fuel = its length); `%%` comments and
    `%(...)%` annotations are skipped. -/
def ptokenize : Nat → List Char → Option (List PTok)
  | 0, _ => some []
  | _, [] => some []
  | n + 1, c :: cs =>
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then ptokenize n cs
    else if c == '%' then
      match cs with
      | '%' :: rest => ptokenize n (rest.dropWhile (· != '\n'))
      | '(' :: rest =>
        let rest' := (rest.dropWhile (· != ')')).drop 2
        ptokenize n rest'
      | _ => none
    else if c == '.' then (ptokenize n cs).map (PTok.dot :: ·)
    else if c == ',' then (ptokenize n cs).map (PTok.comma :: ·)
    else if c == '(' then (ptokenize n cs).map (PTok.lp :: ·)
    else if c == ')' then (ptokenize n cs).map (PTok.rp :: ·)
    else if c == '∧' then (ptokenize n cs).map (PTok.andT :: ·)
    else if c == '∨' then (ptokenize n cs).map (PTok.orT :: ·)
    else if c == '¬' then (ptokenize n cs).map (PTok.notT :: ·)
    else if c == '→' then (ptokenize n cs).map (PTok.impT :: ·)
    else if c == '↔' then (ptokenize n cs).map (PTok.iffT :: ·)
    else if c == '⊥' then (ptokenize n cs).map (PTok.falseT :: ·)
    else if c == '⊤' then (ptokenize n cs).map (PTok.trueT :: ·)
    else if c == '/' then
      match cs with
      | '\\' :: rest => (ptokenize n rest).map (PTok.andT :: ·)
      | _ => none
    else if c == '\\' then
      match cs with
      | '/' :: rest => (ptokenize n rest).map (PTok.orT :: ·)
      | _ => none
    else if c == '=' then
      match cs with
      | '>' :: rest => (ptokenize n rest).map (PTok.impT :: ·)
      | _ => none
    else if c == '<' then
      match cs with
      | '=' :: '>' :: rest => (ptokenize n rest).map (PTok.iffT :: ·)
      | _ => none
    else if c == '-' || c == '−' then
      match cs with
      | '>' :: rest | '→' :: rest => (ptokenize n rest).map (PTok.impT :: ·)
      | _ => none
    else if isIdChar c then
      let (w, rest) := (c :: cs).span isIdChar
      let s := String.ofList w
      let t := if s == "not" then PTok.notT else if s == "true" then PTok.trueT
        else if s == "false" then PTok.falseT else PTok.ident s
      (ptokenize n rest).map (t :: ·)
    else none

/-- Formula parser (precedence: `<=>` < `=>` (right associative) < `\/` < `/\` < `not`), by
    fuel. Returns the formula and the remaining tokens. -/
def pform : Nat → List PTok → Option (PForm × List PTok)
  | 0, _ => none
  | n + 1, ts => do
    let (a, r) ← pimp n ts
    match r with
    | .iffT :: r' => do let (b, r'') ← pform n r'; pure (.iff a b, r'')
    | _ => pure (a, r)
where
  pimp : Nat → List PTok → Option (PForm × List PTok)
    | 0, _ => none
    | n + 1, ts => do
      let (a, r) ← por n ts
      match r with
      | .impT :: r' => do let (b, r'') ← pimp n r'; pure (.imp a b, r'')
      | _ => pure (a, r)
  por : Nat → List PTok → Option (PForm × List PTok)
    | 0, _ => none
    | n + 1, ts => do
      let (a, r) ← pand n ts
      porRest n a r
  porRest : Nat → PForm → List PTok → Option (PForm × List PTok)
    | 0, _, _ => none
    | n + 1, a, .orT :: r => do let (b, r') ← pand n r; porRest n (.or a b) r'
    | _ + 1, a, r => some (a, r)
  pand : Nat → List PTok → Option (PForm × List PTok)
    | 0, _ => none
    | n + 1, ts => do
      let (a, r) ← pnot n ts
      pandRest n a r
  pandRest : Nat → PForm → List PTok → Option (PForm × List PTok)
    | 0, _, _ => none
    | n + 1, a, .andT :: r => do let (b, r') ← pnot n r; pandRest n (.and a b) r'
    | _ + 1, a, r => some (a, r)
  pnot : Nat → List PTok → Option (PForm × List PTok)
    | 0, _ => none
    | n + 1, .notT :: r => do let (a, r') ← pnot n r; pure (.not a, r')
    | _ + 1, .ident s :: r => some (.atom s, r)
    | _ + 1, .trueT :: r => some (.top, r)
    | _ + 1, .falseT :: r => some (.bot, r)
    | n + 1, .lp :: r => do
      let (a, r') ← pform n r
      match r' with
      | .rp :: r'' => pure (a, r'')
      | _ => none
    | _, _ => none

/-- `props A, B, ...` declarations followed by `. φ` sentences: declared symbols and sentences. -/
def pbasic : Nat → List PTok → Option (List String × List PForm)
  | 0, _ => none
  | _, [] => some ([], [])
  | n + 1, .ident kw :: r =>
    if kw == "props" || kw == "prop" then do
      let (ids, r') ← pids n r
      let (ds, fs) ← pbasic n r'
      pure (ids ++ ds, fs)
    else none
  | n + 1, .dot :: r => do
    let (φ, r') ← pform n r
    let (ds, fs) ← pbasic n r'
    pure (ds, φ :: fs)
  | _, _ => none
where
  pids : Nat → List PTok → Option (List String × List PTok)
    | 0, _ => none
    | n + 1, .ident s :: .comma :: r => do let (ids, r') ← pids n r; pure (s :: ids, r')
    | _ + 1, .ident s :: r => some ([s], r)
    | _, _ => none

/-- Read a propositional basic OMS. -/
def readProp (s : String) : Option (List String × List PForm) := do
  let cs := s.toList
  let ts ← ptokenize cs.length cs
  pbasic (4 * ts.length + 4) ts

/-- The atoms of a formula. -/
def PForm.atoms : PForm → List String
  | .atom p => [p]
  | .top | .bot => []
  | .not φ => φ.atoms
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.atoms ++ ψ.atoms

theorem PForm.allAtoms_of_atoms (A : String → Bool) :
    ∀ φ : PForm, (∀ p ∈ φ.atoms, A p = true) → φ.allAtoms A = true := by
  intro φ
  induction φ <;> simp_all [PForm.atoms, PForm.allAtoms]

/-- `semBasic` for PL: the result signature is the local signature together with the declared
    symbols and the symbols occurring in the sentences (4.2: in signature-free use "a signature can
    be obtained a posteriori by collecting all non-logical symbols occurring in the sentences");
    every symbol must belong to the universe. -/
def plBasic (U : List String) (S : PSig U) (b : BasicOMS) :
    Option (Σ' (S' : PSig U), (∀ s, S.1 s = true → S'.1 s = true) ×' (List PForm)) := do
  let (ds, fs) ← readProp b.text
  let new := ds ++ fs.flatMap PForm.atoms
  if h : new.all (fun s => U.contains s) = true then
    let S' : PSig U := ⟨fun s => S.1 s || new.contains s, fun s hs => by
      cases h1 : S.1 s
      · simp [h1] at hs
        rw [List.all_eq_true] at h
        simpa using h s hs
      · exact S.2 s h1⟩
    pure ⟨S', fun s hs => by simp [S', hs], fs⟩
  else none

theorem plBasic_atoms (U : List String) (S : PSig U) (b : BasicOMS) S' hS fs
    (h : plBasic U S b = some ⟨S', hS, fs⟩) : ∀ φ ∈ fs, φ.allAtoms S'.1 = true := by
  unfold plBasic at h
  cases hr : readProp b.text with
  | none => simp [hr] at h
  | some r =>
    obtain ⟨ds, fs0⟩ := r
    simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      cases h
      intro φ hφ
      apply PForm.allAtoms_of_atoms
      intro p hp
      simp only [List.contains_append, Bool.or_eq_true]
      right; right
      simp only [List.contains_eq_any_beq, List.any_flatMap, List.any_eq_true, beq_iff_eq]
      exact ⟨φ, hφ, p, hp, rfl⟩
    · cases h

end Owl2Verify.SemWeb.Full.Dol
