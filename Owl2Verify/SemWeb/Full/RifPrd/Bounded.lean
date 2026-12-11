import Owl2Verify.SemWeb.Full.RifPrd.Safeness

/-!
# RIF-PRD Part 11 (completion pass): boundedness and variable safeness as relations (§4.1.3)

The definitions of §4.1.3 are recursive through "f' = And(c[1]...c[i-1] c[i+1]...c[n])" and,
for an atomic formula a, through "v is bound in the conjunctive formula f = And(a)", so they are
not structural recursions. `Safeness.lean` computes them with fuel (`varBound`, `termBound`,
`varSafe`). Here they are stated literally as inductive relations (the least relations closed
under the clauses of the definitions), and the fuel functions are proved SOUND for them: whatever
the fuel, a `true` answer is a derivation of the relation. (Completeness of the standard fuel
`fuelFor` is not proved.)
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section BoundRel
variable {C : Type} [DecidableEq C] (P : BindingPatterns C)

mutual
/-- §4.1.3 Definition (Boundedness), terms: "An external term External(f(t[1],...,t[n])) is
bound in a condition formula, if and only if f has a valid binding pattern (p[1], ..., p[n])
and, for all j, 1 ≤ j ≤ n, such that p[j]=b, t[j] is bound in the formula." A variable term is
bound when the variable is; constants and (ground) lists are bound (modelling choice of
`termBound`, observation O8). -/
inductive TermBoundR : Term C → Formula C → Prop
  | const (c : C) (f : Formula C) : TermBoundR (.const c) f
  | list (ts : List (Term C)) (f : Formula C) : TermBoundR (.list ts) f
  | var {v : Var} {f : Formula C} : VarBoundR v f → TermBoundR (.var v) f
  | ext {g : C} {args : List (Term C)} {f : Formula C} (pat : List BP) :
      pat ∈ P g args.length → pat.length = args.length →
      (∀ pt ∈ pat.zip args, pt.1 = BP.b → TermBoundR pt.2 f) → TermBoundR (.pos g args) f

/-- §4.1.3 Definition (Boundedness), variables. -/
inductive VarBoundR : Var → Formula C → Prop
  /-- "a is neither an equality nor an external predicate, and v occurs as an argument in a" -/
  | atomArg {v : Var} {a : Atomic C} : a.isEqOrExt = false → v ∈ a.argVars →
      VarBoundR v (.atomic a)
  /-- "or v is bound in the conjunctive formula f = And(a)" -/
  | atomAnd {v : Var} {a : Atomic C} : VarBoundR v (.and [.atomic a]) → VarBoundR v (.atomic a)
  /-- And(c[1]...c[n]), n ≥ 1: "v is bound in at least one of the conjuncts" -/
  | andConj {v : Var} {cs : List (Formula C)} {c : Formula C} : c ∈ cs → VarBoundR v c →
      VarBoundR v (.and cs)
  /-- "v occurs as the j-th argument in a conjunct, c[i], that is an externally defined
  predicate, and the j-th position in a binding pattern that is associated with c[i] is u, and
  all the arguments that occur, in c[i], in positions with value b in the same binding pattern
  are bound in f' = And(c[1]...c[i-1] c[i+1]...c[n])" -/
  | andExt {v : Var} {cs : List (Formula C)} (i : Nat) {p : C} {args : List (Term C)}
      (pat : List BP) : cs[i]? = some (.atomic (.external p args)) →
      pat ∈ P p args.length → pat.length = args.length →
      (∃ pt ∈ pat.zip args, pt.1 = BP.u ∧ pt.2 = .var v) →
      (∀ pt ∈ pat.zip args, pt.1 = BP.b → TermBoundR pt.2 (.and (cs.eraseIdx i))) →
      VarBoundR v (.and cs)
  /-- "v occurs in a conjunct, c[i], that is an equality formula, and v occurs as the term on one
  side of the equality, and the term on the other side of the equality is bound in f'" (v on
  the left) -/
  | andEqL {v : Var} {cs : List (Formula C)} (i : Nat) {r : Term C} :
      cs[i]? = some (.atomic (.equal (.var v) r)) → TermBoundR r (.and (cs.eraseIdx i)) →
      VarBoundR v (.and cs)
  /-- the same, v on the right -/
  | andEqR {v : Var} {cs : List (Formula C)} (i : Nat) {l : Term C} :
      cs[i]? = some (.atomic (.equal l (.var v))) → TermBoundR l (.and (cs.eraseIdx i)) →
      VarBoundR v (.and cs)
  /-- "v is bound in a disjunction formula, if and only if v is bound in every disjunct where it
  occurs" -/
  | or {v : Var} {cs : List (Formula C)} : (∀ c ∈ cs, v ∈ c.vars → VarBoundR v c) →
      VarBoundR v (.or cs)
  /-- "v is bound in an existential formula, Exists v[1],...,v[n] (f'), n ≥ 1, if and only if v is
  bound in f'" -/
  | ex {v : Var} {xs : List Var} {f : Formula C} : VarBoundR v f → VarBoundR v (.ex xs f)
end

/-- §4.1.3 Definition (Variable safeness), as an inductive relation. -/
inductive VarSafeR : Var → Formula C → Prop
  /-- "f is an atomic formula and f is not an equality formula in which both terms are variables
  and v occurs in f" -/
  | atomic {v : Var} {a : Atomic C} : a.isVarEq = none → v ∈ a.allVars → VarSafeR v (.atomic a)
  /-- "f is a conjunction ... and v is safe in at least one conjunct in f" -/
  | andConj {v : Var} {cs : List (Formula C)} {c : Formula C} : c ∈ cs → VarSafeR v c →
      VarSafeR v (.and cs)
  /-- "or v occurs in a conjunct, c[i], that is an equality formula in which both terms are
  variables, and v occurs as the term on one side of the equality, and the variable on the other
  side of the equality is safe in f'" (v on the left) -/
  | andEqL {v : Var} {cs : List (Formula C)} (i : Nat) {y : Var} :
      cs[i]? = some (.atomic (.equal (.var v) (.var y))) → VarSafeR y (.and (cs.eraseIdx i)) →
      VarSafeR v (.and cs)
  /-- the same, v on the right -/
  | andEqR {v : Var} {cs : List (Formula C)} (i : Nat) {x : Var} :
      cs[i]? = some (.atomic (.equal (.var x) (.var v))) → VarSafeR x (.and (cs.eraseIdx i)) →
      VarSafeR v (.and cs)
  /-- "f is a disjunction, and v is safe in every disjunct" -/
  | or {v : Var} {cs : List (Formula C)} : (∀ c ∈ cs, VarSafeR v c) → VarSafeR v (.or cs)
  /-- "f is an existential formula, f = Exists v[1],...,v[n] (f'), n ≥ 1, and v is safe in f'" -/
  | ex {v : Var} {xs : List Var} {f : Formula C} : VarSafeR v f → VarSafeR v (.ex xs f)

/-- `isVar` decides equality with a variable term. -/
theorem Term.isVar_eq {v : Var} : ∀ {t : Term C}, t.isVar v = true → t = .var v
  | .var x, h => by simp [Term.isVar] at h; subst h; rfl
  | .const _, h | .list _, h | .pos _ _, h => by simp [Term.isVar] at h

/-- Soundness of the fuel-bounded boundedness check: for every fuel `k`, a `true` answer of
`termBound`/`varBound` is an instance of the relation. -/
theorem bound_sound : ∀ k : Nat,
    (∀ (t : Term C) (f : Formula C), termBound P k t f = true → TermBoundR P t f) ∧
    (∀ (v : Var) (f : Formula C), varBound P k v f = true → VarBoundR P v f)
  | 0 => ⟨fun _ _ h => by simp [termBound] at h, fun _ _ h => by simp [varBound] at h⟩
  | k + 1 => by
    obtain ⟨ihT, ihV⟩ := bound_sound k
    refine ⟨fun t f h => ?_, fun v f h => ?_⟩
    · cases t with
      | const c => exact .const c f
      | list ts => exact .list ts f
      | var x => simp only [termBound] at h; exact .var (ihV _ _ h)
      | pos g args =>
        simp only [termBound, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          List.all_eq_true, Bool.or_eq_true] at h
        obtain ⟨pat, hp, hl, hall⟩ := h
        exact .ext pat hp hl (fun pt hpt hb => (hall pt hpt).elim (fun hu => by rw [hb] at hu; cases hu) (fun h' => ihT _ _ h'))
    · cases f with
      | atomic a =>
        simp only [varBound, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_iff_mem] at h
        rcases h with ⟨h1, h2⟩ | h
        · exact .atomArg h1 h2
        · exact .atomAnd (ihV _ _ h)
      | and cs =>
        cases cs with
        | nil => simp [varBound] at h
        | cons c cs' =>
          simp only [varBound, Bool.or_eq_true, List.any_eq_true] at h
          rcases h with ⟨c', hc', hb⟩ | ⟨i, _, hi⟩
          · exact .andConj hc' (ihV _ _ hb)
          · revert hi
            generalize hci : (c :: cs')[i]? = ci
            intro hi
            match ci, hi with
            | some (.atomic (.external p args)), hi =>
              simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                Bool.or_eq_true] at hi
              obtain ⟨pat, hp, ⟨hl, ⟨pt, hpt, hu, hv⟩⟩, hall⟩ := hi
              exact .andExt i pat hci hp hl ⟨pt, hpt, hu, Term.isVar_eq hv⟩
                (fun pt hpt hb => (hall pt hpt).elim (fun hu => by rw [hb] at hu; cases hu) (fun h' => ihT _ _ h'))
            | some (.atomic (.equal l r)), hi =>
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hi
              rcases hi with ⟨hl, hr⟩ | ⟨hr, hl⟩
              · rw [Term.isVar_eq hl] at hci; exact .andEqL i hci (ihT _ _ hr)
              · rw [Term.isVar_eq hr] at hci; exact .andEqR i hci (ihT _ _ hl)
            | some (.atomic (.atom _ _)), hi | some (.atomic (.member _ _)), hi
            | some (.atomic (.subclass _ _)), hi | some (.atomic (.frame _ _)), hi
            | some (.and _), hi | some (.or _), hi | some (.not _), hi | some (.ex _ _), hi
            | none, hi => simp at hi
      | or cs =>
        simp only [varBound, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.contains_iff_mem] at h
        refine .or fun c hc hv => ?_
        rcases h c hc with h' | h'
        · simp_all
        · exact ihV _ _ h'
      | ex xs f' => simp only [varBound] at h; exact .ex (ihV _ _ h)
      | not _ => simp [varBound] at h

/-- `Bound` (standard fuel) implies the relation of §4.1.3. -/
theorem Bound_sound (v : Var) (f : Formula C) (h : Bound P v f = true) : VarBoundR P v f :=
  (bound_sound P _).2 v f h

/-- Soundness of the fuel-bounded safeness check. -/
theorem varSafe_sound : ∀ (k : Nat) (v : Var) (f : Formula C), varSafe k v f = true → VarSafeR v f
  | 0, _, _, h => by simp [varSafe] at h
  | k + 1, v, f, h => by
    cases f with
    | atomic a =>
      simp only [varSafe, Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_iff_mem] at h
      exact .atomic h.1 h.2
    | and cs =>
      cases cs with
      | nil => simp [varSafe] at h
      | cons c cs' =>
        simp only [varSafe, Bool.or_eq_true, List.any_eq_true] at h
        rcases h with ⟨c', hc', hb⟩ | ⟨i, _, hi⟩
        · exact .andConj hc' (varSafe_sound k _ _ hb)
        · revert hi
          generalize hci : (c :: cs')[i]? = ci
          intro hi
          match ci, hi with
          | some (.atomic a), hi =>
            cases a with
            | equal l r =>
              cases l <;> cases r <;> simp [Atomic.isVarEq] at hi
              rename_i x y
              rcases hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
              · exact .andEqL i hci (varSafe_sound k _ _ hs)
              · exact .andEqR i hci (varSafe_sound k _ _ hs)
            | _ => simp [Atomic.isVarEq] at hi
          | some (.and _), hi | some (.or _), hi | some (.not _), hi | some (.ex _ _), hi
          | none, hi => simp at hi
    | or cs =>
      simp only [varSafe, List.all_eq_true] at h
      exact .or fun c hc => varSafe_sound k _ _ (h c hc)
    | ex xs f' => simp only [varSafe] at h; exact .ex (varSafe_sound k _ _ h)
    | not _ => simp [varSafe] at h

/-- `Safe` (standard fuel) implies the relation of §4.1.3. -/
theorem Safe_sound (v : Var) (f : Formula C) (h : Safe v f = true) : VarSafeR v f :=
  varSafe_sound _ v f h

/-- Negation binds nothing: "an universally quantified (rule) variable is never bound or safe in a
condition formula as a consequence of occurring in a negative formula". -/
theorem not_bound (v : Var) (f : Formula C) : ¬ VarBoundR P v (.not f) := by
  intro h; cases h

theorem not_safe (v : Var) (f : Formula C) : ¬ VarSafeR v (.not f) := by
  intro h; cases h

end BoundRel

end Owl2Verify.SemWeb.Full.RifPrd
