import Owl2Verify.SemWeb.Full.RifPrd.Syntax

/-!
# RIF-PRD Part 2: operational semantics of condition formulas (Section 2.2)

* Built-ins and datatypes are a PARAMETER (`Builtins`): which constants are in datatype symbol
  spaces, when two such constants "have the same value", the evaluation of external functions
  (partial: `none` = no value, e.g. an error case left unspecified by RIF-DTB) and of external
  predicates.
* `MatchesU B U Φ σ ψ` is §2.2.1 "σ matches ψ to Φ" with the values that the existential clause
  may assign to new variables restricted to `U`; the specification's relation is `Matches`
  (`U` = all ground terms).
* `matchB` is an executable matcher in which `U` is a finite list `L` of candidate ground terms;
  `matchB_iff` proves that it decides `MatchesU B (· ∈ L)` on fact sets that satisfy two of the
  state conditions of §2.2.2.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- PARAMETER: the datatypes and external functions/predicates of [RIF-DTB] (and user externals).
* `isDatatype c`: c is "a constant in a symbol space that is a data type";
* `sameValue c d`: two such constants "have the same value" (assumed an equivalence; not used
  as a hypothesis anywhere below);
* `evalFun f args`: "the externally defined results of interpreting a function with ground
  arguments" (`none`: no value);
* `evalPred p args`: "the external definition maps σ(ψ) to t (or true)";
* `isAction p`: p is a "ground atomic builtin action" (§3.2 rule 5, §6). -/
structure Builtins (C : Type) where
  isDatatype : C → Bool
  sameValue : C → C → Bool
  evalFun : C → List (GTerm C) → Option (GTerm C)
  evalPred : C → List (GTerm C) → Bool
  isAction : C → Bool

/-- §2.2.1 Definition (Ground Substitution), as a partial map from variables to ground terms
(Dom(σ) = the variables mapped to `some`). The spec's finiteness of Dom(σ) is not enforced. -/
abbrev GSubst (C : Type) := Var → Option (GTerm C)

/-- §2.2.1 Definition (Substitution): "a function σ from Var to Term such that the set
{x ∈ Var | x ≠ σ(x)} is finite", with that finite set listed in `dom`. -/
structure Substitution (C : Type) where
  map : Var → Term C
  dom : List Var
  finite : ∀ x, map x ≠ .var x → x ∈ dom

/-- §2.2.1 Definition (Ground Substitution) for a general substitution: "∀ x ∈ Dom(σ),
Var(σ(x)) = ∅" (here with no positional terms either, per the erratum text of §2.2.1). -/
def Substitution.IsGround {C : Type} (σ : Substitution C) : Prop :=
  ∀ x ∈ σ.dom, ∃ g : GTerm C, σ.map x = g.toTerm

/-- The empty ground substitution. -/
def GSubst.empty {C : Type} : GSubst C := fun _ => none

/-- Extension of a ground substitution by one binding. -/
def GSubst.update {C : Type} (σ : GSubst C) (x : Var) (g : GTerm C) : GSubst C :=
  fun y => if y = x then some g else σ y

/-- §2.2.1 "σ' extends σ in such a way that σ' agrees with σ where σ is defined". -/
def Extends {C : Type} (σ σ' : GSubst C) : Prop := ∀ x g, σ x = some g → σ' x = some g

section Inst
variable {C : Type} (B : Builtins C)

mutual
/-- §2.2.1 σ(t): substitute σ(x) for every x ∈ Var(t) and replace every externally defined
term by "the externally defined results of interpreting a function with ground arguments".
`none` when a variable is unbound or an external function has no value. -/
def Term.inst (σ : GSubst C) : Term C → Option (GTerm C)
  | .const c => some (.const c)
  | .var x => σ x
  | .list ts => match Term.instL σ ts with
      | some gs => some (.list gs)
      | none => none
  | .pos f args => match Term.instL σ args with
      | some gs => B.evalFun f gs
      | none => none
/-- `Term.inst` over a list. -/
def Term.instL (σ : GSubst C) : List (Term C) → Option (List (GTerm C))
  | [] => some []
  | t :: ts => match Term.inst σ t, Term.instL σ ts with
      | some g, some gs => some (g :: gs)
      | _, _ => none
end

/-- σ applied to a list of slots. -/
def slotsInst (σ : GSubst C) : List (Term C × Term C) → Option (List (GTerm C × GTerm C))
  | [] => some []
  | (k, v) :: s => match Term.inst B σ k, Term.inst B σ v, slotsInst σ s with
      | some k', some v', some s' => some ((k', v') :: s')
      | _, _, _ => none

/-- §2.2.1 σ(ψ) for an atomic formula ψ. -/
def Atomic.inst (σ : GSubst C) : Atomic C → Option (GAtom C)
  | .atom p args => (Term.instL B σ args).map (GAtom.atom p)
  | .external p args => (Term.instL B σ args).map (GAtom.external p)
  | .equal a b => match Term.inst B σ a, Term.inst B σ b with
      | some x, some y => some (.equal x y)
      | _, _ => none
  | .member a b => match Term.inst B σ a, Term.inst B σ b with
      | some x, some y => some (.member x y)
      | _, _ => none
  | .subclass a b => match Term.inst B σ a, Term.inst B σ b with
      | some x, some y => some (.subclass x y)
      | _, _ => none
  | .frame o s => match Term.inst B σ o, slotsInst B σ s with
      | some o', some s' => some (.frame o' s')
      | _, _ => none

end Inst

/-! ### Variables at any depth (a technical device for the executable matcher) -/

section AllVars
variable {C : Type}

mutual
/-- Variables occurring anywhere in a term, including inside list terms (Var(list) = ∅ in the
spec because list elements must be ground). -/
def Term.allVars : Term C → List Var
  | .const _ => []
  | .var x => [x]
  | .list ts => Term.allVarsL ts
  | .pos _ args => Term.allVarsL args
/-- `allVars` over a list. -/
def Term.allVarsL : List (Term C) → List Var
  | [] => []
  | t :: ts => t.allVars ++ Term.allVarsL ts
end

/-- `allVars` of slots. -/
def slotAllVars : List (Term C × Term C) → List Var
  | [] => []
  | (k, v) :: s => k.allVars ++ v.allVars ++ slotAllVars s

/-- `allVars` of an atomic formula. -/
def Atomic.allVars : Atomic C → List Var
  | .atom _ args => Term.allVarsL args
  | .external _ args => Term.allVarsL args
  | .equal a b => a.allVars ++ b.allVars
  | .member a b => a.allVars ++ b.allVars
  | .subclass a b => a.allVars ++ b.allVars
  | .frame o s => o.allVars ++ slotAllVars s

mutual
/-- Every variable occurring in a formula (free or existentially bound), at any depth. -/
def Formula.allVars : Formula C → List Var
  | .atomic a => a.allVars
  | .and fs => Formula.allVarsL fs
  | .or fs => Formula.allVarsL fs
  | .not f => f.allVars
  | .ex xs f => xs ++ f.allVars
/-- `allVars` over a list of formulas. -/
def Formula.allVarsL : List (Formula C) → List Var
  | [] => []
  | f :: fs => f.allVars ++ Formula.allVarsL fs
end

mutual
theorem Term.vars_sub : ∀ (t : Term C) x, x ∈ t.vars → x ∈ t.allVars
  | .const _, _, h => by simp [Term.vars] at h
  | .var _, _, h => by simpa [Term.vars, Term.allVars] using h
  | .list _, _, h => by simp [Term.vars] at h
  | .pos _ args, x, h => by
      simp only [Term.vars, Term.allVars] at h ⊢; exact Term.varsL_sub args x h
theorem Term.varsL_sub : ∀ (ts : List (Term C)) x, x ∈ Term.varsL ts → x ∈ Term.allVarsL ts
  | [], _, h => by simp [Term.varsL] at h
  | t :: ts, x, h => by
      simp only [Term.varsL, Term.allVarsL, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Term.vars_sub t x h)
      · exact Or.inr (Term.varsL_sub ts x h)
end

theorem slotVars_sub : ∀ (s : List (Term C × Term C)) x, x ∈ slotVars s → x ∈ slotAllVars s
  | [], _, h => by simp [slotVars] at h
  | (k, v) :: s, x, h => by
      simp only [slotVars, slotAllVars, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (Term.vars_sub k x h))
      · exact Or.inl (Or.inr (Term.vars_sub v x h))
      · exact Or.inr (slotVars_sub s x h)

theorem Atomic.vars_sub (a : Atomic C) (x : Var) (h : x ∈ a.vars) : x ∈ a.allVars := by
  cases a with
  | atom _ args => exact Term.varsL_sub args x h
  | external _ args => exact Term.varsL_sub args x h
  | equal a b =>
      simp only [Atomic.vars, Atomic.allVars, List.mem_append] at h ⊢
      exact h.imp (Term.vars_sub a x) (Term.vars_sub b x)
  | member a b =>
      simp only [Atomic.vars, Atomic.allVars, List.mem_append] at h ⊢
      exact h.imp (Term.vars_sub a x) (Term.vars_sub b x)
  | subclass a b =>
      simp only [Atomic.vars, Atomic.allVars, List.mem_append] at h ⊢
      exact h.imp (Term.vars_sub a x) (Term.vars_sub b x)
  | frame o s =>
      simp only [Atomic.vars, Atomic.allVars, List.mem_append] at h ⊢
      exact h.imp (Term.vars_sub o x) (slotVars_sub s x)

mutual
theorem Formula.vars_sub : ∀ (f : Formula C) x, x ∈ f.vars → x ∈ f.allVars
  | .atomic a, x, h => Atomic.vars_sub a x h
  | .and fs, x, h => Formula.varsL_sub fs x h
  | .or fs, x, h => Formula.varsL_sub fs x h
  | .not f, x, h => Formula.vars_sub f x h
  | .ex xs f, x, h => by
      simp only [Formula.vars, List.mem_filter] at h
      simp only [Formula.allVars, List.mem_append]
      exact Or.inr (Formula.vars_sub f x h.1)
theorem Formula.varsL_sub : ∀ (fs : List (Formula C)) x, x ∈ Formula.varsL fs → x ∈ Formula.allVarsL fs
  | [], _, h => by simp [Formula.varsL] at h
  | f :: fs, x, h => by
      simp only [Formula.varsL, Formula.allVarsL, List.mem_append] at h ⊢
      exact h.imp (Formula.vars_sub f x) (Formula.varsL_sub fs x)
end

end AllVars

/-! ### 2.2.1 Matching substitution -/

section Matching
variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- "l[1[i]] and l[2[i]] are both constants in symbol spaces that are data types and they have the
same value" (also used for the third equality clause). -/
def dtSame : GTerm C → GTerm C → Bool
  | .const a, .const b => B.isDatatype a && B.isDatatype b && B.sameValue a b
  | _, _ => false

/-- §2.2.1 second equality clause: "σ(t[1]) and σ(t[2]) are list terms with the same length n≥0
and, for all i ..., either l[1[i]] and l[2[i]] are both constants in symbol spaces that are data
types and they have the same value, or l[1[i]] = l[2[i]] ∈ Φ". (Same length and position-wise
condition, stated by recursion on the two lists.) -/
inductive ListEqPW (Φ : List (GAtom C)) : List (GTerm C) → List (GTerm C) → Prop
  | nil : ListEqPW Φ [] []
  | cons {a b as bs} : (dtSame B a b = true ∨ GAtom.equal a b ∈ Φ) → ListEqPW Φ as bs →
      ListEqPW Φ (a :: as) (b :: bs)

/-- §2.2.1 Definition (Matching substitution), atomic case, stated on the ground atomic formula
σ(ψ). The clauses:
* `mem`: "σ(ψ) ∈ Φ";
* `frameSplit`: "ψ is a frame with multiple slots, o[s[1]->v[1]...s[n]->v[n]], n > 1, and there is
  one i, 1≤i≤n, such that σ matches the conjunction And(o[s[i]->v[i]] o[s[1]->v[1]...s[i-1]->v[i-1]
  s[i+1]->v[i+1]...s[n]->v[n]]) to Φ";
* `eqSame`, `eqList`, `eqDt`: the three equality clauses ("the same ground term"; lists; "constants
  in symbol spaces that are data types and they have the same value");
* `memberSub`: "ψ is a membership formula o # c, and there is a ground term c' such that σ
  matches the conjunction And(o#c' c'##c) to Φ";
* `ext`: "ψ is an external atomic formula and the external definition maps σ(ψ) to t". -/
inductive AtomHolds (Φ : List (GAtom C)) : GAtom C → Prop
  | mem {g} : g ∈ Φ → AtomHolds Φ g
  | frameSplit {o : GTerm C} {s : List (GTerm C × GTerm C)} (i : Nat) (hi : i < s.length) :
      1 < s.length → AtomHolds Φ (.frame o [s[i]]) → AtomHolds Φ (.frame o (s.eraseIdx i)) →
      AtomHolds Φ (.frame o s)
  | eqSame {t} : AtomHolds Φ (.equal t t)
  | eqList {l1 l2} : ListEqPW B Φ l1 l2 → AtomHolds Φ (.equal (.list l1) (.list l2))
  | eqDt {a b} : dtSame B (.const a) (.const b) = true → AtomHolds Φ (.equal (.const a) (.const b))
  | memberSub {o c : GTerm C} (c' : GTerm C) :
      AtomHolds Φ (.member o c') → AtomHolds Φ (.subclass c' c) → AtomHolds Φ (.member o c)
  | ext {p args} : B.evalPred p args = true → AtomHolds Φ (.external p args)

mutual
/-- §2.2.1 Definition (Matching substitution), with the values given to new variables by the
existential clause restricted to `U`.
* atomic ψ: σ(ψ) is defined and one of the atomic clauses holds (`AtomHolds`);
* "ψ is Not(f) and σ does not match the condition formula f to Φ";
* "ψ is And(f[1] ... f[n]) and either n = 0 or ∀ i, 1 ≤ i ≤ n, σ matches f[i] to Φ";
* "ψ is Or(f[1] ... f[n]) and n > 0 and ∃ i, 1 ≤ i ≤ n, such that σ matches f[i] to Φ";
* "ψ is Exists ?v[1] ... ?v[n] (f), and there is a substitution σ' that extends σ in such a way
  that σ' agrees with σ where σ is defined, and Var(f) ⊆ Dom(σ'); and σ' matches f to Φ". -/
def MatchesU (U : GTerm C → Prop) (Φ : List (GAtom C)) : GSubst C → Formula C → Prop
  | σ, .atomic a => ∃ g, a.inst B σ = some g ∧ AtomHolds B Φ g
  | σ, .and fs => MatchesAllU U Φ σ fs
  | σ, .or fs => MatchesAnyU U Φ σ fs
  | σ, .not f => ¬ MatchesU U Φ σ f
  | σ, .ex _ f => ∃ σ' : GSubst C, Extends σ σ' ∧ (∀ x ∈ f.vars, (σ' x).isSome = true) ∧
      (∀ x g, σ x = none → σ' x = some g → U g) ∧ MatchesU U Φ σ' f
/-- Conjunction clause. -/
def MatchesAllU (U : GTerm C → Prop) (Φ : List (GAtom C)) : GSubst C → List (Formula C) → Prop
  | _, [] => True
  | σ, f :: fs => MatchesU U Φ σ f ∧ MatchesAllU U Φ σ fs
/-- Disjunction clause (false for `Or()`). -/
def MatchesAnyU (U : GTerm C → Prop) (Φ : List (GAtom C)) : GSubst C → List (Formula C) → Prop
  | _, [] => False
  | σ, f :: fs => MatchesU U Φ σ f ∨ MatchesAnyU U Φ σ fs
end

/-- §2.2.1 "σ matches ψ to Φ" for "a ground substitution such that Var(ψ) ⊆ Dom(σ)", the
existential clause ranging over all ground terms. -/
def Matches (Φ : List (GAtom C)) (σ : GSubst C) (ψ : Formula C) : Prop :=
  (∀ x ∈ ψ.vars, (σ x).isSome = true) ∧ MatchesU B (fun _ => True) Φ σ ψ

/-! ### 2.2.2 Condition satisfaction -/

/-- §2.2.2 Definition (State of the fact base): Φ "contains no frame with multiple slots" and
1. equalities between datatype constants relate constants with the same value;
2. "for every equality formula t[1] = t[2] ∈ Φ, either t[1] is not a constant in a symbol space
   that is a data type, or t[2] is not a list term";
3. symmetry of equality between constants; 4. transitivity of equality between constants;
5. "for all triple of constants c[1], c[2], c[3], if c[1]##c[2] ∈ Φ and c[2]##c[3] ∈ Φ, then
   c[1]##c[3] ∈ Φ".
Fact sets are finite lists (states with infinitely many facts are not modelled). -/
structure IsState (Φ : List (GAtom C)) : Prop where
  noMulti : ∀ o s, GAtom.frame o s ∈ Φ → s.length ≤ 1
  eqDt : ∀ a b, GAtom.equal (.const a) (.const b) ∈ Φ → B.isDatatype a = true →
    B.isDatatype b = true → B.sameValue a b = true
  eqNotDtList : ∀ a l, GAtom.equal (.const a) (.list l) ∈ Φ → B.isDatatype a = false
  eqSymm : ∀ a b, GAtom.equal (.const a) (.const b) ∈ Φ → GAtom.equal (.const b) (.const a) ∈ Φ
  eqTrans : ∀ a b c, GAtom.equal (.const a) (.const b) ∈ Φ →
    GAtom.equal (.const b) (.const c) ∈ Φ → GAtom.equal (.const a) (.const c) ∈ Φ
  subTrans : ∀ a b c, GAtom.subclass (.const a) (.const b) ∈ Φ →
    GAtom.subclass (.const b) (.const c) ∈ Φ → GAtom.subclass (.const a) (.const c) ∈ Φ

/-- §2.2.2 Definition (Condition satisfaction): "ψ is satisfied in a state of the fact base, w,
if and only if w is represented by a set of ground atomic formulas Φ, and there is a ground
substitution σ that matches ψ to Φ". -/
def Satisfied (Φ : List (GAtom C)) (ψ : Formula C) : Prop :=
  IsState B Φ ∧ ∃ σ, Matches B Φ σ ψ

/-! ### Executable matcher -/

/-- Decision procedure for `AtomHolds` (correct on fact sets without multi-slot frames and with a
transitive `##`, theorem `atomHoldsB_iff`). -/
def atomHoldsB (Φ : List (GAtom C)) : GAtom C → Bool
  | .frame o s => decide (GAtom.frame o s ∈ Φ) ||
      (decide (1 < s.length) && s.all (fun kv => decide (GAtom.frame o [kv] ∈ Φ)))
  | .equal a b => decide (GAtom.equal a b ∈ Φ) || decide (a = b) || dtSame B a b ||
      (match a, b with
       | .list l1, .list l2 => listEqB l1 l2
       | _, _ => false)
  | .member o c => decide (GAtom.member o c ∈ Φ) || Φ.any (fun h => match h with
      | .subclass c' c'' => decide (c'' = c) && decide (GAtom.member o c' ∈ Φ)
      | _ => false)
  | .external p args => decide (GAtom.external p args ∈ Φ) || B.evalPred p args
  | g => decide (g ∈ Φ)
where
  /-- Decision procedure for `ListEqPW`. -/
  listEqB : List (GTerm C) → List (GTerm C) → Bool
    | [], [] => true
    | a :: as, b :: bs => (dtSame B a b || decide (GAtom.equal a b ∈ Φ)) && listEqB as bs
    | _, _ => false

/-- All extensions of σ that leave the variables in `xs` unbound or bind them to an element of
`L` (other variables untouched). -/
def extensions (L : List (GTerm C)) (σ : GSubst C) : List Var → List (GSubst C)
  | [] => [σ]
  | x :: xs => (extensions L σ xs).flatMap fun τ => τ :: L.map (fun g => τ.update x g)

/-- Variables a candidate extension may bind: those occurring in f and unbound in σ. -/
def newVars (σ : GSubst C) (f : Formula C) : List Var := f.allVars.filter fun x => (σ x).isNone

mutual
/-- Executable §2.2.1 matching, with existential witnesses drawn from the finite list `L`. -/
def matchB (L : List (GTerm C)) (Φ : List (GAtom C)) : GSubst C → Formula C → Bool
  | σ, .atomic a => match a.inst B σ with
      | some g => atomHoldsB B Φ g
      | none => false
  | σ, .and fs => matchAllB L Φ σ fs
  | σ, .or fs => matchAnyB L Φ σ fs
  | σ, .not f => !matchB L Φ σ f
  | σ, .ex _ f => (extensions L σ (newVars σ f)).any fun σ' =>
      f.vars.all (fun x => (σ' x).isSome) && matchB L Φ σ' f
/-- Conjunction. -/
def matchAllB (L : List (GTerm C)) (Φ : List (GAtom C)) : GSubst C → List (Formula C) → Bool
  | _, [] => true
  | σ, f :: fs => matchB L Φ σ f && matchAllB L Φ σ fs
/-- Disjunction. -/
def matchAnyB (L : List (GTerm C)) (Φ : List (GAtom C)) : GSubst C → List (Formula C) → Bool
  | _, [] => false
  | σ, f :: fs => matchB L Φ σ f || matchAnyB L Φ σ fs
end

/-- Executable condition satisfaction: some ground substitution over `L` matches ψ. -/
def satisfiedB (L : List (GTerm C)) (Φ : List (GAtom C)) (ψ : Formula C) : Bool :=
  matchB B L Φ GSubst.empty (.ex [] ψ)

end Matching

/-! ### Correctness of the executable matcher -/

section Correct
variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- Hypotheses on Φ under which `atomHoldsB` decides `AtomHolds`: no multi-slot frames (a state
condition of §2.2.2) and `##` transitive on all ground terms (§2.2.2 requires it for constants
only). -/
structure ExecOK (Φ : List (GAtom C)) : Prop where
  noMulti : ∀ o s, GAtom.frame o s ∈ Φ → s.length ≤ 1
  subTrans : ∀ a b c, GAtom.subclass a b ∈ Φ → GAtom.subclass b c ∈ Φ → GAtom.subclass a c ∈ Φ

theorem listEqB_iff (Φ : List (GAtom C)) :
    ∀ l1 l2, atomHoldsB.listEqB B Φ l1 l2 = true ↔ ListEqPW B Φ l1 l2
  | [], [] => by simp [atomHoldsB.listEqB]; exact ListEqPW.nil
  | [], _ :: _ => by simp [atomHoldsB.listEqB]; intro h; cases h
  | _ :: _, [] => by simp [atomHoldsB.listEqB]; intro h; cases h
  | a :: as, b :: bs => by
      simp only [atomHoldsB.listEqB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        listEqB_iff Φ as bs]
      constructor
      · rintro ⟨h1, h2⟩; exact ListEqPW.cons h1 h2
      · intro h; cases h with
        | cons h1 h2 => exact ⟨h1, h2⟩

theorem atomHolds_subclass {Φ : List (GAtom C)} {a b : GTerm C}
    (h : AtomHolds B Φ (.subclass a b)) : GAtom.subclass a b ∈ Φ := by
  cases h with
  | mem h => exact h

theorem mem_eraseIdx_or {α : Type} :
    ∀ (l : List α) (i : Nat) (hi : i < l.length) (x : α), x ∈ l → x = l[i] ∨ x ∈ l.eraseIdx i
  | [], _, hi, _, _ => by simp at hi
  | a :: l, 0, _, x, h => by
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)
  | a :: l, i + 1, hi, x, h => by
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr (by simp [h])
      · rcases mem_eraseIdx_or l i (by simpa using hi) x h with h' | h'
        · exact Or.inl (by simpa using h')
        · exact Or.inr (by simp [h'])

theorem length_eraseIdx_lt {α : Type} :
    ∀ (l : List α) (i : Nat), i < l.length → (l.eraseIdx i).length + 1 = l.length
  | [], _, hi => by simp at hi
  | _ :: l, 0, _ => by simp
  | _ :: l, i + 1, hi => by
      simp only [List.eraseIdx_cons_succ, List.length_cons]
      have := length_eraseIdx_lt l i (by simpa using hi)
      omega

theorem frame_of_singles {Φ : List (GAtom C)} (o : GTerm C) :
    ∀ s : List (GTerm C × GTerm C), 1 < s.length → (∀ kv ∈ s, GAtom.frame o [kv] ∈ Φ) →
      AtomHolds B Φ (.frame o s)
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | a :: b :: rest, _, hall => by
      refine AtomHolds.frameSplit (s := a :: b :: rest) 0 (by simp) (by simp) ?_ ?_
      · exact AtomHolds.mem (hall a (by simp))
      · show AtomHolds B Φ (.frame o (b :: rest))
        cases rest with
        | nil => exact AtomHolds.mem (hall b (by simp))
        | cons c rest' =>
            exact frame_of_singles o (b :: c :: rest') (by simp)
              (fun kv hkv => hall kv (List.mem_cons_of_mem _ hkv))

/-- `atomHoldsB` decides the atomic clauses of §2.2.1 (under `ExecOK`). -/
theorem atomHoldsB_iff {Φ : List (GAtom C)} (hok : ExecOK Φ) (g : GAtom C) :
    atomHoldsB B Φ g = true ↔ AtomHolds B Φ g := by
  constructor
  · intro h
    cases g with
    | atom p args => exact AtomHolds.mem (by simpa [atomHoldsB] using h)
    | subclass a b => exact AtomHolds.mem (by simpa [atomHoldsB] using h)
    | external p args =>
        simp only [atomHoldsB, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact AtomHolds.mem h
        · exact AtomHolds.ext h
    | frame o s =>
        simp only [atomHoldsB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at h
        rcases h with h | ⟨h1, h2⟩
        · exact AtomHolds.mem h
        · exact frame_of_singles B o s h1 h2
    | member o c =>
        simp only [atomHoldsB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
        rcases h with h | ⟨h', hh', hm⟩
        · exact AtomHolds.mem h
        · cases h' with
          | subclass c' c'' =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
              obtain ⟨rfl, hm⟩ := hm
              exact AtomHolds.memberSub c' (AtomHolds.mem hm) (AtomHolds.mem hh')
          | _ => simp at hm
    | equal a b =>
        simp only [atomHoldsB, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with ((h | h) | h) | h
        · exact AtomHolds.mem h
        · subst h; exact AtomHolds.eqSame
        · cases a with
          | const a => cases b with
            | const b => exact AtomHolds.eqDt h
            | list _ => simp [dtSame] at h
          | list _ => simp [dtSame] at h
        · cases a with
          | const _ => cases b <;> simp at h
          | list l1 => cases b with
            | const _ => simp at h
            | list l2 => exact AtomHolds.eqList ((listEqB_iff B Φ l1 l2).1 h)
  · intro h
    induction h with
    | @mem g hg =>
        cases g <;> simp [atomHoldsB, hg]
    | @frameSplit o s i hi hlen _ _ ih1 ih2 =>
        simp only [atomHoldsB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.length_singleton, Nat.lt_irrefl, false_and, or_false,
          decide_false, Bool.false_and] at ih1 ih2 ⊢
        refine Or.inr ⟨hlen, fun kv hkv => ?_⟩
        rcases mem_eraseIdx_or s i hi kv hkv with h | h
        · subst h; simpa using ih1
        · rcases ih2 with h2 | ⟨_, h2⟩
          · have hle := hok.noMulti _ _ h2
            have hl := length_eraseIdx_lt s i hi
            match hr : s.eraseIdx i, h, h2, hle with
            | [y], h, h2, _ =>
                simp only [List.mem_singleton] at h; subst h; exact h2
            | [], h, _, _ => simp at h
            | _ :: _ :: _, _, _, hle => simp at hle
          · exact h2 kv h
    | eqSame => simp [atomHoldsB]
    | @eqList l1 l2 h =>
        simp [atomHoldsB, (listEqB_iff B Φ l1 l2).2 h]
    | @eqDt a b h => simp [atomHoldsB, h]
    | @memberSub o c c' _ hsub ih1 _ =>
        have hs := atomHolds_subclass B hsub
        simp only [atomHoldsB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ih1 ⊢
        refine Or.inr ?_
        rcases ih1 with h1 | ⟨h', hh', hm⟩
        · exact ⟨.subclass c' c, hs, by simp [h1]⟩
        · cases h' with
          | subclass c1 c2 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
              obtain ⟨rfl, hm⟩ := hm
              exact ⟨.subclass c1 c, hok.subTrans _ _ _ hh' hs, by simp [hm]⟩
          | _ => simp at hm
    | @ext p args h => simp [atomHoldsB, h]

/-! #### Irrelevance of variables that do not occur -/

mutual
theorem Term.inst_congr : ∀ (t : Term C) (σ1 σ2 : GSubst C),
    (∀ x ∈ t.allVars, σ1 x = σ2 x) → t.inst B σ1 = t.inst B σ2
  | .const _, _, _, _ => rfl
  | .var x, _, _, h => h x (by simp [Term.allVars])
  | .list ts, σ1, σ2, h => by
      simp only [Term.inst, Term.instL_congr ts σ1 σ2 (by simpa [Term.allVars] using h)]
  | .pos f args, σ1, σ2, h => by
      simp only [Term.inst, Term.instL_congr args σ1 σ2 (by simpa [Term.allVars] using h)]
theorem Term.instL_congr : ∀ (ts : List (Term C)) (σ1 σ2 : GSubst C),
    (∀ x ∈ Term.allVarsL ts, σ1 x = σ2 x) → Term.instL B σ1 ts = Term.instL B σ2 ts
  | [], _, _, _ => rfl
  | t :: ts, σ1, σ2, h => by
      simp only [Term.allVarsL, List.mem_append] at h
      simp only [Term.instL, Term.inst_congr t σ1 σ2 (fun x hx => h x (Or.inl hx)),
        Term.instL_congr ts σ1 σ2 (fun x hx => h x (Or.inr hx))]
end

theorem slotsInst_congr : ∀ (s : List (Term C × Term C)) (σ1 σ2 : GSubst C),
    (∀ x ∈ slotAllVars s, σ1 x = σ2 x) → slotsInst B σ1 s = slotsInst B σ2 s
  | [], _, _, _ => rfl
  | (k, v) :: s, σ1, σ2, h => by
      simp only [slotAllVars, List.mem_append] at h
      simp only [slotsInst, Term.inst_congr B k σ1 σ2 (fun x hx => h x (Or.inl (Or.inl hx))),
        Term.inst_congr B v σ1 σ2 (fun x hx => h x (Or.inl (Or.inr hx))),
        slotsInst_congr s σ1 σ2 (fun x hx => h x (Or.inr hx))]

theorem Atomic.inst_congr (a : Atomic C) (σ1 σ2 : GSubst C)
    (h : ∀ x ∈ a.allVars, σ1 x = σ2 x) : a.inst B σ1 = a.inst B σ2 := by
  cases a with
  | atom p args => simp only [Atomic.inst, Term.instL_congr B args σ1 σ2 h]
  | external p args => simp only [Atomic.inst, Term.instL_congr B args σ1 σ2 h]
  | equal a b =>
      simp only [Atomic.allVars, List.mem_append] at h
      simp only [Atomic.inst, Term.inst_congr B a σ1 σ2 (fun x hx => h x (Or.inl hx)),
        Term.inst_congr B b σ1 σ2 (fun x hx => h x (Or.inr hx))]
  | member a b =>
      simp only [Atomic.allVars, List.mem_append] at h
      simp only [Atomic.inst, Term.inst_congr B a σ1 σ2 (fun x hx => h x (Or.inl hx)),
        Term.inst_congr B b σ1 σ2 (fun x hx => h x (Or.inr hx))]
  | subclass a b =>
      simp only [Atomic.allVars, List.mem_append] at h
      simp only [Atomic.inst, Term.inst_congr B a σ1 σ2 (fun x hx => h x (Or.inl hx)),
        Term.inst_congr B b σ1 σ2 (fun x hx => h x (Or.inr hx))]
  | frame o s =>
      simp only [Atomic.allVars, List.mem_append] at h
      simp only [Atomic.inst, Term.inst_congr B o σ1 σ2 (fun x hx => h x (Or.inl hx)),
        slotsInst_congr B s σ1 σ2 (fun x hx => h x (Or.inr hx))]

/-- One direction of the existential case of `MatchesU_congr`, given the result for the body. -/
theorem ex_transfer (U : GTerm C → Prop) (Φ : List (GAtom C)) (xs : List Var) (f : Formula C)
    (ih : ∀ τ1 τ2 : GSubst C, (∀ x ∈ f.allVars, τ1 x = τ2 x) →
      (MatchesU B U Φ τ1 f → MatchesU B U Φ τ2 f))
    (σ1 σ2 : GSubst C) (h : ∀ x ∈ (Formula.ex xs f).allVars, σ1 x = σ2 x) :
    MatchesU B U Φ σ1 (.ex xs f) → MatchesU B U Φ σ2 (.ex xs f) := by
  rintro ⟨σ1', hext, hcov, hU, hm⟩
  have hocc : ∀ x ∈ f.allVars, σ1 x = σ2 x := fun x hx =>
    h x (by simp [Formula.allVars, hx])
  refine ⟨fun x => if x ∈ f.allVars then σ1' x else σ2 x, ?_, ?_, ?_, ?_⟩
  · intro x g hx
    by_cases hm' : x ∈ f.allVars
    · simp only [hm', if_true]; exact hext x g (by rw [hocc x hm']; exact hx)
    · simp only [hm', if_false]; exact hx
  · intro x hx
    simp only [Formula.vars_sub f x hx, if_true]; exact hcov x hx
  · intro x g hx hg
    by_cases hm' : x ∈ f.allVars
    · simp only [hm', if_true] at hg; exact hU x g (by rw [hocc x hm']; exact hx) hg
    · simp only [hm', if_false] at hg; rw [hx] at hg; cases hg
  · exact ih σ1' _ (fun x hx => by simp [hx]) hm

mutual
/-- Matching depends only on the values of the variables that occur in the formula. -/
theorem MatchesU_congr (U : GTerm C → Prop) (Φ : List (GAtom C)) : ∀ (ψ : Formula C)
    (σ1 σ2 : GSubst C), (∀ x ∈ ψ.allVars, σ1 x = σ2 x) →
    (MatchesU B U Φ σ1 ψ ↔ MatchesU B U Φ σ2 ψ)
  | .atomic a, σ1, σ2, h => by
      simp only [MatchesU, Atomic.inst_congr B a σ1 σ2 h]
  | .and fs, σ1, σ2, h => by
      simp only [MatchesU]; exact MatchesAllU_congr U Φ fs σ1 σ2 h
  | .or fs, σ1, σ2, h => by
      simp only [MatchesU]; exact MatchesAnyU_congr U Φ fs σ1 σ2 h
  | .not f, σ1, σ2, h => by
      simp only [MatchesU]; rw [MatchesU_congr U Φ f σ1 σ2 h]
  | .ex xs f, σ1, σ2, h => by
      have ih : ∀ τ1 τ2 : GSubst C, (∀ x ∈ f.allVars, τ1 x = τ2 x) →
          (MatchesU B U Φ τ1 f → MatchesU B U Φ τ2 f) :=
        fun τ1 τ2 hτ => (MatchesU_congr U Φ f τ1 τ2 hτ).1
      exact ⟨ex_transfer B U Φ xs f ih σ1 σ2 h,
        ex_transfer B U Φ xs f ih σ2 σ1 (fun x hx => (h x hx).symm)⟩
theorem MatchesAllU_congr (U : GTerm C → Prop) (Φ : List (GAtom C)) :
    ∀ (fs : List (Formula C)) (σ1 σ2 : GSubst C), (∀ x ∈ Formula.allVarsL fs, σ1 x = σ2 x) →
    (MatchesAllU B U Φ σ1 fs ↔ MatchesAllU B U Φ σ2 fs)
  | [], _, _, _ => by simp [MatchesAllU]
  | f :: fs, σ1, σ2, h => by
      simp only [Formula.allVarsL, List.mem_append] at h
      simp only [MatchesAllU]
      rw [MatchesU_congr U Φ f σ1 σ2 (fun x hx => h x (Or.inl hx)),
        MatchesAllU_congr U Φ fs σ1 σ2 (fun x hx => h x (Or.inr hx))]
theorem MatchesAnyU_congr (U : GTerm C → Prop) (Φ : List (GAtom C)) :
    ∀ (fs : List (Formula C)) (σ1 σ2 : GSubst C), (∀ x ∈ Formula.allVarsL fs, σ1 x = σ2 x) →
    (MatchesAnyU B U Φ σ1 fs ↔ MatchesAnyU B U Φ σ2 fs)
  | [], _, _, _ => by simp [MatchesAnyU]
  | f :: fs, σ1, σ2, h => by
      simp only [Formula.allVarsL, List.mem_append] at h
      simp only [MatchesAnyU]
      rw [MatchesU_congr U Φ f σ1 σ2 (fun x hx => h x (Or.inl hx)),
        MatchesAnyU_congr U Φ fs σ1 σ2 (fun x hx => h x (Or.inr hx))]
end

/-! #### The enumeration of extensions is sound and complete -/

theorem extensions_sound (L : List (GTerm C)) (σ : GSubst C) :
    ∀ (xs : List Var) (τ : GSubst C), τ ∈ extensions L σ xs →
      (∀ x, x ∉ xs → τ x = σ x) ∧ (∀ x g, τ x = some g → σ x = some g ∨ g ∈ L)
  | [], τ, h => by
      simp only [extensions, List.mem_singleton] at h; subst h
      exact ⟨fun _ _ => rfl, fun _ _ h => Or.inl h⟩
  | x :: xs, τ, h => by
      simp only [extensions, List.mem_flatMap, List.mem_cons, List.mem_map] at h
      obtain ⟨τ0, h0, h1⟩ := h
      obtain ⟨ih1, ih2⟩ := extensions_sound L σ xs τ0 h0
      rcases h1 with rfl | ⟨g, hg, rfl⟩
      · exact ⟨fun y hy => ih1 y (fun h => hy (List.mem_cons_of_mem _ h)), ih2⟩
      · refine ⟨fun y hy => ?_, fun y g' hy => ?_⟩
        · have hyx : y ≠ x := fun e => hy (e ▸ List.mem_cons_self ..)
          simp only [GSubst.update, hyx, if_false]
          exact ih1 y (fun h => hy (List.mem_cons_of_mem _ h))
        · by_cases hyx : y = x
          · simp only [GSubst.update, hyx, if_true, Option.some.injEq] at hy
            exact Or.inr (hy ▸ hg)
          · simp only [GSubst.update, hyx, if_false] at hy; exact ih2 y g' hy

theorem extensions_complete (L : List (GTerm C)) (σ : GSubst C) :
    ∀ (xs : List Var) (τ : GSubst C), (∀ x ∈ xs, σ x = none) → (∀ x, x ∉ xs → τ x = σ x) →
      (∀ x ∈ xs, ∀ g, τ x = some g → g ∈ L) → τ ∈ extensions L σ xs
  | [], τ, _, h1, _ => by
      simp only [extensions, List.mem_singleton]
      funext y; exact h1 y (by simp)
  | x :: xs, τ, hnone, h1, h2 => by
      simp only [extensions, List.mem_flatMap, List.mem_cons, List.mem_map]
      let τ0 : GSubst C := fun y => if y = x then (if x ∈ xs then τ y else σ y) else τ y
      have hτ0 : τ0 ∈ extensions L σ xs := by
        refine extensions_complete L σ xs τ0 (fun y hy => hnone y (List.mem_cons_of_mem _ hy))
          (fun y hy => ?_) (fun y hy g hg => ?_)
        · by_cases hyx : y = x
          · subst hyx; simp [τ0, hy]
          · simp only [τ0, hyx, if_false]
            exact h1 y (by simp [hyx, hy])
        · by_cases hyx : y = x
          · subst hyx; simp only [τ0, hy, if_true] at hg
            exact h2 y (by simp) g hg
          · simp only [τ0, hyx, if_false] at hg
            exact h2 y (List.mem_cons_of_mem _ hy) g hg
      refine ⟨τ0, hτ0, ?_⟩
      by_cases hx : x ∈ xs
      · left; funext y; by_cases hyx : y = x
        · subst hyx; simp [τ0, hx]
        · simp [τ0, hyx]
      · cases hτx : τ x with
        | none =>
            left; funext y; by_cases hyx : y = x
            · subst hyx; simp [τ0, hx, hτx, hnone y (by simp)]
            · simp [τ0, hyx]
        | some g =>
            right; refine ⟨g, h2 x (by simp) g hτx, ?_⟩
            funext y; by_cases hyx : y = x
            · subst hyx; simp [GSubst.update, hτx]
            · simp [GSubst.update, τ0, hyx]

/-! #### Main correctness theorem -/

mutual
/-- `matchB` decides §2.2.1 matching with existential witnesses restricted to `L`. -/
theorem matchB_iff (L : List (GTerm C)) (Φ : List (GAtom C)) (hok : ExecOK Φ) :
    ∀ (ψ : Formula C) (σ : GSubst C), matchB B L Φ σ ψ = true ↔ MatchesU B (· ∈ L) Φ σ ψ
  | .atomic a, σ => by
      simp only [matchB, MatchesU]
      cases h : a.inst B σ with
      | none => simp
      | some g => simp [atomHoldsB_iff B hok g]
  | .and fs, σ => by simp only [matchB, MatchesU]; exact matchAllB_iff L Φ hok fs σ
  | .or fs, σ => by simp only [matchB, MatchesU]; exact matchAnyB_iff L Φ hok fs σ
  | .not f, σ => by
      simp only [matchB, MatchesU, Bool.not_eq_true', ← matchB_iff L Φ hok f σ]
      cases matchB B L Φ σ f <;> simp
  | .ex xs f, σ => by
      simp only [matchB, MatchesU, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
      constructor
      · rintro ⟨τ, hτ, hcov, hm⟩
        have hnone : ∀ x ∈ newVars σ f, σ x = none := fun x hx => by
          simp only [newVars, List.mem_filter, Option.isNone_iff_eq_none] at hx; exact hx.2
        obtain ⟨hs1, hs2⟩ := extensions_sound L σ (newVars σ f) τ hτ
        refine ⟨τ, fun x g hx => ?_, hcov, fun x g hx hg => ?_, (matchB_iff L Φ hok f τ).1 hm⟩
        · by_cases hn : x ∈ newVars σ f
          · rw [hnone x hn] at hx; cases hx
          · rw [hs1 x hn]; exact hx
        · rcases hs2 x g hg with h | h
          · rw [hx] at h; cases h
          · exact h
      · rintro ⟨σ', hext, hcov, hU, hm⟩
        let ks := newVars σ f
        let τ : GSubst C := fun x => if x ∈ ks then σ' x else σ x
        have hagree : ∀ x ∈ f.allVars, σ' x = τ x := by
          intro x hx
          by_cases hk : x ∈ ks
          · simp [τ, hk]
          · simp only [τ, hk, if_false]
            simp only [ks, newVars, List.mem_filter, hx, true_and, Option.isNone_iff_eq_none] at hk
            cases hσ : σ x with
            | none => exact absurd hσ hk
            | some g => exact hext x g hσ
        have hτ : τ ∈ extensions L σ ks := by
          refine extensions_complete L σ ks τ (fun x hx => ?_) (fun x hx => by simp [τ, hx])
            (fun x hx g hg => ?_)
          · simp only [ks, newVars, List.mem_filter, Option.isNone_iff_eq_none] at hx; exact hx.2
          · simp only [τ, hx, if_true] at hg
            have hσ : σ x = none := by
              simp only [ks, newVars, List.mem_filter, Option.isNone_iff_eq_none] at hx
              exact hx.2
            exact hU x g hσ hg
        refine ⟨τ, hτ, fun x hx => ?_, ?_⟩
        · rw [← hagree x (Formula.vars_sub f x hx)]; exact hcov x hx
        · exact (matchB_iff L Φ hok f τ).2 ((MatchesU_congr B _ Φ f σ' τ hagree).1 hm)
theorem matchAllB_iff (L : List (GTerm C)) (Φ : List (GAtom C)) (hok : ExecOK Φ) :
    ∀ (fs : List (Formula C)) (σ : GSubst C),
      matchAllB B L Φ σ fs = true ↔ MatchesAllU B (· ∈ L) Φ σ fs
  | [], σ => by simp [matchAllB, MatchesAllU]
  | f :: fs, σ => by
      simp only [matchAllB, MatchesAllU, Bool.and_eq_true, matchB_iff L Φ hok f σ,
        matchAllB_iff L Φ hok fs σ]
theorem matchAnyB_iff (L : List (GTerm C)) (Φ : List (GAtom C)) (hok : ExecOK Φ) :
    ∀ (fs : List (Formula C)) (σ : GSubst C),
      matchAnyB B L Φ σ fs = true ↔ MatchesAnyU B (· ∈ L) Φ σ fs
  | [], σ => by simp [matchAnyB, MatchesAnyU]
  | f :: fs, σ => by
      simp only [matchAnyB, MatchesAnyU, Bool.or_eq_true, matchB_iff L Φ hok f σ,
        matchAnyB_iff L Φ hok fs σ]
end

/-- Satisfaction (§2.2.2) with substitution values drawn from `U`, as matching of the empty
substitution against an existential with no variables. -/
theorem satisfied_as_ex (U : GTerm C → Prop) (Φ : List (GAtom C)) (ψ : Formula C) :
    MatchesU B U Φ GSubst.empty (.ex [] ψ) ↔
      ∃ σ : GSubst C, (∀ x ∈ ψ.vars, (σ x).isSome = true) ∧ (∀ x g, σ x = some g → U g) ∧
        MatchesU B U Φ σ ψ := by
  constructor
  · rintro ⟨σ', _, hcov, hU, hm⟩; exact ⟨σ', hcov, fun x g h => hU x g rfl h, hm⟩
  · rintro ⟨σ', hcov, hU, hm⟩
    exact ⟨σ', fun _ _ h => by simp [GSubst.empty] at h, hcov, fun x g _ h => hU x g h, hm⟩

/-- `satisfiedB` decides (the matching part of) §2.2.2 condition satisfaction with values in `L`;
with `L` containing every value, this is `Satisfied` minus the state conditions. -/
theorem satisfiedB_iff (L : List (GTerm C)) (Φ : List (GAtom C)) (hok : ExecOK Φ)
    (ψ : Formula C) :
    satisfiedB B L Φ ψ = true ↔
      ∃ σ : GSubst C, (∀ x ∈ ψ.vars, (σ x).isSome = true) ∧ (∀ x g, σ x = some g → g ∈ L) ∧
        MatchesU B (· ∈ L) Φ σ ψ := by
  rw [satisfiedB, matchB_iff B L Φ hok, satisfied_as_ex]

/-- `MatchesU` is monotone in the witness domain on formulas without negation. -/
theorem MatchesU_mono_atomic {U V : GTerm C → Prop} {Φ : List (GAtom C)} {σ : GSubst C}
    {a : Atomic C} : MatchesU B U Φ σ (.atomic a) ↔ MatchesU B V Φ σ (.atomic a) := by
  simp [MatchesU]

end Correct

end Owl2Verify.SemWeb.Full.RifPrd
