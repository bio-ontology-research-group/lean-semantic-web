import Owl2Verify.SemWeb.Full.RifPrd.Rules

/-!
# RIF-PRD Part 6: safeness, normalisation, well-formed groups and documents
(Sections 4.1.3, 4.1.4, 4.2.2, 5.1, 5.2)

* Binding patterns are a PARAMETER (`BindingPatterns`), with the RIF-DTB defaults of §4.1.3 as
  `dtbPatterns`.
* Boundedness and variable safeness are recursive definitions whose recursion goes through
  "f' = And(c[1]...c[i-1] c[i+1]...c[n])" and, for an atomic formula, through "And(a)"; they are
  computed with fuel (`fuelFor`, three times the size of the formula plus 6; when fuel runs out the
  answer is `false`, i.e. not bound / not safe).
* The normal form of §4.1.3 (renaming apart, pulling existentials to the front, disjunctive normal
  form, negated existentials kept as literals and normalised separately) is `normalize`.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### 4.1.3 Binding patterns -/

/-- §4.1.3 Definition (Binding pattern): "p[i]=b or p[i]=u ... b stands for a "bound" and u
stands for an "unbound" argument". -/
inductive BP where
  | b | u
  deriving DecidableEq, Repr

/-- PARAMETER: "Each external function or predicate has an associated list of valid binding
patterns" (indexed by the operator constant and the arity). -/
abbrev BindingPatterns (C : Type) := C → Nat → List (List BP)

/-- §4.1.3 the binding patterns of [RIF-DTB]: "Every function or predicate f defined in [RIF-DTB]
has a valid binding pattern for each of its schemas with only the symbol b ...; In addition, the
external predicate pred:iri-string has the valid binding patterns (b, u) and (u, b) and the external
predicate pred:list-contains has the valid binding pattern (b, u). The functions and predicates
defined in [RIF-DTB] have no other valid binding patterns." `isDtb f n`: f/n is a schema of
RIF-DTB (PARAMETER). -/
def dtbPatterns {C : Type} [DecidableEq C] (isDtb : C → Nat → Bool) (iriString listContains : C) :
    BindingPatterns C := fun f n =>
  (if isDtb f n then [List.replicate n BP.b] else [])
  ++ (if f = iriString ∧ n = 2 then [[BP.b, BP.u], [BP.u, BP.b]] else [])
  ++ (if f = listContains ∧ n = 2 then [[BP.b, BP.u]] else [])

section Bound
variable {C : Type} [DecidableEq C] (P : BindingPatterns C)

/-- Size of a formula (number of nodes, terms counted by their size). -/
def Term.size {C : Type} : Term C → Nat
  | .const _ => 1
  | .var _ => 1
  | .list ts => 1 + sizeL ts
  | .pos _ args => 1 + sizeL args
where
  /-- Size of a list of terms. -/
  sizeL : List (Term C) → Nat
    | [] => 0
    | t :: ts => Term.size t + sizeL ts

/-- Size of an atomic formula. -/
def Atomic.size {C : Type} : Atomic C → Nat
  | .atom _ args => 1 + Term.size.sizeL args
  | .external _ args => 1 + Term.size.sizeL args
  | .equal a b => 1 + a.size + b.size
  | .member a b => 1 + a.size + b.size
  | .subclass a b => 1 + a.size + b.size
  | .frame o s => 1 + o.size + (s.map fun kv => kv.1.size + kv.2.size).sum

mutual
/-- Size of a formula. -/
def Formula.size {C : Type} : Formula C → Nat
  | .atomic a => a.size
  | .and fs => 1 + Formula.sizeL fs
  | .or fs => 1 + Formula.sizeL fs
  | .not f => 1 + f.size
  | .ex _ f => 1 + f.size
/-- Size of a list of formulas. -/
def Formula.sizeL {C : Type} : List (Formula C) → Nat
  | [] => 0
  | f :: fs => f.size + Formula.sizeL fs
end

/-- Fuel used for the recursive definitions of §4.1.3 (modelling note). -/
def fuelFor (f : Formula C) : Nat := 3 * f.size + 6

/-- Direct argument positions of an atomic formula ("v occurs as an argument in a"): the arguments
of a positional atom, object and class of a membership/subclass, object, names and values of a
frame. (Variables inside positional terms are not arguments; see Observations.) -/
def Atomic.argVars : Atomic C → List Var
  | .atom _ args => args.filterMap fun t => match t with | .var x => some x | _ => none
  | .member a b => [a, b].filterMap fun t => match t with | .var x => some x | _ => none
  | .subclass a b => [a, b].filterMap fun t => match t with | .var x => some x | _ => none
  | .frame o s => (o :: (s.map fun kv => [kv.1, kv.2]).flatten).filterMap fun t =>
      match t with | .var x => some x | _ => none
  | _ => []

/-- Equality or external predicate? -/
def Atomic.isEqOrExt : Atomic C → Bool
  | .equal _ _ | .external _ _ => true
  | _ => false

mutual
/-- §4.1.3 Definition (Boundedness), for terms: "An external term External(f(t[1],...,t[n])) is
bound in a condition formula, if and only if f has a valid binding pattern (p[1], ..., p[n]) and,
for all j, 1 ≤ j ≤ n, such that p[j]=b, t[j] is bound in the formula." A variable term is bound if
the variable is bound; constants and lists (ground) are taken to be bound (the definition is silent
on them). -/
def termBound : Nat → Term C → Formula C → Bool
  | 0, _, _ => false
  | _ + 1, .const _, _ => true
  | _ + 1, .list _, _ => true
  | k + 1, .var v, f => varBound k v f
  | k + 1, .pos g args, f => (P g args.length).any fun pat =>
      pat.length == args.length &&
      (pat.zip args).all fun pt => pt.1 == BP.u || termBound k pt.2 f
/-- §4.1.3 Definition (Boundedness), for variables in atomic formulas, conjunctions (n ≥ 1),
disjunctions and existentials. Negations bind nothing ("the two definitions ... are not extended
for negation"). -/
def varBound : Nat → Var → Formula C → Bool
  | 0, _, _ => false
  -- "a is neither an equality nor an external predicate, and v occurs as an argument in a; or v
  -- is bound in the conjunctive formula f = And(a)"
  | k + 1, v, .atomic a => (!a.isEqOrExt && a.argVars.contains v) || varBound k v (.and [.atomic a])
  | _ + 1, _, .and [] => false
  | k + 1, v, .and cs =>
      -- "v is bound in at least one of the conjuncts"
      cs.any (fun c => varBound k v c) ||
      (List.range cs.length).any fun i =>
        let rest := Formula.and (cs.eraseIdx i)
        match cs[i]? with
        -- "v occurs as the j-th argument in a conjunct, c[i], that is an externally defined
        -- predicate, and the j-th position in a binding pattern that is associated with c[i] is u,
        -- and all the arguments that occur, in c[i], in positions with value b in the same binding
        -- pattern are bound in f' = And(c[1]...c[i-1] c[i+1]...c[n])"
        | some (.atomic (.external p args)) => (P p args.length).any fun pat =>
            pat.length == args.length &&
            (pat.zip args).any (fun pt => pt.1 == BP.u && pt.2.isVar v) &&
            (pat.zip args).all (fun pt => pt.1 == BP.u || termBound k pt.2 rest)
        -- "v occurs in a conjunct, c[i], that is an equality formula, and v occurs as the term on
        -- one side of the equality, and the term on the other side of the equality is bound in f'"
        | some (.atomic (.equal l r)) =>
            (l.isVar v && termBound k r rest) || (r.isVar v && termBound k l rest)
        | _ => false
  -- "v is bound in a disjunction formula, if and only if v is bound in every disjunct where it occurs"
  | k + 1, v, .or cs => cs.all fun c => !(c.vars.contains v) || varBound k v c
  -- "v is bound in an existential formula, Exists v[1],...,v[n] (f'), n ≥ 1, iff v is bound in f'"
  | k + 1, v, .ex _ f => varBound k v f
  | _ + 1, _, .not _ => false
end

/-- An equality whose two sides are variables. -/
def Atomic.isVarEq : Atomic C → Option (Var × Var)
  | .equal (.var x) (.var y) => some (x, y)
  | _ => none

/-- §4.1.3 Definition (Variable safeness), with fuel. -/
def varSafe : Nat → Var → Formula C → Bool
  | 0, _, _ => false
  -- "f is an atomic formula and f is not an equality formula in which both terms are variables and
  -- v occurs in f"
  | _ + 1, v, .atomic a => a.isVarEq.isNone && a.allVars.contains v
  | _ + 1, _, .and [] => false
  -- "f is a conjunction ... and v is safe in at least one conjunct in f, or v occurs in a conjunct,
  -- c[i], that is an equality formula in which both terms are variables, and v occurs as the term
  -- on one side of the equality, and the variable on the other side of the equality is safe in f'"
  | k + 1, v, .and cs => cs.any (fun c => varSafe k v c) ||
      (List.range cs.length).any fun i =>
        match cs[i]? with
        | some (.atomic a) => match a.isVarEq with
          | some (x, y) => (x == v && varSafe k y (.and (cs.eraseIdx i))) ||
              (y == v && varSafe k x (.and (cs.eraseIdx i)))
          | none => false
        | _ => false
  -- "f is a disjunction, and v is safe in every disjunct"
  | k + 1, v, .or cs => cs.all fun c => varSafe k v c
  -- "f is an existential formula ... and v is safe in f'"
  | k + 1, v, .ex _ f => varSafe k v f
  | _ + 1, _, .not _ => false

/-- Bound in a formula (with the standard fuel). -/
def Bound (v : Var) (f : Formula C) : Bool := varBound P (fuelFor f) v f

/-- Safe in a formula (with the standard fuel). -/
def Safe (v : Var) (f : Formula C) : Bool := varSafe (fuelFor f) v f

end Bound

/-! ### 4.1.3 The normal form: renaming, existential prefix, disjunctive normal form -/

section Normal
variable {C : Type}

mutual
/-- Rename the free occurrences of variable x to y in a term (terms have no binders). -/
def Term.rename (x y : Var) : Term C → Term C
  | .const c => .const c
  | .var z => if z = x then .var y else .var z
  | .list ts => .list (Term.renameL x y ts)
  | .pos f args => .pos f (Term.renameL x y args)
/-- `Term.rename` over a list. -/
def Term.renameL (x y : Var) : List (Term C) → List (Term C)
  | [] => []
  | t :: ts => Term.rename x y t :: Term.renameL x y ts
end

/-- Rename in an atomic formula. -/
def Atomic.rename (x y : Var) : Atomic C → Atomic C
  | .atom p args => .atom p (Term.renameL x y args)
  | .external p args => .external p (Term.renameL x y args)
  | .equal a b => .equal (a.rename x y) (b.rename x y)
  | .member a b => .member (a.rename x y) (b.rename x y)
  | .subclass a b => .subclass (a.rename x y) (b.rename x y)
  | .frame o s => .frame (o.rename x y) (s.map fun kv => (kv.1.rename x y, kv.2.rename x y))

mutual
/-- Rename the free occurrences of x to y in a formula (stops under an existential binding x). -/
def Formula.rename (x y : Var) : Formula C → Formula C
  | .atomic a => .atomic (a.rename x y)
  | .and fs => .and (Formula.renameL x y fs)
  | .or fs => .or (Formula.renameL x y fs)
  | .not f => .not (f.rename x y)
  | .ex vs f => if vs.contains x then .ex vs f else .ex vs (f.rename x y)
/-- `Formula.rename` over a list. -/
def Formula.renameL (x y : Var) : List (Formula C) → List (Formula C)
  | [] => []
  | f :: fs => Formula.rename x y f :: Formula.renameL x y fs
end

/-- Rename a list of bound variables to fresh variables `n, n+1, ...`. -/
def renameBound : Nat → List Var → Formula C → List Var × Formula C × Nat
  | n, [], f => ([], f, n)
  | n, x :: xs, f =>
      let (ys, f', n') := renameBound (n + 1) xs (f.rename x n)
      (n :: ys, f', n')

/-- §4.1.3 transform 1 (first part): "all the quantified variables are renamed ... and given a name
that is unique in f". Every existential variable is renamed to a fresh variable `≥ n`. The size
argument `k` is a fuel bound (renaming does not change the size). -/
def renameApartK : Nat → Nat → Formula C → Formula C × Nat
  | 0, n, f => (f, n)
  | _ + 1, n, .atomic a => (.atomic a, n)
  | k + 1, n, .and fs =>
      let r := fs.foldl (fun (acc : List (Formula C) × Nat) f =>
        let (f', m) := renameApartK k acc.2 f; (acc.1 ++ [f'], m)) ([], n)
      (.and r.1, r.2)
  | k + 1, n, .or fs =>
      let r := fs.foldl (fun (acc : List (Formula C) × Nat) f =>
        let (f', m) := renameApartK k acc.2 f; (acc.1 ++ [f'], m)) ([], n)
      (.or r.1, r.2)
  | k + 1, n, .not f => let (f', m) := renameApartK k n f; (.not f', m)
  | k + 1, n, .ex vs f =>
      let (vs', f1, n1) := renameBound n vs f
      let (f2, n2) := renameApartK k n1 f1
      (.ex vs' f2, n2)

/-- Maximal variable occurring in a formula (to choose fresh names). -/
def maxVar (f : Formula C) : Nat := f.allVars.foldl max 0

/-- Renaming apart, with fresh names above every variable of f. -/
def renameApart (f : Formula C) : Formula C :=
  (renameApartK (f.size + 1) (maxVar f + 1) f).1

/-- A literal of the normal form: a positive atomic formula, or a negated sub-formula (atomic or
existential, "existential formulas that occur inside a negated formula are handled as if they were
atomic formulas"). -/
inductive Lit (C : Type) where
  | pos : Atomic C → Lit C
  | neg : Formula C → Lit C

/-- Conjunction of two DNFs (distribution). -/
def dnfAnd (a b : List (List (Lit C))) : List (List (Lit C)) :=
  a.flatMap fun x => b.map fun y => x ++ y

/-- Turn a literal into a formula. -/
def Lit.toFormula : Lit C → Formula C
  | .pos a => .atomic a
  | .neg g => .not g

/-- The formula Or(And(...) ...) of a list of clauses. -/
def clausesToFormula (d : List (List (Lit C))) : Formula C :=
  .or (d.map fun cl => .and (cl.map Lit.toFormula))

mutual
/-- Disjunctive normal form ([Mendelson97] p. 30) with polarity `pol` (negations pushed inward by
De Morgan; double negations cancel). Returns the clauses and the existential variables pulled to
the front (positive positions only). An existential under a negation is kept as a literal and
normalised separately (its own prefix and DNF). -/
def dnf : Bool → Formula C → List (List (Lit C)) × List Var
  | true, .atomic a => ([[.pos a]], [])
  | false, .atomic a => ([[.neg (.atomic a)]], [])
  | true, .and fs => dnfAndL true fs
  | false, .and fs => dnfOrL false fs
  | true, .or fs => dnfOrL true fs
  | false, .or fs => dnfAndL false fs
  | pol, .not f => dnf (!pol) f
  | true, .ex vs f => let (d, xs) := dnf true f; (d, vs ++ xs)
  | false, .ex vs f => let (d, xs) := dnf true f; ([[.neg (.ex (vs ++ xs) (clausesToFormula d))]], [])
/-- DNF of a conjunction (polarity-adjusted). -/
def dnfAndL : Bool → List (Formula C) → List (List (Lit C)) × List Var
  | _, [] => ([[]], [])
  | pol, f :: fs => let (d1, x1) := dnf pol f; let (d2, x2) := dnfAndL pol fs
      (dnfAnd d1 d2, x1 ++ x2)
/-- DNF of a disjunction (polarity-adjusted). -/
def dnfOrL : Bool → List (Formula C) → List (List (Lit C)) × List Var
  | _, [] => ([], [])
  | pol, f :: fs => let (d1, x1) := dnf pol f; let (d2, x2) := dnfOrL pol fs
      (d1 ++ d2, x1 ++ x2)
end

/-- §4.1.3 the normal form: "(possibly existentially quantified) resulting formula ... in
disjunctive normal form", after renaming apart. -/
def normalize (f : Formula C) : Formula C :=
  let (d, xs) := dnf true (renameApart f)
  let body : Formula C := .or (d.map fun cl => .and (cl.map Lit.toFormula))
  if xs.isEmpty then body else .ex xs body

/-- The disjuncts of the normal form, each with the existential prefix (used by §4.2.2). -/
def disjuncts (f : Formula C) : List (Formula C) :=
  let (d, xs) := dnf true (renameApart f)
  d.map fun cl => if xs.isEmpty then .and (cl.map Lit.toFormula)
    else .ex xs (.and (cl.map Lit.toFormula))

end Normal

/-! ### 4.1.3 Rule, group and document safeness -/

section RuleSafe
variable {C : Type} [DecidableEq C] (P : BindingPatterns C)

/-- Flatten nested rules with variable declaration: declared variables, patterns, the innermost
action block and its condition (if any). -/
def Rule.flat : Rule C → List Var × List (Formula C) × Option (Formula C) × ActionBlock C
  | .uncond a => ([], [], none, a)
  | .cond c a => ([], [], some c, a)
  | .forallR vs ps r => let (vs', ps', c, a) := r.flat; (vs ++ vs', ps ++ ps', c, a)

/-- §4.1.3 safeness of a conditional action block If C Then A: "all the variables in Var(A) are
safe in C, and all the variables in Var(r) are bound in C" (C taken in the normal form). -/
def condBlockSafe (c : Formula C) (a : ActionBlock C) : Bool :=
  let nc := normalize c
  a.vars.all (fun x => Safe x nc) &&
    (Rule.cond c a).vars.all (fun x => Bound P x nc)

/-- §4.1.3 Definition (RIF-PRD rule safeness):
* "r is an unconditional action block, and Var(r) = ∅";
* "r is a conditional action block, If C Then A, and all the variables in Var(A) are safe in C,
  and all the variables in Var(r) are bound in C";
* "r is a rule with variable declaration ... r' is an unconditional action block, A, and the
  conditional action block If And(p[1]...p[m]) Then A is safe; or r' is a conditional action block,
  If C Then A, and the conditional action block If And(C p[1]...p[m]) Then A is safe; or r' is a rule
  with variable declaration ... and the rule with variable declaration ∀ v[1]...v[n] v'[1]...v'[n']
  such that p[1]...p[m] p'[1]...p'[m'] (r"), is safe" (implemented by flattening the nested
  declarations first). -/
def Rule.safe (r : Rule C) : Bool :=
  match r with
  | .uncond a => a.vars.isEmpty
  | .cond c a => condBlockSafe P c a
  | .forallR _ _ _ => match r.flat with
    | (_, ps, none, a) => condBlockSafe P (.and ps) a
    | (_, ps, some c, a) => condBlockSafe P (.and (c :: ps)) a

mutual
/-- §4.1.3 Definition (Group safeness): "it is empty, that is, n = 0; or s[1] and ... and s[n] are
safe" (a nested group by the same definition). -/
def Sentence.safe : Sentence C → Bool
  | .rule r => r.safe P
  | .group _ _ ss => Sentence.safeL ss
/-- Safeness of all members. -/
def Sentence.safeL : List (Sentence C) → Bool
  | [] => true
  | s :: ss => Sentence.safe s && Sentence.safeL ss
end

/-- Group safeness. -/
def Group.safe (g : Group C) : Bool := Sentence.safeL P g.sentences

/-- §4.1.4 Definition (Well-formed group): "it is safe and it contains only well-formed groups ...
and well-formed rules, r[1]...r[m], ..., such that Var(r[i]) = ∅". -/
def Sentence.wellFormed (E : ExtSchemas C) : Sentence C → Bool
  | .rule r => r.wellFormed E && r.vars.isEmpty
  | .group _ _ ss => Sentence.safeL P ss && wfL ss
where
  /-- Well-formedness of members. -/
  wfL : List (Sentence C) → Bool
    | [] => true
    | s :: ss => Sentence.wellFormed E s && wfL ss

/-- Well-formed group. -/
def Group.wellFormed (E : ExtSchemas C) (g : Group C) : Bool :=
  g.safe P && Sentence.wellFormed.wfL P E g.sentences

end RuleSafe

/-! ### 4.2.2 Rules normalisation -/

section Normalisation
variable {C : Type}

/-- §4.2.2 "the rule R: If C[1] Or ... Or C[n] Then A is equivalent to the set of rules
{r[i=0..n]| r[i]: If C[i] Then A}". Each rule is replaced by a group with the rule's priority
containing one rule per disjunct of the normal form of its condition (patterns of rules with
variable declaration are merged into the condition first, as in the safeness definition). The
existential prefix is distributed over the disjuncts (see Observations). -/
def Rule.normalizeRule (r : Rule C) : List (Rule C) :=
  match r.flat with
  | (_, [], none, a) => [.uncond a]
  | (vs, ps, c, a) =>
      let cond : Formula C := match c with
        | some c => .and (c :: ps)
        | none => .and ps
      (disjuncts cond).map fun d => if vs.isEmpty then .cond d a else .forallR (dedup vs) [] (.cond d a)

/-- §4.2.2 normalisation of a rule set: "Each rule is replaced by a group of rules with the same
priority as the rule it replaces"; compound actions are expanded by `Action.expand`. -/
def normalizeRuleSet (RS : List (RuleEntry C)) : List (RuleEntry C) :=
  RS.flatMap fun e => (e.rule.normalizeRule).map fun r => ⟨r, e.priority⟩

end Normalisation

/-! ### 5.1 Documents -/

section Documents
variable {C : Type} [DecidableEq C]

/-- PARAMETER: dereferencing a locator IRI to a RIF-PRD document ("identifies and locates the
document to be imported"); `none` when it does not identify one. -/
abbrev Resolver (C : Type) := C → Option (Document C)

/-- §5.1.1 "RIF-PRD gives meaning to one-argument import directives only": the RIF documents
directly imported by D. -/
def Document.directImports (res : Resolver C) (D : Document C) : List (Document C) :=
  D.imports.filterMap fun i => if i.profile.isNone then res i.locator else none

/-- §5.1.2 Definition (Imported document): "directly imported by D, or ... imported, directly or
not, by a RIF document that is directly imported by D". -/
inductive Imported (res : Resolver C) : Document C → Document C → Prop
  | direct {D D'} : D' ∈ D.directImports res → Imported res D D'
  | trans {D D' D''} : D' ∈ D.directImports res → Imported res D' D'' → Imported res D D''

/-- §5.1.2 Definition (Document safeness): "it contains a safe group, or no group at all, and all
the documents that it imports are safe". -/
def DocSafe (P : BindingPatterns C) (res : Resolver C) (D : Document C) : Prop :=
  (∀ g, D.group = some g → g.safe P = true) ∧
  ∀ D', Imported res D D' → ∀ g, D'.group = some g → g.safe P = true

/-- §5.1.3 Definition (Conflict resolution strategy associated with a document): "explicitly or
implicitly attached to the top-level group in D, or ... in a RIF-PRD document that is imported by
D". -/
def AssocStrategy (fc : C) (res : Resolver C) (D : Document C) (s : C) : Prop :=
  (∃ g, D.group = some g ∧ g.strategyOrDefault fc = s) ∨
  ∃ D', Imported res D D' ∧ ∃ g, D'.group = some g ∧ g.strategyOrDefault fc = s

mutual
/-- Context occurrences of constants in a sentence (conditions, patterns, actions, bindings). -/
def Sentence.occ : Sentence C → List (C × Ctx)
  | .rule r => r.occ
  | .group _ _ ss => Sentence.occL ss
/-- Over a list of sentences. -/
def Sentence.occL : List (Sentence C) → List (C × Ctx)
  | [] => []
  | s :: ss => Sentence.occ s ++ Sentence.occL ss
/-- Context occurrences in a rule. -/
def Rule.occ : Rule C → List (C × Ctx)
  | .uncond a => a.occ
  | .cond c a => c.occ ++ a.occ
  | .forallR _ ps r => Formula.occL ps ++ r.occ
/-- Context occurrences in an action block. -/
def ActionBlock.occ : ActionBlock C → List (C × Ctx)
  | ⟨ds, as⟩ => (ds.map fun d => match d.2 with
      | .new => []
      | .frame o s => (Atomic.frame o s).occ).flatten ++
    (as.map fun a => match a with
      | .assert φ | .retract φ | .modify φ => φ.occ
      | .retractSlot o s => o.occ ++ s.occ
      | .retractObj t => t.occ
      | .execute p args => (p, Ctx.extPred) :: Term.occL args).flatten
end

/-- §5.1.3 Definition (Well-formed RIF-PRD document), for a document D and the list `imps` of the
documents it imports (`ImportsAre` below):
* "the locator IRI provided by all the import directives in D, if any, identify well-formed
  RIF-PRD documents" (`imps` well formed in the same sense, non-recursively here);
* "D contains a well-formed group or no group at all";
* "D has only one associated conflict resolution strategy";
* "every non-rif:local constant that occurs in D or in one of the documents imported by D, occurs
  in the same context in D and in all the documents imported by D" (`isLocal`: PARAMETER). -/
def DocWellFormed (P : BindingPatterns C) (E : ExtSchemas C) (fc : C) (isLocal : C → Bool)
    (D : Document C) (imps : List (Document C)) : Prop :=
  (∀ D' ∈ imps, ∀ g, D'.group = some g → g.wellFormed P E = true) ∧
  (∀ g, D.group = some g → g.wellFormed P E = true) ∧
  (∀ s1 s2, ((∃ g, D.group = some g ∧ g.strategyOrDefault fc = s1) ∨
      ∃ D' ∈ imps, ∃ g, D'.group = some g ∧ g.strategyOrDefault fc = s1) →
    ((∃ g, D.group = some g ∧ g.strategyOrDefault fc = s2) ∨
      ∃ D' ∈ imps, ∃ g, D'.group = some g ∧ g.strategyOrDefault fc = s2) → s1 = s2) ∧
  (let allOcc := ((D :: imps).map fun d => match d.group with
      | some g => Sentence.occL g.sentences
      | none => []).flatten
   uniqueContexts (allOcc.filter fun p => !isLocal p.1) = true)

/-- `imps` lists exactly the documents imported by D. -/
def ImportsAre (res : Resolver C) (D : Document C) (imps : List (Document C)) : Prop :=
  ∀ D', D' ∈ imps ↔ Imported res D D'

end Documents

/-! ### 5.2 Operational semantics of documents -/

section DocSemantics
variable {C : Type}

mutual
/-- Map the constants of a term. -/
def Term.mapC (ρ : C → C) : Term C → Term C
  | .const c => .const (ρ c)
  | .var x => .var x
  | .list ts => .list (Term.mapCL ρ ts)
  | .pos f args => .pos (ρ f) (Term.mapCL ρ args)
/-- Over a list. -/
def Term.mapCL (ρ : C → C) : List (Term C) → List (Term C)
  | [] => []
  | t :: ts => Term.mapC ρ t :: Term.mapCL ρ ts
end

/-- Map the constants of an atomic formula. -/
def Atomic.mapC (ρ : C → C) : Atomic C → Atomic C
  | .atom p args => .atom (ρ p) (Term.mapCL ρ args)
  | .external p args => .external (ρ p) (Term.mapCL ρ args)
  | .equal a b => .equal (a.mapC ρ) (b.mapC ρ)
  | .member a b => .member (a.mapC ρ) (b.mapC ρ)
  | .subclass a b => .subclass (a.mapC ρ) (b.mapC ρ)
  | .frame o s => .frame (o.mapC ρ) (s.map fun kv => (kv.1.mapC ρ, kv.2.mapC ρ))

mutual
/-- Map the constants of a formula. -/
def Formula.mapC (ρ : C → C) : Formula C → Formula C
  | .atomic a => .atomic (a.mapC ρ)
  | .and fs => .and (Formula.mapCL ρ fs)
  | .or fs => .or (Formula.mapCL ρ fs)
  | .not f => .not (f.mapC ρ)
  | .ex vs f => .ex vs (f.mapC ρ)
/-- Over a list. -/
def Formula.mapCL (ρ : C → C) : List (Formula C) → List (Formula C)
  | [] => []
  | f :: fs => Formula.mapC ρ f :: Formula.mapCL ρ fs
end

/-- Map the constants of an action. -/
def Action.mapC (ρ : C → C) : Action C → Action C
  | .assert φ => .assert (φ.mapC ρ)
  | .retract φ => .retract (φ.mapC ρ)
  | .retractSlot o s => .retractSlot (o.mapC ρ) (s.mapC ρ)
  | .retractObj t => .retractObj (t.mapC ρ)
  | .modify φ => .modify (φ.mapC ρ)
  | .execute p args => .execute (ρ p) (Term.mapCL ρ args)

/-- Map the constants of an action block. -/
def ActionBlock.mapC (ρ : C → C) (b : ActionBlock C) : ActionBlock C :=
  ⟨b.decls.map (fun d => (d.1, match d.2 with
      | .new => .new
      | .frame o s => .frame (o.mapC ρ) (s.map fun kv => (kv.1.mapC ρ, kv.2.mapC ρ)))),
   b.actions.map (Action.mapC ρ)⟩

/-- Map the constants of a rule. -/
def Rule.mapC (ρ : C → C) : Rule C → Rule C
  | .uncond a => .uncond (a.mapC ρ)
  | .cond c a => .cond (c.mapC ρ) (a.mapC ρ)
  | .forallR vs ps r => .forallR vs (Formula.mapCL ρ ps) (r.mapC ρ)

/-- §5.2 "the rule set that is the union of the rule sets represented by the top-level groups in D
and the imported documents, with the rif:local constants renamed to ensure that the same symbol
does not occur in two different component rule sets". `ren i` renames the rif:local constants of
the i-th component (PARAMETER; assumed to rename locals apart and fix other constants). -/
def documentRuleSet (ren : Nat → C → C) (docs : List (Document C)) : List (RuleEntry C) :=
  ((List.range docs.length).zip docs).flatMap fun p => match p.2.group with
    | some g => g.ruleSet.map fun e => ⟨e.rule.mapC (ren p.1), e.priority⟩
    | none => []

/-- The renaming hypothesis of §5.2 (stated, not used in proofs). -/
def RenamesLocalsApart (isLocal : C → Bool) (ren : Nat → C → C) : Prop :=
  (∀ i c, isLocal c = false → ren i c = c) ∧
  (∀ i j c d, isLocal c = true → isLocal d = true → ren i c = ren j d → i = j ∧ c = d)

variable [DecidableEq C]

/-- §5.2 Operational semantics of RIF-PRD documents: the set of final fact sets of the document
D with imported documents `imps` (no imports: `imps = []`), "evaluated with the conflict resolution
strategy that is associated to the document, and the default halting test". Only
rif:forwardChaining has a normative meaning; for any other associated strategy the result is
left undetermined (`False`). -/
def DocumentFinalFacts (B : Builtins C) (isIri : C → Bool) (fc : C) (ren : Nat → C → C)
    (D : Document C) (imps : List (Document C)) (w w' : List (GAtom C)) : Prop :=
  (∀ g, D.group = some g → g.strategyOrDefault fc = fc) ∧
  FinalFacts B univ isIri (documentRuleSet ren (D :: imps)) w w'

end DocSemantics

end Owl2Verify.SemWeb.Full.RifPrd
