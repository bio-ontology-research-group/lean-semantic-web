/-!
  Owl2Verify.SemWeb.Full.Prov.ConstraintsBasic

  Constraints of the PROV Data Model (PROV-CONSTRAINTS), W3C Recommendation 30 April 2013
  (https://www.w3.org/TR/2013/REC-prov-constraints-20130430/).  This part: Section 4 (basic
  concepts: terms, statements, instances, substitution, satisfaction, unification,
  isomorphism), Section 5.1 (Definitions 1-4 and Table 3: expansion of the compact PROV-N
  forms), and the generic rule machinery (rules as data plus a matcher) used by the
  inferences and constraints of Sections 5-6.

  Modelling notes:
  * The constant type `C` (constant identifiers and literal values) is a parameter with
    decidable equality.  "distinct URIs or literal values in PROV are assumed to be distinct"
    (§5) is exactly decidable equality on `C`.  Co-reference resolution and namespace-prefix
    expansion, which §7 asks the application to perform beforehand, are a parameter
    (`canon : C → C`, see `Normalise`).
  * Attribute lists contain constants only: "we do not allow existential variables that stand
    for unknown attribute lists" (§2.4) and §4 applies substitutions to terms only.
  * Statements are kept generically: relation name + argument list (the identifier first, for
    relations with identifiers) + attribute list.  `Rel.arity` fixes the argument count of the
    fully expanded form; `Stmt.wf` checks it.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints

/-! ## §4 Basic concepts -/

/-- §4 "A PROV term is a constant identifier c, a placeholder -, a literal value, or an
existential variable x." -/
inductive Term (C : Type) where
  | const (c : C)
  | lit (c : C)
  | ph
  | var (x : Nat)
deriving DecidableEq, Repr

/-- The basic PROV relations (the predicates `p` of §4 statements `p(t1,...,tn)` or
`p(id;t1,...,tn)`). -/
inductive Rel where
  | entity | activity | agent
  | used | wasGeneratedBy | wasInformedBy | wasStartedBy | wasEndedBy | wasInvalidatedBy
  | wasDerivedFrom | wasAttributedTo | wasAssociatedWith | actedOnBehalfOf | wasInfluencedBy
  | alternateOf | specializationOf | hadMember
deriving DecidableEq, Repr

def Rel.all : List Rel :=
  [.entity, .activity, .agent, .used, .wasGeneratedBy, .wasInformedBy, .wasStartedBy,
   .wasEndedBy, .wasInvalidatedBy, .wasDerivedFrom, .wasAttributedTo, .wasAssociatedWith,
   .actedOnBehalfOf, .wasInfluencedBy, .alternateOf, .specializationOf, .hadMember]

/-- Number of term arguments of the fully expanded statement (identifier included):
`entity(id,attrs)`, `activity(id,t1,t2,attrs)`, `agent(id,attrs)`, `used(id;a,e,t,attrs)`,
`wasGeneratedBy(id;e,a,t,attrs)`, `wasInformedBy(id;a2,a1,attrs)`,
`wasStartedBy(id;a2,e,a1,t,attrs)`, `wasEndedBy(id;a2,e,a1,t,attrs)`,
`wasInvalidatedBy(id;e,a,t,attrs)`, `wasDerivedFrom(id;e2,e1,a,g2,u1,attrs)`,
`wasAttributedTo(id;e,ag,attrs)`, `wasAssociatedWith(id;a,ag,pl,attrs)`,
`actedOnBehalfOf(id;ag2,ag1,a,attrs)`, `wasInfluencedBy(id;o2,o1,attrs)`,
`alternateOf(e1,e2)`, `specializationOf(e1,e2)`, `hadMember(c,e)`
(PROV-DM Table 6, PROV-CONSTRAINTS Table 1). -/
def Rel.arity : Rel → Nat
  | .entity => 1 | .activity => 3 | .agent => 1
  | .used => 4 | .wasGeneratedBy => 4 | .wasInformedBy => 3 | .wasStartedBy => 5
  | .wasEndedBy => 5 | .wasInvalidatedBy => 4 | .wasDerivedFrom => 6
  | .wasAttributedTo => 3 | .wasAssociatedWith => 4 | .actedOnBehalfOf => 4
  | .wasInfluencedBy => 3
  | .alternateOf => 2 | .specializationOf => 2 | .hadMember => 2

/-- The relations with an (optional) identifier `r(id; ...)`, i.e. the set of Definition 1
(optional-identifiers): used, wasGeneratedBy, wasInvalidatedBy, wasInfluencedBy, wasStartedBy,
wasEndedBy, wasInformedBy, wasDerivedFrom, wasAttributedTo, wasAssociatedWith,
actedOnBehalfOf. -/
def Rel.hasId : Rel → Bool
  | .used | .wasGeneratedBy | .wasInvalidatedBy | .wasInfluencedBy | .wasStartedBy
  | .wasEndedBy | .wasInformedBy | .wasDerivedFrom | .wasAttributedTo | .wasAssociatedWith
  | .actedOnBehalfOf => true
  | _ => false

/-- Relations with an attribute list (all but alternateOf, specializationOf, hadMember:
"Definitions 1 and 2 do not apply to alternateOf and specializationOf, which do not have
identifiers and attributes"; PROV-DM §5.6.2 for hadMember). -/
def Rel.hasAttrs : Rel → Bool
  | .alternateOf | .specializationOf | .hadMember => false
  | _ => true

/-- An attribute list: attribute-value pairs of constants. -/
abbrev Attrs (C : Type) := List (C × C)

/-- §4 "A PROV statement is an expression of the form p(t1,...,tn) or p(id;t1,...,tn)":
relation, terms (identifier first when `rel.hasId`), attribute list. -/
structure Stmt (C : Type) where
  rel : Rel
  args : List (Term C)
  attrs : Attrs C
deriving DecidableEq, Repr

/-- Arity check of the expanded abstract syntax. -/
def Stmt.wf {C} (s : Stmt C) : Bool :=
  s.args.length == s.rel.arity && (s.rel.hasAttrs || s.attrs.isEmpty)

/-- §4 "A PROV instance is a set of PROV statements. Two instances are considered to be the
same if they contain the same statements, without regard to order or repetition."  Kept as a
list; `Instance.sameSet` is the set equality. -/
abbrev Instance (C : Type) := List (Stmt C)

section Generic
variable {C : Type} [DecidableEq C]

/-- Subset of lists (as sets). -/
def subsetB {α} [DecidableEq α] (xs ys : List α) : Bool := xs.all (fun x => ys.contains x)
/-- Set equality of lists. -/
def setEqB {α} [DecidableEq α] (xs ys : List α) : Bool := subsetB xs ys && subsetB ys xs

/-- Remove duplicates (keeps first occurrences); structural. -/
def dedup {α} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedup xs; if r.contains x then r else x :: r

/-- §7.1 "a PROV statement carrying attributes is equivalent to any other statement obtained by
reordering attribute-value pairs and eliminating duplicate pairs": statement equality with
attribute lists compared as sets. -/
def Stmt.eqUpToAttrs (s t : Stmt C) : Bool :=
  s.rel == t.rel && s.args == t.args && setEqB s.attrs t.attrs

/-- Membership up to attribute reordering. -/
def Instance.memA (I : Instance C) (s : Stmt C) : Bool := I.any (fun t => s.eqUpToAttrs t)

/-- §4 instance identity "without regard to order or repetition" (attribute order ignored as
well, §7.1). -/
def Instance.sameSet (I J : Instance C) : Bool :=
  I.all (fun s => J.memA s) && J.all (fun s => I.memA s)

/-! ### §4 Substitution -/

/-- §4 "A substitution S is a mapping [x1=t1,...,xn=tn] associating existential variables with
terms." -/
abbrev Subst (C : Type) := List (Nat × Term C)

/-- §4 S(c) = c; S(xi) = ti if xi is bound; S(x) = x otherwise (literals and the placeholder are
unchanged). -/
def Term.subst (S : Subst C) : Term C → Term C
  | .var x => match S.lookup x with
    | some t => t
    | none => .var x
  | t => t

/-- §4 S(p(t1,...,tn)) = p(S(t1),...,S(tn)) and S(p(id;t1,...,tn)) = p(S(id);S(t1),...,S(tn)). -/
def Stmt.subst (S : Subst C) (s : Stmt C) : Stmt C :=
  { s with args := s.args.map (Term.subst S) }

/-- §4 S(I) = { S(A) | A ∈ I } (duplicates removed: an instance is a set). -/
def Instance.subst (S : Subst C) (I : Instance C) : Instance C := dedup (I.map (Stmt.subst S))

/-- §4 "We say that A is satisfied in I by S if S(A) ∈ I." -/
def SatisfiedBy (I : Instance C) (S : Subst C) (A : Stmt C) : Prop := Stmt.subst S A ∈ I

/-- §4 "a set of statements {A1,...,An} is satisfied in I if each Ai is satisfied in I by S"
and "a set of statements is satisfiable in I if there is some substitution S that satisfies
the statements in I." -/
def Satisfiable (I : Instance C) (As : List (Stmt C)) : Prop :=
  ∃ S : Subst C, ∀ A ∈ As, SatisfiedBy I S A

/-- Composition: apply `T` after `S` (`(compose T S)(t) = T(S(t))` on terms). -/
def Subst.compose (T S : Subst C) : Subst C :=
  S.map (fun p => (p.1, Term.subst T p.2)) ++ T

/-! ### §4 Unification -/

/-- §4 Unification of a pair of terms:
"If t and t' are constant identifiers or literal values (including the placeholder -), then
there are two cases. If t = t' then their unifier is the empty substitution, otherwise
unification fails.  If x is an existential variable and t' is any term ..., then their unifier
is [x=t']. In the special case where t'=x, the unifier is the empty substitution.  If t is any
term ... and x' is an existential variable, then their unifier is the same as the unifier of x
and t."  `none` = failure. -/
def unify : Term C → Term C → Option (Subst C)
  | .var x, t => if t = .var x then some [] else some [(x, t)]
  | t, .var x => some [(x, t)]
  | t, t' => if t = t' then some [] else none

/-- Unifier of the term `t`: `S(t) = S(t')` (the unifier property).  Proved for every case. -/
theorem unify_sound (t t' : Term C) (S : Subst C) (h : unify t t' = some S) :
    Term.subst S t = Term.subst S t' := by
  cases t with
  | var x =>
    simp only [unify] at h
    split at h
    · cases h; simp_all
    · cases h
      cases t' with
      | var y =>
        have hy : (y == x) = false := by
          cases hyx : (y == x) with
          | false => rfl
          | true => exact absurd (by simpa using hyx) (fun e : y = x => by subst e; simp_all)
        simp [Term.subst, List.lookup, hy]
      | _ => simp [Term.subst, List.lookup]
  | const c =>
    cases t' with
    | var y => simp [unify] at h; cases h; simp [Term.subst, List.lookup]
    | _ => simp only [unify] at h; split at h <;> simp_all
  | lit c =>
    cases t' with
    | var y => simp [unify] at h; cases h; simp [Term.subst, List.lookup]
    | _ => simp only [unify] at h; split at h <;> simp_all
  | ph =>
    cases t' with
    | var y => simp [unify] at h; cases h; simp [Term.subst, List.lookup]
    | _ => simp only [unify] at h; split at h <;> simp_all

/-- Simultaneous unification of two lists of terms (componentwise), threading the
substitution; used by uniqueness constraints (several equations) and key constraints (all
corresponding parameters). -/
def unifyList : List (Term C) → List (Term C) → Subst C → Option (Subst C)
  | [], [], S => some S
  | t :: ts, u :: us, S =>
    match unify (Term.subst S t) (Term.subst S u) with
    | some S1 => unifyList ts us (Subst.compose S1 S)
    | none => none
  | _, _, _ => none

/-! ### §4 Isomorphism -/

/-- Variables of a statement / instance. -/
def Term.vars : Term C → List Nat
  | .var x => [x]
  | _ => []
def Stmt.vars (s : Stmt C) : List Nat := s.args.flatMap Term.vars
def Instance.vars (I : Instance C) : List Nat := dedup (I.flatMap Stmt.vars)

/-- Largest variable index + 1 (the next fresh variable). -/
def Instance.fresh (I : Instance C) : Nat := (I.flatMap Stmt.vars).foldl (fun m x => max m (x + 1)) 0

/-- A variable renaming (list of pairs) is a bijection between its domain and range. -/
def isInjective (R : List (Nat × Nat)) : Bool :=
  allDistinctB (R.map (·.1)) && allDistinctB (R.map (·.2))
where
  allDistinctB : List Nat → Bool
    | [] => true
    | x :: xs => !xs.contains x && allDistinctB xs

/-- Extend a renaming so that term `t` maps to term `u`; constants must coincide; variables must
map to variables, consistently and injectively. -/
def matchRen (R : List (Nat × Nat)) : Term C → Term C → Option (List (Nat × Nat))
  | .var x, .var y =>
    match R.lookup x with
    | some y' => if y' = y then some R else none
    | none => if (R.map (·.2)).contains y then none else some ((x, y) :: R)
  | .var _, _ => none
  | _, .var _ => none
  | t, u => if t = u then some R else none

def matchRenList (R : List (Nat × Nat)) : List (Term C) → List (Term C) → Option (List (Nat × Nat))
  | [], [] => some R
  | t :: ts, u :: us => match matchRen R t u with
    | some R' => matchRenList R' ts us
    | none => none
  | _, _ => none

/-- Search for a renaming mapping every statement of `I` (in order) onto some statement of `J`
(attribute lists as sets). Backtracking over the choices. -/
def isoSearch (J : Instance C) : Instance C → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], R => some R
  | s :: ss, R =>
    (J.filterMap (fun t => if s.rel == t.rel && setEqB s.attrs t.attrs then
        matchRenList R s.args t.args else none)).findSome? (fun R' => isoSearch J ss R')

/-- §4 "Two PROV instances I and I' are isomorphic if there exists an invertible substitution S
that maps each variable of I to a distinct variable of I' and such that S(I) = I'."  Executable
check: an injective variable renaming maps `I` into `I'` (as sets, attributes as sets) and the
two instances have the same number of distinct statements. -/
def isoB (I J : Instance C) : Bool :=
  let I' := dedup I
  let J' := dedup J
  I'.length == J'.length && (isoSearch J' I' []).isSome

/-- Renaming as a substitution. -/
def renSubst (R : List (Nat × Nat)) : Subst C := R.map (fun p => (p.1, Term.var p.2))

/-- §4 isomorphism as a proposition. -/
def Isomorphic (I J : Instance C) : Prop :=
  ∃ R : List (Nat × Nat), isInjective R = true ∧ (∀ x ∈ I.vars, x ∈ R.map (·.1)) ∧
    (Instance.subst (renSubst R) I).sameSet J = true

end Generic

/-! ## §5.1 Definitions 1-4 and Table 3: expansion of compact forms -/

/-- A statement as written in PROV-N before expansion: the identifier may be omitted (`none`),
the arguments may be a short form, and the attribute list may be omitted (`none`). -/
structure SurfaceStmt (C : Type) where
  rel : Rel
  id : Option (Term C)
  args : List (Term C)
  attrs : Option (Attrs C)
deriving DecidableEq, Repr

/-- Definition 3 (definition-short-forms): the argument count (identifier excluded) of each
short form: activity(id,attrs); wasGeneratedBy(id; e,attrs); used(id; a,attrs);
wasStartedBy(id; a,attrs); wasEndedBy(id; a,attrs); wasInvalidatedBy(id; e,attrs);
wasDerivedFrom(id; e2,e1,attrs); wasAssociatedWith(id; e,attrs);
actedOnBehalfOf(id; a2,a1,attrs). -/
def Rel.shortFormLength : Rel → Option Nat
  | .activity => some 0
  | .wasGeneratedBy => some 1 | .used => some 1 | .wasStartedBy => some 1
  | .wasEndedBy => some 1 | .wasInvalidatedBy => some 1 | .wasDerivedFrom => some 2
  | .wasAssociatedWith => some 1 | .actedOnBehalfOf => some 2
  | _ => none

/-- Number of arguments after the identifier (or after the object identifier for
entity/activity/agent, which is mandatory and kept in `args`). -/
def Rel.argsAfterId (r : Rel) : Nat := if r.hasId then r.arity - 1 else r.arity

/-- Table 3 "Expandable and Non-Expandable Parameters", as positions in the expanded argument
list (identifier at position 0).  wasDerivedFrom: g,u expandable only "where a is not
placeholder -".  activity: t1, t2 by the first two clauses of Definition 4. -/
def expandablePositions {C} (r : Rel) (args : List (Term C)) : List Nat :=
  match r with
  | .activity => [1, 2]
  | .used => [2, 3]
  | .wasGeneratedBy => [2, 3]
  | .wasStartedBy => [2, 3, 4]
  | .wasEndedBy => [2, 3, 4]
  | .wasInvalidatedBy => [2, 3]
  | .wasDerivedFrom => match (args[3]? : Option (Term C)) with
    | some Term.ph => []
    | _ => [4, 5]
  | .wasAssociatedWith => [2]
  | .actedOnBehalfOf => [3]
  | _ => []

/-- Table 3 "non-expandable" column: wasDerivedFrom a (when given) and g,u (when a is -);
wasAssociatedWith pl. -/
def nonExpandablePositions {C} (r : Rel) (args : List (Term C)) : List Nat :=
  match r with
  | .wasDerivedFrom => match (args[3]? : Option (Term C)) with
    | some Term.ph => [4, 5]
    | _ => [3]
  | .wasAssociatedWith => [3]
  | _ => []

section Expand
variable {C : Type} [DecidableEq C]

/-- Replace placeholders at the given positions by fresh variables `n, n+1, ...`; returns the
new list and the next fresh index. -/
def expandAt (ps : List Nat) : Nat → List (Term C) → Nat → List (Term C) × Nat
  | _, [], n => ([], n)
  | i, t :: ts, n =>
    let (t', n') := if ps.contains i && t == Term.ph then (Term.var n, n + 1) else (t, n)
    let (rest, n'') := expandAt ps (i + 1) ts n'
    (t' :: rest, n'')

/-- Definition 3 (definition-short-forms) pads a short form with `-`, e.g.
"wasGeneratedBy(id; e,attrs) IF AND ONLY IF wasGeneratedBy(id; e,-,-,attrs)".  PROV-N also
lets trailing optional parameters be left out in other positions (PROV-DM Example 52 writes
`used(ex:len, ex:in)` and `wasGeneratedBy(ex:out, ex:len)`); PROV-CONSTRAINTS has no rule for
these forms, so they are treated the same way (missing trailing parameters are `-`).  Lists that
are already full length are unchanged. -/
def padArgs {C} (r : Rel) (args : List (Term C)) : List (Term C) :=
  args ++ List.replicate (r.argsAfterId - args.length) Term.ph

/-- Definition 3 is the special case of `padArgs` at the short-form length. -/
theorem padArgs_shortForm {C} (r : Rel) (k : Nat) (h : r.shortFormLength = some k)
    (args : List (Term C)) (hl : args.length = k + (if r.hasId then 0 else 1)) :
    (padArgs r args).length = r.argsAfterId := by
  cases r <;> simp_all [padArgs, Rel.shortFormLength, Rel.argsAfterId, Rel.hasId, Rel.arity] <;>
    omega

/-- Definitions 1-4 applied to one compact statement, with fresh variables from `n`.
* Definition 1 (optional-identifiers): `r(a1,...,an)` and `r(-; a1,...,an)` become
  `r(id; a1,...,an)` with a fresh id.
* Definition 2 (optional-attributes): an omitted attribute list is `[]`.
* Definition 3 (definition-short-forms): a short form is padded with `-`.
* Definition 4 (optional-placeholders): `-` in an expandable parameter (Table 3) becomes a
  fresh existential variable; non-expandable `-` stay.
Returns the expanded statement and the next fresh index. -/
def expandStmt (s : SurfaceStmt C) (n : Nat) : Stmt C × Nat :=
  -- Definition 1
  let (idArgs, n1) : List (Term C) × Nat :=
    if s.rel.hasId then
      match s.id with
      | none => ([Term.var n], n + 1)
      | some Term.ph => ([Term.var n], n + 1)
      | some t => ([t], n)
    else ([], n)
  -- Definition 3, and PROV-N's omitted trailing optional parameters (see `padArgs`)
  let body : List (Term C) := padArgs s.rel s.args
  let full := idArgs ++ body
  -- Definition 4
  let (args', n2) := expandAt (expandablePositions s.rel full) 0 full n1
  -- Definition 2
  (⟨s.rel, args', s.attrs.getD []⟩, n2)

/-- Variables already used in a compact instance. -/
def SurfaceStmt.vars (s : SurfaceStmt C) : List Nat :=
  (s.id.toList ++ s.args).flatMap Term.vars

/-- §7.1 step 1 "Apply all definitions to I by replacing each defined statement by its
definition (possibly introducing fresh existential variables in the process)": expansion of a
whole compact instance, fresh variables distinct from all variables of the input. -/
def expandInstance (I : List (SurfaceStmt C)) : Instance C :=
  let n0 := (I.flatMap SurfaceStmt.vars).foldl (fun m x => max m (x + 1)) 0
  let rec go : List (SurfaceStmt C) → Nat → Instance C
    | [], _ => []
    | s :: ss, n => let (s', n') := expandStmt s n; s' :: go ss n'
  dedup (go I n0)

end Expand

/-! ## Rules as data (§2.4 "Formulas") -/

/-- A term pattern in a rule: a rule variable (`v`), a rule variable that "MUST NOT be a
placeholder" (`nv`, used where the document says "In this inference, none of a, gen2 or use1
can be placeholders -" etc.), the placeholder `-` itself, or a constant. -/
inductive PTerm (C : Type) where
  | v (x : Nat)
  | nv (x : Nat)
  | ph
  | c (k : C)
deriving DecidableEq, Repr

/-- An attribute-list pattern: unconstrained, a rule variable `attrs`, the empty list `[]`, or
"contains the pair (a = v)" (used for `[prov:type='prov:Revision']` and
`[prov:type='prov:EmptyCollection']`, see the coverage notes). -/
inductive APat (C : Type) where
  | any
  | var (k : Nat)
  | empty
  | has (a v : C)
deriving DecidableEq, Repr

/-- An atomic formula pattern `p(t1,...,tn)` with an attribute-list pattern. -/
structure Atom (C : Type) where
  rel : Rel
  args : List (PTerm C)
  attrs : APat C
deriving DecidableEq, Repr

/-- Variables of a pattern. -/
def PTerm.vars {C} : PTerm C → List Nat
  | .v x | .nv x => [x]
  | _ => []
def Atom.vars {C} (a : Atom C) : List Nat := a.args.flatMap PTerm.vars

/-- §2.4: inference "IF A1 and ... and Ap THEN there exists y1...ym such that B1 and ... and
Bk"; the existential variables are the conclusion variables not bound by the hypotheses. -/
structure Inference (C : Type) where
  num : Nat
  name : String
  hyps : List (Atom C)
  concl : List (Atom C)
deriving Repr

/-- §6.1 uniqueness constraint "IF hyp1 and ... and hypn THEN t1 = u1 and ... and tn = un". -/
structure Uniqueness (C : Type) where
  num : Nat
  name : String
  hyps : List (Atom C)
  eqs : List (PTerm C × PTerm C)
deriving Repr

/-- §6.1 key constraint "The ak field is a KEY for relation r(a0; a1,...,an)". -/
structure Key where
  num : Nat
  rel : Rel
  keyPos : Nat
deriving DecidableEq, Repr

/-- §6.2 conclusions "precedes" / "strictly precedes". -/
inductive Order where
  | precedes | strictlyPrecedes
deriving DecidableEq, Repr

/-- §6.2 ordering constraint "IF hyp1 and ... and hypn THEN evt1 precedes/strictly precedes
evt2". -/
structure Ordering (C : Type) where
  num : Nat
  name : String
  hyps : List (Atom C)
  lhs : PTerm C
  ord : Order
  rhs : PTerm C
deriving Repr

/-- §6.3 "typeOf(id) is a subset of {'entity', 'activity', 'agent', 'prov:Collection',
'prov:EmptyCollection'}". -/
inductive PType where
  | entity | activity | agent | collection | emptyCollection
deriving DecidableEq, Repr

/-- §6.3 typing rule "IF hyps THEN 'type' ∈ typeOf(x) AND ...". -/
structure Typing (C : Type) where
  num : Nat
  hyps : List (Atom C)
  concl : List (PTerm C × PType)
deriving Repr

/-- §6.4 impossibility constraint "IF hyp1 and ... and hypn THEN INVALID"; hypotheses may also
be typing atoms `'type' ∈ typeOf(x)` (Constraints 55 and 56). -/
structure Impossibility (C : Type) where
  num : Nat
  name : String
  hyps : List (Atom C)
  typeHyps : List (PTerm C × PType)
deriving Repr

/-! ## The matcher: all substitutions satisfying a list of atoms -/

/-- A matching environment: rule variables to terms, attribute variables to lists. -/
structure Env (C : Type) where
  terms : List (Nat × Term C)
  attrs : List (Nat × Attrs C)
deriving DecidableEq, Repr

section Match
variable {C : Type} [DecidableEq C]

def Env.empty : Env C := ⟨[], []⟩

/-- Match one term pattern against a term. -/
def matchTerm (env : Env C) : PTerm C → Term C → Option (Env C)
  | .v x, t => match env.terms.lookup x with
    | some t' => if t' = t then some env else none
    | none => some { env with terms := (x, t) :: env.terms }
  | .nv x, t => if t = .ph then none else match env.terms.lookup x with
    | some t' => if t' = t then some env else none
    | none => some { env with terms := (x, t) :: env.terms }
  | .ph, t => if t = .ph then some env else none
  | .c k, t => if t = .const k ∨ t = .lit k then some env else none

def matchTerms (env : Env C) : List (PTerm C) → List (Term C) → Option (Env C)
  | [], [] => some env
  | p :: ps, t :: ts => match matchTerm env p t with
    | some env' => matchTerms env' ps ts
    | none => none
  | _, _ => none

/-- Hypothesis-side attribute matching. -/
def matchAttrsHyp (env : Env C) : APat C → Attrs C → Option (Env C)
  | .any, _ => some env
  | .var k, as => match env.attrs.lookup k with
    | some bs => if setEqB as bs then some env else none
    | none => some { env with attrs := (k, as) :: env.attrs }
  | .empty, as => if as.isEmpty then some env else none
  | .has a v, as => if as.contains (a, v) then some env else none

/-- Conclusion-side attribute matching for "the entire conclusion already holds": a conclusion
attribute list `L` holds in a statement whose attribute list contains `L` (see coverage note:
the attribute-as-relation reading of Appendix A). -/
def matchAttrsConcl (env : Env C) : APat C → Attrs C → Bool
  | .any, _ => true
  | .var k, as => match env.attrs.lookup k with
    | some bs => subsetB bs as
    | none => true
  | .empty, _ => true
  | .has a v, as => as.contains (a, v)

/-- All extensions of `env` matching atom `a` against some statement of `I`. -/
def matchAtom (I : Instance C) (env : Env C) (a : Atom C) : List (Env C) :=
  I.filterMap (fun s =>
    if s.rel = a.rel then
      match matchTerms env a.args s.args with
      | some env' => matchAttrsHyp env' a.attrs s.attrs
      | none => none
    else none)

/-- All environments satisfying the conjunction of atoms (left to right). -/
def matchAll (I : Instance C) : List (Atom C) → Env C → List (Env C)
  | [], env => [env]
  | a :: as, env => (matchAtom I env a).flatMap (fun env' => matchAll I as env')

/-- Conclusion-side matching (existential variables free, attributes by containment). -/
def matchAtomConcl (I : Instance C) (env : Env C) (a : Atom C) : List (Env C) :=
  I.filterMap (fun s =>
    if s.rel = a.rel then
      match matchTerms env a.args s.args with
      | some env' => if matchAttrsConcl env' a.attrs s.attrs then some env' else none
      | none => none
    else none)

def matchAllConcl (I : Instance C) : List (Atom C) → Env C → List (Env C)
  | [], env => [env]
  | a :: as, env => (matchAtomConcl I env a).flatMap (fun env' => matchAllConcl I as env')

/-- "the entire conclusion already holds (for some y1,...,ym)". -/
def concludesB (I : Instance C) (concl : List (Atom C)) (env : Env C) : Bool :=
  !(matchAllConcl I concl env).isEmpty

/-- Instantiate a pattern term; unbound variables become fresh existential variables.
Returns the term and the updated environment and fresh counter. -/
def instTerm (env : Env C) (n : Nat) : PTerm C → Term C × Env C × Nat
  | .v x | .nv x => match env.terms.lookup x with
    | some t => (t, env, n)
    | none => (.var n, { env with terms := (x, .var n) :: env.terms }, n + 1)
  | .ph => (.ph, env, n)
  | .c k => (.const k, env, n)

def instTerms (env : Env C) (n : Nat) : List (PTerm C) → List (Term C) × Env C × Nat
  | [] => ([], env, n)
  | p :: ps =>
    let (t, env1, n1) := instTerm env n p
    let (ts, env2, n2) := instTerms env1 n1 ps
    (t :: ts, env2, n2)

def instAttrs (env : Env C) : APat C → Attrs C
  | .var k => (env.attrs.lookup k).getD []
  | .has a v => [(a, v)]
  | _ => []

/-- Instantiate a conclusion ("adding B1 ∧ ... ∧ Bk to the instance, generating fresh
existential variables y1,...,ym"). -/
def instAtoms (env : Env C) (n : Nat) : List (Atom C) → Instance C × Nat
  | [] => ([], n)
  | a :: as =>
    let (ts, env1, n1) := instTerms env n a.args
    let (rest, n2) := instAtoms env1 n1 as
    (⟨a.rel, ts, instAttrs env1 a.attrs⟩ :: rest, n2)

/-- Instantiate a pattern term under an environment (no fresh variables). -/
def evalTerm (env : Env C) : PTerm C → Option (Term C)
  | .v x | .nv x => env.terms.lookup x
  | .ph => some .ph
  | .c k => some (.const k)

end Match

end Owl2Verify.SemWeb.Full.Prov.Constraints
