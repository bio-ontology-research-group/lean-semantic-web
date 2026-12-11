/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Basic

  Complete Lean translation of Section 18 ("Definition of SPARQL") of
  SPARQL 1.1 Query Language, W3C Recommendation 21 March 2013,
  https://www.w3.org/TR/sparql11-query/ , part 1 of 6:

  * 18.1 Initial definitions (RDF terms, simple literals, RDF datasets, active graph,
    dataset merge, query variables, triple patterns, basic graph patterns, property
    paths, property path patterns, solution mappings, solution sequences, solution
    sequence modifiers, the abstract query, query levels);
  * the notions of 18.3 used everywhere (μ0, Ω0, compatible mappings, merge, card);
  * the expression language, taken as a PARAMETER (section 17 is translated elsewhere):
    `ExprSem` bundles every section 17 / 15.1 / XPath operation that Section 18 calls;
  * the nondeterministic choices that Section 18 leaves open (ToList order, ORDER BY
    ties, REDUCED, SAMPLE, GROUP_CONCAT order), as an oracle `Choice` with the
    constraints the text states (`Choice.Admissible`).

  Representation choices (see also the coverage file):
  * A solution mapping is a finite association list kept sorted by variable
    (canonical form), so Lean equality is equality of partial functions on canonical
    lists. `Canon` states the invariant.
  * A multiset is a list, read up to permutation; card[Ω](μ) = `Ω.count μ`.
  * A solution sequence is a list (order significant).
  * Graphs are lists of triples, read as sets.
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-! ## 18.1.1 RDF Terms -/

/-- 18.1.1 "Let I be the set of all IRIs." IRIs are represented by their string form. -/
abbrev IRI := String

/-- 18.1.1 RDF Literals (RDF-L). SPARQL 1.1 is based on RDF 1.0: a literal has a lexical
form and optionally a datatype IRI or a language tag (`Literal.WF`: not both). -/
structure Literal where
  lex : String
  dt : Option IRI := none
  lang : Option String := none
  deriving DecidableEq, Repr

/-- Well-formedness of an RDF 1.0 literal: not both a datatype and a language tag. -/
def Literal.WF (l : Literal) : Prop := ¬ (l.dt.isSome ∧ l.lang.isSome)

/-- 18.1.1 "The set of RDF Terms, RDF-T, is I ∪ RDF-L ∪ RDF-B."  Blank nodes (RDF-B)
are identified by natural numbers, so that fresh blank nodes are easy to produce. -/
inductive Term where
  | iri (i : IRI)
  | lit (l : Literal)
  | bnode (b : Nat)
  deriving DecidableEq, Repr

namespace Term
def isIRI : Term → Bool | iri _ => true | _ => false
def isLit : Term → Bool | lit _ => true | _ => false
def isBNode : Term → Bool | bnode _ => true | _ => false
end Term

/-! ## 18.1.2 Simple Literal -/

/-- 18.1.2 "The set of Simple Literals is the set of all RDF Literals with no language tag
or datatype IRI." -/
def Literal.isSimple (l : Literal) : Bool := l.dt.isNone && l.lang.isNone

/-- A term is a simple literal. -/
def Term.isSimpleLiteral : Term → Bool
  | .lit l => l.isSimple
  | _ => false

/-! ## RDF graphs (from RDF Concepts; used by 18.1.3) -/

/-- An RDF triple. The type allows generalized triples; `Triple.WF` is the RDF condition. -/
abbrev Triple := Term × Term × Term

/-- RDF 1.0 well-formedness of a triple: subject IRI or blank node, predicate IRI. -/
def Triple.WF (t : Triple) : Prop := (t.1.isIRI ∨ t.1.isBNode) ∧ t.2.1.isIRI

/-- An RDF graph, as a list read as a set of triples. -/
abbrev Graph := List Triple

/-- Blank nodes occurring in a graph. -/
def Graph.bnodes (G : Graph) : List Nat :=
  G.flatMap fun (s, p, o) => [s, p, o].filterMap fun | .bnode b => some b | _ => none

/-- Largest blank node identifier in a graph plus one (a bound for fresh blank nodes). -/
def Graph.bnodeBound (G : Graph) : Nat := (G.bnodes.foldl max 0) + 1

/-- Rename blank nodes of a term by adding `off`. -/
def Term.shiftB (off : Nat) : Term → Term
  | .bnode b => .bnode (b + off)
  | t => t

/-- Rename blank nodes of a graph by adding `off` (a graph isomorphism). -/
def Graph.shiftB (off : Nat) (G : Graph) : Graph :=
  G.map fun (s, p, o) => (s.shiftB off, p.shiftB off, o.shiftB off)

/-- Merge of RDF graphs (RDF Semantics): union after standardising blank nodes apart.
The merge is defined up to isomorphism; this function picks the representative that
renames the blank nodes of the second graph beyond those of the first. -/
def Graph.merge (G1 G2 : Graph) : Graph :=
  G1 ++ (G2.shiftB G1.bnodeBound).filter fun t => !G1.contains t

/-! ## 18.1.3 RDF Dataset -/

/-- 18.1.3 "An RDF dataset is a set: { G, (<u1>, G1), (<u2>, G2), . . . (<un>, Gn) } where G
and each Gi are graphs, and each <ui> is an IRI." -/
structure Dataset where
  /-- "G is called the default graph." -/
  dflt : Graph
  /-- "(<ui>, Gi) are called named graphs." -/
  named : List (IRI × Graph)

/-- 18.1.3 "Each <ui> is distinct." -/
def Dataset.WF (D : Dataset) : Prop := (D.named.map Prod.fst).Nodup

/-- 18.6 "D[i] : The graph with IRI i in dataset D". -/
def Dataset.get? (D : Dataset) (i : IRI) : Option Graph := D.named.lookup i

/-- 18.1.3 Definition: Active Graph. "The active graph is the graph from the dataset used for
basic graph pattern matching."  A dataset paired with its active graph, D(G) of 18.6. -/
structure ActiveDataset where
  D : Dataset
  G : Graph

/-- 18.1.3 Definition: RDF Dataset Merge.
"G is the merge of G1 and G2; (<ui>, Gi) where <ui> is in N1 but not in N2; (<ui>, Gi) where
<ui> is in N2 but not in N1; (<ui>, Gi) where <ui> is equal to <uj> in N1 and equal to <uk> in
N2 and Gi is the merge of G1j and G2k". -/
def Dataset.merge (DS1 DS2 : Dataset) : Dataset where
  dflt := Graph.merge DS1.dflt DS2.dflt
  named :=
    (DS1.named.map fun (u, g) =>
        match DS2.named.lookup u with
        | some g2 => (u, Graph.merge g g2)
        | none => (u, g)) ++
      DS2.named.filter fun (u, _) => (DS1.named.lookup u).isNone

/-! ## 18.1.4 Query Variables -/

/-- 18.1.4 "A query variable is a member of the set V where V is infinite and disjoint from
RDF-T."  Besides named variables we have the fresh variables of the translation
(18.2.2.4 "?V is a fresh variable"), the temporary aggregate variables agg_i (18.2.4.1),
and the fresh variables of path evaluation (18.4, sequence paths). -/
inductive Var where
  | named (n : String)
  | fresh (n : Nat)
  | agg (i : Nat)
  | pathTmp (n : Nat)
  deriving DecidableEq, Repr

/-- A strict total order on variables, used to keep mappings in canonical form. -/
def Var.lt : Var → Var → Bool
  | .named a, .named b => decide (a < b)
  | .fresh a, .fresh b => decide (a < b)
  | .agg a, .agg b => decide (a < b)
  | .pathTmp a, .pathTmp b => decide (a < b)
  | a, b =>
    let r : Var → Nat := fun | .named _ => 0 | .fresh _ => 1 | .agg _ => 2 | .pathTmp _ => 3
    decide (r a < r b)

/-- An RDF term or a query variable (RDF-T ∪ V). -/
inductive TV where
  | var (v : Var)
  | term (t : Term)
  deriving DecidableEq, Repr

/-- Var(x1, ..., xn) of 18.4: the variables among the arguments. -/
def TV.vars : List TV → List Var
  | [] => []
  | .var v :: r => if (TV.vars r).contains v then TV.vars r else v :: TV.vars r
  | .term _ :: r => TV.vars r

/-! ## 18.1.5 Triple Patterns -/

/-- 18.1.5 "A triple pattern is member of the set: (RDF-T ∪ V) x (I ∪ V) x (RDF-T ∪ V)". -/
abbrev TriplePattern := TV × TV × TV

/-- The restriction of the predicate position to I ∪ V (18.1.5). Literal subjects are
allowed ("This definition of Triple Pattern includes literal subjects"). -/
def TriplePattern.WF (tp : TriplePattern) : Prop :=
  match tp.2.1 with
  | .var _ => True
  | .term t => t.isIRI = true

/-! ## 18.1.6 Basic Graph Patterns -/

/-- 18.1.6 "A Basic Graph Pattern is a set of Triple Patterns." (a list read as a set) -/
abbrev BGP := List TriplePattern

/-- 18.1.6 "The empty graph pattern is a basic graph pattern which is the empty set." -/
def BGP.empty : BGP := []

/-! ## 18.1.7 Property Path Patterns -/

/-- 18.1.7 Definition: Property Path. "A Property Path is a sequence of triples, ti in
sequence ST, ... such that, for i=0 to n, the object of ti is the same term as the subject
of ti+1." -/
def IsPropertyPath : List Triple → Prop
  | [] => True
  | [_] => True
  | t :: u :: r => t.2.2 = u.1 ∧ IsPropertyPath (u :: r)

/-- "We call the subject of t0 the start of the path." -/
def pathStart (st : List Triple) : Option Term := st.head?.map (·.1)

/-- "We call the object of tn the end of the path." -/
def pathEnd (st : List Triple) : Option Term := st.getLast?.map (·.2.2)

/-- "A Property Path is a path in graph G if each ti is a triple of G." -/
def IsPathIn (G : Graph) (st : List Triple) : Prop := IsPropertyPath st ∧ ∀ t ∈ st, t ∈ G

/-- 18.1.7 Definition: Property Path Expression, in its algebra form (18.2.2.3 table):
link, inv, seq, alt, ZeroOrMorePath, OneOrMorePath, ZeroOrOnePath, NPS. -/
inductive PathExpr where
  | link (i : IRI)
  | inv (p : PathExpr)
  | seq (p q : PathExpr)
  | alt (p q : PathExpr)
  | zeroOrMore (p : PathExpr)
  | oneOrMore (p : PathExpr)
  | zeroOrOne (p : PathExpr)
  | nps (s : List IRI)
  deriving DecidableEq, Repr

/-- 18.1.7 "A property path pattern is a member of the set: (RDF-T ∪ V) x PP x (RDF-T ∪ V)". -/
abbrev PathPattern := TV × PathExpr × TV

/-! ## 18.1.8 Solution Mapping -/

/-- 18.1.8 "A solution mapping, μ, is a partial function μ : V -> RDF-T."
Represented as an association list sorted by `Var.lt` (see `Canon`). -/
abbrev Mu := List (Var × Term)

/-- Canonical form of a mapping: keys strictly increasing. -/
def Canon : Mu → Prop
  | [] => True
  | [_] => True
  | a :: b :: r => Var.lt a.1 b.1 = true ∧ Canon (b :: r)

/-- Decidable check of `Canon`. -/
def canonB : Mu → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => Var.lt a.1 b.1 && canonB (b :: r)

/-- μ(v), the value of a mapping at a variable. -/
def Mu.app (μ : Mu) (v : Var) : Option Term := μ.lookup v

/-- 18.1.8 "The domain of μ, dom(μ), is the subset of V where μ is defined." -/
def Mu.dom (μ : Mu) : List Var := μ.map Prod.fst

/-- Insert a binding, keeping the list sorted; an existing binding for the variable is kept. -/
def Mu.insert (v : Var) (t : Term) : Mu → Mu
  | [] => [(v, t)]
  | (w, s) :: r =>
    if Var.lt v w then (v, t) :: (w, s) :: r
    else if v = w then (w, s) :: r
    else (w, s) :: Mu.insert v t r

/-- Canonical mapping from an arbitrary list of bindings (first binding of a variable wins). -/
def Mu.ofList (l : List (Var × Term)) : Mu := l.foldr (fun (v, t) acc => Mu.insert v t acc) []

/-- 18.1.8 Definition: Solution Sequence. "A solution sequence is a list of solutions,
possibly unordered." -/
abbrev SolSeq := List Mu

/-- Multisets of solution mappings (18.3: "the possible solutions form a multiset"),
as lists read up to permutation. -/
abbrev Multiset := List Mu

/-- 18.3 "Write card[Ω](μ) for the cardinality of solution mapping μ in a multiset of
mappings Ω." -/
def card (Ω : List Mu) (μ : Mu) : Nat := Ω.count μ

/-- Equality of multisets: same cardinality for every element. -/
def MsEq {α : Type} [DecidableEq α] (A B : List α) : Prop := ∀ x, A.count x = B.count x

/-- Decidable multiset equality (checked on the elements of both lists). -/
def msEqB {α : Type} [DecidableEq α] (A B : List α) : Bool :=
  (A ++ B).all fun x => A.count x == B.count x

/-! ## 18.3 notation used throughout -/

/-- 18.3 "Write μ0 for the mapping such that dom(μ0) is the empty set." -/
def mu0 : Mu := []

/-- 18.3 "Write Ω0 for the multiset consisting of exactly the empty mapping μ0, with
cardinality 1. This is the join identity." -/
def Omega0 : Multiset := [mu0]

/-- 18.3 "Write μ(x) for the solution mapping variable x to RDF term t : { (x, t) }". -/
def muSingle (x : Var) (t : Term) : Mu := [(x, t)]

/-- 18.3 "Write Ω(x) for the multiset consisting of exactly μ(?x->t)". -/
def omegaSingle (x : Var) (t : Term) : Multiset := [muSingle x t]

/-- 18.3 Definition: Compatible Mappings. "Two solution mappings μ1 and μ2 are compatible
if, for every variable v in dom(μ1) and in dom(μ2), μ1(v) = μ2(v)." -/
def Compatible (μ1 μ2 : Mu) : Prop :=
  ∀ v t1 t2, μ1.app v = some t1 → μ2.app v = some t2 → t1 = t2

/-- Executable compatibility test. -/
def compatible (μ1 μ2 : Mu) : Bool :=
  μ1.all fun (v, t) =>
    match μ2.lookup v with
    | none => true
    | some s => decide (s = t)

/-- 18.3 "If μ1 and μ2 are compatible then μ1 ∪ μ2 is also a mapping. Write merge(μ1, μ2)
for μ1 ∪ μ2". -/
def merge (μ1 μ2 : Mu) : Mu := μ1.foldr (fun (v, t) acc => Mu.insert v t acc) μ2

/-- Restriction of a mapping to a list of variables (Proj(μ, PV) of 18.5). -/
def Mu.restrict (μ : Mu) (vs : List Var) : Mu := μ.filter fun (v, _) => vs.contains v

/-- Domains are disjoint (used by Minus, 18.5). -/
def domDisjoint (μ1 μ2 : Mu) : Bool := μ1.all fun (v, _) => (μ2.lookup v).isNone

/-! ## 18.1.9 Solution Sequence Modifiers -/

/-- 18.1.9 "A solution sequence modifier is one of: Order By, Projection, Distinct, Reduced,
Offset, Limit". -/
inductive SolutionModifier where
  | orderBy
  | projection
  | distinct
  | reduced
  | offset
  | limit
  deriving DecidableEq, Repr

/-! ## Expressions (section 17, taken as a parameter)

Section 18 manipulates expressions syntactically (FILTER collection, EXISTS translation,
aggregate replacement, substitute) and evaluates them as `expr(μ)` (18.1.8). The concrete
operators and functions are those of section 17, formalised by another module: here they
are an arbitrary type `Fn` of operator/function symbols, interpreted by `ExprSem.apply`. -/

/-- Set functions of 18.5.1.1: "Count, Sum, Min, Max, Avg, GroupConcat, and Sample", plus
local extensions ("Systems may choose to expand this set using local extensions"). -/
inductive SetFn where
  | count
  | sum
  | min
  | max
  | avg
  | groupConcat
  | sample
  | ext (name : IRI)
  deriving DecidableEq, Repr

/-- Expressions over operator symbols `Fn`, with graph patterns of type `P` inside
EXISTS / NOT EXISTS. In the abstract syntax `P` is the syntax of group graph patterns; in
the algebra `P` is the algebra. `notExists` and `agg` occur only in the abstract syntax
(18.2.2.2 and 18.2.4.1 remove them). -/
inductive Expr (Fn P : Type) where
  | var (v : Var)
  | const (t : Term)
  /-- Any section 17 operator or function form applied to arguments. -/
  | app (f : Fn) (args : List (Expr Fn P))
  /-- EXISTS { P } (syntax) and exists(P) (algebra). -/
  | existsE (p : P)
  /-- NOT EXISTS { P } (syntax only). -/
  | notExistsE (p : P)
  /-- An aggregate R(args ; scalarvals) (syntax only); `star` is COUNT(*). -/
  | agg (f : SetFn) (distinct : Bool) (star : Bool) (args : List (Expr Fn P))
      (scalarvals : List (String × String))

/-- The parameter: everything Section 18 uses from sections 15.1 and 17 and from XPath
Functions and Operators. -/
structure ExprSem (Fn : Type) where
  /-- Value of an operator/function applied to argument values; `none` is an error.
  Non-strict forms (||, &&, IF, COALESCE, BOUND) receive the error-or-value of every
  argument, which is equivalent since evaluation is total and side-effect free. -/
  apply : Fn → List (Option Term) → Option Term
  /-- Effective boolean value (17.2.2); `none` is a type error. -/
  ebv : Term → Option Bool
  /-- The logical-and operator, used for "Conjunction of expressions in FS" (18.2.2.7). -/
  andFn : Fn
  /-- fn:not, used for NOT EXISTS (18.2.2.2). -/
  notFn : Fn
  /-- The boolean literal `true` (used in LeftJoin(G, A, true), 18.2.2.6) and false. -/
  boolTerm : Bool → Term
  /-- The xsd:integer literal for a natural number ("0"^^xsd:integer in Sum/Avg, Count
  results, the grouping constant (1)). -/
  intLit : Nat → Term
  /-- op:numeric-add (used by Sum, 18.5.1.3); `none` is an error. -/
  numericAdd : Term → Term → Option Term
  /-- op:numeric-divide (used by Avg, 18.5.1.4). -/
  numericDivide : Term → Term → Option Term
  /-- The ORDER BY ordering of 15.1 on values (`none` = unbound or error): strictly less. -/
  orderLt : Option Term → Option Term → Bool
  /-- CONCAT (17.4.3.12, corrected by errata-query-4). -/
  concat : List (Option Term) → Option Term
  /-- The simple literal with a given string ("" and the separator in GroupConcat). -/
  strLit : String → Term
  /-- Extension set functions (18.5.1.1 "local extensions"). -/
  extAgg : IRI → List (List (Option Term)) → List (String × String) → Option Term

/-! ## Nondeterministic choices left open by Section 18 -/

/-- The choices Section 18 leaves to the implementation:
* `perm`: the order of ToList ("a sequence of mappings μ in Ω in any order"), also used
  for the ToList in Sum/Min/Max and the order of GroupConcat ("The order of the strings is
  not specified");
* `sortBy`: OrderBy ("the sequence satisfies the ordering condition"), ties arbitrary;
* `reduce`: Reduced ("card[Reduced(Ψ)](μ) is between 1 and card[Ψ](μ)");
* `pick`: Sample ("returns an arbitrary value from the multiset").
Modelling note: a single oracle makes the same choice for equal inputs at different
places; the specification would allow different choices. -/
structure Choice where
  perm : {α : Type} → List α → List α
  sortBy : {α : Type} → (α → α → Bool) → List α → List α
  reduce : {α : Type} → [DecidableEq α] → List α → List α
  pick : {α : Type} → List α → Option α

/-- A sequence satisfies an ordering condition: no later element is strictly before an
earlier one. -/
def SortedBy {α : Type} (lt : α → α → Bool) : List α → Prop
  | [] => True
  | a :: r => (∀ b ∈ r, lt b a = false) ∧ SortedBy lt r

/-- The constraints stated in 18.5 on the choices. -/
structure Choice.Admissible (c : Choice) : Prop where
  perm_ok : ∀ {α : Type} [DecidableEq α] (l : List α), MsEq (c.perm l) l
  sortBy_perm : ∀ {α : Type} [DecidableEq α] (lt : α → α → Bool) (l : List α),
    MsEq (c.sortBy lt l) l
  sortBy_sorted : ∀ {α : Type} (lt : α → α → Bool) (l : List α), SortedBy lt (c.sortBy lt l)
  reduce_card : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α), x ∈ l →
    1 ≤ (c.reduce l).count x ∧ (c.reduce l).count x ≤ l.count x
  reduce_sub : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α), x ∈ c.reduce l → x ∈ l
  /-- 18.5 Reduced: "The order of Reduced(Ψ) must preserve any ordering given by OrderBy."
  Read as: the result is a subsequence of the input (completion pass, December 2026). -/
  reduce_order : ∀ {α : Type} [DecidableEq α] (l : List α), (c.reduce l).Sublist l
  pick_mem : ∀ {α : Type} (l : List α) (x : α), c.pick l = some x → x ∈ l
  pick_some : ∀ {α : Type} (l : List α), l ≠ [] → (c.pick l).isSome

/-- Insertion of an element into a sequence ordered by `lt` (stable: after equals). -/
def insertBy {α : Type} (lt : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: r => if lt a b then a :: b :: r else b :: insertBy lt a r

/-- Stable insertion sort. -/
def insertionSort {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | a :: r => insertBy lt a (insertionSort lt r)

/-- The default choice: ToList keeps the list order, ORDER BY is a stable insertion sort,
REDUCED removes nothing, SAMPLE takes the first element. -/
def defaultChoice : Choice where
  perm := fun l => l
  sortBy := fun lt l => insertionSort lt l
  reduce := fun l => l
  pick := fun l => l.head?

/-! ## 18.1.10 SPARQL Query -/

/-- Query forms (section 16; their semantics are not part of Section 18). -/
inductive QueryForm where
  | select
  | construct (template : List TriplePattern)
  | ask
  | describe (targets : List TV)
  deriving Repr

/-- 18.1.10 "A SPARQL Abstract Query is a tuple (E, DS, QF) where: E is a SPARQL algebra
expression, DS is an RDF Dataset, QF is a query form". Generic in the algebra type. -/
structure AbstractQuery (Alg : Type) where
  E : Alg
  DS : Dataset
  QF : QueryForm

end Owl2Verify.SemWeb.Full.SparqlAlgebra
