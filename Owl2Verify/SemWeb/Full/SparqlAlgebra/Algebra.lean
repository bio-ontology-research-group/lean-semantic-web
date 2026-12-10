import Owl2Verify.SemWeb.Full.SparqlAlgebra.Basic

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Algebra

  SPARQL 1.1 Query Language, Section 18, part 2 of 6:
  * 18.3 Basic graph pattern matching (pattern instance mappings, the declarative
    definition, and an executable matcher), 18.3.2 scoping graph;
  * 18.4 Property path evaluation (every case, the node set, ALP);
  * 18.5 the algebra operators on multisets and sequences (Filter, Join, Diff, LeftJoin,
    Union, Minus, Extend, ToList, OrderBy, Project, Distinct, Reduced, Slice, ToMultiSet);
  * 18.5.1 the aggregate algebra (Group, ListEval, Aggregation, AggregateJoin, Flatten,
    and every set function: Count, Sum, Avg, Min, Max, GroupConcat, Sample);
  * the SPARQL algebra expression type itself (the symbols listed in 18.2).

  The operators take the value of an expression as a function `Mu → Except Err (Option Term)`
  ("Write expr(μ) for the value of the expression expr, using the terms for variables given
  by μ. Evaluation may result in an error.", 18.1.8): `none` is a SPARQL expression error,
  an `Except` error is a failure of the model (fuel, ill-formed or undefined algebra).
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-! ## Failures of evaluation (not SPARQL expression errors) -/

/-- Reasons why the evaluation of an algebra expression has no defined result. -/
inductive Err where
  /-- The evaluation fuel ran out (modelling artefact). -/
  | noFuel
  /-- The algebra expression is ill-formed (e.g. substitute put a term where only a
  variable may stand, or a syntax-only form reached evaluation). -/
  | illFormed
  /-- 18.5 "Extend is undefined when var in dom(μ)." -/
  | extendUndefined
  /-- An operator received the wrong kind of value (e.g. Join applied to a grouping). -/
  | wrongSort
  /-- SERVICE evaluation failed (Federated Query). -/
  | serviceFailed
  deriving DecidableEq, Repr

/-- The value of an expression on a mapping (18.1.8 "expr(μ)"). -/
abbrev ExprVal := Mu → Except Err (Option Term)

/-! ## 18.3.1 Basic graph pattern matching -/

/-- Variables occurring in a BGP (18.2.1 "v occurs in the BGP"), without repetition. -/
def bgpVars (b : BGP) : List Var :=
  TV.vars (b.flatMap fun (s, p, o) => [s, p, o])

/-- Blank nodes occurring in a BGP. -/
def bgpBNodes (b : BGP) : List Nat :=
  (b.flatMap fun (s, p, o) => [s, p, o].filterMap fun
    | .term (.bnode n) => some n
    | _ => none).foldr (fun n acc => if acc.contains n then acc else n :: acc) []

/-- 18.3.1 Definition: Pattern Instance Mapping. "A Pattern Instance Mapping, P, is the
combination of an RDF instance mapping, σ, and solution mapping, μ. P(x) = μ(σ(x))".
"P(x) denotes the result of replacing blank nodes b in x for which σ is defined with σ(b)
and all variables v in x for which μ is defined with μ(v)." -/
def applyP (σ : Nat → Option Term) (μ : Mu) : TV → TV
  | .term (.bnode b) => match σ b with | some t => .term t | none => .term (.bnode b)
  | .var v => match μ.app v with | some t => .term t | none => .var v
  | x => x

/-- P applied to a triple pattern gives an RDF triple if no variable is left. -/
def instTP (σ : Nat → Option Term) (μ : Mu) (tp : TriplePattern) : Option Triple :=
  match applyP σ μ tp.1, applyP σ μ tp.2.1, applyP σ μ tp.2.2 with
  | .term s, .term p, .term o => some (s, p, o)
  | _, _, _ => none

/-- "P(BGP) is a subgraph of G". -/
def InstSubgraph (G : Graph) (σ : Nat → Option Term) (μ : Mu) (b : BGP) : Prop :=
  ∀ tp ∈ b, ∃ t, instTP σ μ tp = some t ∧ t ∈ G

/-- 18.3.1 Definition: Basic Graph Pattern Matching. "μ is a solution for BGP from G when
there is a pattern instance mapping P such that P(BGP) is a subgraph of G and μ is the
restriction of P to the query variables in BGP." -/
def IsBGPSolution (G : Graph) (b : BGP) (μ : Mu) : Prop :=
  Canon μ ∧ (∀ v, v ∈ μ.dom ↔ v ∈ bgpVars b) ∧ ∃ σ, InstSubgraph G σ μ b

/-- "card[Ω](μ) = card[Ω](number of distinct RDF instance mappings, σ, such that P = μ(σ)
is a pattern instance mapping and P(BGP) is a subgraph of G)."  An instance mapping is
counted by its restriction to the blank nodes of the BGP (otherwise there would be
infinitely many; see Observations). `n` is that number. -/
def BGPCard (G : Graph) (b : BGP) (μ : Mu) (n : Nat) : Prop :=
  ∃ L : List (List (Nat × Term)), L.Nodup ∧ L.length = n ∧
    ∀ s : List (Nat × Term),
      s ∈ L ↔ (s.map Prod.fst = bgpBNodes b ∧ InstSubgraph G (fun x => s.lookup x) μ b)

/-- Keys of a pattern instance mapping during matching: variables and blank nodes. -/
inductive PKey where
  | v (x : Var)
  | b (n : Nat)
  deriving DecidableEq

/-- The key of a pattern position, or the constant term. -/
def pkeyOf : TV → Sum PKey Term
  | .var x => .inl (.v x)
  | .term (.bnode n) => .inl (.b n)
  | .term t => .inr t

/-- Match one pattern position against a term under a partial assignment. -/
def unifyPos (asg : List (PKey × Term)) (x : TV) (t : Term) : Option (List (PKey × Term)) :=
  match pkeyOf x with
  | .inr c => if c = t then some asg else none
  | .inl k =>
    match asg.lookup k with
    | some u => if u = t then some asg else none
    | none => some ((k, t) :: asg)

/-- All extensions of `asg` matching triple pattern `tp` against some triple of G. -/
def matchTP (G : Graph) (asg : List (PKey × Term)) (tp : TriplePattern) :
    List (List (PKey × Term)) :=
  G.filterMap fun (s, p, o) => do
    let a1 ← unifyPos asg tp.1 s
    let a2 ← unifyPos a1 tp.2.1 p
    unifyPos a2 tp.2.2 o

/-- Backtracking matcher: one result per pattern instance mapping (σ, μ) with
P(BGP) ⊆ G (G read as a set without repeated triples). -/
def bgpMatch (G : Graph) : BGP → List (PKey × Term) → List (List (PKey × Term))
  | [], asg => [asg]
  | tp :: r, asg => (matchTP G asg tp).flatMap fun a => bgpMatch G r a

/-- Executable 18.3.1: the multiset of solutions of a BGP over G, the multiplicity of μ
being the number of instance mappings σ. "If a basic graph pattern is the empty set, then
the solution is Ω0." -/
def evalBGP (G : Graph) (b : BGP) : Multiset :=
  (bgpMatch G b []).map fun asg =>
    Mu.ofList (asg.filterMap fun | (.v x, t) => some (x, t) | _ => none)

/-- All terms of a graph (the only possible values of σ and μ in a match). -/
def Graph.terms (G : Graph) : List Term :=
  (G.flatMap fun (s, p, o) => [s, p, o]).foldr (fun t acc => if acc.contains t then acc else t :: acc) []

/-- All assignments of values from `cands` to the keys `ks`. -/
def allAssign {κ : Type} (cands : List Term) : List κ → List (List (κ × Term))
  | [] => [[]]
  | k :: ks => (allAssign cands ks).flatMap fun a => cands.map fun t => (k, t) :: a

/-- A second executable reading of 18.3.1 that follows the definition literally: every
μ with dom(μ) = vars(BGP) and every σ on the blank nodes of the BGP, with values among the
terms of G, kept when P(BGP) ⊆ G. Used to cross-check `evalBGP` on examples. -/
def evalBGPDef (G : Graph) (b : BGP) : Multiset :=
  (allAssign G.terms (bgpVars b)).flatMap fun m =>
    let μ := Mu.ofList m
    (allAssign G.terms (bgpBNodes b)).filterMap fun s =>
      if b.all (fun tp => match instTP (fun x => s.lookup x) μ tp with
                          | some t => G.contains t
                          | none => false)
      then some μ else none

/-! ## 18.3.2 Treatment of blank nodes: the scoping graph -/

/-- 18.3.2 "the scoping graph, which is graph-equivalent to the active graph of DS but
shares no blank nodes with DS or with BGP."  A graph SG is a scoping graph for AG avoiding
the blank nodes `avoid` if it is the image of AG under an injective blank node renaming
whose range avoids `avoid`. -/
def IsScopingGraph (AG SG : Graph) (avoid : List Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ a b, f a = f b → a = b) ∧ (∀ b ∈ AG.bnodes, f b ∉ avoid) ∧
    SG = AG.map fun (s, p, o) =>
      let r : Term → Term := fun | .bnode b => .bnode (f b) | t => t
      (r s, r p, r o)

/-- A dataset with all blank nodes renamed beyond `off` (used to build the scoping graph
of every graph of the dataset at once: "The same scoping graph is used for all solutions
to a single query"). -/
def Dataset.shiftB (off : Nat) (D : Dataset) : Dataset where
  dflt := D.dflt.shiftB off
  named := D.named.map fun (u, g) => (u, g.shiftB off)

theorem shiftB_isScoping (AG : Graph) (avoid : List Nat) (off : Nat)
    (h : ∀ b ∈ AG.bnodes, b + off ∉ avoid) : IsScopingGraph AG (AG.shiftB off) avoid := by
  refine ⟨fun b => b + off, fun a b hab => by simp at hab; omega, h, ?_⟩
  unfold Graph.shiftB
  apply List.map_congr_left
  intro x _
  rcases x with ⟨s, p, o⟩
  cases s <;> cases p <;> cases o <;> rfl

/-! ## 18.4 Property path patterns -/

/-- 18.4 Definition: Node set of a graph. "nodes(G) = { n | n is an RDF term that is used
as a subject or object of a triple of G}". -/
def nodes (G : Graph) : List Term :=
  (G.flatMap fun (s, _, o) => [s, o]).foldr (fun t acc => if acc.contains t then acc else t :: acc) []

/-- Remove duplicates, keeping first occurrences (set-valued results). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: r => a :: (dedup r).filter (· ≠ a)

/-- 18.4 Definition: Function ALP, the recursive part.
"ALP(x:term, path, V:set of RDF terms) = if ( x in V ) return; add x to V;
X = eval(x,path); For n:term in X: ALP(n, path, V)".  `step` is eval(x, path); `fuel`
bounds the recursion depth (modelling note: the depth is at most the number of distinct
terms reachable, at most |nodes(G)| + 1, so fuel |nodes(G)| + 2 suffices). V is a set,
as corrected by errata-query-1. -/
def alpGo (step : Term → List Term) : Nat → Term → List Term → List Term
  | 0, _, V => V
  | f + 1, x, V =>
    if V.contains x then V
    else (step x).foldl (fun V' n => alpGo step f n V') (V ++ [x])

/-- 18.4 "ALP(x:term, path) = Let V = empty multiset; ALP(x:term, path, V); return is V". -/
def alp (step : Term → List Term) (fuel : Nat) (x : Term) : List Term := alpGo step fuel x []

/-- Values of a variable in a list of mappings (extracting eval(x, path) from
eval(Path(x, path, ?v))). -/
def valuesOf (v : Var) (Ω : List Mu) : List Term := Ω.filterMap fun μ => μ.app v

/-- μ'(μ, x) of 18.4: "μ'(μ,x) = μ(x) if x is a variable; μ'(μ,t) = t if t is a RDF term". -/
def muPrime (μ : Mu) : TV → Option Term
  | .var v => μ.app v
  | .term t => some t

/-- 18.4 Definition: Evaluation of NegatedPropertySet, LITERAL reading:
"eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G, such that the IRI of
p ∉ S }".  As written, μ ranges over all mappings (no restriction on dom(μ)). -/
def NPSLiteral (G : Graph) (S : List IRI) (x y : TV) (μ : Mu) : Prop :=
  ∃ s o p, muPrime μ x = some s ∧ muPrime μ y = some o ∧ (s, Term.iri p, o) ∈ G ∧ p ∉ S

/-- Build the mapping {(X, a), (Y, b)} for endpoint pairs (terms contribute nothing);
`none` if the same variable would get two values. -/
def bindEnds (x : TV) (a : Term) (y : TV) (b : Term) : Option Mu :=
  let m1 : Mu := match x with | .var v => [(v, a)] | .term _ => []
  let m2 : Mu := match y with | .var v => [(v, b)] | .term _ => []
  if compatible m1 m2 then some (merge m1 m2) else none

/-- Do endpoints that are terms agree with the given values? -/
def endOK (x : TV) (a : Term) : Bool :=
  match x with
  | .term t => decide (t = a)
  | .var _ => true

/-- 18.4: eval(Path(X, PP, Y)) over the active graph G, for every path form.
`d` is the nesting depth, used to name the fresh variables of sequence paths and of
eval(x:term, path) (`Var.pathTmp d`). -/
def evalPath (G : Graph) (d : Nat) (x : TV) : PathExpr → TV → Multiset
  /- Definition: Evaluation of Predicate Property Path.
     "eval(Path(X, link(iri), Y)) = evaluation of basic graph pattern {X iri Y}" -/
  | .link i, y => evalBGP G [(x, .term (.iri i), y)]
  /- Definition: Evaluation of Inverse Property Path.
     "eval(Path(X, inv(P), Y)) = eval(Path(Y, P, X))" -/
  | .inv p, y => evalPath G d y p x
  /- Definition: Evaluation of Sequence Property Path.
     "A = Join( eval(Path(X, P, V)), eval(Path(V, Q, Y)) );
      eval(Path(X, seq(P,Q), Y)) = Project(A, Var(X,Y))" -/
  | .seq p q, y =>
    let V := TV.var (.pathTmp d)
    let A := (evalPath G (d + 1) x p V).flatMap fun μ1 =>
      (evalPath G (d + 1) V q y).filterMap fun μ2 =>
        if compatible μ1 μ2 then some (merge μ1 μ2) else none
    A.map fun μ => μ.restrict (TV.vars [x, y])
  /- Definition: Evaluation of Alternative Property Path.
     "eval(Path(X, alt(P,Q), Y)) = Union(eval(Path(X, P, Y)), eval(Path(X, Q, Y)))" -/
  | .alt p q, y => evalPath G d x p y ++ evalPath G d x q y
  /- Definition: Evaluation of ZeroOrOnePath (four cases). -/
  | .zeroOrOne p, y =>
    let one := evalPath G d x p y
    match x, y with
    | .term a, .var vy =>
      -- "{ (Y, yn) | yn = X or {(Y, yn)} in eval(Path(X,P,Y)) }"
      dedup ([(vy, a)] :: (valuesOf vy one).map fun t => [(vy, t)])
    | .var vx, .term b =>
      -- "{ (X, xn) | xn = Y or {(X, xn)} in eval(Path(X,P,Y)) }"
      dedup ([(vx, b)] :: (valuesOf vx one).map fun t => [(vx, t)])
    | .term a, .term b =>
      -- "{ {} } if X = Y or eval(Path(X,P,Y)) is not empty; { } othewise"
      if a = b || !one.isEmpty then [mu0] else []
    | .var vx, .var vy =>
      -- "{ (X, xn) (Y, yn) | either (yn in nodes(G) and xn = yn) or
      --   {(X,xn), (Y,yn)} in eval(Path(X,P,Y)) }"
      dedup ((nodes G).filterMap (fun n => bindEnds (.var vx) n (.var vy) n) ++ one)
  /- Definition: Evaluation of ZeroOrMorePath. -/
  | .zeroOrMore p, y =>
    let tmp := Var.pathTmp d
    let fuel := (nodes G).length + 2
    -- eval(x:term, path) for the forward and the inverse path (inv unfolded by its
    -- definition: eval(Path(n, inv(P), V)) = eval(Path(V, P, n))).
    let stepF : Term → List Term := fun n => valuesOf tmp (evalPath G (d + 1) (.term n) p (.var tmp))
    let stepB : Term → List Term := fun n => valuesOf tmp (evalPath G (d + 1) (.var tmp) p (.term n))
    match x, y with
    | .term a, .var vy =>
      -- "eval(Path(X:term, ZeroOrMorePath(path), vy:var)) = { { (vy, n) } | n in ALP(X, path) }"
      (alp stepF fuel a).map fun n => [(vy, n)]
    | .var vx, .var vy =>
      -- "{ { (vx, t), (vy, n) } | t in nodes(G), (vy, n) in
      --    eval(Path(t, ZeroOrMorePath(path), vy)) }"
      (nodes G).flatMap fun t => (alp stepF fuel t).filterMap fun n => bindEnds (.var vx) t (.var vy) n
    | .var vx, .term b =>
      -- "eval(Path(vx:var, ZeroOrMorePath(path), y:term)) =
      --    eval(Path(y:term, ZeroOrMorePath(inv(path)), vx:var))"
      (alp stepB fuel b).map fun n => [(vx, n)]
    | .term a, .term b =>
      -- "{ { } } if { (vy:var,y) } in eval(Path(x, ZeroOrMorePath(path) vy); { } otherwise"
      if (alp stepF fuel a).contains b then [mu0] else []
  /- Definition: Evaluation of OneOrMorePath. -/
  | .oneOrMore p, y =>
    let tmp := Var.pathTmp d
    let fuel := (nodes G).length + 2
    let stepF : Term → List Term := fun n => valuesOf tmp (evalPath G (d + 1) (.term n) p (.var tmp))
    let stepB : Term → List Term := fun n => valuesOf tmp (evalPath G (d + 1) (.var tmp) p (.term n))
    -- "Let X = eval(x, path); Let V = the empty multiset; For n in X: ALP(n, path, V);
    --  result is V"
    let oneOrMoreFrom (step : Term → List Term) (a : Term) : List Term :=
      (step a).foldl (fun V n => alpGo step fuel n V) []
    match x, y with
    | .term a, .var vy => (oneOrMoreFrom stepF a).map fun n => [(vy, n)]
    | .var vx, .var vy =>
      -- "{ { (vx, t), (vy, n) } | t in nodes(G), (vy, n) in eval(Path(t, OneOrMorePath(path), vy)) }"
      (nodes G).flatMap fun t => (oneOrMoreFrom stepF t).filterMap fun n =>
        bindEnds (.var vx) t (.var vy) n
    | .var vx, .term b =>
      -- "eval(Path(y:term, OneOrMorePath(inv(path)), vx))"
      (oneOrMoreFrom stepB b).map fun n => [(vx, n)]
    | .term a, .term b =>
      if (oneOrMoreFrom stepF a).contains b then [mu0] else []
  /- Definition: Evaluation of NegatedPropertySet, with dom(μ) = Var(x, y) (the literal
     text does not restrict dom(μ): see `NPSLiteral` and Observations), as a set. -/
  | .nps S, y =>
    dedup (G.filterMap fun (s, p, o) =>
      match p with
      | .iri pi =>
        if S.contains pi then none
        else if endOK x s && endOK y o then bindEnds x s y o else none
      | _ => none)

/-! ## 18.5 SPARQL algebra operators -/

section Operators
variable {Fn : Type} (sem : ExprSem Fn)

/-- "expr(μ) ... has an effective boolean value of true". -/
def ebvTrue (v : Option Term) : Bool :=
  match v with
  | some t => sem.ebv t == some true
  | none => false

/-- "expr(merge(μ, μ')) has an effective boolean value of false". -/
def ebvFalse (v : Option Term) : Bool :=
  match v with
  | some t => sem.ebv t == some false
  | none => false

/-- 18.5 Definition: Filter. "Filter(expr, Ω, D(G)) = { μ | μ in Ω and expr(μ) is an
expression that has an effective boolean value of true }; card[Filter(expr, Ω, D(G))](μ) =
card[Ω](μ)". (The dataset D(G) is carried by `e`, which evaluates exists.) -/
def opFilter (e : ExprVal) (Ω : Multiset) : Except Err Multiset :=
  Ω.filterM fun μ => do return ebvTrue sem (← e μ)

end Operators

/-- 18.5 Definition: Join. "Join(Ω1, Ω2) = { merge(μ1, μ2) | μ1 in Ω1 and μ2 in Ω2, and μ1
and μ2 are compatible }; card[Join(Ω1, Ω2)](μ) = ... sum over (μ1, μ2),
card[Ω1](μ1)*card[Ω2](μ2)". The list comprehension realises the sum of products. -/
def opJoin (Ω1 Ω2 : Multiset) : Multiset :=
  Ω1.flatMap fun μ1 => Ω2.filterMap fun μ2 =>
    if compatible μ1 μ2 then some (merge μ1 μ2) else none

section Operators2
variable {Fn : Type} (sem : ExprSem Fn)

/-- 18.5 Definition: Diff, LITERAL text. "Diff(Ω1, Ω2, expr) = { μ | μ in Ω1 such that
∀ μ′ in Ω2, either μ and μ′ are not compatible or μ and μ' are compatible and
expr(merge(μ, μ')) has an effective boolean value of false }; card = card[Ω1](μ)". -/
def opDiff (e : ExprVal) (Ω1 Ω2 : Multiset) : Except Err Multiset :=
  Ω1.filterM fun μ => Ω2.allM fun μ' =>
    if compatible μ μ' then do return ebvFalse sem (← e (merge μ μ')) else pure true

/-- Diff as clarified by errata-query-12: "expr(merge(μ, μ')) does not have an effective
boolean value of true" (errors count as false). -/
def opDiffErrata12 (e : ExprVal) (Ω1 Ω2 : Multiset) : Except Err Multiset :=
  Ω1.filterM fun μ => Ω2.allM fun μ' =>
    if compatible μ μ' then do return !ebvTrue sem (← e (merge μ μ')) else pure true

/-- 18.5 Definition: LeftJoin. "LeftJoin(Ω1, Ω2, expr) = Filter(expr, Join(Ω1, Ω2)) ∪
Diff(Ω1, Ω2, expr); card[LeftJoin](μ) = card[Filter(expr, Join(Ω1, Ω2))](μ) +
card[Diff(Ω1, Ω2, expr)](μ)". -/
def opLeftJoin (e : ExprVal) (Ω1 Ω2 : Multiset) : Except Err Multiset := do
  let f ← opFilter sem e (opJoin Ω1 Ω2)
  let d ← opDiff sem e Ω1 Ω2
  return f ++ d

/-- 18.5 LeftJoin "Written in full" (the explanatory expansion, as published, with the
third clause "∃ μ2 in Ω2, μ1 and μ2 are compatible and expr(merge(μ1, μ2)) is false",
which errata-query-7 corrects). -/
def opLeftJoinWrittenInFull (e : ExprVal) (Ω1 Ω2 : Multiset) : Except Err Multiset := do
  let part1 ← opFilter sem e (opJoin Ω1 Ω2)
  let part2 := Ω1.filter fun μ1 => Ω2.all (fun μ2 => !compatible μ1 μ2) || Ω2.isEmpty
  let part3 ← Ω1.filterM fun μ1 => Ω2.anyM fun μ2 =>
    if compatible μ1 μ2 then do return ebvFalse sem (← e (merge μ1 μ2)) else pure false
  return part1 ++ part2 ++ part3

end Operators2

/-- 18.5 Definition: Union. "Union(Ω1, Ω2) = { μ | μ in Ω1 or μ in Ω2 };
card[Union(Ω1, Ω2)](μ) = card[Ω1](μ) + card[Ω2](μ)". -/
def opUnion (Ω1 Ω2 : Multiset) : Multiset := Ω1 ++ Ω2

/-- 18.5 Definition: Minus. "Minus(Ω1, Ω2) = { μ | μ in Ω1 . ∀ μ' in Ω2, either μ and μ'
are not compatible or dom(μ) and dom(μ') are disjoint }; card = card[Ω1](μ)". -/
def opMinus (Ω1 Ω2 : Multiset) : Multiset :=
  Ω1.filter fun μ => Ω2.all fun μ' => !compatible μ μ' || domDisjoint μ μ'

/-- 18.5 Definition: Extend, on one mapping. "Extend(μ, var, expr) = μ ∪ { (var,value) |
var not in dom(μ) and value = expr(μ) }; Extend(μ, var, expr) = μ if var not in dom(μ) and
expr(μ) is an error; Extend is undefined when var in dom(μ)." -/
def extendOne (μ : Mu) (v : Var) (e : ExprVal) : Except Err Mu :=
  if (μ.app v).isSome then throw .extendUndefined
  else do
    match ← e μ with
    | some t => return Mu.insert v t μ
    | none => return μ

/-- 18.5 "Extend(Ω, var, expr) = { Extend(μ, var, expr) | μ in Ω }". -/
def opExtend (Ω : Multiset) (v : Var) (e : ExprVal) : Except Err Multiset :=
  Ω.mapM fun μ => extendOne μ v e

/-- 18.5 Definition: ToList. "ToList(Ω) = a sequence of mappings μ in Ω in any order, with
card[Ω](μ) occurrences of μ". -/
def opToList (c : Choice) (Ω : Multiset) : SolSeq := c.perm Ω

/-- Lexicographic ORDER BY comparison of key lists: `asc` per condition (15.1, 18.5). -/
def keyLt (lt : Option Term → Option Term → Bool) :
    List Bool → List (Option Term) → List (Option Term) → Bool
  | asc :: ds, a :: as, b :: bs =>
    let before := if asc then lt a b else lt b a
    let after := if asc then lt b a else lt a b
    before || (!after && keyLt lt ds as bs)
  | _, _, _ => false

/-- 18.5 Definition: OrderBy. "OrderBy(Ψ, condition) = [ μ | μ in Ψ and the sequence
satisfies the ordering condition]; card = card[Ψ](μ)". The keys (values of the order
expressions) are computed first; the condition is `keyLt` on keys. -/
def opOrderBy (c : Choice) (lt : Option Term → Option Term → Bool) (asc : List Bool)
    (keyed : List (Mu × List (Option Term))) : SolSeq :=
  (c.sortBy (fun a b => keyLt lt asc a.2 b.2) keyed).map Prod.fst

/-- 18.5 Definition: Project. "Proj(μ, PV) to be the restriction of μ to variables in PV.
Project(Ψ, PV) = [ Proj(Ψ[μ], PV) | μ in Ψ ]". (Order preserved.) -/
def opProject (Ψ : SolSeq) (PV : List Var) : SolSeq := Ψ.map fun μ => μ.restrict PV

/-- 18.5 Definition: Distinct. "Distinct(Ψ) = [ μ | μ in Ψ ]; card[Distinct(Ψ)](μ) = 1.
The order of Distinct(Ψ) must preserve any ordering given by OrderBy." -/
def opDistinct (Ψ : SolSeq) : SolSeq := dedup Ψ

/-- 18.5 Definition: Reduced. "card[Reduced(Ψ)](μ) is between 1 and card[Ψ](μ)". -/
def opReduced (c : Choice) (Ψ : SolSeq) : SolSeq := c.reduce Ψ

/-- 18.5 Definition: Slice. "Slice(Ψ, start, length)[i] = Ψ[start+i] for i = 0 to
(length-1)"; length defaults to size(M) - start (18.2.5.5), here `none`. -/
def opSlice (Ψ : SolSeq) (start : Nat) (length : Option Nat) : SolSeq :=
  match length with
  | some l => (Ψ.drop start).take l
  | none => Ψ.drop start

/-- 18.5 Definition: ToMultiSet. "ToMultiSet(Ψ) = { μ | μ in Ψ }; card = card[Ψ](μ)". -/
def opToMultiSet (Ψ : SolSeq) : Multiset := Ψ

/-! ## 18.5.1 Aggregate algebra -/

/-- Group keys: lists of values or errors (ListEval results). -/
abbrev Key := List (Option Term)

/-- 18.5.1 Definition: ListEval. "ListEval((expr1, ..., exprn), μ) returns a list (e1, ...,
en), where ei = expri(μ) or error. ListEval retains errors". -/
def listEval (es : List ExprVal) (μ : Mu) : Except Err Key := es.mapM fun e => e μ

/-- 18.5.1 Definition: Group. "Group(exprlist, Ω) = { ListEval(exprlist, μ) → { μ' | μ' in
Ω, ListEval(exprlist, μ) = ListEval(exprlist, μ') } | μ in Ω }".  The groups are kept as
multisets (the set-builder { μ' | ... } is read with multiplicities; see Observations). -/
def opGroup (es : List ExprVal) (Ω : Multiset) : Except Err (List (Key × Multiset)) := do
  let keyed ← Ω.mapM fun μ => do return (μ, ← listEval es μ)
  let keys := dedup (keyed.map Prod.snd)
  return keys.map fun k => (k, (keyed.filter fun p => p.2 = k).map Prod.fst)

/-- 18.5.1 Definition: Flatten. "Flatten(M) ... returns the multiset { x | L in M and x in L }". -/
def flatten (M : List Key) : List (Option Term) := M.flatten

section SetFunctions
variable {Fn : Type} (sem : ExprSem Fn) (c : Choice)

/-- 18.5.1.2 Definition: Count. "N = Flatten(M); remove error elements from N;
Count(M) = card[N]". -/
def setCount (M : List Key) : Option Term :=
  some (sem.intLit ((flatten M).filter Option.isSome).length)

/-- op:numeric-add lifted to errors. -/
def addOpt (a b : Option Term) : Option Term := do sem.numericAdd (← a) (← b)

/-- 18.5.1.3 "Sum(S) = op:numeric-add(S1, Sum(S2..n)) when card[S] > 1;
Sum(S) = op:numeric-add(S1, 0) when card[S] = 1; Sum(S) = "0"^^xsd:integer when card[S] = 0". -/
def sumSeq : List (Option Term) → Option Term
  | [] => some (sem.intLit 0)
  | [s] => addOpt sem s (some (sem.intLit 0))
  | s :: r => addOpt sem s (sumSeq r)

/-- 18.5.1.3 Definition: Sum. "Sum(M) = Sum(ToList(Flatten(M)))." -/
def setSum (M : List Key) : Option Term := sumSeq sem (c.perm (flatten M))

/-- 18.5.1.4 Definition: Avg. "Avg(M) = "0"^^xsd:integer, where Count(M) = 0;
Avg(M) = Sum(M) / Count(M), where Count(M) > 0". -/
def setAvg (M : List Key) : Option Term :=
  let n := ((flatten M).filter Option.isSome).length
  if n = 0 then some (sem.intLit 0)
  else do sem.numericDivide (← setSum sem c M) (sem.intLit n)

/-- 18.5.1.5 Definition: Min. "Min(M) = Min(ToList(Flatten(M))); Min({}) = error. ... this
sequence is ordered as per the ORDER BY ASC clause. Min(S) = S0". -/
def setMin (M : List Key) : Option Term :=
  match c.sortBy sem.orderLt (c.perm (flatten M)) with
  | [] => none
  | s :: _ => s

/-- 18.5.1.6 Definition: Max. "Max(M) = Max(ToList(Flatten(M))); Max({}) = error. ... ordered
as per the ORDER BY DESC clause. Max(S) = S0". -/
def setMax (M : List Key) : Option Term :=
  match c.sortBy (fun a b => sem.orderLt b a) (c.perm (flatten M)) with
  | [] => none
  | s :: _ => s

/-- 18.5.1.7 "GroupConcat(S, sep) = "", where |S| = 0; = CONCAT("", S0), where |S| = 1;
= CONCAT(S0, sep, GroupConcat(S1..n-1, sep)), where |S| > 1". -/
def groupConcatSeq (sep : String) : List (Option Term) → Option Term
  | [] => some (sem.strLit "")
  | [s] => sem.concat [some (sem.strLit ""), s]
  | s :: r => sem.concat [s, some (sem.strLit sep), groupConcatSeq sep r]

/-- 18.5.1.7 Definition: GroupConcat. "If the "separator" scalar argument is absent from
GROUP_CONCAT then it is taken to be the "space" character ... The multiset of values, M
passed as an argument is converted to a sequence S. GroupConcat(M, scalarvals) =
GroupConcat(Flatten(M), scalarvals("separator"))". -/
def setGroupConcat (M : List Key) (scalarvals : List (String × String)) : Option Term :=
  groupConcatSeq sem ((scalarvals.lookup "separator").getD " ") (c.perm (flatten M))

/-- 18.5.1.8 Definition: Sample. "Sample(M) = v, where v in Flatten(M); Sample({}) = error". -/
def setSample (M : List Key) : Option Term := (c.pick (flatten M)).getD none

/-- The set function named by `f` (18.5.1.1). -/
def applySetFn (f : SetFn) (M : List Key) (scalarvals : List (String × String)) : Option Term :=
  match f with
  | .count => setCount sem M
  | .sum => setSum sem c M
  | .avg => setAvg sem c M
  | .min => setMin sem c M
  | .max => setMax sem c M
  | .groupConcat => setGroupConcat sem c M scalarvals
  | .sample => setSample c M
  | .ext name => sem.extAgg name M scalarvals

/-- 18.5.1 Definition: Aggregation. "Aggregation(exprlist, func, scalarvals, { key1→Ω1, ...,
keym→Ωm } ) = { (key, F(Ω)) | key → Ω in { ... } } where M(Ω) = { ListEval(exprlist, μ) |
μ in Ω }; F(Ω) = func(M(Ω), scalarvals), for non-DISTINCT; F(Ω) = func(Distinct(M(Ω)),
scalarvals), for DISTINCT".  "Special Case: when COUNT is used with the expression * the
value of F will be the cardinality of the group solution sequence, card[Ω], or
card[Distinct(Ω)] if the DISTINCT keyword is present." -/
def opAggregation (args : List ExprVal) (star : Bool) (f : SetFn) (distinct : Bool)
    (scalarvals : List (String × String)) (groups : List (Key × Multiset)) :
    Except Err (List (Key × Option Term)) :=
  groups.mapM fun (k, Ω) => do
    if star && f == .count then
      return (k, some (sem.intLit (if distinct then (dedup Ω).length else Ω.length)))
    else
      let M ← Ω.mapM (listEval args)
      return (k, applySetFn sem c f (if distinct then dedup M else M) scalarvals)

end SetFunctions

/-- 18.5.1 Definition: AggregateJoin. "Let K = { key | key in dom(Sj) for some 1 <= j <= n }
be the set of keys, then AggregateJoin(S1, ..., Sn) = { agg1→val1, ..., aggn→valn | key in
K and key→vali in Si for each 1 <= i <= n }".  The temporary variables are passed
explicitly; 18.6 "if eval(D(G), Ai) is an error, it is ignored": an error value leaves
agg_i unbound. -/
def opAggregateJoin (names : List Var) (Ss : List (List (Key × Option Term))) : Multiset :=
  let K := dedup (Ss.flatMap fun S => S.map Prod.fst)
  K.map fun k =>
    Mu.ofList ((names.zip Ss).filterMap fun (v, S) =>
      match S.lookup k with
      | some (some t) => some (v, t)
      | _ => none)

/-! ## The SPARQL algebra (the symbols listed in 18.2) -/

/-- SPARQL algebra expressions. Graph pattern symbols: BGP, Join, LeftJoin, Filter, Union,
Graph, Extend, Minus, Group, Aggregation, AggregateJoin, plus Path (18.2.2.4), the
multiset 'data' of inline data (18.2.2.6, here `table`), and Service (Federated Query).
Solution modifiers: ToList, OrderBy, Project, Distinct, Reduced, Slice, ToMultiSet.
Lists of pairs are stored as pairs of lists to keep the type a plain nested inductive. -/
inductive Alg (Fn : Type) where
  | bgp (b : BGP)
  | path (x : TV) (p : PathExpr) (y : TV)
  | join (a b : Alg Fn)
  | leftJoin (a b : Alg Fn) (e : Expr Fn (Alg Fn))
  | filter (e : Expr Fn (Alg Fn)) (a : Alg Fn)
  | union (a b : Alg Fn)
  | graph (g : TV) (a : Alg Fn)
  | service (silent : Bool) (g : TV) (a : Alg Fn)
  | extend (a : Alg Fn) (v : Var) (e : Expr Fn (Alg Fn))
  | minus (a b : Alg Fn)
  | table (data : List Mu)
  | group (es : List (Expr Fn (Alg Fn))) (a : Alg Fn)
  | aggregation (args : List (Expr Fn (Alg Fn))) (star : Bool) (f : SetFn) (distinct : Bool)
      (scalarvals : List (String × String)) (g : Alg Fn)
  /-- AggregateJoin(A1, ..., An), with the temporary variable agg_i of each Ai. -/
  | aggregateJoin (names : List Var) (as : List (Alg Fn))
  | toList (a : Alg Fn)
  /-- OrderBy(M, comparators): `asc[i]` and `es[i]` give the i-th comparator. -/
  | orderBy (a : Alg Fn) (asc : List Bool) (es : List (Expr Fn (Alg Fn)))
  | project (a : Alg Fn) (vars : List Var)
  | distinct (a : Alg Fn)
  | reduced (a : Alg Fn)
  | slice (a : Alg Fn) (start : Nat) (length : Option Nat)
  | toMultiSet (a : Alg Fn)

/-- The empty basic graph pattern Z (18.2.2.8 "Z is the empty basic graph pattern"). -/
def Alg.Z {Fn : Type} : Alg Fn := .bgp []

end Owl2Verify.SemWeb.Full.SparqlAlgebra
