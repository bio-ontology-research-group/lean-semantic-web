import Owl2Verify.SemWeb.Full.SparqlAlgebra.Algebra

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Eval

  SPARQL 1.1 Query Language, Section 18, part 3 of 6: 18.6 Evaluation Semantics, every
  eval rule, with the substitute function used by EXISTS (18.6 Definition: Substitute,
  Definition: Evaluation of Exists, and 18.5 Definition: Exists).

  eval(D(G), algebra expression) is a total function of a fuel bound: EXISTS evaluates
  substitute(P, μ), which is not a subterm of the expression, so structural recursion on the
  expression is impossible. Fuel is the nesting depth of evaluation; `Err.noFuel` reports
  exhaustion, and every stated example result is an `.ok` value (so fuel did not run out).
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-- The parameters of evaluation: the expression semantics (section 17), the choices left
open by the specification, and SERVICE invocation (SPARQL 1.1 Federated Query 3.2, outside
Section 18): `service silent endpoint pattern` is the "multiset of solution mappings
corresponding to the results of executing query SELECT * WHERE Q against the service
endpoint ... in case of a successful service invocation according to the SPARQL protocol",
or `none` when the invocation fails (remote execution and the protocol are a parameter). -/
structure Ctx (Fn : Type) where
  sem : ExprSem Fn
  ch : Choice
  service : Bool → Term → Alg Fn → Option Multiset

/-- Values produced by evaluating an algebra expression: a multiset or sequence of
solution mappings, the result of Group (keys to multisets), or of Aggregation (keys to
values). -/
inductive Res where
  | ms (Ω : List Mu)
  | groups (g : List (Key × Multiset))
  | aggs (a : List (Key × Option Term))

/-- Expect a multiset or sequence. -/
def Res.toMs : Res → Except Err (List Mu)
  | .ms Ω => pure Ω
  | _ => throw .wrongSort

/-- Expect a grouping. -/
def Res.toGroups : Res → Except Err (List (Key × Multiset))
  | .groups g => pure g
  | _ => throw .wrongSort

/-- Expect an aggregation result. -/
def Res.toAggs : Res → Except Err (List (Key × Option Term))
  | .aggs a => pure a
  | _ => throw .wrongSort

/-! ## 18.6 Definition: Substitute -/

/-- Replace a variable by its value under μ. -/
def substTV (μ : Mu) : TV → TV
  | .var v => match μ.app v with | some t => .term t | none => .var v
  | x => x

section Subst
variable {Fn : Type}

mutual
/-- 18.6 Definition: Substitute. "substitute(pattern, μ) = the pattern formed by replacing
every occurrence of a variable v in pattern by μ(v) for each v in dom(μ)".
Every occurrence is replaced: in triple patterns, path endpoints, GRAPH names, and inside
every expression (including nested exists). Where the algebra only admits a variable
(the target of Extend, the variables of Project, the temporary variables of AggregateJoin)
the replacement produces no algebra expression: the result is `none` (ill-formed).
The inline data of `table` contains no occurrence of a variable in a pattern position and
is left unchanged (see errata-query-10 and Observations). -/
def substA (μ : Mu) : Alg Fn → Option (Alg Fn)
  | .bgp b => some (.bgp (b.map fun (s, p, o) => (substTV μ s, substTV μ p, substTV μ o)))
  | .path x p y => some (.path (substTV μ x) p (substTV μ y))
  | .join a b => do return .join (← substA μ a) (← substA μ b)
  | .leftJoin a b e => do return .leftJoin (← substA μ a) (← substA μ b) (← substE μ e)
  | .filter e a => do return .filter (← substE μ e) (← substA μ a)
  | .union a b => do return .union (← substA μ a) (← substA μ b)
  | .graph g a => do return .graph (substTV μ g) (← substA μ a)
  | .service s g a => do return .service s (substTV μ g) (← substA μ a)
  | .extend a v e =>
    if (μ.app v).isSome then none
    else do return .extend (← substA μ a) v (← substE μ e)
  | .minus a b => do return .minus (← substA μ a) (← substA μ b)
  | .table data => some (.table data)
  | .group es a => do return .group (← substEs μ es) (← substA μ a)
  | .aggregation args st f d sv g => do
    return .aggregation (← substEs μ args) st f d sv (← substA μ g)
  | .aggregateJoin names as =>
    if names.any (fun v => (μ.app v).isSome) then none
    else do return .aggregateJoin names (← substAs μ as)
  | .toList a => do return .toList (← substA μ a)
  | .orderBy a asc es => do return .orderBy (← substA μ a) asc (← substEs μ es)
  | .project a vs =>
    if vs.any (fun v => (μ.app v).isSome) then none
    else do return .project (← substA μ a) vs
  | .distinct a => do return .distinct (← substA μ a)
  | .reduced a => do return .reduced (← substA μ a)
  | .slice a s l => do return .slice (← substA μ a) s l
  | .toMultiSet a => do return .toMultiSet (← substA μ a)

def substAs (μ : Mu) : List (Alg Fn) → Option (List (Alg Fn))
  | [] => some []
  | a :: r => do return (← substA μ a) :: (← substAs μ r)

def substE (μ : Mu) : Expr Fn (Alg Fn) → Option (Expr Fn (Alg Fn))
  | .var v => some (match μ.app v with | some t => .const t | none => .var v)
  | .const t => some (.const t)
  | .app f args => do return .app f (← substEs μ args)
  | .existsE p => do return .existsE (← substA μ p)
  | .notExistsE p => do return .notExistsE (← substA μ p)
  | .agg f d st args sv => do return .agg f d st (← substEs μ args) sv

def substEs (μ : Mu) : List (Expr Fn (Alg Fn)) → Option (List (Expr Fn (Alg Fn)))
  | [] => some []
  | e :: r => do return (← substE μ e) :: (← substEs μ r)
end

end Subst

/-! ## 18.6 Evaluation semantics -/

section Eval
variable {Fn : Type}

/-- The graph with IRI i in dataset D, D[i]. -/
def namedGraph (D : Dataset) (i : IRI) : Option Graph := D.get? i

mutual
/-- expr(μ) (18.1.8) with the dataset and active graph D(G) needed by exists.
18.6 Definition: Evaluation of Exists. "The value exists(P), given D(G) is true if and only
if eval(D(G), substitute(P, μ)) is a non-empty sequence."  NOT EXISTS and aggregates do not
occur in algebra expressions (18.2.2.2, 18.2.4.1); meeting one is `Err.illFormed`. -/
def evalE (c : Ctx Fn) : Nat → Dataset → Graph → Mu → Expr Fn (Alg Fn) → Except Err (Option Term)
  | 0, _, _, _, _ => throw .noFuel
  | _ + 1, _, _, μ, .var v => pure (μ.app v)
  | _ + 1, _, _, _, .const t => pure (some t)
  | f + 1, D, G, μ, .app fn args => do
    let vs ← args.mapM fun e => evalE c f D G μ e
    return c.sem.apply fn vs
  | f + 1, D, G, μ, .existsE p =>
    match substA μ p with
    | none => throw .illFormed
    | some p' => do
      let Ω ← (← eval c f D G p').toMs
      return some (c.sem.boolTerm (!Ω.isEmpty))
  | _ + 1, _, _, _, .notExistsE _ => throw .illFormed
  | _ + 1, _, _, _, .agg .. => throw .illFormed

/-- eval(D(G), algebra expression), 18.6. -/
def eval (c : Ctx Fn) : Nat → Dataset → Graph → Alg Fn → Except Err Res
  | 0, _, _, _ => throw .noFuel
  | f + 1, D, G, a =>
    let ev : Expr Fn (Alg Fn) → ExprVal := fun e μ => evalE c f D G μ e
    match a with
    /- Definition: Evaluation of a Basic Graph Pattern. "eval(D(G), BGP) = multiset of
       solution mappings. See section Basic Graph Patterns" -/
    | .bgp b => pure (.ms (evalBGP G b))
    /- Definition: Evaluation of a Property Path Pattern. -/
    | .path x p y => pure (.ms (evalPath G 0 x p y))
    /- Definition: Evaluation of Join. "eval(D(G), Join(P1, P2)) = Join(eval(D(G), P1),
       eval(D(G), P2))" -/
    | .join a b => do
      let Ω1 ← (← eval c f D G a).toMs
      let Ω2 ← (← eval c f D G b).toMs
      return .ms (opJoin Ω1 Ω2)
    /- Definition: Evaluation of LeftJoin. "eval(D(G), LeftJoin(P1, P2, F)) =
       LeftJoin(eval(D(G), P1), eval(D(G), P2), F)" -/
    | .leftJoin a b e => do
      let Ω1 ← (← eval c f D G a).toMs
      let Ω2 ← (← eval c f D G b).toMs
      return .ms (← opLeftJoin c.sem (ev e) Ω1 Ω2)
    /- Definition: Evaluation of Filter. "eval(D(G), Filter(F, P)) = Filter(F,
       eval(D(G),P), D(G))" -/
    | .filter e a => do
      let Ω ← (← eval c f D G a).toMs
      return .ms (← opFilter c.sem (ev e) Ω)
    /- Definition: Evaluation of Union. -/
    | .union a b => do
      let Ω1 ← (← eval c f D G a).toMs
      let Ω2 ← (← eval c f D G b).toMs
      return .ms (opUnion Ω1 Ω2)
    /- Definition: Evaluation of Graph. "if IRI is a graph name in D eval(D(G), Graph(IRI,P))
       = eval(D(D[IRI]), P); if IRI is not a graph name in D eval(D(G), Graph(IRI,P)) = the
       empty multiset; eval(D(G), Graph(var,P)) = Let R be the empty multiset; foreach IRI i
       in D: R := Union(R, Join( eval(D(D[i]), P) , Ω(?var->i) )); the result is R" -/
    | .graph g a =>
      match g with
      | .term (.iri i) =>
        match namedGraph D i with
        | some Gi => eval c f D Gi a
        | none => pure (.ms [])
      | .term _ => pure (.ms [])
      | .var v => do
        let parts ← D.named.mapM fun (i, Gi) => do
          let Ω ← (← eval c f D Gi a).toMs
          return opJoin Ω (omegaSingle v (.iri i))
        return .ms (parts.foldl opUnion [])
    /- SPARQL 1.1 Federated Query 3.2, Definition: Evaluation of a Service Pattern.
       "eval(D(G), Service(IRI,P,SilentOp)) = Invocation( iri, P, SilentOp ) where:
       Invocation(IRI, P, SilentOp) is the multiset of solution mappings corresponding to the
       results of executing query SELECT * WHERE Q against the service endpoint with IRI
       iri ... in case of a successful service invocation ..., and otherwise Ω0 in case
       SilentOp is true, and otherwise error."  SERVICE with a variable has no official
       semantics (Federated Query 4 is informative): evaluation fails. -/
    | .service silent g _ =>
      match g with
      | .term t =>
        match c.service silent t a with
        | some Ω => pure (.ms Ω)
        | none => if silent then pure (.ms Omega0) else throw .serviceFailed
      | .var _ => throw .serviceFailed
    /- Definition: Evaluation of Extend. "eval(D(G), Extend(P, var, expr)) =
       Extend(eval(D(G), P), var, expr)" -/
    | .extend a v e => do
      let Ω ← (← eval c f D G a).toMs
      return .ms (← opExtend Ω v (ev e))
    /- Minus: evaluated like Join (the 18.6 list has no separate rule; see Observations 22;
       the SPARQL 1.2 draft adds exactly this rule, w3c/sparql-query#357). -/
    | .minus a b => do
      let Ω1 ← (← eval c f D G a).toMs
      let Ω2 ← (← eval c f D G b).toMs
      return .ms (opMinus Ω1 Ω2)
    /- Inline data: "The result is a multiset of solution mappings 'data'." -/
    | .table data => pure (.ms data)
    /- Definition: Evaluation of Group. "eval(D(G), Group(exprlist, P)) = Group(exprlist,
       eval(D(G), P))" -/
    | .group es a => do
      let Ω ← (← eval c f D G a).toMs
      return .groups (← opGroup (es.map ev) Ω)
    /- Definition: Evaluation of Aggregation. "eval(D(G), Aggregation(exprlist, func,
       scalarvals, P)) = Aggregation(exprlist, func, scalarvals, eval(D(G), P))" -/
    | .aggregation args st fn d sv g => do
      let gs ← (← eval c f D G g).toGroups
      return .aggs (← opAggregation c.sem c.ch (args.map ev) st fn d sv gs)
    /- Definition: Evaluation of AggregateJoin. "eval(D(G), AggregateJoin(A1, ..., An)) =
       AggregateJoin(eval(D(G), A1), ..., eval(D(G), An)). Note that if eval(D(G), Ai) is
       an error, it is ignored." -/
    | .aggregateJoin names as => do
      let Ss ← as.mapM fun ai => do (← eval c f D G ai).toAggs
      return .ms (opAggregateJoin names Ss)
    /- Definition: Evaluation of ToList. -/
    | .toList a => do return .ms (opToList c.ch (← (← eval c f D G a).toMs))
    /- Definition: Evaluation of OrderBy. "eval(D(G), OrderBy(L, condition)) =
       OrderBy(eval(D(G), L), condition)" -/
    | .orderBy a asc es => do
      let Ψ ← (← eval c f D G a).toMs
      let keyed ← Ψ.mapM fun μ => do return (μ, ← listEval (es.map ev) μ)
      return .ms (opOrderBy c.ch c.sem.orderLt asc keyed)
    /- Definition: Evaluation of Project. -/
    | .project a vs => do return .ms (opProject (← (← eval c f D G a).toMs) vs)
    /- Definition: Evaluation of Distinct. -/
    | .distinct a => do return .ms (opDistinct (← (← eval c f D G a).toMs))
    /- Definition: Evaluation of Reduced. -/
    | .reduced a => do return .ms (opReduced c.ch (← (← eval c f D G a).toMs))
    /- Definition: Evaluation of Slice. -/
    | .slice a s l => do return .ms (opSlice (← (← eval c f D G a).toMs) s l)
    /- Definition: Evaluation of ToMultiSet. "eval(D(G), ToMultiSet(L)) =
       ToMultiSet(eval(D), M))" (sic; read as ToMultiSet(eval(D(G), L))). -/
    | .toMultiSet a => do return .ms (opToMultiSet (← (← eval c f D G a).toMs))
end

end Eval

/-! ## Blank nodes of an algebra expression (for the scoping graph) -/

section BNodes
variable {Fn : Type}

/-- Blank nodes of a term-or-variable. -/
def TV.bnodes : TV → List Nat
  | .term (.bnode b) => [b]
  | _ => []

mutual
/-- Blank nodes occurring in an algebra expression. -/
def bnodesA : Alg Fn → List Nat
  | .bgp b => b.flatMap fun (s, p, o) => s.bnodes ++ p.bnodes ++ o.bnodes
  | .path x _ y => x.bnodes ++ y.bnodes
  | .join a b => bnodesA a ++ bnodesA b
  | .leftJoin a b e => bnodesA a ++ bnodesA b ++ bnodesE e
  | .filter e a => bnodesE e ++ bnodesA a
  | .union a b => bnodesA a ++ bnodesA b
  | .graph g a => g.bnodes ++ bnodesA a
  | .service _ g a => g.bnodes ++ bnodesA a
  | .extend a _ e => bnodesA a ++ bnodesE e
  | .minus a b => bnodesA a ++ bnodesA b
  | .table data => data.flatMap fun μ => μ.flatMap fun (_, t) => (TV.term t).bnodes
  | .group es a => bnodesEs es ++ bnodesA a
  | .aggregation args _ _ _ _ g => bnodesEs args ++ bnodesA g
  | .aggregateJoin _ as => bnodesAs as
  | .toList a => bnodesA a
  | .orderBy a _ es => bnodesA a ++ bnodesEs es
  | .project a _ => bnodesA a
  | .distinct a => bnodesA a
  | .reduced a => bnodesA a
  | .slice a _ _ => bnodesA a
  | .toMultiSet a => bnodesA a
def bnodesAs : List (Alg Fn) → List Nat
  | [] => []
  | a :: r => bnodesA a ++ bnodesAs r
def bnodesE : Expr Fn (Alg Fn) → List Nat
  | .var _ => []
  | .const t => (TV.term t).bnodes
  | .app _ args => bnodesEs args
  | .existsE p => bnodesA p
  | .notExistsE p => bnodesA p
  | .agg _ _ _ args _ => bnodesEs args
def bnodesEs : List (Expr Fn (Alg Fn)) → List Nat
  | [] => []
  | e :: r => bnodesE e ++ bnodesEs r
end

end BNodes

/-- Evaluation of an abstract query (E, DS, QF): "The active graph is initially the default
graph." (18.6). The query form QF (section 16) is not evaluated here. -/
def evalAbstract {Fn : Type} (c : Ctx Fn) (fuel : Nat) (q : AbstractQuery (Alg Fn)) :
    Except Err Res :=
  eval c fuel q.DS q.DS.dflt q.E

/-- Evaluation over the scoping graph (18.3.2): every graph of the dataset has its blank
nodes renamed apart from those of the dataset and of the query, once for the whole query. -/
def evalAbstractScoped {Fn : Type} (c : Ctx Fn) (fuel : Nat) (q : AbstractQuery (Alg Fn)) :
    Except Err Res :=
  let all := q.DS.dflt.bnodes ++ (q.DS.named.flatMap fun (_, g) => g.bnodes) ++ bnodesA q.E
  let off := all.foldl max 0 + 1
  let D := q.DS.shiftB off
  eval c fuel D D.dflt q.E

end Owl2Verify.SemWeb.Full.SparqlAlgebra
