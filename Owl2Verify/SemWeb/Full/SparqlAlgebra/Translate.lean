import Owl2Verify.SemWeb.Full.SparqlAlgebra.Syntax

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Translate

  SPARQL 1.1 Query Language, Section 18, part 5 of 6: 18.2 Translation to the SPARQL
  Algebra, every step:
  * 18.2.2.2 collect FILTER elements (with EXISTS / NOT EXISTS translation),
  * 18.2.2.3 translate property path expressions,
  * 18.2.2.4 translate property path patterns (with fresh variables),
  * 18.2.2.5 translate basic graph patterns (adjacent triple patterns),
  * 18.2.2.6 translate graph patterns (GroupOrUnionGraphPattern, GraphGraphPattern,
    GroupGraphPattern with OPTIONAL / MINUS / BIND / other forms, InlineData, SubSelect),
  * 18.2.2.7 filters of group, 18.2.2.8 simplification (both readings of when it applies),
  * 18.2.4.1 grouping and aggregation, 18.2.4.2 HAVING, 18.2.4.3 VALUES, 18.2.4.4 SELECT
    expressions (with its syntax error),
  * 18.2.5 solution modifiers (ToList, ORDER BY, projection, DISTINCT, REDUCED, OFFSET and
    LIMIT) and 18.2.5.6 the final algebra expression.

  Translation is a function into `Except String` (the syntax error of 18.2.4.4) with a
  counter for fresh variables (`Var.fresh n`).
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-- Translation monad: fresh-variable counter and syntax errors. -/
abbrev TM := StateT Nat (Except String)

/-- "?V is a fresh variable" (18.2.2.4). -/
def freshVar : TM Var := do
  let n ← get
  set (n + 1)
  return .fresh n

/-! ## 18.2.2.3 Translate Property Path Expressions -/

/-- 18.2.2.3 table "Syntax Form (path) / Algebra (path)": iri → link(iri); ^path →
inv(path); !(:iri1|...|:irin) → NPS({:iri1 ... :irin}); !(^:iri1|...|^:irin) →
inv(NPS({:iri1 ... :irin})); !(:iri1|...|:irii|^:irii+1|...|^:irim) →
alt(NPS({:iri1 ...:irii}), inv(NPS({:irii+1, ..., :irim}))); path1 / path2 →
seq(path1, path2); path1 | path2 → alt(path1, path2); path* → ZeroOrMorePath(path);
path+ → OneOrMorePath(path); path? → ZeroOrOnePath(path). "This applies to all elements of a
property path expression recursively." -/
def trPath : PathS → PathExpr
  | .iri i => .link i
  | .inv p => .inv (trPath p)
  | .seq p q => .seq (trPath p) (trPath q)
  | .alt p q => .alt (trPath p) (trPath q)
  | .star p => .zeroOrMore (trPath p)
  | .plus p => .oneOrMore (trPath p)
  | .opt p => .zeroOrOne (trPath p)
  | .negSet fwd bwd =>
    if bwd.isEmpty then .nps fwd
    else if fwd.isEmpty then .inv (.nps bwd)
    else .alt (.nps fwd) (.inv (.nps bwd))

/-! ## 18.2.2.4 Translate Property Path Patterns -/

/-- A translated pattern item: a triple pattern or a remaining path pattern Path(X, P, Y). -/
abbrev PItem := Sum TriplePattern PathPattern

/-- 18.2.2.4 table: "X link(iri) Y → X iri Y; X inv(iri) Y → Y iri X; X seq(P, Q) Y →
X P ?V . ?V Q Y (errata-query-18; the Recommendation prints "?V Q P"); X P Y →
Path(X, P, Y)". "Translations earlier in the table are applied in preference to the last
translation."  The rules are applied again to the patterns produced by seq (see the
example ":list rdf:rest*/rdf:first ?member"). -/
def trPP : TV → PathExpr → TV → TM (List PItem)
  | x, .link i, y => pure [.inl (x, .term (.iri i), y)]
  | x, .inv (.link i), y => pure [.inl (y, .term (.iri i), x)]
  | x, .seq p q, y => do
    let v ← freshVar
    let l1 ← trPP x p (.var v)
    let l2 ← trPP (.var v) q y
    return l1 ++ l2
  | x, p, y => pure [.inr (x, p, y)]

/-! ## 18.2.2.5 Translate Basic Graph Patterns -/

/-- "After translating property paths, any adjacent triple patterns are collected together
to form a basic graph pattern BGP(triples)."  Remaining paths become Path(X, P, Y). -/
def groupAdj {Fn : Type} : List PItem → List (Alg Fn)
  | [] => []
  | .inl t :: r =>
    match groupAdj r with
    | .bgp b :: rest => .bgp (t :: b) :: rest
    | rest => .bgp [t] :: rest
  | .inr (x, p, y) :: r => .path x p y :: groupAdj r

/-- Translate a block of syntax triples (expanded already) into BGP and Path algebra. -/
def trTriples {Fn : Type} (tps : List SynTriple) : TM (List (Alg Fn)) := do
  let items ← tps.mapM fun (s, v, o) =>
    match v with
    | .var x => pure [.inl (s, .var x, o)]
    | .path p => trPP s (trPath p) o
  return groupAdj items.flatten

/-! ## 18.2.2.8 Simplification -/

section Simplify
variable {Fn : Type}

/-- Is this the empty basic graph pattern Z? -/
def isZ : Alg Fn → Bool
  | .bgp [] => true
  | _ => false

mutual
/-- 18.2.2.8 "Replace join(Z, A) by A; Replace join(A, Z) by A", everywhere (bottom-up,
including patterns inside exists). -/
def simpA : Alg Fn → Alg Fn
  | .join a b =>
    let a' := simpA a
    let b' := simpA b
    if isZ a' then b' else if isZ b' then a' else .join a' b'
  | .bgp b => .bgp b
  | .path x p y => .path x p y
  | .leftJoin a b e => .leftJoin (simpA a) (simpA b) (simpE e)
  | .filter e a => .filter (simpE e) (simpA a)
  | .union a b => .union (simpA a) (simpA b)
  | .graph g a => .graph g (simpA a)
  | .service s g a => .service s g (simpA a)
  | .extend a v e => .extend (simpA a) v (simpE e)
  | .minus a b => .minus (simpA a) (simpA b)
  | .table d => .table d
  | .group es a => .group (simpEs es) (simpA a)
  | .aggregation args st f d sv g => .aggregation (simpEs args) st f d sv (simpA g)
  | .aggregateJoin ns as => .aggregateJoin ns (simpAs as)
  | .toList a => .toList (simpA a)
  | .orderBy a asc es => .orderBy (simpA a) asc (simpEs es)
  | .project a vs => .project (simpA a) vs
  | .distinct a => .distinct (simpA a)
  | .reduced a => .reduced (simpA a)
  | .slice a s l => .slice (simpA a) s l
  | .toMultiSet a => .toMultiSet (simpA a)
def simpAs : List (Alg Fn) → List (Alg Fn)
  | [] => []
  | a :: r => simpA a :: simpAs r
def simpE : Expr Fn (Alg Fn) → Expr Fn (Alg Fn)
  | .var v => .var v
  | .const t => .const t
  | .app f args => .app f (simpEs args)
  | .existsE p => .existsE (simpA p)
  | .notExistsE p => .notExistsE (simpA p)
  | .agg f d st args sv => .agg f d st (simpEs args) sv
def simpEs : List (Expr Fn (Alg Fn)) → List (Expr Fn (Alg Fn))
  | [] => []
  | e :: r => simpE e :: simpEs r
end

end Simplify

/-! ## Aggregate rewriting helpers (18.2.4.1) -/

section AggHelpers
variable {Fn P : Type}

mutual
/-- Does an expression contain an aggregate (outside EXISTS patterns)? -/
def containsAgg : Expr Fn P → Bool
  | .agg .. => true
  | .app _ args => containsAggL args
  | _ => false
def containsAggL : List (Expr Fn P) → Bool
  | [] => false
  | e :: r => containsAgg e || containsAggL r
end

mutual
/-- "For each unaggregated variable V in X: Replace V with Sample(V)". A variable is
unaggregated when it occurs outside every aggregate (see Observations, errata-query-14). -/
def sampleVars : Expr Fn P → Expr Fn P
  | .var v => .agg .sample false false [.var v] []
  | .app f args => .app f (sampleVarsL args)
  | e => e
def sampleVarsL : List (Expr Fn P) → List (Expr Fn P)
  | [] => []
  | e :: r => sampleVars e :: sampleVarsL r
end

/-- An aggregate R(args ; scalarvals) taken out of the query level. -/
structure AggSpec (Fn P : Type) where
  args : List (Expr Fn P)
  star : Bool
  f : SetFn
  distinct : Bool
  sv : List (String × String)

/-- State of the aggregation step: the counter i and the list A of (agg_i, aggregate). -/
abbrev AggM (Fn P : Type) := StateM (Nat × List (Var × AggSpec Fn P))

/-- Allocate agg_i for an aggregate ("Ai := Aggregation(args, R, scalarvals, G);
Replace R(...) with aggi in Q; i := i + 1"). -/
def allocAgg (s : AggSpec Fn P) : AggM Fn P Var := do
  let (i, acc) ← get
  set (i + 1, acc ++ [(Var.agg i, s)])
  return .agg i

mutual
/-- "For each aggregate R(args ; scalarvals) now in X ... Replace R(...) with aggi". -/
def repAgg : Expr Fn P → AggM Fn P (Expr Fn P)
  | .agg f d st args sv => do return .var (← allocAgg ⟨args, st, f, d, sv⟩)
  | .app f args => do return .app f (← repAggL args)
  | e => pure e
def repAggL : List (Expr Fn P) → AggM Fn P (List (Expr Fn P))
  | [] => pure []
  | e :: r => do return (← repAgg e) :: (← repAggL r)
end

end AggHelpers

/-- The multiset 'data' of InlineData (18.2.2.6): "data is formed by forming a solution
mapping from the variable in the corresponding position in list of variables (or single
variable), omitting a binding if the BindingValue is the word UNDEF." -/
def dataOf (vs : List Var) (rows : List (List (Option Term))) : List Mu :=
  rows.map fun row => Mu.ofList ((vs.zip row).filterMap fun (v, o) => o.map fun t => (v, t))

/-! ## 18.2.4 and 18.2.5: one query level after its pattern -/

section Level
variable {Fn : Type} (sem : ExprSem Fn)

/-- 18.2.4 (Grouping, Aggregates, HAVING, VALUES, Select expressions, in this order) and
18.2.5 (ToList, ORDER BY, Projection, DISTINCT, REDUCED, OFFSET/LIMIT) for one query level,
given the algebra translation `P` of its GroupGraphPattern and its translated clauses.
* `items`: SELECT items, `(none, v)` for a variable, `(some e, v)` for (e AS v);
* `hasGroupBy`, `gexprs`: the GROUP BY clause and its expressions; `gvars`: variables
  of GROUP BY (bare variables and AS targets);
* `scopeWhere`: in-scope variables of the WHERE pattern (18.2.1).
Returns the final expression M and the projection variables PV. -/
def finishLevel (P : Alg Fn) (star : Bool) (items : List (Option (Expr Fn (Alg Fn)) × Var))
    (hasGroupBy : Bool) (gexprs : List (Expr Fn (Alg Fn))) (gvars : List Var)
    (havs : List (Expr Fn (Alg Fn))) (ords : List (Bool × Expr Fn (Alg Fn)))
    (m : SelMod) (lim off : Option Nat) (vals : Option (List Var × List (List (Option Term))))
    (scopeWhere : List Var) : Except String (Alg Fn × List Var) := do
  /- 18.2.4.1 Step: GROUP BY. "If Q contains GROUP BY exprlist: Let G := Group(exprlist, P);
     Else If Q contains an aggregate in SELECT, HAVING, ORDER BY: Let G := Group((1), P);
     Else skip the rest of the aggregate step" -/
  let hasAgg := items.any (fun (e?, _) => match e? with | some e => containsAgg e | none => false)
    || havs.any containsAgg || ords.any (fun p => containsAgg p.2)
  let grouped := hasGroupBy || hasAgg
  let (P1, E0, items1, havs1, ords1) :=
    if grouped then
      let G : Alg Fn :=
        if hasGroupBy then .group gexprs P else .group [.const (sem.intLit 1)] P
      /- Step: Aggregates. "Global i := 1. For each (X AS Var) in SELECT, each HAVING(X),
         and each ORDER BY X in Q: For each unaggregated variable V in X: Replace V with
         Sample(V). For each aggregate R(args ; scalarvals) now in X: Ai :=
         Aggregation(args, R, scalarvals, G); Replace R(...) with aggi in Q; i := i + 1.
         For each variable V appearing outside of an aggregate: Ai := Aggregation(V,
         Sample, {}, G); E := E append (V, aggi); i := i + 1.  A := Ai, ..., Ai-1;
         P := AggregateJoin(A)" -/
      let run : AggM Fn (Alg Fn) _ := do
        let items' ← items.mapM fun (e?, v) =>
          match e? with
          | some X => do return (some (← repAgg (sampleVars X)), v)
          | none => pure (none, v)
        let havs' ← havs.mapM fun X => repAgg (sampleVars X)
        let ords' ← ords.mapM fun (a, X) => do return (a, ← repAgg (sampleVars X))
        let E ← items.filterMapM fun (e?, v) =>
          match e? with
          | none => do
            let ai ← allocAgg ⟨[.var v], false, .sample, false, []⟩
            return some (v, (Expr.var ai : Expr Fn (Alg Fn)))
          | some _ => pure none
        return (items', havs', ords', E)
      let ((items', havs', ords', E), (_, specs)) := run.run (1, [])
      let P' : Alg Fn := .aggregateJoin (specs.map Prod.fst)
        (specs.map fun (_, s) => .aggregation s.args s.star s.f s.distinct s.sv G)
      (P', E, items', havs', ords')
    else (P, [], items, havs, ords)
  /- 18.2.4.2 HAVING. "For each HAVING(E) in Q: P := Filter(E, P)" -/
  let P2 := havs1.foldl (fun P h => .filter h P) P1
  /- 18.2.4.3 VALUES. "P := Join(P, ToMultiSet(data))" -/
  let P3 := match vals with
    | some (vs, rows) => .join P2 (.toMultiSet (.table (dataOf vs rows)))
    | none => P2
  /- 18.2.4.4 SELECT expressions. "Let VS := list of all variables visible in the pattern,
     so restricted by sub-SELECT projected variables and GROUP BY variables. Not visible:
     only in filter, exists/not exists, masked by a subselect, non-projected GROUP
     variables, only in the right hand side of MINUS".  The "not visible" list is exactly
     what the 18.2.1 in-scope definition excludes, so VS is the in-scope set of the WHERE
     pattern, or the GROUP BY variables when the level is grouped. -/
  let VS := if grouped then gvars else scopeWhere
  let (PV, E) ←
    if star then pure (VS, E0)
    else items1.foldlM (init := (([] : List Var), E0)) fun (PV, E) (e?, v) =>
      match e? with
      | none => pure (vunion PV [v], E)
      | some e =>
        /- "variable must not appear in VS nor in PV; if it does then generate a syntax
           error and stop" -/
        if VS.contains v || PV.contains v then throw "syntax error (18.2.4.4)"
        else pure (vunion PV [v], E ++ [(v, e)])
  /- "For each pair (var, expr) in E: X := Extend(X, var, expr)" -/
  let X := E.foldl (fun X (v, e) => .extend X v e) P3
  /- 18.2.5 "Step: ToList. Let M := ToList(Pattern)" -/
  let M : Alg Fn := .toList X
  /- 18.2.5.1 "M := OrderBy(M, list of order comparators)" -/
  let M := if ords1.isEmpty then M else .orderBy M (ords1.map Prod.fst) (ords1.map Prod.snd)
  /- 18.2.5.2 "M := Project(M, PV)" -/
  let M := .project M PV
  /- 18.2.5.3, 18.2.5.4 "M := Distinct(M)", "M := Reduced(M)" -/
  let M := match m with
    | .distinct => .distinct M
    | .reduced => .reduced M
    | .none => M
  /- 18.2.5.5 "M := Slice(M, start, length); start defaults to 0; length defaults to
     (size(M)-start)." -/
  let M := if lim.isSome || off.isSome then .slice M (off.getD 0) lim else M
  return (M, PV)

end Level

/-! ## 18.2.2 Converting graph patterns (the main translation) -/

section Translation
variable {Fn : Type} (sem : ExprSem Fn) (during : Bool)

/-- "Let X := Conjunction of expressions in FS" (18.2.2.7), left-nested &&. -/
def conj : List (Expr Fn (Alg Fn)) → Option (Expr Fn (Alg Fn))
  | [] => none
  | e :: r => some (r.foldl (fun acc x => .app sem.andFn [acc, x]) e)

/-- Translate pending triples and join them to G (18.2.2.5 and "If E is any other form:
Let A := Translate(E); G := Join(G, A)"). -/
def flush (pending : List SynTriple) (G : Alg Fn) : TM (Alg Fn) := do
  let algs ← trTriples pending
  return algs.foldl (fun G A => .join G A) G

mutual
/-- Expressions: 18.2.2.2 "In expr, replace NOT EXISTS{P} with fn:not(exists(translate(P)));
In expr, replace EXISTS{P} with exists(translate(P))".  Applied to every expression (also
outside FILTER; see Observations). Aggregates stay until 18.2.4.1. -/
def trE : Expr Fn (GGP Fn) → TM (Expr Fn (Alg Fn))
  | .var v => pure (.var v)
  | .const t => pure (.const t)
  | .app f args => do return .app f (← trEs args)
  | .existsE p => do return .existsE (← trGGP p)
  | .notExistsE p => do return .app sem.notFn [.existsE (← trGGP p)]
  | .agg f d st args sv => do return .agg f d st (← trEs args) sv

def trEs : List (Expr Fn (GGP Fn)) → TM (List (Expr Fn (Alg Fn)))
  | [] => pure []
  | e :: r => do return (← trE e) :: (← trEs r)

/-- translate(graph pattern), 18.2.2.6 for GroupGraphPattern and SubSelect, with 18.2.2.2
(collect filters) and 18.2.2.7 (filters of group). With `during = true`, the
simplification step is applied at the end of every group (the non-preferred reading). -/
def trGGP : GGP Fn → TM (Alg Fn)
  | .group els => do
    /- "Let FS := the empty set; For each form FILTER(expr) in the group graph pattern:
       ... FS := FS ∪ {expr}" -/
    let FS ← trFilters els
    /- "Let G := the empty pattern, a basic graph pattern which is the empty set." -/
    let G ← trSeq [] els .Z
    /- 18.2.2.7 "If FS is not empty: Let X := Conjunction of expressions in FS;
       G := Filter(X, G)" -/
    let G := match conj sem FS with
      | some X => .filter X G
      | none => G
    return if during then simpA G else G
  /- "If the form is SubSelect: The result is ToMultiset(Translate(SubSelect))" -/
  | .subSelect q => do
    let (M, _) ← trSubQ q
    return .toMultiSet M

/-- The FILTER expressions of a group, translated, in order. -/
def trFilters : List (Elem Fn) → TM (List (Expr Fn (Alg Fn)))
  | [] => pure []
  | .filter e :: r => do return (← trE e) :: (← trFilters r)
  | _ :: r => trFilters r

/-- 18.2.2.6 "For each element E in the GroupGraphPattern" (in lexical order,
errata-query-2). `pending` holds the triple patterns of adjacent triples blocks (FILTERs
have been collected out of the group, so they do not separate blocks). -/
def trSeq (pending : List SynTriple) : List (Elem Fn) → Alg Fn → TM (Alg Fn)
  | [], G => flush pending G
  | .triples t :: r, G => trSeq (pending ++ t) r G
  | .filter _ :: r, G => trSeq pending r G
  /- "If E is of the form OPTIONAL{P}: Let A := Translate(P); If A is of the form
     Filter(F, A2): G := LeftJoin(G, A2, F); Else G := LeftJoin(G, A, true)" -/
  | .optional p :: r, G => do
    let G ← flush pending G
    let A ← trGGP p
    let G' : Alg Fn := match A with
      | .filter F A2 => .leftJoin G A2 F
      | _ => .leftJoin G A (.const (sem.boolTerm true))
    trSeq [] r G'
  /- "If E is of the form MINUS{P}: G := Minus(G, Translate(P))" -/
  | .minus p :: r, G => do
    let G ← flush pending G
    let A ← trGGP p
    trSeq [] r (.minus G A)
  /- "If E is of the form BIND(expr AS var): G := Extend(G, var, expr)" -/
  | .bind e v :: r, G => do
    let G ← flush pending G
    let e' ← trE e
    trSeq [] r (.extend G v e')
  /- "If E is any other form: Let A := Translate(E); G := Join(G, A)" -/
  | .union alts :: r, G => do
    let G ← flush pending G
    let A ← trAlts alts none
    trSeq [] r (.join G A)
  /- "If the form is GraphGraphPattern: If the form is GRAPH IRI GroupGraphPattern: The
     result is Graph(IRI, Translate(GroupGraphPattern)); If the form is GRAPH Var
     GroupGraphPattern: The result is Graph(Var, Translate(GroupGraphPattern))" -/
  | .graph g p :: r, G => do
    let G ← flush pending G
    let A ← trGGP p
    trSeq [] r (.join G (.graph g A))
  /- SERVICE: not translated by Section 18; SPARQL 1.1 Federated Query 3.1 "If E is of the
     form SERVICE [SILENT] IRI {P}: Let G := Join(G, Service(IRI, Transform(P), SilentOp))".
     Federated Query 3.1 also keeps the clause "If E is any other form ... G := Join(G, A)";
     SERVICE is read as handled by its own clause only (see Observations 32). -/
  | .service s g p :: r, G => do
    let G ← flush pending G
    let A ← trGGP p
    trSeq [] r (.join G (.service s g A))
  /- "If the form is InlineData: The result is a multiset of solution mappings 'data'." -/
  | .values vs rows :: r, G => do
    let G ← flush pending G
    trSeq [] r (.join G (.table (dataOf vs rows)))

/-- 18.2.2.6 "If the form is GroupOrUnionGraphPattern: Let A := undefined; For each element
G in the GroupOrUnionGraphPattern: If A is undefined A := Translate(G) Else A :=
Union(A, Translate(G)); The result is A". -/
def trAlts : List (GGP Fn) → Option (Alg Fn) → TM (Alg Fn)
  | [], none => pure .Z
  | [], some A => pure A
  | p :: r, acc => do
    let T ← trGGP p
    trAlts r (some (match acc with | none => T | some A => .union A T))

/-- One query level: its pattern, then 18.2.4 and 18.2.5 (`finishLevel`). -/
def trSubQ : SubQ Fn → TM (Alg Fn × List Var)
  | .mk m star items wher gb hv ob lim off vals => do
    let P ← trGGP wher
    let its ← trItems items
    let gs ← trGroups gb
    let hs ← trEs hv
    let os ← trOrders ob
    match finishLevel sem P star its (!gb.isEmpty) gs (groupScope gb) hs os m lim off vals
        (scopeGGP wher) with
    | .ok r => pure r
    | .error msg => throw msg

def trItems : List (SelItem Fn) → TM (List (Option (Expr Fn (Alg Fn)) × Var))
  | [] => pure []
  | .var v :: r => do return (none, v) :: (← trItems r)
  | .as e v :: r => do return (some (← trE e), v) :: (← trItems r)

/-- GROUP BY expressions; for (expr AS v) only expr enters Group(exprlist, P): Section 18
gives no translation of the AS part (see Observations). -/
def trGroups : List (GroupCond Fn) → TM (List (Expr Fn (Alg Fn)))
  | [] => pure []
  | .expr e :: r => do return (← trE e) :: (← trGroups r)
  | .as e _ :: r => do return (← trE e) :: (← trGroups r)

def trOrders : List (OrderCond Fn) → TM (List (Bool × Expr Fn (Alg Fn)))
  | [] => pure []
  | .mk a e :: r => do return (a, ← trE e) :: (← trOrders r)
end

/-- 18.2.5.6 Final Algebra Expression: "The overall abstract query is M."  The abstract
query (E, DS, QF) of 18.1.10. The simplification step is applied after all the
translation ("Applying the simpification step after all the translation of graph patterns
is the preferred reading"), and in addition during translation when `during = true`. -/
def translate (q : Query Fn) : Except String (AbstractQuery (Alg Fn)) := do
  let ((M, _), _) ← (trSubQ sem during q.level).run 0
  return ⟨simpA M, q.DS, q.form⟩

/-- Translation of a group graph pattern alone (as in the examples of 18.2.3), before
and after simplification. -/
def translateGGP (p : GGP Fn) : Except String (Alg Fn) := do
  let (A, _) ← (trGGP sem during p).run 0
  return A

end Translation

end Owl2Verify.SemWeb.Full.SparqlAlgebra
