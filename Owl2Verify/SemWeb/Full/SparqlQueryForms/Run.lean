import Owl2Verify.SemWeb.Full.SparqlQueryForms.Eval

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Run

  Evaluation of algebra expressions (18.6), property paths (18.4), aggregates (18.5.1),
  EXISTS with substitute (18.6), and the query-level machinery of sections 2 to 14: the RDF
  dataset of a query (13.2), GRAPH (13.3), SERVICE (14, parameter), and the SELECT,
  CONSTRUCT, ASK and DESCRIBE forms.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## 18.6 substitute -/

/-- Replace a variable by its value under μ. -/
def substTV (μ : Mu) : TV → TV
  | .var v => match μ.get v with | some t => .term t | none => .var v
  | x => x

mutual
/-- 18.6 "substitute(pattern, μ) = the pattern formed by replacing every occurrence of a
variable v in pattern by μ(v) for each v in dom(μ)". Positions that only admit a variable
(the target of Extend, projection lists, aggregate variables) and inline data are left
unchanged (see Observations of the section 18 module for the problems of this definition,
which the examples do not exercise). -/
def substA (μ : Mu) : Nat → Alg → Alg
  | 0, a => a
  | f + 1, a =>
    match a with
    | .bgp ts => .bgp (ts.map fun (s, p, o) => (substTV μ s, substTV μ p, substTV μ o))
    | .path x p y => .path (substTV μ x) p (substTV μ y)
    | .join x y => .join (substA μ f x) (substA μ f y)
    | .leftJoin x y e => .leftJoin (substA μ f x) (substA μ f y) (substE μ f e)
    | .filter e x => .filter (substE μ f e) (substA μ f x)
    | .union x y => .union (substA μ f x) (substA μ f y)
    | .minus x y => .minus (substA μ f x) (substA μ f y)
    | .graph g x => .graph (substTV μ g) (substA μ f x)
    | .service s g x => .service s (substTV μ g) (substA μ f x)
    | .extend x v e => .extend (substA μ f x) v (substE μ f e)
    | .table rows => .table rows
    | .groupAgg ks ags x =>
      .groupAgg (ks.map (substE μ f)) (ags.map fun (v, s) => (v, { s with arg := s.arg.map (substE μ f) }))
        (substA μ f x)
    | .orderBy x cs => .orderBy (substA μ f x) (cs.map fun (b, e) => (b, substE μ f e))
    | .project x vs => .project (substA μ f x) vs
    | .distinct x => .distinct (substA μ f x)
    | .reduced x => .reduced (substA μ f x)
    | .slice x s l => .slice (substA μ f x) s l
    | .toMultiset x => .toMultiset (substA μ f x)

def substE (μ : Mu) : Nat → Expr Alg → Expr Alg
  | 0, e => e
  | f + 1, e =>
    match e with
    | .var v => match μ.get v with | some t => .const t | none => .var v
    | .bin op a b => .bin op (substE μ f a) (substE μ f b)
    | .un op a => .un op (substE μ f a)
    | .inE ng a l => .inE ng (substE μ f a) (l.map (substE μ f))
    | .call nm l => .call nm (l.map (substE μ f))
    | .func i d l => .func i d (l.map (substE μ f))
    | .exists ng p => .exists ng (substA μ f p)
    | .agg nm d a s => .agg nm d (a.map (substE μ f)) s
    | x => x
end

/-! ## 18.4 Property paths -/

/-- 18.4 "nodes(G) = { n | n is an RDF term that is used as a subject or object of a triple
of G}". -/
def nodes (G : Graph) : List Term := (G.flatMap fun (s, _, o) => [s, o]).eraseDups

/-- 18.4 Function ALP: "ALP(x:term, path, V:set of RDF terms) = if ( x in V ) return; add x
to V; X = eval(x,path); For n:term in X: ALP(n, path, V)". `step` is eval(x, path). Fuel
is a bound on the recursion depth; each level adds a new element to V, and every element
reached by `step u` is a node of G or `u` itself (already in V), so the elements along one
chain of calls are distinct members of nodes(G) ∪ {x}, and |nodes(G)| + 2 levels suffice
(argument, not a Lean proof). -/
def alp (step : Term → List Term) : Nat → Term → List Term → List Term
  | 0, _, V => V
  | f + 1, x, V =>
    if V.contains x then V
    else (step x).foldl (fun acc n => alp step f n acc) (V ++ [x])

/-- Solutions binding the variables among x, y to the given terms (a solution of the form
{ (vx, t), (vy, n) } of 18.4; inconsistent if x and y are the same variable with different
values). -/
def bindEnds (x y : TV) (tx ty : Term) : Option Mu :=
  match x, y with
  | .var a, .var b => if a == b then (if tx == ty then some [(a, tx)] else none)
                      else some (Mu.norm [(a, tx), (b, ty)])
  | .var a, .term t => if t == ty then some [(a, tx)] else none
  | .term t, .var b => if t == tx then some [(b, ty)] else none
  | .term t, .term u => if t == tx && u == ty then some [] else none

/-- 18.4 eval(Path(X, PP, Y)) over the active graph G. Fresh variables of sequence paths
are ".s<fuel>" (distinct along every evaluation branch). -/
def evalPath (G : Graph) : Nat → TV → PathA → TV → List Mu
  | 0, _, _, _ => []
  | f + 1, x, p, y =>
    -- the terms reached from a term t by one match of path q
    let reach (q : PathA) (t : Term) : List Term :=
      (evalPath G f (.term t) q (.var k!".r")).filterMap fun μ => μ.get k!".r"
    match p with
    | .link i => evalBGP G [(x, .term (.iri i), y)]
    | .inv q => evalPath G f y q x
    | .seq q r =>
      -- "A = Join( eval(Path(X, P, V)), eval(Path(V, Q, Y)) ); eval(Path(X, seq(P,Q), Y))
      -- = Project(A, Var(X,Y))"
      let V : TV := .var (k!".s" ++ natChars f)
      let A := opJoin (evalPath G f x q V) (evalPath G f V r y)
      A.map fun μ => μ.restrict (tvVars [x, y])
    | .alt q r => opUnion (evalPath G f x q y) (evalPath G f x r y)
    | .zeroOrOne q =>
      -- the four cases of "Definition: Evaluation of ZeroOrOnePath" (sets of solutions)
      match x, y with
      | .term tx, .var _ =>
        ((tx :: reach q tx).filterMap fun n => bindEnds x y tx n).eraseDups
      | .var _, .term ty =>
        ((ty :: (evalPath G f y (.inv q) (.var k!".r")).filterMap (·.get k!".r")).filterMap
          fun n => bindEnds x y n ty).eraseDups
      | .term tx, .term ty =>
        if tx == ty || !(evalPath G f x q y).isEmpty then [[]] else []
      | .var _, .var _ =>
        (((nodes G).filterMap fun n => bindEnds x y n n) ++
          (evalPath G f x q y)).map Mu.norm |>.eraseDups
    | .zeroOrMore q =>
      let fuelA := (nodes G).length + 2
      let alpFrom (t : Term) (q' : PathA) : List Term :=
        alp (fun u => (evalPath G f (.term u) q' (.var k!".r")).filterMap (·.get k!".r"))
          fuelA t []
      match x, y with
      | .term tx, .var _ => (alpFrom tx q).filterMap fun n => bindEnds x y tx n
      | .var _, .var _ =>
        (nodes G).flatMap fun t => (alpFrom t q).filterMap fun n => bindEnds x y t n
      | .var _, .term ty =>
        -- "eval(Path(y:term, ZeroOrMorePath(inv(path)), vx:var))"
        (alpFrom ty (.inv q)).filterMap fun n => bindEnds x y n ty
      | .term tx, .term ty => if (alpFrom tx q).contains ty then [[]] else []
    | .oneOrMore q =>
      let fuelA := (nodes G).length + 2
      let stepOf (q' : PathA) (u : Term) : List Term :=
        (evalPath G f (.term u) q' (.var k!".r")).filterMap (·.get k!".r")
      -- "Let X = eval(x, path); Let V = the empty multiset; For n in X: ALP(n, path, V);
      -- result is V"
      let oneFrom (t : Term) (q' : PathA) : List Term :=
        (stepOf q' t).foldl (fun V n => alp (stepOf q') fuelA n V) []
      match x, y with
      | .term tx, .var _ => (oneFrom tx q).filterMap fun n => bindEnds x y tx n
      | .var _, .var _ =>
        (nodes G).flatMap fun t => (oneFrom t q).filterMap fun n => bindEnds x y t n
      | .var _, .term ty => (oneFrom ty (.inv q)).filterMap fun n => bindEnds x y n ty
      | .term tx, .term ty => if (oneFrom tx q).contains ty then [[]] else []
    | .nps S =>
      -- "eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G, such that the
      -- IRI of p ∉ S }", with dom(μ) = Var(x, y) (see Observations)
      (G.filterMap fun (s, p, o) =>
        match p with
        | .iri i => if S.contains i then none else bindEnds x y s o
        | _ => none).eraseDups

/-- Fuel for `evalPath` that is enough for every call: each recursive call of `evalPath` is
on a proper subpath, except that ZeroOrOnePath, ZeroOrMorePath and OneOrMorePath of `q`
evaluate `inv(q)`; weighting the three modifiers 2 and `inv` 1 makes every recursive call go
to a path of smaller weight. (Completion pass: replaces the earlier constant fuel 64.
Sufficiency is this argument, not a Lean proof.) -/
def PathA.weight : PathA → Nat
  | .link _ => 1
  | .nps _ => 1
  | .inv p => p.weight + 1
  | .seq p q => p.weight + q.weight + 1
  | .alt p q => p.weight + q.weight + 1
  | .zeroOrMore p => p.weight + 2
  | .oneOrMore p => p.weight + 2
  | .zeroOrOne p => p.weight + 2

/-! ## 18.5.1 Set functions -/

/-- Sum (18.5.1.3): op:numeric-add over the list, "0"^^xsd:integer for the empty list; an
error element makes the sum an error. -/
def setSum (xs : List (Option Term)) : Option Term :=
  xs.foldr (fun o acc => do
    let a ← o
    let b ← acc
    arith k!"+" a b) (some (.lit ⟨k!"0", some xsdInteger, none⟩))

/-- Count (18.5.1.2): "remove error elements from N; Count(M) = card[N]". -/
def setCount (xs : List (Option Term)) : Term :=
  .lit ⟨natChars (xs.filter Option.isSome).length, some xsdInteger, none⟩

/-- Avg (18.5.1.4): "0"^^xsd:integer if Count is 0, else Sum(M) / Count(M). -/
def setAvg (xs : List (Option Term)) : Option Term :=
  let c := (xs.filter Option.isSome).length
  if c == 0 then some (.lit ⟨k!"0", some xsdInteger, none⟩)
  else do
    let s ← setSum xs
    arith k!"/" s (.lit ⟨natChars c, some xsdInteger, none⟩)

/-- Min (18.5.1.5): the first element in ORDER BY ASC order; error for the empty list. -/
def setMin (xs : List (Option Term)) : Option Term :=
  match xs with
  | [] => none
  | x :: r => r.foldl (fun acc y => if orderLt y acc then y else acc) x

/-- Max (18.5.1.6): the first element in ORDER BY DESC order; error for the empty list. -/
def setMax (xs : List (Option Term)) : Option Term :=
  match xs with
  | [] => none
  | x :: r => r.foldl (fun acc y => if orderLt acc y then y else acc) x

/-- Sample (18.5.1.8): some value of the list (here: the first non-error value, as
errata-query-16 suggests); error for the empty list. -/
def setSample (xs : List (Option Term)) : Option Term :=
  match xs.filterMap id with
  | v :: _ => some v
  | [] => none

/-- GroupConcat (18.5.1.7): separator default " "; string arguments only. -/
def setGroupConcat (xs : List (Option Term)) (sep : Option Str) : Option Term := do
  let ss ← xs.mapM fun o => o.bind fun t => (strArg t).map Prod.fst
  let sp := sep.getD [' ']
  let body := match ss with
    | [] => []
    | s :: r => r.foldl (fun acc x => acc ++ sp ++ x) s
  some (.lit ⟨body, none, none⟩)

/-- Apply a set function by name to the multiset M (already flattened, one argument per
aggregate in SPARQL 1.1's built-in aggregates). -/
def applySetFn (name : Str) (sep : Option Str) (xs : List (Option Term)) : Option Term :=
  if name == k!"COUNT" then some (setCount xs)
  else if name == k!"SUM" then setSum xs
  else if name == k!"AVG" then setAvg xs
  else if name == k!"MIN" then setMin xs
  else if name == k!"MAX" then setMax xs
  else if name == k!"SAMPLE" then setSample xs
  else if name == k!"GROUP_CONCAT" then setGroupConcat xs sep
  else none

/-- Group the solutions by their key lists (Group of 18.5.1, keys may contain errors). -/
def groupBy (keyed : List (List (Option Term) × Mu)) : List (List (Option Term) × List Mu) :=
  keyed.foldl (fun acc (k, μ) =>
    if acc.any (·.1 == k) then acc.map fun (k', g) => if k' == k then (k', g ++ [μ]) else (k', g)
    else acc ++ [(k, [μ])]) []

/-! ## 18.6 Evaluation -/

mutual
/-- eval(D(G), A): the multiset (list) of solutions of an algebra expression for dataset D
with active graph G. -/
def evalA (P : Params) (D : Dataset) (G : Graph) : Nat → Alg → Except Str (List Mu)
  | 0, _ => .error k!"fuel"
  | f + 1, a =>
    match a with
    | .bgp ts => .ok (evalBGP G ts)
    | .path x p y => .ok (evalPath G (p.weight + 1) x p y)
    | .join x y => do return opJoin (← evalA P D G f x) (← evalA P D G f y)
    | .leftJoin x y e => do
      -- LeftJoin(Ω1, Ω2, expr) = Filter(expr, Join(Ω1, Ω2)) ∪ Diff(Ω1, Ω2, expr)
      let o1 ← evalA P D G f x
      let o2 ← evalA P D G f y
      let ok (μ : Mu) : Bool := ((evalE P D G f μ e).bind ebv) == some true
      let filt := (opJoin o1 o2).filter ok
      -- Diff: "μ in Ω1 such that ∀ μ′ in Ω2, either μ and μ′ are not compatible or μ and μ'
      -- are compatible and expr(merge(μ, μ')) has an effective boolean value of false"
      -- (errors counted as false, errata-query-12)
      let diff := o1.filter fun μ => o2.all fun μ' =>
        !compatible μ μ' || !ok (Mu.norm (mergeMu μ μ'))
      return filt ++ diff
    | .filter e x => do
      -- Filter(expr, Ω) = { μ | μ in Ω and expr(μ) has an effective boolean value of true }
      let o ← evalA P D G f x
      return o.filter fun μ => ((evalE P D G f μ e).bind ebv) == some true
    | .union x y => do return opUnion (← evalA P D G f x) (← evalA P D G f y)
    | .minus x y => do return opMinus (← evalA P D G f x) (← evalA P D G f y)
    | .graph g x =>
      match g with
      | .term (.iri i) =>
        -- "if IRI is a graph name in D: eval(D(D[IRI]), P); if IRI is not a graph name in
        -- D: the empty multiset"
        match D.get? i with
        | some Gi => evalA P D Gi f x
        | none => .ok []
      | .var v => do
        -- "Let R be the empty multiset; foreach IRI i in D: R := Union(R, Join(
        -- eval(D(D[i]), P), Ω(?var->i)))"
        let mut R : List Mu := []
        for (i, Gi) in D.named do
          let o ← evalA P D Gi f x
          R := opUnion R (opJoin o [[(v, .iri i)]])
        return R
      | _ => .ok []
    | .service silent g x =>
      match g with
      | .term t =>
        match P.service t x with
        | some r => .ok r
        | none => if silent then .ok [[]] else .error k!"SERVICE failed"
      | .var _ => .error k!"SERVICE with a variable endpoint is not evaluated"
    | .extend x v e => do
      -- Extend(μ, var, expr) = μ ∪ { (var,value) | var not in dom(μ) and value = expr(μ) };
      -- = μ if expr(μ) is an error; undefined when var in dom(μ)
      let o ← evalA P D G f x
      o.mapM fun μ =>
        if (μ.get v).isSome then .error k!"Extend undefined: variable already bound"
        else match evalE P D G f μ e with
          | some t => .ok (Mu.norm ((v, t) :: μ))
          | none => .ok μ
    | .table rows => .ok rows
    | .groupAgg keys aggs x => do
      let o ← evalA P D G f x
      -- Group(exprlist, Ω): ListEval of the keys, errors retained
      let groups := groupBy (o.map fun μ => (keys.map (evalE P D G f μ), μ))
      -- Aggregation and AggregateJoin: one solution per key; an error leaves agg[i] unbound
      return groups.map fun (_, Ω) =>
        Mu.norm (aggs.filterMap fun (av, s) =>
          let M : List (Option Term) := match s.arg with
            | some e => Ω.map fun μ => evalE P D G f μ e
            | none => Ω.map fun _ => some (.lit ⟨k!"1", some xsdInteger, none⟩)
          let M' := if s.distinct then
              (if s.arg.isNone then (Ω.map Mu.norm).eraseDups.map fun _ => some (.lit ⟨k!"1", some xsdInteger, none⟩)
               else M.eraseDups)
            else M
          (applySetFn s.name s.sep M').map (av, ·))
    | .orderBy x conds => do
      let o ← evalA P D G f x
      let key (μ : Mu) : List (Bool × Option Term) := conds.map fun (asc, e) => (asc, evalE P D G f μ e)
      let lt (a b : Mu) : Bool :=
        let rec cmp : List (Bool × Option Term) → List (Bool × Option Term) → Bool
          | (asc, x) :: r1, (_, y) :: r2 =>
            if asc then (if orderLt x y then true else if orderLt y x then false else cmp r1 r2)
            else (if orderLt y x then true else if orderLt x y then false else cmp r1 r2)
          | _, _ => false
        cmp (key a) (key b)
      return o.foldl (fun acc μ => insertBy lt μ acc) []
    | .project x vs => do return (← evalA P D G f x).map fun μ => μ.restrict vs
    | .distinct x => do return opDistinct (← evalA P D G f x)
    | .reduced x => evalA P D G f x
    | .slice x s l => do return opSlice (← evalA P D G f x) s l
    | .toMultiset x => evalA P D G f x

/-- The value of an expression under a solution (`none` is an error). -/
def evalE (P : Params) (D : Dataset) (G : Graph) : Nat → Mu → Expr Alg → Option Term
  | 0, _, _ => none
  | f + 1, μ, e =>
    match e with
    | .var v => μ.get v
    | .const t => some t
    | .bin op a b =>
      if op == k!"||" then
        -- 17.2 logical-or: true if either is true, false if both false, otherwise error
        let x := (evalE P D G f μ a).bind ebv
        let y := (evalE P D G f μ b).bind ebv
        match x, y with
        | some true, _ => some (boolT true)
        | _, some true => some (boolT true)
        | some false, some false => some (boolT false)
        | _, _ => none
      else if op == k!"&&" then
        let x := (evalE P D G f μ a).bind ebv
        let y := (evalE P D G f μ b).bind ebv
        match x, y with
        | some false, _ => some (boolT false)
        | _, some false => some (boolT false)
        | some true, some true => some (boolT true)
        | _, _ => none
      else do
        let x ← evalE P D G f μ a
        let y ← evalE P D G f μ b
        if op == k!"=" then boolT <$> termEq x y
        else if op == k!"!=" then (fun r => boolT !r) <$> termEq x y
        else if op == k!"<" then boolT <$> termLt x y
        else if op == k!">" then boolT <$> termLt y x
        else if op == k!"<=" then do
          let l ← termLt x y
          let q ← termEq x y
          some (boolT (l || q))
        else if op == k!">=" then do
          let l ← termLt y x
          let q ← termEq x y
          some (boolT (l || q))
        else arith op x y
    | .un op a => do
      let x ← evalE P D G f μ a
      if op == k!"!" then (fun b => boolT !b) <$> ebv x
      else if op == k!"-" then do
        let (t, q) ← numOf x
        mkNum t q.neg
      else do let _ ← numOf x; some x
    | .inE ng a l => do
      -- 17.4.1.9 IN: true if some element is equal, error if none is and some comparison
      -- is an error, false otherwise (left side evaluated once, clarification-query-1)
      let x ← evalE P D G f μ a
      let rs := l.map fun e2 => (evalE P D G f μ e2).bind (termEq x)
      let r ← if rs.contains (some true) then some true
              else if rs.contains none then none else some false
      some (boolT (if ng then !r else r))
    | .call nm args =>
      if nm == k!"BOUND" then
        match args with
        | [.var v] => some (boolT (μ.get v).isSome)
        | _ => none
      else if nm == k!"IF" then
        match args with
        | [c, t, el] => do
          let b ← (evalE P D G f μ c).bind ebv
          if b then evalE P D G f μ t else evalE P D G f μ el
        | _ => none
      else if nm == k!"COALESCE" then
        (args.map fun x => evalE P D G f μ x).findSome? id
      else callBuiltin P nm (args.map fun x => evalE P D G f μ x)
    | .func i _ args => do
      let vs ← (args.map fun x => evalE P D G f μ x).mapM id
      P.extFun i vs
    | .exists ng p =>
      -- "exists(P), given D(G) is true if and only if eval(D(G), substitute(P, μ)) is a
      -- non-empty sequence"
      match evalA P D G f (substA μ f p) with
      | .ok r => some (boolT (if ng then r.isEmpty else !r.isEmpty))
      | .error _ => none
    | .agg .. => none
end

/-! ## 13.2 The RDF dataset of a query -/

/-- 13.2 "The dataset resulting from a number of FROM and FROM NAMED clauses is: a default
graph consisting of the RDF merge of the graphs referred to in the FROM clauses, and a set
of (IRI, graph) pairs, one from each FROM NAMED clause. If there is no FROM clause, but
there is one or more FROM NAMED clauses, then the dataset includes an empty graph for the
default graph." 13.2.2 "Using the same IRI in two or more FROM NAMED clauses results in one
named graph with that IRI appearing in the dataset." A graph that cannot be obtained makes
the description fail (the document does not say what happens; see Observations). -/
def datasetOfDescription (P : Params) (froms named : List IRI) : Except Str Dataset := do
  let gs ← froms.mapM fun i => match P.retrieve i with
    | some g => Except.ok g
    | none => Except.error (k!"cannot obtain graph " ++ i)
  let ns ← named.eraseDups.mapM fun i => match P.retrieve i with
    | some g => Except.ok (i, g)
    | none => Except.error (k!"cannot obtain graph " ++ i)
  return ⟨Graph.mergeAll gs, ns⟩

/-- 13.2 "If a query provides such a dataset description, then it is used in place of any
dataset that the query service would use if no dataset description is provided in a query.
The RDF dataset may also be specified in a SPARQL protocol request, in which case the
protocol description overrides any description in the query itself. A query service may
refuse a query request if the dataset description is not acceptable to the service." -/
def queryDataset (P : Params) (q : Query) : Except Str Dataset :=
  let (fs, ns) := match P.protocolDataset with
    | some d => d
    | none => (q.fromIris, q.fromNamed)
  if fs.isEmpty && ns.isEmpty then .ok P.serviceDataset
  else if !P.accepts fs ns then .error k!"dataset description refused"
  else datasetOfDescription P fs ns

/-! ## Query forms -/

/-- The result of a query. -/
inductive QResult where
  | select (sols : List Mu)
  | ask (b : Bool)
  | graph (g : Graph)

/-- Translate the top query level (18.2) and simplify (18.2.2.8, applied after the whole
translation). -/
def translateQuery (q : Query) : Except Str Alg := do
  let (a, _) ← (trSel 1000 q.level).run {}
  return simpA 1000 a

/-- Instantiate a CONSTRUCT template with one solution: template blank nodes become fresh
blank nodes per solution ".c<i>.<label>"; triples with an unbound variable or that are not
valid RDF triples are left out (16.2). -/
def instTemplate (i : Nat) (μ : Mu) (tmpl : List PTriple) : Graph :=
  let inst : TV → Option Term := fun
    | .var v => μ.get v
    | .term (.bnode l) => some (.bnode (k!".c" ++ natChars i ++ k!"." ++ l))
    | .term t => some t
  tmpl.filterMap fun (s, p, o) => do
    let s' ← inst s
    let p' ← match p with
      | .var v => μ.get v
      | .path (.iri x) => some (.iri x)
      | .path _ => none
    let o' ← inst o
    if (s'.isIRI || s'.isBNode) && p'.isIRI then some (s', p', o') else none

/-- Evaluate a parsed query: dataset (13.2), translation (18.2), evaluation with the default
graph as the initial active graph (18.6, 13 "Outside the use of GRAPH, matching is done
using the default graph"), and the query form. -/
def runQuery (P : Params) (q : Query) : Except Str QResult := do
  let D ← queryDataset P q
  let a ← translateQuery q
  let sols ← evalA P D D.dflt 1000 a
  match q.form with
  | .select => return .select sols
  | .ask => return .ask (!sols.isEmpty)
  | .construct tmpl =>
    let rec go : Nat → List Mu → Graph
      | _, [] => []
      | i, μ :: r => instTemplate i μ tmpl ++ go (i + 1) r
    return .graph (go 0 sols).eraseDups
  | .describe targets _ =>
    let ts := targets.flatMap fun
      | .term t => [t]
      | .var v => sols.filterMap (·.get v)
    return .graph (P.describe D ts.eraseDups)

/-- Parse and run a query string. -/
def runString (P : Params) (s : Str) : Except Str QResult := do
  runQuery P (← parseQuery s)

end Owl2Verify.SemWeb.Full.SparqlQueryForms
