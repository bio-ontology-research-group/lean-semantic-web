import Owl2Verify.SemWeb.Full.Shacl12.Syntax

/-!
  Owl2Verify.SemWeb.Full.Shacl12.NodeExpr

  Node expressions, new in SHACL 1.2:
  * SHACL 1.2 Core Sec. 5 (node expressions, evalExpr, IRI and literal expressions);
  * SHACL 1.2 Node Expressions (WD 16 November 2026, https://www.w3.org/TR/shacl12-node-expr/)
    Sec. 3 (syntax, named and list parameter functions, failures, the shapes graph), Sec. 4
    (the whole library), Sec. 5 (SPARQL function expressions; the SPARQL function semantics is
    a parameter), Sec. 6 (custom functions and shnex:arg);
  * SHACL 1.2 SPARQL-Related Features (WD 19 November 2026) Sec. 6 (select expressions and
    SPARQL expr expressions; SPARQL evaluation is a parameter).

  Evaluation is a total function with a fuel counter for nesting (node expressions are nodes of
  the shapes graph and may be cyclic); running out of fuel is an evaluation failure.
  Conformance checking (needed by filter shape, find first, match all, nodes matching,
  conformsToShape) and "has n as a focus node" (path values, step 2) are supplied by the
  surrounding SHACL process through `ExprEnv` (3.4 "the shapes graph is reused from the
  surrounding SHACL process"); Validate.lean ties the knot with a fuel counter.
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-- Node Expressions 5: a SPARQL function argument: a value, unbound (no output node), or a
    SPARQL error (evaluation failure or more than one output node). -/
inductive SArg where
  | val (t : Term)
  | unbound
  | err
deriving DecidableEq, Repr

/-- Core 5 "scope is a map from (key) terms to individual (value) terms." -/
abbrev Scope := List (Term × Term)

def Scope.get (sc : Scope) (k : Term) : Option Term := (sc.find? (·.1 = k)).map (·.2)

/-- Everything node-expression evaluation needs from its context.
    * `SG`: the shapes graph (Core 5: "During evaluation, the engine can access triples related
      to expr in the shapes graph"; Node Expressions 3.4).
    * `conforms fg n s`: conformance of `n` to shape `s` with data graph `fg` (Node Expressions
      3.4); `.error` = failure.
    * `focusOf fg p n`: "property shape p has n as a focus node" (path values, 4.1.4 step 2).
    * `lib`: Node Expressions library supported; `sparqlOn`: SHACL-SPARQL node expressions.
    * `sparqlCall f args`: SPARQL 1.2 semantics of function `f` (Node Expressions 5), `none`
      = SPARQL error.  Parameter: SPARQL 1.2 Query Sec. 17.
    * `orderLt`: SPARQL ORDER BY ordering (4.2.8); `aggMin`, `aggMax`, `aggSum`: SPARQL MIN,
      MAX, SUM on non-empty lists (`none` = SPARQL error), 4.4.
    * `select q fg μ`: SPARQL 1.2 evaluation of SELECT query text `q` on `fg` with pre-bound
      variables `μ` (SHACL-SPARQL Appendix A), returning the bindings of the only projected
      variable; `none` = not a valid query projecting exactly one variable. -/
structure ExprEnv where
  SG : Graph
  conforms : Graph → Term → Term → Outcome Bool
  focusOf : Graph → Term → Term → Outcome Bool
  lib : Bool := true
  sparqlOn : Bool := false
  sparqlCall : Term → List SArg → Option Term := fun _ _ => none
  orderLt : Term → Term → Bool := fun _ _ => false
  aggMin : List Term → Option Term := fun _ => none
  aggMax : List Term → Option Term := fun _ => none
  aggSum : List Term → Option Term := fun _ => none
  select : String → Graph → Solution → Option (List Term) := fun _ _ _ => none

/-! ## Node expression functions -/

/-- The node expression functions (function names in comments). -/
inductive Kind where
  | iriE            -- sh:IRIExpression (Core 5.1)
  | litE            -- sh:LiteralExpression (Core 5.2)
  | tripleE         -- sh:TripleTermExpression (NE 3.1.3)
  | emptyE          -- shnex:EmptyExpression (4.1.1)
  | varE            -- shnex:VarExpression (4.1.2)
  | listE           -- shnex:ListExpression (4.1.3)
  | pathValuesE     -- shnex:PathValuesExpression (4.1.4)
  | existsE         -- shnex:ExistsExpression (4.1.5)
  | ifE             -- shnex:IfExpression (4.1.6)
  | distinctE       -- shnex:DistinctExpression (4.2.1)
  | intersectionE   -- shnex:IntersectionExpression (4.2.2)
  | concatE         -- shnex:ConcatExpression (4.2.3)
  | removeE         -- shnex:RemoveExpression (4.2.4)
  | filterShapeE    -- shnex:FilterShapeExpression (4.2.5)
  | limitE          -- shnex:LimitExpression (4.2.6)
  | offsetE         -- shnex:OffsetExpression (4.2.7)
  | orderByE        -- shnex:OrderByExpression (4.2.8)
  | flatMapE        -- shnex:FlatMapExpression (4.3.1)
  | findFirstE      -- shnex:FindFirstExpression (4.3.2)
  | matchAllE       -- shnex:MatchAllExpression (4.3.3)
  | countE          -- shnex:CountExpression (4.4.1)
  | minE            -- shnex:MinExpression (4.4.2)
  | maxE            -- shnex:MaxExpression (4.4.3)
  | sumE            -- shnex:SumExpression (4.4.4)
  | instancesOfE    -- shnex:InstancesOfExpression (4.5.1)
  | nodesMatchingE  -- shnex:NodesMatchingExpression (4.5.2)
  | conformsToShapeE -- shnex:conformsToShape (4.5.3)
  | sparqlFnE       -- sparql:<NAME> (5)
  | argE            -- shnex:ArgExpression (6.3)
  | customNamedE    -- custom named parameter expression (6.1)
  | customListE     -- custom list parameter expression (6.2)
  | selectE         -- sh:SelectExpression (SPARQL 6.1)
  | sparqlExprE     -- sh:SPARQLExprExpression (SPARQL 6.2)
deriving DecidableEq, Repr

/-- Node Expressions 5: the SPARQL function names of the SHACL node expression SPARQL
    vocabulary (the table of Sec. 5, 74 functions). -/
def sparqlFunctionNames : List String :=
  ["abs", "bnode", "bound", "ceil", "coalesce", "concat", "contains", "datatype", "day",
   "divide", "encode-for-uri", "equals", "floor", "greater-than", "greater-than-or-equal",
   "hasLang", "hasLangdir", "hours", "if", "iri", "isBlank", "isIRI", "isLiteral", "isNumeric",
   "isTriple", "isURI", "lang", "langdir", "langMatches", "lcase", "less-than",
   "less-than-or-equal", "logical-and", "logical-not", "logical-or", "md5", "minutes", "month",
   "multiply", "not-equals", "now", "object", "plus", "predicate", "rand", "regex", "replace",
   "round", "sameTerm", "sameValue", "seconds", "sha1", "sha256", "sha384", "sha512", "str",
   "strafter", "strbefore", "strdt", "strends", "strlang", "strlangdir", "strlen", "strstarts",
   "struuid", "subject", "substr", "subtract", "timezone", "triple", "tz", "ucase",
   "unary-minus", "unary-plus", "uri", "uuid", "year"]

def sparqlFunctions : List Term := sparqlFunctionNames.map sparqlFn

/-- Node Expressions 5: "the functions that handle unbound values (sparql:bound,
    sparql:coalesce, sparql:if, sparql:logical-and and sparql:logical-or)". -/
def unboundHandlers : List Term :=
  ["bound", "coalesce", "if", "logical-and", "logical-or"].map sparqlFn

/-- Named parameter functions of the library: kind, key parameter, allowed properties,
    mandatory properties (the property tables of Sec. 4 and 6.3; key parameter first). -/
def namedTable : List (Kind × Term × List Term × List Term) :=
  [ (.varE, shnex "var", [shnex "var"], [shnex "var"]),
    (.listE, rdf "first", [rdf "first", rdf "rest"], [rdf "first", rdf "rest"]),
    (.pathValuesE, shnex "pathValues", [shnex "pathValues", shnex "focusNode"], [shnex "pathValues"]),
    (.existsE, shnex "exists", [shnex "exists"], [shnex "exists"]),
    (.ifE, shnex "if", [shnex "if", shnex "then", shnex "else"], [shnex "if"]),
    (.distinctE, shnex "distinct", [shnex "distinct"], [shnex "distinct"]),
    (.intersectionE, shnex "intersection", [shnex "intersection"], [shnex "intersection"]),
    (.concatE, shnex "concat", [shnex "concat"], [shnex "concat"]),
    (.removeE, shnex "remove", [shnex "remove", shnex "nodes"], [shnex "remove", shnex "nodes"]),
    (.filterShapeE, shnex "filterShape", [shnex "filterShape", shnex "nodes"], [shnex "filterShape", shnex "nodes"]),
    (.limitE, shnex "limit", [shnex "limit", shnex "nodes"], [shnex "limit", shnex "nodes"]),
    (.offsetE, shnex "offset", [shnex "offset", shnex "nodes"], [shnex "offset", shnex "nodes"]),
    (.orderByE, shnex "orderBy", [shnex "orderBy", shnex "nodes", shnex "desc"], [shnex "orderBy", shnex "nodes"]),
    (.flatMapE, shnex "flatMap", [shnex "flatMap", shnex "nodes"], [shnex "flatMap"]),
    (.findFirstE, shnex "findFirst", [shnex "findFirst", shnex "nodes"], [shnex "findFirst"]),
    (.matchAllE, shnex "matchAll", [shnex "matchAll", shnex "nodes"], [shnex "matchAll"]),
    (.countE, shnex "count", [shnex "count"], [shnex "count"]),
    (.minE, shnex "min", [shnex "min"], [shnex "min"]),
    (.maxE, shnex "max", [shnex "max"], [shnex "max"]),
    (.sumE, shnex "sum", [shnex "sum"], [shnex "sum"]),
    (.instancesOfE, shnex "instancesOf", [shnex "instancesOf"], [shnex "instancesOf"]),
    (.nodesMatchingE, shnex "nodesMatching", [shnex "nodesMatching"], [shnex "nodesMatching"]),
    (.argE, shnex "arg", [shnex "arg"], [shnex "arg"]) ]

/-- The key parameters of the built-in named parameter functions. -/
def builtinKeyParams : List Term := namedTable.map (·.2.1)

/-- 4 "Such blank nodes are only well-formed when they are not the subject of any other
    triples, and when none of these properties is used more than once." -/
def tableMatch (G : Graph) (b : Term) (allowed mand : List Term) : Bool :=
  let ts := G.filter (fun t => t.s = b)
  ts.all (fun t => decide (t.p ∈ allowed)) &&
  mand.all (fun p => ts.any (fun t => t.p = p)) &&
  allowed.all (fun p => (ts.filter (fun t => t.p = p)).length ≤ 1)

/-- The only value of `p` at `b` (if exactly one). -/
def oneVal (G : Graph) (b p : Term) : Option Term :=
  match values G b p with | [v] => some v | _ => none

def isStringLit : Term → Bool
  | .lit l => l.dt = xsd "string"
  | _ => false

def isConstantExpr (t : Term) : Bool := t.isIRI || t.isLiteral || t.isTripleTerm

/-- 6.1 custom named parameter functions of `SG`: "an IRI in a shapes graph that is a SHACL
    instance of sh:NamedParameterExpressionFunction, a SHACL subclass of
    sh:NamedParameterExpression, and the subject of a triple with the predicate
    sh:bodyExpression." -/
def customNamedFns (SG : Graph) : List Term :=
  (nodes SG).filter (fun f => f.isIRI &&
    isShaclInstance SG f (sh "NamedParameterExpressionFunction") &&
    isShaclSubclass SG f (sh "NamedParameterExpression") &&
    !(values SG f (sh "bodyExpression")).isEmpty)

/-- 6.2 custom list parameter functions. -/
def customListFns (SG : Graph) : List Term :=
  (nodes SG).filter (fun f => f.isIRI &&
    isShaclInstance SG f (sh "ListParameterExpressionFunction") &&
    isShaclSubclass SG f (sh "ListParameterExpression") &&
    !(values SG f (sh "bodyExpression")).isEmpty)

/-- 6.1 parameter paths of a function, and the key parameters ("At least one of the
    parameters has sh:keyParameter true"). -/
def fnParamPaths (SG : Graph) (f : Term) : List Term :=
  (values SG f (sh "parameter")).flatMap (fun d => values SG d (sh "path"))

def keyParamsOf (SG : Graph) (f : Term) : List Term :=
  ((values SG f (sh "parameter")).filter (fun d => decide (trueT ∈ values SG d (sh "keyParameter")))).flatMap
    (fun d => values SG d (sh "path"))

/-- 3.2.2 list parameter function: "a blank node that is the subject of a single triple";
    returns its list parameter property and its arguments (rules 1-3, in order). -/
def listCall (G : Graph) (b : Term) : Option (Term × List Term) :=
  match G.filter (fun t => t.s = b) with
  | [t] =>
    if t.o = rdf "nil" then some (t.p, [])
    else if t.o.isBlank && isShaclList G t.o then some (t.p, members G t.o)
    else some (t.p, [t.o])
  | _ => none

/-- The node expression functions whose syntax rules `e` follows. -/
def matchingKinds (env : ExprEnv) (e : Term) : List Kind :=
  let G := env.SG
  match e with
  | .iri _ => [.iriE]
  | .lit _ => [.litE]
  | .triple _ _ _ => if env.lib then [.tripleE] else []
  | .bnode _ =>
    if !env.lib && !env.sparqlOn then [] else
    let lib := if !env.lib then [] else
      (if tripleCountOf G e = 0 then [Kind.emptyE] else []) ++
      (namedTable.filterMap (fun r =>
        if tableMatch G e r.2.2.1 r.2.2.2 then
          (match r.1 with
           | .varE => (oneVal G e (shnex "var")).bind (fun v =>
               if isStringLit v && lexOf v ≠ some "" then some Kind.varE else none)
           | .listE => if isShaclList G e && (members G e).all isConstantExpr then some .listE else none
           | .pathValuesE => (oneVal G e (shnex "pathValues")).bind (fun p =>
               if isWfPath G p then some .pathValuesE else none)
           | .ifE => if (values G e (shnex "then")).isEmpty && (values G e (shnex "else")).isEmpty then none else some .ifE
           | .intersectionE => (oneVal G e (shnex "intersection")).bind (fun l => if isShaclList G l then some .intersectionE else none)
           | .concatE => (oneVal G e (shnex "concat")).bind (fun l => if isShaclList G l then some .concatE else none)
           | .limitE => (oneVal G e (shnex "limit")).bind (fun v => match intVal v with
               | some i => if 0 ≤ i then some .limitE else none | none => none)
           | .offsetE => (oneVal G e (shnex "offset")).bind (fun v => match intVal v with
               | some i => if 0 ≤ i then some .offsetE else none | none => none)
           | .argE => (oneVal G e (shnex "arg")).bind (fun v =>
               if v.isIRI || (intVal v).isSome then some .argE else none)
           | k => some k)
        else none)) ++
      (match listCall G e with
       | some (p, args) =>
         (if p = shnex "conformsToShape" && args.length = 2 then [Kind.conformsToShapeE] else []) ++
         (if decide (p ∈ sparqlFunctions) then [Kind.sparqlFnE] else []) ++
         (if decide (p ∈ customListFns G) then [Kind.customListE] else [])
       | none => []) ++
      (if (customNamedFns G).any (fun f => (keyParamsOf G f).any (fun k => (values G e k).length = 1))
       then [Kind.customNamedE] else [])
    let sp := if !env.sparqlOn then [] else
      (match values G e (sh "select") with
       | [v] => if isStringLit v && (values G e (sh "prefixes")).length ≤ 1 then [Kind.selectE] else []
       | _ => []) ++
      (match values G e (sh "sparqlExpr") with
       | [v] => if isStringLit v && (values G e (sh "prefixes")).length ≤ 1 then [Kind.sparqlExprE] else []
       | _ => [])
    lib ++ sp

/-- Core 5 "A node expression is a node that follows the syntax rules of exactly one node
    expression function." -/
def classify (env : ExprEnv) (e : Term) : Option Kind :=
  match matchingKinds env e with
  | [k] => some k
  | _ => none

/-- Insertion of `x` with key `kx` into a list sorted by keys (stable: after equal keys). -/
def insertByKey (lt : Option Term → Option Term → Bool) (x : Term × Option Term) :
    List (Term × Option Term) → List (Term × Option Term)
  | [] => [x]
  | y :: ys => if lt x.2 y.2 then x :: y :: ys else y :: insertByKey lt x ys

def sortByKey (lt : Option Term → Option Term → Bool) (xs : List (Term × Option Term)) : List (Term × Option Term) :=
  xs.foldl (fun acc x => insertByKey lt x acc) []

/-- 4.2.8 "Nodes where c(n) is unbound are considered smaller than those that have any
    value." -/
def keyLt (lt : Term → Term → Bool) : Option Term → Option Term → Bool
  | none, some _ => true
  | some a, some b => lt a b
  | _, _ => false

/-- Filter with an outcome-valued predicate. -/
def filterM' {α : Type} (f : α → Outcome Bool) : List α → Outcome (List α)
  | [] => .ok []
  | x :: xs => do let b ← f x; let r ← filterM' f xs; pure (if b then x :: r else r)

/-- Find first with an outcome-valued predicate. -/
def findM' {α : Type} (f : α → Outcome Bool) : List α → Outcome (Option α)
  | [] => .ok none
  | x :: xs => do let b ← f x; if b then pure (some x) else findM' f xs

/-- SHACL-SPARQL 6.1 "If the name of a variable in scope is not a string literal, use "arg" +
    str(name)."  Returns `none` (failure) if the name is "this" or not a valid VARNAME. -/
def scopeVarName (k : Term) : Option String :=
  let nm := match k with
    | .lit l => if l.dt = xsd "string" then l.lex else "arg" ++ l.lex
    | .iri s => "arg" ++ s
    | _ => "arg"
  if nm = "this" || !isVarname nm then none else some nm

/-- SHACL-SPARQL 6.1/6.2 pre-bindings: this := focus node, plus the scope variables. -/
def sparqlPrebinding (focus : Option Term) (sc : Scope) : Option Solution :=
  (sc.mapM (fun kv => (scopeVarName kv.1).map (fun n => (n, kv.2)))).map (fun vs =>
    (match focus with | some f => [("this", f)] | none => []) ++ vs)

/-- Node expression evaluation `evalExpr(expr, focusGraph, focusNode, scope) -> outputNodes`
    (Core 5).  Arguments: fuel, focus graph, focus node (`none` = "may have no value"), scope,
    expression.  `.error` = evaluation failure. -/
def evalExpr (env : ExprEnv) : Nat → Graph → Option Term → Scope → Term → Outcome (List Term)
  | 0, _, _, _, _ => .error "node expression evaluation: fuel exhausted"
  | k + 1, fg, fnode, sc, e =>
    let G := env.SG
    let ev := evalExpr env k
    let focusOrFail : Outcome Term := match fnode with
      | some f => .ok f
      | none => .error "node expression uses the focus node, which has no value (NE 3.3)"
    let inputNodes : Outcome (List Term) := match oneVal G e (shnex "nodes") with
      | some n => ev fg fnode sc n
      | none => do let f ← focusOrFail; pure [f]
    match classify env e with
    | none => .error "ill-formed node expression"
    | some kind =>
    match kind with
    | .iriE | .litE | .tripleE => .ok [e]
    | .emptyE => .ok []
    | .varE =>
      match (oneVal G e (shnex "var")).bind lexOf with
      | some "focusNode" => do let f ← focusOrFail; pure [f]
      | some v => .ok (match sc.get (strLit v) with | some a => [a] | none => [])
      | none => .error "var"
    | .listE => .ok (members G e)
    | .pathValuesE =>
      match oneVal G e (shnex "pathValues") with
      | none => .error "pathValues"
      | some pt =>
      match pathOf G pt with
      | none => .error "pathValues: ill-formed path"
      | some path => do
        let N ← match oneVal G e (shnex "focusNode") with
          | some fe => ev fg fnode sc fe
          | none => do let f ← focusOrFail; pure [f]
        match N with
        | [] => pure []
        | [n] => do
          let s1 := pathValues fg path n
          let pss := if pt.isIRI then (nodes G).filter (fun ps => decide (pt ∈ values G ps (sh "path"))) else []
          let pss ← filterM' (fun ps => env.focusOf fg ps n) pss
          let s2 ← mapM' (fun ps => do
              let vs ← mapM' (fun x => ev fg (some n) [] x) (values G ps (sh "values"))
              pure vs.flatten) pss
          let s12 := s1 ++ s2.flatten
          if s12.isEmpty then do
            let s3 ← mapM' (fun ps => do
                let vs ← mapM' (fun x => ev fg (some n) [] x) (values G ps (sh "defaultValue"))
                pure vs.flatten) pss
            pure (dedup s3.flatten)
          else pure (dedup s12)
        | _ => .error "pathValues: shnex:focusNode produced more than one node"
    | .existsE => do
      let N ← ev fg fnode sc ((oneVal G e (shnex "exists")).getD e)
      pure [if N.isEmpty then falseT else trueT]
    | .ifE => do
      let IFs ← ev fg fnode sc ((oneVal G e (shnex "if")).getD e)
      if IFs = [trueT] then
        (match oneVal G e (shnex "then") with | some t => ev fg fnode sc t | none => pure [])
      else
        (match oneVal G e (shnex "else") with | some t => ev fg fnode sc t | none => pure [])
    | .distinctE => do
      let N ← ev fg fnode sc ((oneVal G e (shnex "distinct")).getD e)
      pure (dedupFirst [] N)
    | .intersectionE => do
      let ms := members G ((oneVal G e (shnex "intersection")).getD e)
      let outs ← mapM' (ev fg fnode sc) ms
      match outs with
      | [] => pure []
      | o :: os => pure (dedup (o.filter (fun x => os.all (fun l => decide (x ∈ l)))))
    | .concatE => do
      let ms := members G ((oneVal G e (shnex "concat")).getD e)
      let outs ← mapM' (ev fg fnode sc) ms
      pure outs.flatten
    | .removeE => do
      let M ← ev fg fnode sc ((oneVal G e (shnex "remove")).getD e)
      let N ← inputNodes
      pure (N.filter (fun x => !decide (x ∈ M)))
    | .filterShapeE => do
      let s := (oneVal G e (shnex "filterShape")).getD e
      let N ← inputNodes
      filterM' (fun n => env.conforms fg n s) N
    | .limitE => do
      let N ← inputNodes
      pure (N.take ((((oneVal G e (shnex "limit")).bind intVal).getD 0).toNat))
    | .offsetE => do
      let N ← inputNodes
      pure (N.drop ((((oneVal G e (shnex "offset")).bind intVal).getD 0).toNat))
    | .orderByE => do
      let N ← inputNodes
      let ob := (oneVal G e (shnex "orderBy")).getD e
      let keyed ← mapM' (fun n => do let c ← ev fg (some n) sc ob; pure (n, c.head?)) N
      let sorted := (sortByKey (keyLt env.orderLt) keyed).map (·.1)
      pure (if decide (trueT ∈ values G e (shnex "desc")) then sorted.reverse else sorted)
    | .flatMapE => do
      let N ← inputNodes
      let fm := (oneVal G e (shnex "flatMap")).getD e
      let outs ← mapM' (fun n => ev fg (some n) sc fm) N
      pure outs.flatten
    | .findFirstE => do
      let N ← inputNodes
      let s := (oneVal G e (shnex "findFirst")).getD e
      let r ← findM' (fun n => env.conforms fg n s) N
      pure (match r with | some n => [n] | none => [])
    | .matchAllE => do
      let N ← inputNodes
      let s := (oneVal G e (shnex "matchAll")).getD e
      let ok ← filterM' (fun n => env.conforms fg n s) N
      pure [if ok.length = N.length then trueT else falseT]
    | .countE => do
      let N ← ev fg fnode sc ((oneVal G e (shnex "count")).getD e)
      pure [intLit N.length]
    | .minE => do
      let N ← ev fg fnode sc ((oneVal G e (shnex "min")).getD e)
      if N.isEmpty then pure [] else
      match env.aggMin N with | some t => pure [t] | none => .error "MIN: SPARQL error"
    | .maxE => do
      let N ← ev fg fnode sc ((oneVal G e (shnex "max")).getD e)
      if N.isEmpty then pure [] else
      match env.aggMax N with | some t => pure [t] | none => .error "MAX: SPARQL error"
    | .sumE => do
      let N ← ev fg fnode sc ((oneVal G e (shnex "sum")).getD e)
      if N.isEmpty then pure [intLit 0] else
      match env.aggSum N with | some t => pure [t] | none => .error "SUM: SPARQL error"
    | .instancesOfE => do
      let types ← ev fg fnode sc ((oneVal G e (shnex "instancesOf")).getD e)
      if types.any (fun t => !t.isIRI) then .error "instancesOf: a type is not an IRI" else
      pure (dedup (types.flatMap (shaclInstancesIn fg fg)))
    | .nodesMatchingE => do
      let s := (oneVal G e (shnex "nodesMatching")).getD e
      filterM' (fun n => env.conforms fg n s) (nodes fg)
    | .conformsToShapeE =>
      match listCall G e with
      | some (_, [ne, se]) => do
        let N ← ev fg fnode sc ne
        let S ← ev fg fnode sc se
        match N, S with
        | [n], [s] =>
          if !s.isIRI then .error "conformsToShape: shape is not an IRI" else do
          let b ← env.conforms fg n s
          pure [if b then trueT else falseT]
        | [], [_] => pure [] | [_], [] => pure [] | [], [] => pure []
        | _, _ => .error "conformsToShape: an argument produced more than one node"
      | _ => .error "conformsToShape"
    | .sparqlFnE =>
      match listCall G e with
      | some (f, args) =>
        let sargs := args.map (fun a => match ev fg fnode sc a with
          | .ok [t] => SArg.val t
          | .ok [] => SArg.unbound
          | _ => SArg.err)
        if !(sargs.any (· == .err)) && sargs.any (· == .unbound) && !decide (f ∈ unboundHandlers) then .ok []
        else match env.sparqlCall f sargs with
          | some t => .ok [t]
          | none => .error "SPARQL function error"
      | none => .error "sparql function"
    | .argE =>
      match oneVal G e (shnex "arg") with
      | some a =>
        match sc.get a with
        | some v => if (intVal a).isSome then .ok [v] else if a.isIRI then ev fg fnode [] v else .ok []
        | none => .ok []
      | none => .ok []
    | .customNamedE =>
      match (customNamedFns G).find? (fun f => (keyParamsOf G f).any (fun kp => (values G e kp).length = 1)) with
      | some f =>
        let argScope := (fnParamPaths G f).filterMap (fun p => (oneVal G e p).map (fun v => (p, v)))
        match oneVal G f (sh "bodyExpression") with
        | some body => ev fg fnode argScope body
        | none => .error "custom named function without single body"
      | none => .error "custom named"
    | .customListE =>
      match listCall G e with
      | some (f, args) => do
        let outs ← mapM' (ev fg fnode sc) args
        if outs.any (fun o => o.length > 1) then .error "custom list: argument with several nodes" else
        if outs.any (·.isEmpty) then pure [] else
        let argScope := (List.range outs.length).zip outs |>.map (fun io => (intLit io.1, io.2.headD e))
        match oneVal G f (sh "bodyExpression") with
        | some body => do
          let r ← ev fg fnode argScope body
          if r.length > 1 then .error "custom list: more than one output node" else pure r
        | none => .error "custom list function without single body"
      | none => .error "custom list"
    | .selectE =>
      match (oneVal G e (sh "select")).bind lexOf, sparqlPrebinding fnode sc with
      | some q, some μ =>
        match env.select (prefixedQuery G e q) fg μ with
        | some ts => .ok ts
        | none => .error "select expression: invalid query"
      | _, _ => .error "select expression: invalid scope variable"
    | .sparqlExprE =>
      match (oneVal G e (sh "sparqlExpr")).bind lexOf, sparqlPrebinding fnode sc with
      | some x, some μ =>
        match env.select (prefixedQuery G e ("SELECT (" ++ x ++ " AS ?result) WHERE {}")) fg μ with
        | some ts => .ok ts
        | none => .error "SPARQL expr expression: invalid query"
      | _, _ => .error "SPARQL expr expression: invalid scope variable"

/-- The sub-expressions of a node expression (for deep well-formedness). -/
def subExprs (env : ExprEnv) (e : Term) : List Term :=
  let G := env.SG
  let vs := fun p => values G e p
  match classify env e with
  | some .pathValuesE => vs (shnex "focusNode")
  | some .existsE => vs (shnex "exists")
  | some .ifE => vs (shnex "if") ++ vs (shnex "then") ++ vs (shnex "else")
  | some .distinctE => vs (shnex "distinct")
  | some .intersectionE => (vs (shnex "intersection")).flatMap (members G)
  | some .concatE => (vs (shnex "concat")).flatMap (members G)
  | some .removeE => vs (shnex "remove") ++ vs (shnex "nodes")
  | some .filterShapeE | some .limitE | some .offsetE => vs (shnex "nodes")
  | some .orderByE => vs (shnex "orderBy") ++ vs (shnex "nodes")
  | some .flatMapE => vs (shnex "flatMap") ++ vs (shnex "nodes")
  | some .findFirstE | some .matchAllE => vs (shnex "nodes")
  | some .countE => vs (shnex "count")
  | some .minE => vs (shnex "min")
  | some .maxE => vs (shnex "max")
  | some .sumE => vs (shnex "sum")
  | some .instancesOfE => vs (shnex "instancesOf")
  | some .conformsToShapeE | some .sparqlFnE | some .customListE =>
    match listCall G e with | some (_, args) => args | none => []
  | _ => []

/-- "well-formed node expression": the node and (fuel-bounded) all its sub-expressions follow
    the syntax rules of exactly one function. -/
def wfExprFuel (env : ExprEnv) : Nat → Term → Bool
  | 0, _ => false
  | k + 1, e => (classify env e).isSome && (subExprs env e).all (wfExprFuel env k)

def isWfExpr (env : ExprEnv) (e : Term) : Bool := wfExprFuel env (env.SG.length + 2) e

/-- Default fuel for expression evaluation: graph size plus two. -/
def evalExprD (env : ExprEnv) (fg : Graph) (fnode : Option Term) (sc : Scope) (e : Term) : Outcome (List Term) :=
  evalExpr env (env.SG.length + 2) fg fnode sc e

/-- Node Expressions 6.1 syntax: "The key parameters of all node expression functions
    (including the built-in ones from the shnex: namespace) must be disjoint."  (Checked for
    the custom functions of `SG` against each other and against the built-in key parameters.) -/
def keyParamsDisjoint (SG : Graph) : Bool :=
  let fs := customNamedFns SG
  fs.all (fun f => (keyParamsOf SG f).all (fun k =>
    !decide (k ∈ builtinKeyParams) && fs.all (fun g => f = g || !decide (k ∈ keyParamsOf SG g))))

/-- Node Expressions 6.1 syntax rule for custom named parameter functions: single body
    expression, parameters with exactly one IRI sh:path, at least one key parameter. -/
def customNamedFnOK (SG : Graph) (f : Term) : Bool :=
  (values SG f (sh "bodyExpression")).length = 1 &&
  (values SG f (sh "parameter")).all (fun d => match values SG d (sh "path") with
    | [p] => p.isIRI | _ => false) &&
  !(keyParamsOf SG f).isEmpty

/-- Node Expressions 6.2 syntax rule for custom list parameter functions: single body. -/
def customListFnOK (SG : Graph) (f : Term) : Bool := (values SG f (sh "bodyExpression")).length = 1

end Owl2Verify.SemWeb.Full.Shacl12
