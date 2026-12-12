import Owl2Verify.SemWeb.Full.Shacl12.Validate

/-!
  Owl2Verify.SemWeb.Full.Shacl12.Sparql

  SHACL 1.2 SPARQL-Related Features (WD 19 November 2026), the parts not already in
  NodeExpr.lean (select / SPARQL expr expressions) and Validate.lean (validators of
  sh:SPARQLConstraintComponent and of SPARQL-based constraint components, result mapping,
  result annotations):
  * Appendix A pre-binding: the restrictions (changed in 1.2: VALUES only when it mentions a
    pre-bound variable, sub-SELECT allowed, SERVICE conditionally permitted), the Values
    Insertion function Replace(X, μ) on a small SPARQL algebra, and the pre-bound variables;
  * 7.3 evaluation of custom SPARQL functions declared as custom list parameter functions, and
    the registration rules;
  * the parameter-name rules of 4.2.1 (used by WellFormed.lean).
  SPARQL parsing and evaluation are parameters (an abstract query summary and the engines of
  `Params`).
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-! ## Appendix A Pre-binding of variables -/

/-- What the pre-binding restrictions need to know about a parsed SPARQL query (parameter:
    SPARQL 1.2 parsing). -/
structure QueryInfo where
  hasMinus : Bool
  valuesVars : List String     -- variables mentioned in VALUES clauses
  asVars : List String         -- variables bound with the form `AS ?var`
  hasService : Bool
deriving DecidableEq, Repr

/-- Appendix A "the term potentially pre-bound variables includes the variables this, value
    (for ASK queries), any variables that represent the parameters of the constraint component
    that uses the query, and the variables that represent the scope variables of SPARQL-based
    node expressions (such as arg0)." -/
def potentiallyPrebound (isAsk : Bool) (paramNames scopeNames : List String) : List String :=
  "this" :: (if isAsk then ["value"] else []) ++ paramNames ++ scopeNames

/-- Appendix A restrictions: "SPARQL queries MUST not contain a MINUS clause"; "MUST not contain
    a VALUES clause that mentions any potentially pre-bound variable"; "MUST not use the syntax
    form AS ?var for any potentially pre-bound variable"; SERVICE: "Implementations that do not
    permit SERVICE MUST report a failure".  `true` = no failure required. -/
def prebindingOK (permitService : Bool) (pb : List String) (q : QueryInfo) : Bool :=
  !q.hasMinus && !q.valuesVars.any (fun v => decide (v ∈ pb)) &&
  !q.asVars.any (fun v => decide (v ∈ pb)) && (permitService || !q.hasService)

/-- A small SPARQL algebra, enough to state Values Insertion (the leaves Replace acts on are
    basic graph patterns, property path expressions and Graph(Var, pattern)). -/
inductive Alg where
  | bgp (id : Nat)
  | path (id : Nat)
  | graphVar (v : String) (p : Alg)
  | graphIri (g : Term) (p : Alg)
  | join (a b : Alg)
  | leftJoin (a b : Alg)
  | union (a b : Alg)
  | filter (e : Nat) (a : Alg)
  | extend (a : Alg) (v : String) (e : Nat)
  | minus (a b : Alg)
  | table (rows : List Solution)
deriving Repr

/-- Appendix A "Table(μ) = { μ }". -/
def tableOf (μ : Solution) : Alg := .table [μ]

/-- Appendix A "Define the Values Insertion function Replace(X, μ) to replace each occurrence Y
    of a Basic Graph Pattern, Property Path Expression, Graph(Var, pattern) in X with join(Y,
    Table(μ))."  (A Graph(Var, pattern) occurrence is replaced as a whole.) -/
def replaceAlg (μ : Solution) : Alg → Alg
  | .bgp i => .join (.bgp i) (tableOf μ)
  | .path i => .join (.path i) (tableOf μ)
  | .graphVar v p => .join (.graphVar v p) (tableOf μ)
  | .graphIri g p => .graphIri g (replaceAlg μ p)
  | .join a b => .join (replaceAlg μ a) (replaceAlg μ b)
  | .leftJoin a b => .leftJoin (replaceAlg μ a) (replaceAlg μ b)
  | .union a b => .union (replaceAlg μ a) (replaceAlg μ b)
  | .filter e a => .filter e (replaceAlg μ a)
  | .extend a v e => .extend (replaceAlg μ a) v e
  | .minus a b => .minus (replaceAlg μ a) (replaceAlg μ b)
  | .table r => .table r

/-- Appendix A "The evaluation of the SPARQL Query Q = (E, DS, QF) with pre-bound variables μ
    is defined as the evaluation of SPARQL query Q' = (Replace(E, μ), DS, QF)."  `evalQ` is the
    SPARQL 1.2 evaluation (parameter). -/
def evalPrebound {DS QF R : Type} (evalQ : Alg → DS → QF → R) (E : Alg) (ds : DS) (qf : QF) (μ : Solution) : R :=
  evalQ (replaceAlg μ E) ds qf

/-- Number of BGP / path / Graph(Var) leaves (each gets one join with Table(μ)). -/
def Alg.leaves : Alg → Nat
  | .bgp _ | .path _ | .graphVar _ _ => 1
  | .graphIri _ p => p.leaves
  | .join a b | .leftJoin a b | .union a b | .minus a b => a.leaves + b.leaves
  | .filter _ a | .extend a _ _ => a.leaves
  | .table _ => 0

/-- Number of Table(μ) nodes. -/
def Alg.tables (μ : Solution) : Alg → Nat
  | .table r => if r = [μ] then 1 else 0
  | .graphVar _ p | .graphIri _ p => p.tables μ
  | .join a b | .leftJoin a b | .union a b | .minus a b => a.tables μ + b.tables μ
  | .filter _ a | .extend a _ _ => a.tables μ
  | _ => 0

/-! ## 4.2.1 parameter names -/

/-- 4.2.1 "Parameter names must not be one of the following: this, path, PATH, value, message,
    failure." -/
def reservedParamNames : List String := ["this", "path", "PATH", "value", "message", "failure"]

/-- 4.2.1 "The parameter name of a parameter declaration is defined as the local name of the
    value of sh:path." -/
def paramName (SG : Graph) (d : Term) : Option String :=
  match values SG d (sh "path") with
  | [.iri u] => localName u
  | _ => none

/-- 4.2.1 syntax rules on the parameter declarations of a component: every parameter name is
    a valid VARNAME, not reserved, unique; sh:optional boolean and at most one; "Every
    constraint component has at least one non-optional parameter." -/
def componentParamsOK (SG : Graph) (c : Term) : Bool :=
  let decls := values SG c (sh "parameter")
  let names := decls.map (paramName SG)
  decls.all (fun d => (values SG d (sh "path")).length = 1 &&
    (match values SG d (sh "path") with | [p] => p.isIRI | _ => false) &&
    (values SG d (sh "optional")).length ≤ 1 &&
    (values SG d (sh "optional")).all isBoolLit) &&
  names.all (fun n => match n with
    | some x => isVarname x && !decide (x ∈ reservedParamNames)
    | none => false) &&
  (dedup names).length = names.length &&
  decls.any (fun d => !decide (trueT ∈ values SG d (sh "optional")))

/-! ## 7.3 Custom SPARQL functions based on node expressions -/

/-- 7.3 "Let f be the iri of a SPARQL function call and args be the list of Expression
    arguments. ... Evaluate each SPARQL expression from args ... Where the evaluation has caused
    an error, the result of the SPARQL function call is also an error, unless the corresponding
    sh:parameter for the argument has sh:optional true. In that case, the argument will be
    unbound in the scope. ... an argument that evaluates to a blank node leads to an evaluation
    failure and thus an error.  Let rs be the output nodes of evalExpr(function, focusGraph, f,
    scope) ... If the list of output nodes rs has exactly one member, then return that node.
    Otherwise, or if the evaluation produces an evaluation failure, the result of the SPARQL
    function call is an error."
    Modelling choice (Observation 6): "evalExpr(function, ...)" is read as the evaluation of
    the function's sh:bodyExpression (the IRI `function` itself would evaluate to ( f )).
    `args` are the already-evaluated SPARQL argument values (`none` = SPARQL error).  The
    optional flags come from the parameter declarations with sh:path shnex:argN. -/
def evalCustomSparqlFunction (env : ExprEnv) (fg : Graph) (f : Term) (args : List (Option Term)) : Option Term :=
  let G := env.SG
  let optionalAt := fun (i : Nat) => (values G f (sh "parameter")).any (fun d =>
    decide (shnex ("arg" ++ toString i) ∈ values G d (sh "path")) && decide (trueT ∈ values G d (sh "optional")))
  let scopeOpt : Option Scope := ((List.range args.length).zip args).foldr (fun ia acc =>
    acc.bind (fun sc => match ia.2 with
      | some t => if t.isBlank then none else some ((intLit ia.1, t) :: sc)
      | none => if optionalAt ia.1 then some sc else none)) (some [])
  match scopeOpt, oneVal G f (sh "bodyExpression") with
  | some sc, some body =>
    match evalExprD env fg (some f) sc body with
    | .ok [r] => some r
    | _ => none
  | _, _ => none

/-- 7.3 registration: "SPARQL engines SHOULD register a function for any SHACL instance of
    sh:ListParameterExpressionFunction from any provided shapes graph. If a function with the
    same IRI is already registered as a built-in or other non-custom function, SPARQL engines
    MUST ignore the attempt to redefine it. If the registered function is itself a custom SPARQL
    function ... the new declaration replaces it."  A registry maps IRIs to `true` (custom,
    with its shapes graph) or `false` (built-in). -/
def registerFunctions (registry : List (Term × Option Graph)) (SG : Graph) : List (Term × Option Graph) :=
  let fs := (nodes SG).filter (fun f => f.isIRI && isShaclInstance SG f (sh "ListParameterExpressionFunction"))
  fs.foldl (fun reg f =>
    match reg.find? (·.1 = f) with
    | some (_, none) => reg                                  -- built-in: ignore
    | some (_, some _) => (f, some SG) :: reg.filter (·.1 ≠ f) -- custom: replace
    | none => (f, some SG) :: reg) registry

end Owl2Verify.SemWeb.Full.Shacl12
