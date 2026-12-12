import Owl2Verify.SemWeb.Full.ShaclAf.Targets

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Expressions

  SHACL Advanced Features (W3C WG Note 08 June 2017):
  * Sec. 5 SHACL functions: parameters and their order (5.2), sh:returnType (5.3),
    SPARQL-based functions and their execution (5.4);
  * Sec. 6 node expressions: the seven types (6.1-6.7) as a datatype, their syntax rules read
    off an RDF shapes graph (`parseNE`), the recursion rule, and the evaluation Eval;
  * Sec. 7 expression constraints (sh:ExpressionConstraintComponent).
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-! ## 5 SHACL functions -/

/-- 5.4 "SHACL instances of sh:SPARQLFunction that are IRIs in a shapes graph are called
    SPARQL-based functions." -/
def isSparqlFunction (SG : Graph) (f : Term) : Bool := f.isIRI && isShaclInstance SG f (sh "SPARQLFunction")

/-- 5.2 "The parameters of a SHACL function are declared using the property sh:parameter." -/
def functionParams (SG : Graph) (f : Term) : List Term := parameterDecls SG f

/-- 5.2 "This corresponds closely to the parameter declarations of SPARQL-based constraint
    components, and the same syntax rules apply."  The SHACL 6.2.1 rules for one declaration:
    exactly one value for sh:path, an IRI; at most one value for sh:optional, an xsd:boolean
    literal. -/
def paramDeclOk (SG : Graph) (d : Term) : Bool :=
  (match values SG d (sh "path") with | [p] => p.isIRI | _ => false) &&
  (let os := values SG d (sh "optional"); os.length ≤ 1 && os.all isBoolLit)

/-- Numeric value of sh:order at a node, "using 0 as default value if unspecified".  A value
    that is not numeric is also read as 0 (such a node violates rule-order-datatype). -/
def orderOf (C : ShaclCore) (G : Graph) (x : Term) : Dec :=
  match (values G x (sh "order")).head? with
  | some v => (numValue C v).getD (Dec.ofInt 0)
  | none => Dec.ofInt 0

/-- Local name of the sh:path of a parameter declaration ("" when there is none). -/
def paramLocalName (SG : Graph) (d : Term) : String := (parameterName SG d).getD ""

/-- 5.2 "The ordering of function parameters is determined as follows: If any of the
    parameters have a value for sh:order then all of them are ordered in ascending order by the
    parameters' numeric values of sh:order, using 0 as default value if unspecified.  If none
    of the parameters have a value for sh:order then all of them are ordered in ascending order
    of the local names of their declared sh:path values."  Ties keep the order in which the
    declarations are listed (the text leaves ties open, Observation 7). -/
def orderedParams (C : ShaclCore) (SG : Graph) (f : Term) : List Term :=
  let ds := functionParams SG f
  if ds.any (fun d => !(values SG d (sh "order")).isEmpty) then
    stableSort (fun a b => (orderOf C SG a).le (orderOf C SG b)) ds
  else
    stableSort (fun a b => strLe (paramLocalName SG a) (paramLocalName SG b)) ds

/-- 5.3 returnType-maxCount "A function has at most one value for sh:returnType." and
    returnType-nodeKind "The values of sh:returnType are IRIs." -/
def returnTypeMaxCountOk (SG : Graph) (f : Term) : Bool := (values SG f (sh "returnType")).length ≤ 1
def returnTypeNodeKindOk (SG : Graph) : Bool := (allValuesOf SG (sh "returnType")).all Term.isIRI

/-- 5.4 the query of a SPARQL-based function: `some (true, q)` for sh:ask, `some (false, q)`
    for sh:select; `none` unless there is exactly one value for either property. -/
def functionQuery (SG : Graph) (f : Term) : Option (Bool × String) :=
  match values SG f (sh "ask"), values SG f (sh "select") with
  | [a], [] => (stringValue a).map (fun q => (true, withPrefixes SG f q))
  | [], [s] => (stringValue s).map (fun q => (false, withPrefixes SG f q))
  | _, _ => none

/-- 5.4 syntax rule SPARQLFunction-query: "SPARQL-based functions have exactly one value for
    either sh:ask or sh:select.  The values of these properties are strings that can be parsed
    into SPARQL queries of type ASK (for sh:ask) or SELECT (for sh:select) using the
    SHACL-SPARQL prefix declaration mechanism.  SELECT queries return exactly one result
    variable and do not use the SELECT * syntax." -/
def sparqlFunctionQueryOk (E : SparqlEngine) (SG : Graph) (f : Term) : Bool :=
  match functionQuery SG f with
  | some (true, q) => (E.ask [] [] q).isSome
  | some (false, q) =>
    !E.selectStar q && (match E.select [] [] q with
      | some (vs, _) => vs.length = 1
      | none => false)
  | none => false

/-- 5.2 "If a function gets invoked without all its mandatory parameters then it returns no
    result node".  `args` follows the parameter order; `none` = no argument. -/
def mandatoryPresent (SG : Graph) (ds : List Term) (args : List (Option Term)) : Bool :=
  (ds.zipIdx).all (fun (d, i) => declOptional SG d || (args.getD i none).isSome)

/-- 5.4 pre-binding: "the SPARQL processor needs to pre-bind variables based on the provided
    arguments of the function call ... the value for the parameter declared as ex:op1 is
    pre-bound to the SPARQL variable $op1". -/
def functionPrebinding (SG : Graph) (ds : List Term) (args : List (Option Term)) : Solution :=
  (ds.zipIdx).filterMap (fun (d, i) =>
    match parameterName SG d, args.getD i none with
    | some n, some a => some (n, a)
    | _, _ => none)

/-- 5.4 "For ASK queries, the function's return value is the result of the ASK query
    execution, i.e. true or false.  For SELECT queries, the function's return value is the
    binding of the (single) result variable of the first solution in the result set. ... If
    the result variable is unbound, then the function generates a SPARQL error."
    `none` = no result node (SPARQL error). -/
def callSparqlFunction (P : Params) (SG DG : Graph) (f : Term) (args : List (Option Term)) : Option Term :=
  let ds := orderedParams P.core SG f
  if !mandatoryPresent SG ds args then none else
  let μ := functionPrebinding SG ds args
  match functionQuery SG f with
  | some (true, q) => (P.sparql.ask DG μ q).map (fun b => if b then trueT else falseT)
  | some (false, q) =>
    match P.sparql.select DG μ q with
    | some ([v], sol :: _) => sol.get v
    | _ => none
  | none => none

/-- 5 "The same function IRI can potentially be executed on a multitude of platforms, if it
    declares execution instructions for these platforms."  A call of SHACL function f: the
    SPARQL-based execution if f is a SPARQL-based function, else the extension hook (e.g.
    SHACL-JS); `none` = no result node. -/
def callFunction (P : Params) (SG DG : Graph) (f : Term) (args : List (Option Term)) : Option Term :=
  if isSparqlFunction SG f then callSparqlFunction P SG DG f args
  else (P.ext.function SG DG f args).getD none

/-! ## 6 Node expressions -/

/-- 6 "Each node expression has one of the following types": focus node (6.1), constant term
    (6.2), filter shape (6.3), function (6.4), path (6.5), intersection (6.6), union (6.7).
    A path expression keeps its sh:path node and the SPARQL path it maps to. -/
inductive NodeExpr where
  | focus
  | const (t : Term)
  | filterShape (shape : Term) (nodes : NodeExpr)
  | function (f : Term) (args : List NodeExpr)
  | path (pathNode : Term) (p : SPath) (nodes : Option NodeExpr)
  | intersection (l : List NodeExpr)
  | union (l : List NodeExpr)
deriving Repr

/-- Fuel for node-expression parsing: number of terms of the shapes graph plus two (each
    nested blank node is new on the current branch, else the recursion rule rejects it). -/
def neFuel (SG : Graph) : Nat := (allTerms SG).length + 2

/-- Exactly one element of the list is `some`. -/
def theOnly {α : Type} : List (Option α) → Option α
  | xs => match xs.filterMap id with
    | [a] => some a
    | _ => none

/-- The syntax rules of 6.1-6.7 read off the shapes graph.  `parseNE C SG fuel stk n` is
    `some e` iff n is a well-formed node expression of type e.  `stk` holds the blank nodes
    on the current branch: 6 node-expressions-recursion "A node expression cannot recursively
    have itself as a 'nested' node expression, e.g. as value of sh:nodes."
    * 6.1 "The IRI sh:this is the (only) node declaring a focus node expression."
    * 6.2 "Any literal or IRI except sh:this declares a constant term expression."
    * 6.3 FilterShapeExpression: "a blank node with exactly one value for sh:filterShape
      (which is a well-formed shape) and exactly one value for sh:nodes (which is a
      well-formed node expression)."
    * 6.5 PathExpression: "a blank node with exactly one value of the property sh:path (which
      are well-formed property paths) and at most one value for sh:nodes (which is a
      well-formed node expression)."
    * 6.6 intersection / 6.7 union: "a blank node with exactly one value for the property
      sh:intersection (sh:union) which is a well-formed SHACL list with at least two members
      (which are well-formed node expressions)."
    * 6.4 FunctionExpression: "a blank node that does not fulfill any of the syntax rules of
      the other node expression types and which is the subject of exactly one triple T where
      the object is a well-formed SHACL list, and each member of that list is a well-formed
      node expression."
    A blank node fulfilling more than one of 6.3/6.5/6.6/6.7 is rejected (Observation 9);
    "subject of exactly one triple T" is read as: exactly one triple in all (Observation 8). -/
def parseNE (C : ShaclCore) (SG : Graph) : Nat → List Term → Term → Option NodeExpr
  | 0, _, _ => none
  | f + 1, stk, n =>
    if n = sh "this" then some .focus
    else if n.isIRI || n.isLiteral then some (.const n)
    else if decide (n ∈ stk) then none
    else
      let sub := parseNE C SG f (n :: stk)
      let listOf (l : Term) : Option (List NodeExpr) :=
        match listMembers SG l with
        | some ms => if ms.length ≥ 2 then mapAll sub ms else none
        | none => none
      let filt : Option NodeExpr :=
        match values SG n (sh "filterShape"), values SG n (sh "nodes") with
        | [s], [m] => if C.wfShape SG s then (sub m).map (.filterShape s) else none
        | _, _ => none
      let pathE : Option NodeExpr :=
        match values SG n (sh "path"), values SG n (sh "nodes") with
        | [p], [] => (pathOf SG p).map (fun sp => .path p sp none)
        | [p], [m] =>
          match pathOf SG p, sub m with
          | some sp, some e => some (.path p sp (some e))
          | _, _ => none
        | _, _ => none
      let inter : Option NodeExpr :=
        match values SG n (sh "intersection") with
        | [l] => (listOf l).map .intersection
        | _ => none
      let uni : Option NodeExpr :=
        match values SG n (sh "union") with
        | [l] => (listOf l).map .union
        | _ => none
      let others := [filt, pathE, inter, uni]
      if others.any Option.isSome then theOnly others
      else
        match triplesFrom SG n with
        | [t] =>
          match listMembers SG t.o with
          | some ms => (mapAll sub ms).map (.function t.p)
          | none => none
        | _ => none

/-- Well-formed node expression n in shapes graph SG, as a datatype value. -/
def nodeExprOf (C : ShaclCore) (SG : Graph) (n : Term) : Option NodeExpr := parseNE C SG (neFuel SG) [] n

/-- Is n a well-formed node expression? -/
def isNodeExpr (C : ShaclCore) (SG : Graph) (n : Term) : Bool := (nodeExprOf C SG n).isSome

/-- All combinations, one element per position (cartesian product). -/
def combinations {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap (fun x => (combinations rest).map (x :: ·))

/-- 6.4 the argument choices of one position: "If one of the node expressions produces the
    empty set and the corresponding function parameter is non-optional, then the result is
    the empty set."  An empty set at an optional position gives the single choice
    "no argument".  `none` = the whole result is empty.  A position beyond the declared
    parameters counts as non-optional. -/
def argChoices (SG : Graph) (ds : List Term) : List (List Term) → Option (List (List (Option Term)))
  | sets =>
    mapAll (fun (s, i) =>
      if s.isEmpty then
        (match ds[i]? with
         | some d => if declOptional SG d then some [none] else none
         | none => none)
      else some (s.map some)) sets.zipIdx

mutual
/-- 6 "Eval($expr, $this) where the first argument $expr is the given expression, $this is
    the current focus node and which produces a set of RDF nodes."
    * 6.1 "Eval(sh:this, $this) produces the set { $this }."
    * 6.2 "Eval($expr, $this) produces the set { $expr }."
    * 6.3 "Eval($expr, $this) produces the set of nodes for each node n produced by evaluating
      N where n conforms to S."
    * 6.4 "Eval($expr, $this) produces the set of nodes returned by evaluating the SHACL
      function specified as predicate of the triple T ... The arguments of the function
      call(s) are based on the results of the node expressions listed in the object list of T
      so that the first list member is used for the first argument, etc.  This is done for all
      combinations of nodes produced by the node expression."
    * 6.5 "Eval($expr, $this) produces the set of values of all nodes produced by N for the
      property path P" (N "defaulting to the focus node expression if absent").
    * 6.6 "the set of nodes that are in all of the result sets produced by the members of L."
    * 6.7 "the set of nodes that are in any of the result sets produced by all of the members
      of L."
    Shapes, functions and paths come from the shapes graph SG; values and conformance are
    taken in the data graph DG. -/
def eval (P : Params) (SG DG : Graph) (this : Term) : NodeExpr → List Term
  | .focus => [this]
  | .const t => [t]
  | .filterShape s n => (eval P SG DG this n).filter (fun x => P.core.conforms SG DG x s)
  | .function f args =>
    let ds := orderedParams P.core SG f
    match argChoices SG ds (evalList P SG DG this args) with
    | none => []
    | some cs => dedup ((combinations cs).filterMap (callFunction P SG DG f))
  | .path _ p none => pathValues DG p this
  | .path _ p (some n) => dedup ((eval P SG DG this n).flatMap (pathValues DG p))
  | .intersection l =>
    match evalList P SG DG this l with
    | [] => []
    | r :: rs => dedup (r.filter (fun x => rs.all (fun s => decide (x ∈ s))))
  | .union l => dedup (evalList P SG DG this l).flatten
/-- Eval over a list of node expressions. -/
def evalList (P : Params) (SG DG : Graph) (this : Term) : List NodeExpr → List (List Term)
  | [] => []
  | e :: es => eval P SG DG this e :: evalList P SG DG this es
end

/-- Eval of the node expression at shapes-graph node n (empty set if n is not well-formed). -/
def evalNode (P : Params) (SG DG : Graph) (this n : Term) : List Term :=
  match nodeExprOf P.core SG n with
  | some e => eval P SG DG this e
  | none => []

/-! ## 7 Expression constraints -/

/-- 7 "Constraint Component IRI: sh:ExpressionConstraintComponent", parameter sh:expression. -/
def expressionComponent : Term := sh "ExpressionConstraintComponent"

/-- 7 syntax rule expression-scope: "The values of sh:expression at a shape must be
    well-formed node expressions." -/
def expressionScopeOk (C : ShaclCore) (SG : Graph) : Bool :=
  (allValuesOf SG (sh "expression")).all (isNodeExpr C SG)

/-- Set equality with { true }. -/
def isOnlyTrue (r : List Term) : Bool := setEq r [trueT]

/-- 7 TEXTUAL DEFINITION "For each value node v where Eval(v, $expression) returns a node set
    that is not equal to { true } there is a validation result that has v as its sh:value and
    $expression as its sh:sourceConstraint.  If the $expression has values for sh:message in
    the shapes graph then these values become the (only) values for sh:resultMessage in the
    validation result."  The arguments of Eval are read in the order of its definition in 6,
    Eval($expression, v) (Observation 1).  Focus node, shape and severity are those of the
    shape being validated (SHACL 3.6.2); without sh:message at the expression the messages
    are left to SHACL Core (empty here).  `none` = the expression is ill-formed. -/
def expressionResults (P : Params) (SG DG : Graph) (shape focus : Term) (valueNodes : List Term)
    (expr : Term) : Option (List Result) :=
  match nodeExprOf P.core SG expr with
  | none => none
  | some e =>
    some ((valueNodes.filter (fun v => !isOnlyTrue (eval P SG DG v e))).map (fun v =>
      { focusNode := focus, value := some v, sourceShape := shape,
        sourceConstraint := some expr, sourceConstraintComponent := expressionComponent,
        severity := ((values SG shape (sh "severity")).head?).getD (sh "Violation"),
        messages := values SG expr (sh "message") }))

end Owl2Verify.SemWeb.Full.ShaclAf
