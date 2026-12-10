import Owl2Verify.SemWeb.Full.ShaclFull.Shapes

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Validate

  SHACL 2017, Sec. 3.4 (validation, failures), 3.5 (conformance checking), 3.6.2
  (validation results and their properties), 3.7 (value nodes), Sec. 4 (the validator of
  every Core constraint component, as in Appendix D), Sec. 5.3 (validator of
  sh:SPARQLConstraintComponent, pre-bound variables, mapping of solution bindings to result
  properties) and Sec. 6.3 (validators of SPARQL-based constraint components).

  Validation is a total function.  Validation and conformance checking refer to each other
  (sh:not, sh:and, sh:or, sh:xone, sh:node, sh:property, sh:qualified*); the mutual unfolding
  carries a fuel counter and running out of fuel is a FAILURE, which 3.4.1 allows ("a
  particular SHACL processor might allow recursive shapes but report a failure if it detects
  a loop ... Failures can also be reported due to resource exhaustion").  The top-level
  validator (Report.lean) uses as fuel the number of shapes plus two.

  Failures are `Except.error`; the string only says why (3.4.1: "Failures are signalled
  through implementation-specific channels").
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

/-! ## Parameters of the translation -/

/-- SPARQL 1.1 Sec. 17.1 operand data types: xsd:integer, xsd:decimal, xsd:float, xsd:double,
    xsd:string, xsd:boolean, xsd:dateTime and the types derived from xsd:integer.  This is
    the default reading of "the datatypes supported by SPARQL 1.1" (4.1.2). -/
def sparql11Datatypes : List String :=
  [xsd "decimal", xsd "float", xsd "double", xsd "string", xsd "boolean", xsd "dateTime"] ++
  integerTypes.map (·.1)

/-- Everything the document delegates to other specifications, as parameters.
    * `sparqlOn`: SHACL-SPARQL processor (true) or SHACL Core processor (false), 1.3.
    * `supportedDatatypes`, `illTypedExt`: 4.1.2 "for the datatypes supported by SPARQL 1.1,
      is not an ill-typed literal"; well-typedness of xsd:string, xsd:boolean and the integer
      types is computed here, of every other datatype by `illTypedExt`.
    * `ltExt`, `leExt`: SPARQL 1.1 `<` and `<=` (Sec. 17.3 operator mapping) for operand
      types other than integer and string literals; `none` = SPARQL error.
    * `regex`, `validRegex`: SPARQL 1.1 REGEX (XPath fn:matches) with optional flags, and
      "valid pattern arguments for the SPARQL REGEX function" (4.4.3).
    * `engine`: SPARQL 1.1 parsing and evaluation (Sparql.lean).
    * `shapesGraphName`: `some g` iff the processor supports the optional pre-bound
      variables shapesGraph and currentShape (5.3.1); g names the shapes graph in the
      dataset.
    * `entailment`: 1.5 entailment regimes the processor supports, as a closure operation
      on the data graph (`none` = not supported).
    * `failOnRecursion`: 3.4.3 leaves validation with recursive shapes to implementations;
      `true` = "produce a failure when they detect recursion". -/
structure Params where
  sparqlOn : Bool := false
  supportedDatatypes : List String := sparql11Datatypes
  illTypedExt : Literal → Bool := fun _ => false
  ltExt : Literal → Literal → Option Bool := fun _ _ => none
  leExt : Literal → Literal → Option Bool := fun _ _ => none
  regex : String → String → Option String → Bool := fun _ _ _ => false
  validRegex : String → Bool := fun _ => true
  engine : SparqlEngine := { parse := fun _ => none, eval := fun _ _ => [] }
  shapesGraphName : Option Term := none
  entailment : Term → Option (Graph → Graph) := fun _ => none
  failOnRecursion : Bool := true

/-! ## 4.1.2 Datatype matching, SPARQL comparison -/

/-- Ill-typed literals: integer family by lexical form and value range, xsd:boolean by
    lexical space {true, false, 1, 0}, xsd:string never; other datatypes by the parameter. -/
def illTyped (P : Params) (l : Literal) : Bool :=
  if isIntegerType l.dt then (intValue l).isNone
  else if l.dt = xsd "boolean" then !(decide (l.lex ∈ ["true", "false", "1", "0"]))
  else if l.dt = xsd "string" then false
  else P.illTypedExt l

/-- 4.1.2 "The datatype of a literal is determined following the datatype function of SPARQL
    1.1.  A literal matches a datatype if the literal's datatype has the same IRI and, for the
    datatypes supported by SPARQL 1.1, is not an ill-typed literal." -/
def datatypeMatches (P : Params) (l : Literal) (D : String) : Bool :=
  decide (l.dt = D) && (if decide (D ∈ P.supportedDatatypes) then !illTyped P l else true)

/-- Code point order on character lists (fn:compare with the code point collation). -/
def charsLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if a.toNat = b.toNat then charsLt as bs else false

/-- SPARQL 1.1 `a < b` (`none` = error): numeric comparison of integer-family literals,
    code point comparison of string literals, other operand types by the parameter. -/
def sparqlLt (P : Params) : Term → Term → Option Bool
  | .lit x, .lit y =>
    if isIntegerType x.dt && isIntegerType y.dt then
      match intValue x, intValue y with
      | some i, some j => some (decide (i < j))
      | _, _ => none
    else if isStringLit x && isStringLit y then some (charsLt x.lex.toList y.lex.toList)
    else P.ltExt x y
  | _, _ => none

/-- SPARQL 1.1 `a <= b`. -/
def sparqlLe (P : Params) : Term → Term → Option Bool
  | .lit x, .lit y =>
    if isIntegerType x.dt && isIntegerType y.dt then
      match intValue x, intValue y with
      | some i, some j => some (decide (i ≤ j))
      | _, _ => none
    else if isStringLit x && isStringLit y then
      some (charsLt x.lex.toList y.lex.toList || decide (x.lex = y.lex))
    else P.leExt x y
  | _, _ => none

/-- 4.1.3 "Any IRI matches only sh:IRI, sh:BlankNodeOrIRI and sh:IRIOrLiteral.  Any blank node
    matches only sh:BlankNode, sh:BlankNodeOrIRI and sh:BlankNodeOrLiteral.  Any literal
    matches only sh:Literal, sh:BlankNodeOrLiteral and sh:IRIOrLiteral." -/
def nodeKindMatches (v k : Term) : Bool :=
  match v with
  | .iri _ => decide (k ∈ [sh "IRI", sh "BlankNodeOrIRI", sh "IRIOrLiteral"])
  | .bnode _ => decide (k ∈ [sh "BlankNode", sh "BlankNodeOrIRI", sh "BlankNodeOrLiteral"])
  | .lit _ => decide (k ∈ [sh "Literal", sh "BlankNodeOrLiteral", sh "IRIOrLiteral"])

/-- 4.1.3 "the following six instances of the class sh:NodeKind". -/
def nodeKinds : List Term :=
  [sh "BlankNode", sh "IRI", sh "Literal", sh "BlankNodeOrIRI", sh "BlankNodeOrLiteral", sh "IRIOrLiteral"]

/-! ## 3.6.2 Validation results -/

/-- 3.6.2 a validation result (an instance of sh:ValidationResult) with its properties:
    sh:focusNode (3.6.2.1, exactly one), sh:resultPath (3.6.2.2, optional), sh:value
    (3.6.2.3, at most one), sh:sourceShape (3.6.2.4), sh:sourceConstraintComponent (3.6.2.5,
    exactly one), sh:detail (3.6.2.6, "may"; this processor produces none),
    sh:resultMessage (3.6.2.7), sh:resultSeverity (3.6.2.8, exactly one) and
    sh:sourceConstraint (5.3.2, for SPARQL-based constraints). -/
structure ValidationResult where
  focusNode : Term
  resultPath : Option Term := none
  value : Option Term := none
  sourceShape : Term
  sourceConstraintComponent : Term
  resultSeverity : Term
  resultMessage : List Term := []
  sourceConstraint : Option Term := none
deriving DecidableEq, Repr

abbrev Outcome (α : Type) := Except String α

/-- Concatenating map in the failure monad; every element is processed (no short cut), so a
    failure anywhere is reported. -/
def concatMapE {α β : Type} (f : α → Outcome (List β)) : List α → Outcome (List β)
  | [] => pure []
  | x :: xs => do
    let a ← f x
    let b ← concatMapE f xs
    pure (a ++ b)

/-- Map in the failure monad. -/
def mapE {α β : Type} (f : α → Outcome β) : List α → Outcome (List β)
  | [] => pure []
  | x :: xs => do
    let a ← f x
    let b ← mapE f xs
    pure (a :: b)

/-- What a validator knows about the current validation of a focus node against a shape. -/
structure Ctx where
  focus : Term
  shape : Term
  path : Option Term
  propertyShape : Bool
  severity : Term
  messages : List Term

/-- A result of the shape in context: 3.6.2.1 focus node, 3.7 "the value of sh:resultPath of
    each validation result is a SHACL property path that represents an equivalent path to the
    one provided in the shape" (the sh:path node itself), 3.6.2.4 source shape, 3.6.2.8
    severity, 2.1.5 messages. -/
def mkRes (ctx : Ctx) (comp : Term) (val : Option Term) : ValidationResult :=
  { focusNode := ctx.focus, resultPath := ctx.path, value := val, sourceShape := ctx.shape,
    sourceConstraintComponent := comp, resultSeverity := ctx.severity, resultMessage := ctx.messages }

/-! ## 5.3.2 message templates -/

/-- Read a variable name up to `}`. -/
def readName : List Char → List Char × List Char
  | [] => ([], [])
  | '}' :: rest => ([], '}' :: rest)
  | c :: rest => let r := readName rest; (c :: r.1, r.2)

/-- 5.3.2 "These message literals may include the names of any SELECT result variables via
    {?varName} or {$varName} ...  These {?varName} and {$varName} blocks SHOULD be replaced with
    suitable string representations of the values of said variables."  The string
    representation used is SPARQL `str` (blank nodes: the label). -/
def fillChars (σ : Solution) : Nat → List Char → List Char
  | 0, cs => cs
  | _ + 1, [] => []
  | f + 1, '{' :: m :: rest =>
    if m = '?' ∨ m = '$' then
      match readName rest with
      | (name, '}' :: after) =>
        match σ.get (String.ofList name) with
        | some t =>
          let s := match t with | .bnode b => b | _ => (strOf t).getD ""
          s.toList ++ fillChars σ f after
        | none => '{' :: m :: name ++ '}' :: fillChars σ f after
      | _ => '{' :: m :: fillChars σ f rest
    else '{' :: fillChars σ f (m :: rest)
  | f + 1, c :: rest => c :: fillChars σ f rest

def fillTemplate (σ : Solution) : Term → Term
  | .lit l => .lit { l with lex := String.ofList (fillChars σ (l.lex.length + 1) l.lex.toList) }
  | t => t

/-! ## Sec. 5 / 6: running SHACL-SPARQL queries -/

/-- The dataset of SHACL-SPARQL queries: the data graph as default graph; the shapes graph as
    named graph if the processor supports $shapesGraph. -/
def datasetOf (P : Params) (DG SG : Graph) : Dataset :=
  { dflt := DG, named := match P.shapesGraphName with | some g => [(g, SG)] | none => [] }

/-- 5.3.1 pre-bound variables: this, and if supported shapesGraph and currentShape. -/
def standardBindings (P : Params) (focus shape : Term) : Solution :=
  [("this", focus)] ++ (match P.shapesGraphName with
    | some g => [("shapesGraph", g), ("currentShape", shape)]
    | none => [])

/-- Prepare the query of a SPARQL-based constraint or validator `x` from its string `qs`:
    5.2.1 prefix handling ("If such a collection ... contains multiple namespaces for the same
    value of sh:prefix, then the shapes graph is ill-formed"; "The SHACL-SPARQL processor MUST
    produce a failure if the resulting query string cannot be parsed into a valid SPARQL 1.1
    query"), 5.2 PATH position, Appendix A restrictions ("MUST report a failure"), 5.3.1
    ("Processors that do not support the variable shapesGraph MUST report a failure if they
    encounter a query that references this variable"; same policy for currentShape). -/
def prepareQuery (P : Params) (SG : Graph) (x : Term) (qs : String) (prebound : List String) :
    Outcome Query :=
  if prefixConflict SG x then .error "ill-formed shapes graph: conflicting prefix declarations"
  else match P.engine.parse (withPrefixes SG x qs) with
    | none => .error "failure: query string cannot be parsed into a valid SPARQL 1.1 query"
    | some q =>
      if !pathPositionOK q then .error "ill-formed shapes graph: PATH outside predicate position"
      else if !(prebindingViolations q prebound).isEmpty then .error "failure: pre-binding restrictions violated"
      else if P.shapesGraphName.isNone && (q.mentions "shapesGraph" || q.mentions "currentShape") then
        .error "failure: query uses $shapesGraph/$currentShape, not supported"
      else pure q

/-- 5.3 / 6.3 "If the shape is a property shape, then prior to execution substitute the
    variable PATH ... with a valid SPARQL surface syntax string of the SHACL property path
    specified via sh:path at the property shape." -/
def substituteShapePath (SG : Graph) (ctx : Ctx) (q : Query) : Outcome Query :=
  if ctx.propertyShape then
    match ctx.path with
    | some p => match pathOf SG p with
      | some sp => pure (q.substPath sp)
      | none => .error "ill-formed shapes graph: sh:path is not a well-formed SHACL property path"
    | none => pure q
  else pure q

/-- The string value of a single literal value of property `p` at `x`. -/
def singleString (G : Graph) (x : Term) (p : String) : Option String :=
  match values G x (sh p) with
  | [.lit l] => some l.lex
  | _ => none

/-- 5.3.2 "Mapping of Solution Bindings to Result Properties ... The rules are meant to be
    executed from top to bottom, so that the first bound value will be used."
    sh:focusNode: the binding for this.  sh:resultPath: the binding for path, if that is an
    IRI; for results produced by a property shape, a path equivalent to its sh:path.
    sh:value: the binding for value; the value node (`valueNode`).  sh:resultMessage: the
    binding for message; the sh:message values of the constraint / validator / component
    (`msgs`), with {?var} templates filled.  sh:sourceConstraint: the value of sh:sparql.
    When none of these rules gives a message, the shape's own sh:message values (2.1.5) are
    used (Observation O7).  `extra` holds further bindings usable in message templates ("If
    the constraint is based on a SPARQL-based constraint component, then the component's
    parameter names can also be used"). -/
def solutionToResult (ctx : Ctx) (comp : Term) (srcConstraint : Option Term) (msgs : List Term)
    (valueNode : Option Term) (extra : Solution) (σ : Solution) : ValidationResult :=
  { focusNode := (σ.get "this").getD ctx.focus,
    resultPath := (match σ.get "path" with
      | some (.iri s) => some (.iri s)
      | _ => if ctx.propertyShape then ctx.path else none),
    value := match σ.get "value" with
      | some v => some v
      | none => valueNode,
    sourceShape := ctx.shape,
    sourceConstraintComponent := comp,
    resultSeverity := ctx.severity,
    resultMessage := (match σ.get "message" with
      | some m => [m]
      | none => if msgs.isEmpty then ctx.messages else msgs.map (fillTemplate (σ ++ extra))),
    sourceConstraint := srcConstraint }

/-- 5.3 "A failure MUST be produced if and only if one of the solutions has true as the
    binding for failure." -/
def failureSolution (sols : List Solution) : Bool := sols.any (fun σ => σ.get "failure" = some trueT)

/-- 5.3 TEXTUAL DEFINITION of the validator of sh:SPARQLConstraintComponent: "There are no
    validation results if the SPARQL-based constraint has true as a value for the property
    sh:deactivated.  Otherwise, execute the SPARQL query specified by the SPARQL-based
    constraint $sparql pre-binding the variables this and, if supported, shapesGraph and
    currentShape ...  If the shape is a property shape, then prior to execution substitute
    the variable PATH ...  There is one validation result for each solution that does not have
    true as the binding for the variable failure."
    "The value node" of 5.3.2 is taken to be the focus node for node shapes (3.7) and to be
    absent for property shapes (Observation O6). -/
def validateSparqlConstraint (P : Params) (DG SG : Graph) (ctx : Ctx) (c : Term) :
    Outcome (List ValidationResult) :=
  if isDeactivated SG c then pure [] else
  match singleString SG c "select" with
  | none => .error "ill-formed shapes graph: a SPARQL-based constraint has exactly one sh:select string"
  | some qs => do
    let q ← prepareQuery P SG c qs ["this", "shapesGraph", "currentShape"]
    let q ← substituteShapePath SG ctx q
    let sols := evalSelectPrebound P.engine (datasetOf P DG SG) q (standardBindings P ctx.focus ctx.shape)
    if failureSolution sols then .error "failure: a solution binds ?failure to true"
    else pure (sols.map (solutionToResult ctx (sh "SPARQLConstraintComponent") (some c)
      (values SG c (sh "message")) (if ctx.propertyShape then none else some ctx.focus) []))

/-- 6.3 Validation with SPARQL-based constraint components.  "As the first step, a validator
    MUST be selected based on the rules outlined in 6.2.3 Validators.  Then ...
    For ASK-based validators: For each value node v where the SPARQL ASK query returns false
    with v pre-bound to the variable value, create one solution consisting of the bindings
    ($this, focus node) and ($value, v).  Let QS be a list of these solutions.
    For SELECT-based validators: If the shape is a property shape, then prior to execution
    substitute the variable PATH ...  Let QS be the solutions produced by executing the SPARQL
    query.  The SPARQL query executions above MUST pre-bind the variables this and, if
    supported, shapesGraph and currentShape ...  In addition, each value of a parameter of the
    constraint component in the constraint MUST be pre-bound as a variable that has the
    parameter name as its name.  The production rules for the validation results are
    identical to those for SPARQL-based constraints, using the solutions QS."
    Messages (5.3.2): the validator's sh:message values, else the component's. -/
def validateSparqlComponent (P : Params) (DG SG : Graph) (ctx : Ctx) (vn : List Term) (c : Constraint) :
    Outcome (List ValidationResult) :=
  let comp := c.component.iri
  match selectValidator SG comp ctx.propertyShape with
  | none => pure []   -- "If no suitable validator can be found, a SHACL-SPARQL processor ignores the constraint."
  | some (val, isSelect) =>
    let paramBs : Solution := c.params.filterMap (fun pv => (paramVarName pv.1).map (fun n => (n, pv.2)))
    let names := paramBs.map (·.1)
    let base := standardBindings P ctx.focus ctx.shape ++ paramBs
    let msgs := let m := values SG val (sh "message"); if m.isEmpty then values SG comp (sh "message") else m
    let finish (qsols : List Solution) (vnode : Option Term) : Outcome (List ValidationResult) :=
      if failureSolution qsols then .error "failure: a solution binds ?failure to true"
      else pure (qsols.map (solutionToResult ctx comp none msgs vnode paramBs))
    if isSelect then
      match singleString SG val "select" with
      | none => .error "ill-formed shapes graph: SELECT-based validators have exactly one sh:select"
      | some qs => do
        let q ← prepareQuery P SG val qs (["this", "shapesGraph", "currentShape"] ++ names)
        let q ← substituteShapePath SG ctx q
        finish (evalSelectPrebound P.engine (datasetOf P DG SG) q base)
          (if ctx.propertyShape then none else some ctx.focus)
    else
      match singleString SG val "ask" with
      | none => .error "ill-formed shapes graph: ASK-based validators have exactly one sh:ask"
      | some qs => do
        let q ← prepareQuery P SG val qs (["this", "shapesGraph", "currentShape", "value"] ++ names)
        let qsols := (vn.filter (fun v =>
            !evalAskPrebound P.engine (datasetOf P DG SG) q (base ++ [("value", v)]))).map
          (fun v => [("this", ctx.focus), ("value", v)])
        finish qsols none

/-! ## Sec. 4 / Appendix D: the validators of the Core constraint components -/

/-- An integer parameter value, failure if the shapes graph is ill-formed there. -/
def intParam (c : Constraint) (p : String) : Outcome Int :=
  match c.get (sh p) with
  | some t => match termInt t with
    | some i => pure i
    | none => .error ("ill-formed shapes graph: sh:" ++ p ++ " is not an xsd:integer literal")
  | none => .error ("missing parameter sh:" ++ p)

/-- Members of a list-valued parameter, failure if it is not a SHACL list. -/
def listParam (SG : Graph) (c : Constraint) (p : String) : Outcome (List Term) :=
  match c.get (sh p) with
  | some l => match listMembers SG l with
    | some ms => pure ms
    | none => .error ("ill-formed shapes graph: value of sh:" ++ p ++ " is not a SHACL list")
  | none => .error ("missing parameter sh:" ++ p)

/-- Validation of a focus node against a constraint (3.4): "the validation results are
    defined by the validators of the constraint component C."  `vf v s` is the validation of
    focus node `v` against shape `s` one nesting level down; conformance checking (3.5) is
    "the set of results ... is empty and no failure has been reported". -/
def validateConstraint (P : Params) (DG SG : Graph) (vf : Term → Term → Outcome (List ValidationResult))
    (ctx : Ctx) (vn : List Term) (c : Constraint) : Outcome (List ValidationResult) :=
  let conf (v s : Term) : Outcome Bool := (vf v s).map List.isEmpty
  let comp := c.component.iri
  let res (val : Option Term) : ValidationResult := mkRes ctx comp val
  let perValue (bad : Term → Bool) : Outcome (List ValidationResult) :=
    pure ((vn.filter bad).map (fun v => res (some v)))
  let is (n : String) : Bool := decide (comp = sh (n ++ "ConstraintComponent"))
  let param (n : String) : Option Term := c.get (sh n)
  -- 4.1.1 "For each value node that is either a literal, or a non-literal that is not a SHACL
  -- instance of $class in the data graph, there is a validation result with the value node as
  -- sh:value."
  if is "Class" then
    match param "class" with
    | some cl => perValue (fun v => v.isLiteral || !isShaclInstance DG v cl)
    | none => pure []
  -- 4.1.2 "For each value node that is not a literal, or is a literal with a datatype that does
  -- not match $datatype, there is a validation result with the value node as sh:value."
  else if is "Datatype" then
    match param "datatype" with
    | some (.iri D) => perValue (fun v => match v with
        | .lit l => !datatypeMatches P l D
        | _ => true)
    | _ => .error "ill-formed shapes graph: sh:datatype value is not an IRI"
  -- 4.1.3 "For each value node that does not match $nodeKind, there is a validation result with
  -- the value node as sh:value."
  else if is "NodeKind" then
    match param "nodeKind" with
    | some k => perValue (fun v => !nodeKindMatches v k)
    | none => pure []
  -- 4.2.1 "If the number of value nodes is less than $minCount, there is a validation result."
  else if is "MinCount" then do
    let m ← intParam c "minCount"
    pure (if (vn.length : Int) < m then [res none] else [])
  -- 4.2.2 "If the number of value nodes is greater than $maxCount, there is a validation result."
  else if is "MaxCount" then do
    let m ← intParam c "maxCount"
    pure (if (vn.length : Int) > m then [res none] else [])
  -- 4.3.1 "For each value node v where the SPARQL expression $minExclusive < v does not return
  -- true, there is a validation result with v as sh:value."
  else if is "MinExclusive" then
    match param "minExclusive" with
    | some m => perValue (fun v => sparqlLt P m v != some true)
    | none => pure []
  -- 4.3.2 "... $minInclusive <= v does not return true ..."
  else if is "MinInclusive" then
    match param "minInclusive" with
    | some m => perValue (fun v => sparqlLe P m v != some true)
    | none => pure []
  -- 4.3.3 "... $maxExclusive > v does not return true ..." (a > b is b < a, SPARQL 17.3)
  else if is "MaxExclusive" then
    match param "maxExclusive" with
    | some m => perValue (fun v => sparqlLt P v m != some true)
    | none => pure []
  -- 4.3.4 "... $maxInclusive >= v does not return true ..."
  else if is "MaxInclusive" then
    match param "maxInclusive" with
    | some m => perValue (fun v => sparqlLe P v m != some true)
    | none => pure []
  -- 4.4.1 "For each value node v where the length (as defined by the SPARQL STRLEN function) of
  -- the string representation of v (as defined by the SPARQL str function) is less than
  -- $minLength, or where v is a blank node, there is a validation result with v as sh:value."
  else if is "MinLength" then do
    let m ← intParam c "minLength"
    perValue (fun v => match strOf v with
      | some s => decide ((strlen s : Int) < m)
      | none => true)
  -- 4.4.2 "... is greater than $maxLength, or where v is a blank node ..."
  else if is "MaxLength" then do
    let m ← intParam c "maxLength"
    perValue (fun v => match strOf v with
      | some s => decide ((strlen s : Int) > m)
      | none => true)
  -- 4.4.3 "For each value node that is a blank node or where the string representation (as
  -- defined by the SPARQL str function) does not match the regular expression $pattern (as
  -- defined by the SPARQL REGEX function), there is a validation result with the value node as
  -- sh:value.  If $flags has a value then the matching MUST follow the definition of the
  -- 3-argument variant of the SPARQL REGEX function, using $flags as third argument."
  else if is "Pattern" then
    match (param "pattern").bind litLex with
    | some pat =>
      let flags := (param "flags").bind litLex
      perValue (fun v => match strOf v with
        | some s => !P.regex s pat flags
        | none => true)
    | none => .error "ill-formed shapes graph: sh:pattern is not a literal"
  -- 4.4.4 "For each value node that is either not a literal or that does not have a language
  -- tag matching any of the basic language ranges that are the members of $languageIn
  -- following the filtering schema defined by the SPARQL langMatches function, there is a
  -- validation result with the value node as sh:value."
  else if is "LanguageIn" then do
    let ms ← listParam SG c "languageIn"
    let ranges := ms.filterMap litLex
    perValue (fun v => match v with
      | .lit l => !ranges.any (langMatches l.lang)
      | _ => true)
  -- 4.4.5 "If $uniqueLang is true then for each non-empty language tag that is used by at
  -- least two value nodes, there is a validation result."
  else if is "UniqueLang" then
    if param "uniqueLang" = some trueT then
      let tags := dedup ((vn.filterMap langOf).filter (· ≠ ""))
      pure ((tags.filter (fun t => decide ((vn.filter (fun v => langOf v = some t)).length ≥ 2))).map
        (fun _ => res none))
    else pure []
  -- 4.5.1 "For each value node that does not exist as a value of the property $equals at the
  -- focus node, there is a validation result with the value node as sh:value.  For each value
  -- of the property $equals at the focus node that is not one of the value nodes, there is a
  -- validation result with the value as sh:value."
  else if is "Equals" then
    match param "equals" with
    | some p =>
      let ev := values DG ctx.focus p
      pure (((vn.filter (fun v => !(decide (v ∈ ev)))).map (fun v => res (some v))) ++
            ((ev.filter (fun w => !(decide (w ∈ vn)))).map (fun w => res (some w))))
    | none => pure []
  -- 4.5.2 "For each value node that also exists as a value of the property $disjoint at the
  -- focus node, there is a validation result with the value node as sh:value."
  else if is "Disjoint" then
    match param "disjoint" with
    | some p => perValue (fun v => decide (v ∈ values DG ctx.focus p))
    | none => pure []
  -- 4.5.3 "For each pair of value nodes and the values of the property $lessThan at the given
  -- focus node where the first value is not less than the second value (based on SPARQL's <
  -- operator) or where the two values cannot be compared, there is a validation result with
  -- the value node as sh:value."  One result per such pair.
  else if is "LessThan" then
    match param "lessThan" with
    | some p =>
      let ws := values DG ctx.focus p
      pure (vn.flatMap (fun v => (ws.filter (fun w => sparqlLt P v w != some true)).map (fun _ => res (some v))))
    | none => pure []
  -- 4.5.4 "... (based on SPARQL's <= operator) ..."
  else if is "LessThanOrEquals" then
    match param "lessThanOrEquals" with
    | some p =>
      let ws := values DG ctx.focus p
      pure (vn.flatMap (fun v => (ws.filter (fun w => sparqlLe P v w != some true)).map (fun _ => res (some v))))
    | none => pure []
  -- 4.6.1 "For each value node v: A failure MUST be reported if the conformance checking of v
  -- against the shape $not produces a failure.  Otherwise, if v conforms to the shape $not,
  -- there is validation result with v as sh:value."
  else if is "Not" then
    match param "not" with
    | some s => concatMapE (fun v => do
        let b ← conf v s
        pure (if b then [res (some v)] else [])) vn
    | none => pure []
  -- 4.6.2 "For each value node v: A failure MUST be produced if the conformance checking of v
  -- against any of the members of $and produces a failure.  Otherwise, if v does not conform
  -- to each member of $and, there is a validation result with v as sh:value."
  else if is "And" then do
    let ms ← listParam SG c "and"
    concatMapE (fun v => do
      let bs ← mapE (conf v) ms
      pure (if bs.all id then [] else [res (some v)])) vn
  -- 4.6.3 "... Otherwise, if v conforms to none of the members of $or there is a validation
  -- result with v as sh:value."
  else if is "Or" then do
    let ms ← listParam SG c "or"
    concatMapE (fun v => do
      let bs ← mapE (conf v) ms
      pure (if bs.any id then [] else [res (some v)])) vn
  -- 4.6.4 "For each value node v let N be the number of the shapes that are members of $xone
  -- where v conforms to the shape.  A failure MUST be produced if the conformance checking of v
  -- against any of the members produces a failure.  Otherwise, if N is not exactly 1, there is
  -- a validation result with v as sh:value."
  else if is "Xone" then do
    let ms ← listParam SG c "xone"
    concatMapE (fun v => do
      let bs ← mapE (conf v) ms
      pure (if (bs.filter id).length = 1 then [] else [res (some v)])) vn
  -- 4.7.1 "For each value node v: A failure MUST be produced if the conformance checking of v
  -- against $node produces a failure.  Otherwise, if v does not conform to $node, there is a
  -- validation result with v as sh:value."
  else if is "Node" then
    match param "node" with
    | some s => concatMapE (fun v => do
        let b ← conf v s
        pure (if b then [] else [res (some v)])) vn
    | none => pure []
  -- 4.7.2 "For each value node v: A failure MUST be produced if the validation of v as focus
  -- node against the property shape $property produces a failure.  Otherwise, the validation
  -- results are the results of validating v as focus node against the property shape
  -- $property."
  else if is "Property" then
    match param "property" with
    | some s => concatMapE (fun v => vf v s) vn
    | none => pure []
  -- 4.7.3 "Let C be the number of value nodes v where v conforms to $qualifiedValueShape and
  -- where v does not conform to any of the sibling shapes for the current shape ...  A failure
  -- MUST be produced if any of the said conformance checks produces a failure.  Otherwise,
  -- there is a validation result if C is less than $qualifiedMinCount" (resp. "greater than
  -- $qualifiedMaxCount").
  else if is "QualifiedMinCount" || is "QualifiedMaxCount" then
    match param "qualifiedValueShape" with
    | some q => do
      let sibs := siblingShapes SG ctx.shape
      let counted ← mapE (fun v => do
          let a ← conf v q
          let bs ← mapE (conf v) sibs
          pure (a && !bs.any id)) vn
      let C : Int := (counted.filter id).length
      if is "QualifiedMinCount" then do
        let m ← intParam c "qualifiedMinCount"
        pure (if C < m then [res none] else [])
      else do
        let m ← intParam c "qualifiedMaxCount"
        pure (if C > m then [res none] else [])
    | none => pure []
  -- 4.8.1 "If $closed is true then there is a validation result for each triple that has a
  -- value node as its subject and a predicate that is not explicitly enumerated as a value of
  -- sh:path in any of the property shapes declared via sh:property at the current shape.  If
  -- $ignoredProperties has a value then the properties enumerated as members of this SHACL
  -- list are also permitted for the value node.  The validation result MUST have the
  -- predicate of the triple as its sh:resultPath, and the object of the triple as its
  -- sh:value."
  else if is "Closed" then
    if param "closed" = some trueT then
      let allowed := (values SG ctx.shape (sh "property")).flatMap (fun ps => values SG ps (sh "path"))
      let ignored := match param "ignoredProperties" with
        | some l => members SG l
        | none => []
      pure ((DG.filter (fun t => decide (t.s ∈ vn) && !(decide (t.p ∈ allowed ++ ignored)))).map
        (fun t => { res (some t.o) with resultPath := some t.p }))
    else pure []
  -- 4.8.2 "If the RDF term $hasValue is not among the value nodes, there is a validation
  -- result."
  else if is "HasValue" then
    match param "hasValue" with
    | some h => pure (if decide (h ∈ vn) then [] else [res none])
    | none => pure []
  -- 4.8.3 "For each value node that is not a member of $in, there is a validation result with
  -- the value node as sh:value."
  else if is "In" then do
    let ms ← listParam SG c "in"
    perValue (fun v => !(decide (v ∈ ms)))
  -- 5.3 sh:SPARQLConstraintComponent
  else if is "SPARQL" then
    match param "sparql" with
    | some x => validateSparqlConstraint P DG SG ctx x
    | none => pure []
  -- 6.3 SPARQL-based constraint components declared in the shapes graph
  else if P.sparqlOn then validateSparqlComponent P DG SG ctx vn c
  else pure []

/-! ## 3.7 Value nodes; 3.4 validation; 3.5 conformance -/

/-- 3.7 "For node shapes the value nodes are the individual focus nodes, forming a set with
    exactly one member.  For property shapes with a value for sh:path p the value nodes are
    the set of nodes in the data graph that can be reached from the focus node with the path
    mapping of p." (Reached = the 1.1 definition of "value for a SPARQL property path".) -/
def valueNodes (DG SG : Graph) (focus s : Term) : Outcome (List Term) :=
  match shapePath SG s with
  | none => pure [focus]
  | some p => match pathOf SG p with
    | some sp => pure (pathValues DG sp focus)
    | none => .error "ill-formed shapes graph: sh:path is not a well-formed SHACL property path"

/-- 3.4 "Validation of a focus node against a shape: Given a focus node in the data graph and a
    shape in the shapes graph, the validation results are the union of the results of the
    validation of the focus node against all constraints declared by the shape, unless the
    shape has been deactivated, in which case the validation results are empty."
    Fuel bounds the nesting of conformance checks; exhaustion is a failure (3.4.1). -/
def validateFocus (P : Params) (DG SG : Graph) : Nat → Term → Term → Outcome (List ValidationResult)
  | 0, _, _ => .error "failure: nesting depth exhausted (recursive shapes or a dependency loop)"
  | n + 1, f, s =>
    if isDeactivated SG s then pure [] else do
      let vn ← valueNodes DG SG f s
      let ctx : Ctx := { focus := f, shape := s, path := shapePath SG s,
                         propertyShape := !(values SG s (sh "path")).isEmpty,
                         severity := severityOf SG s, messages := messagesOf SG s }
      concatMapE (validateConstraint P DG SG (validateFocus P DG SG n) ctx vn)
        (declaredConstraints P.sparqlOn SG s)

/-- 3.5 "A focus node conforms to a shape if and only if the set of result of the validation
    of the focus node against the shape is empty and no failure has been reported by it.
    Conformance checking produces true if and only if a given focus node conforms to a given
    shape, and false otherwise." -/
def conformsTo (P : Params) (DG SG : Graph) (fuel : Nat) (f s : Term) : Outcome Bool :=
  (validateFocus P DG SG fuel f s).map List.isEmpty

/-- 3.4 "Validation of a data graph against a shape: Given a data graph and a shape in the
    shapes graph, the validation results are the union of the results of the validation of
    all focus nodes that are in the target of the shape in the data graph." -/
def validateShape (P : Params) (DG SG : Graph) (fuel : Nat) (s : Term) : Outcome (List ValidationResult) :=
  concatMapE (fun f => validateFocus P DG SG fuel f s) (targetOf SG DG s)

/-- 3.4 "Validation of a data graph against a shapes graph: Given a data graph and a shapes
    graph, the validation results are the union of results of the validation of the data
    graph against all shapes in the shapes graph." -/
def validateGraph (P : Params) (DG SG : Graph) (fuel : Nat) : Outcome (List ValidationResult) :=
  concatMapE (validateShape P DG SG fuel) (shapesOf P.sparqlOn SG)

/-- Default fuel: the number of shapes plus two.  Enough whenever the dependency relation
    (refers plus sibling shapes) is acyclic (not proved; see the coverage file). -/
def defaultFuel (P : Params) (SG : Graph) : Nat := (shapesOf P.sparqlOn SG).length + 2

end Owl2Verify.SemWeb.Full.ShaclFull
