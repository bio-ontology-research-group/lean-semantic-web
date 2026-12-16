import Owl2Verify.SemWeb.Full.Shacl12.NodeExpr

/-!
  Owl2Verify.SemWeb.Full.Shacl12.Validate

  SHACL 1.2 Core: targets (3.1.3, with the new where targets, explicit shape targets and
  sh:ShapeClass), severities and messages on reifiers (3.1.4, 3.1.5), deactivation by node
  expressions and on reifiers (3.1.6), conditions (3.1.7), value nodes with sh:values and
  sh:defaultValue (6.9.4), validation (6.7), conformance checking with a disallowed-severity
  set (6.8), and the validator of every Core constraint component (6.10), plus
  sh:ExpressionConstraintComponent and sh:NodeByExpressionConstraintComponent (Node
  Expressions 7), Dynamic SHACL (Node Expressions 8), sh:SPARQLConstraintComponent and
  SPARQL-based constraint components (SHACL-SPARQL 3, 4, 5).

  Validation and conformance checking refer to each other.  `vstep n` builds the four mutually
  dependent operations (validate, conforms, targets, focusOf) at nesting depth `n` from those
  at depth `n - 1`; depth 0 fails.  6.7.3 leaves recursion undefined and 6.7.1 allows failures
  "due to resource exhaustion", so running out of depth is a failure.
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-! ## Parameters of the translation -/

/-- XSD datatypes for which SPARQL 1.2 defines well-typedness checks in this model (6.10.1.2
    "for the datatypes supported by SPARQL 1.2, is not an ill-typed literal"). -/
def sparqlDatatypesDefault : List String :=
  [xsd "integer", xsd "decimal", xsd "float", xsd "double", xsd "string", xsd "boolean",
   xsd "dateTime"]

/-- Ill-typedness for xsd:integer, xsd:decimal and xsd:boolean (lexical space check); other
    datatypes are treated as well-typed unless `illTypedExt` says otherwise. -/
def illTypedBuiltin (l : Literal) : Bool :=
  if l.dt = xsd "integer" then
    (match parseDecimal l.lex with | some (_, 0) => l.lex.toList.contains '.' | _ => true)
  else if l.dt = xsd "decimal" then (parseDecimal l.lex).isNone
  else if l.dt = xsd "boolean" then !decide (l.lex ∈ ["true", "false", "1", "0"])
  else false

/-- Everything the documents delegate elsewhere, as parameters.
    * `vocab`: add the SHACL vocabulary's prose subclass axioms (Syntax.vocabAxioms).
    * `subClassOfInShapesGraph`: Core 6.4.
    * `disallowed`: the conformance-disallow set, 6.9.1.2 (default Violation, Warning, Info).
    * `lib`, `sparqlOn`, `dynamic`: Node Expressions processor, SHACL-SPARQL processor,
      Dynamic SHACL (NE 8, optional).
    * `supportedDatatypes`, `illTypedExt`: 6.10.1.2.
    * `lt`, `le`: SPARQL 1.2 `<` and `<=` (`none` = error / not comparable), 6.10.3, 6.10.6.
    * `regex`: SPARQL REGEX(text, pattern, flags?), 6.10.4.3.
    * `sparqlCall`, `orderLt`, `aggMin`, `aggMax`, `aggSum`, `select`: see `ExprEnv`.
    * `sparqlSelect q G μ`: SPARQL 1.2 SELECT evaluation with pre-binding μ (SHACL-SPARQL
      Appendix A), all solutions; `none` = query does not parse (failure, SPARQL 1.2 Doc. Conv.).
    * `sparqlAsk q G μ`: ASK queries.
    * `substPATH q p`: substitution of $PATH in predicate positions by the path string;
      `none` = PATH used elsewhere (SHACL-SPARQL 3.2: such a query is ill-formed).
    * `failOnRecursion`: 6.7.3 "SHACL processors may ... produce a failure when they detect
      recursion". -/
structure Params where
  vocab : Bool := true
  subClassOfInShapesGraph : Bool := false
  disallowed : List Term := [sh "Violation", sh "Warning", sh "Info"]
  lib : Bool := false
  sparqlOn : Bool := false
  dynamic : Bool := false
  supportedDatatypes : List String := sparqlDatatypesDefault
  illTypedExt : Literal → Bool := fun _ => false
  lt : Term → Term → Option Bool := fun _ _ => none
  le : Term → Term → Option Bool := fun _ _ => none
  regex : String → String → Option String → Bool := fun _ _ _ => false
  sparqlCall : Term → List SArg → Option Term := fun _ _ => none
  orderLt : Term → Term → Bool := fun _ _ => false
  aggMin : List Term → Option Term := fun _ => none
  aggMax : List Term → Option Term := fun _ => none
  aggSum : List Term → Option Term := fun _ => none
  select : String → Graph → Solution → Option (List Term) := fun _ _ _ => none
  sparqlSelect : String → Graph → Solution → Option (List Solution) := fun _ _ _ => none
  sparqlAsk : String → Graph → Solution → Option Bool := fun _ _ _ => none
  substPATH : String → String → Option String := fun q _ => some q
  failOnRecursion : Bool := false

/-! ## 6.9.2 Validation results -/

/-- 6.9.2 a validation result (sh:detail, an optional MAY, is not modelled; sh:resultPath is
    the path node of the shapes graph rather than its deep copy). -/
structure Result where
  focus : Term
  path : Option Term
  value : Option Term
  source : Term
  comp : Term
  severity : Term
  messages : List Term
  sourceConstraint : Option Term := none
  annotations : List (Term × Term) := []
deriving DecidableEq, Repr

/-! ## Helpers on the shapes graph -/

/-- The components in use for a processor: Core, plus Node Expressions and SPARQL ones. -/
def componentsFor (P : Params) (_SG : Graph) (custom : List Component) : List Component :=
  coreComponents ++ (if P.lib then nodeExprComponents else []) ++
  (if P.sparqlOn then sparqlComponents ++ custom else [])

/-- SHACL-SPARQL 4.2.1 local name: "the longest NCNAME at the end of the IRI, not immediately
    preceded by the first colon in the IRI" (ASCII-only reading of NCName start). -/
def localName (u : String) : Option String :=
  let cs := u.toList
  let suf := (cs.reverse.takeWhile ncNameChar).reverse
  let suf := suf.dropWhile (fun c => !ncNameStartChar c)
  if suf.isEmpty then none else
  let pre := cs.take (cs.length - suf.length)
  let firstColon := cs.findIdx? (· = ':')
  if pre.length > 0 && firstColon = some (pre.length - 1) then none
  else some (String.ofList suf)

/-- SHACL-SPARQL 4.2 "A SPARQL-based constraint component is an IRI that has SHACL type
    sh:ConstraintComponent in the shapes graph"; 4.2.1 its parameters (sh:optional true =
    optional). -/
def sparqlComponentsOf (SG : Graph) : List Component :=
  ((nodes SG).filter (fun c => c.isIRI && isShaclInstance SG c (sh "ConstraintComponent"))).map (fun c =>
    let decls := values SG c (sh "parameter")
    let opt := decls.filter (fun d => decide (trueT ∈ values SG d (sh "optional")))
    let man := decls.filter (fun d => !decide (trueT ∈ values SG d (sh "optional")))
    { iri := c, mandatory := man.flatMap (fun d => values SG d (sh "path")),
      optional := opt.flatMap (fun d => values SG d (sh "path")) })

/-- Severity value (3.1.4) of a shape. -/
def shapeSeverity (SG : Graph) (s : Term) : Option Term := (values SG s (sh "severity")).head?

/-- 3.1.4 "the property sh:severity can also be used on a reifier for a triple where the shape
    is the subject and one of the parameters of the constraint is the predicate." -/
def reifierValues (SG : Graph) (s : Term) (c : Constraint) (p : Term) : List Term :=
  dedup ((constraintTriples s c).flatMap (fun t => (reifiersOf SG t).flatMap (fun r => values SG r p)))

/-- 6.9.2.8 "The value is determined by the following rules (in order): 1. the value of
    sh:severity at a reifier of any of the triples containing the parameters of the constraint
    that caused the result 2. the value of sh:severity of the shape in the shapes graph that
    caused the result 3. defaulting to sh:Violation". -/
def resultSeverity (SG : Graph) (s : Term) (c : Constraint) : Term :=
  match (reifierValues SG s c (sh "severity")).head? with
  | some v => v
  | none => (shapeSeverity SG s).getD (sh "Violation")

/-- 3.1.5 / 6.9.2.7 messages: "Messages declared using reification have precedence over those
    declared at the surrounding shape." -/
def resultMessages (SG : Graph) (s : Term) (c : Constraint) : List Term :=
  match reifierValues SG s c (sh "message") with
  | [] => values SG s (sh "message")
  | ms => ms

/-- 3.1.6 the values of sh:deactivated at reifiers of the constraint's triples. -/
def reifierDeactivations (SG : Graph) (s : Term) (c : Constraint) : List Term :=
  reifierValues SG s c (sh "deactivated")

/-- The string representation (SPARQL str) of an IRI or literal; `none` for blank nodes and
    triple terms (SPARQL 1.2 STR is an error on them). -/
def strOf : Term → Option String
  | .iri s => some s
  | .lit l => some l.lex
  | _ => none

/-- 6.10.1.3 node kinds: "Any IRI matches only sh:IRI, sh:BlankNodeOrIRI and sh:IRIOrLiteral.
    Any blank node matches only sh:BlankNode, sh:BlankNodeOrIRI and sh:BlankNodeOrLiteral. Any
    literal matches only sh:Literal, sh:BlankNodeOrLiteral and sh:IRIOrLiteral. Any triple term
    matches only sh:TripleTerm." (sh:TripleTerm is new in 1.2.) -/
def nodeKindMatches (v k : Term) : Bool :=
  match v with
  | .iri _ => decide (k ∈ [sh "IRI", sh "BlankNodeOrIRI", sh "IRIOrLiteral"])
  | .bnode _ => decide (k ∈ [sh "BlankNode", sh "BlankNodeOrIRI", sh "BlankNodeOrLiteral"])
  | .lit _ => decide (k ∈ [sh "Literal", sh "BlankNodeOrLiteral", sh "IRIOrLiteral"])
  | .triple _ _ _ => k = sh "TripleTerm"

/-- BCP47 / RFC 4647 basic filtering, as used by SPARQL langMatches (6.10.4.5). -/
def langMatches (tag range : String) : Bool :=
  let t := lowerAscii tag
  let r := lowerAscii range
  if r = "*" then t ≠ "" else t = r || strPrefix (r ++ "-") t

/-- 6.10.4.4 "the lexical form contains any of the characters U+000A (line feed), U+000B
    (vertical tab), U+000C (form feed) or U+000D (carriage return)". -/
def hasLineBreak (s : String) : Bool :=
  s.toList.any (fun c => c.toNat = 0x0A || c.toNat = 0x0B || c.toNat = 0x0C || c.toNat = 0x0D)

/-- Parameter values after list expansion: one node or the members of a list. -/
inductive PV where
  | one (t : Term)
  | many (ts : List Term)
deriving DecidableEq, Repr

def PV.toList : PV → List Term
  | .one t => [t]
  | .many ts => ts

/-- Parameters whose values may be blank nodes; Node Expressions 8 excludes them from Dynamic
    SHACL ("except for parameters whose values may be blank nodes (such as sh:node, sh:property
    or sh:qualifiedValueShape)").  Paths may be blank nodes, so the property-pair parameters are
    excluded; sh:hasValue may have any value. -/
def blankAllowedParams : List Term :=
  shapeExpecting ++ [sh "equals", sh "disjoint", sh "subsetOf", sh "lessThan",
    sh "lessThanOrEquals", sh "hasValue", sh "expression", sh "nodeByExpression", sh "sparql"]

/-- Parameters whose values must be xsd:integer / xsd:boolean literals, literals, IRIs, or
    lists of IRIs (the syntax rules of 6.10, checked for Dynamic SHACL computed values). -/
def intParams : List Term :=
  [sh "minCount", sh "maxCount", sh "minLength", sh "maxLength", sh "qualifiedMinCount",
   sh "qualifiedMaxCount", sh "minListLength", sh "maxListLength"]
def boolParams : List Term :=
  [sh "singleLine", sh "uniqueLang", sh "uniqueMembers", sh "qualifiedValueShapesDisjoint",
   sh "reificationRequired"]
def literalParams : List Term :=
  [sh "minExclusive", sh "minInclusive", sh "maxExclusive", sh "maxInclusive"]
def iriListParams : List Term :=
  [sh "class", sh "datatype", sh "nodeKind", sh "rootClass", sh "uniqueValuesFor", sh "ignoredProperties"]

def isBoolLit : Term → Bool
  | .lit l => l.dt = xsd "boolean"
  | _ => false

/-- NE 8 "if the value of the parameter does not satisfy the syntax rules that the constraint
    component defines for its parameters" (checked for computed values; simplified to node
    kinds and datatypes). -/
def pvSyntaxOK (p : Term) (pv : PV) : Bool :=
  if decide (p ∈ intParams) then pv.toList.all (fun t => (intVal t).isSome)
  else if decide (p ∈ boolParams) then pv.toList.all isBoolLit
  else if decide (p ∈ literalParams) then pv.toList.all Term.isLiteral
  else if decide (p ∈ iriListParams) then pv.toList.all Term.isIRI
  else if p = sh "languageIn" || p = sh "pattern" || p = sh "flags" then pv.toList.all isStringLit
  else if p = sh "closed" then pv.toList.all (fun t => isBoolLit t || t = sh "ByTypes")
  else true

/-! ## The four mutually dependent operations -/

/-- Validation (per focus node and shape), conformance checking, targets, and "has n as a focus
    node", all relative to a data graph. -/
structure Ops where
  validate : Graph → Term → Term → Outcome (List Result)
  conforms : Graph → Term → Term → Outcome Bool
  targets : Graph → Term → Outcome (List Term)
  focusOf : Graph → Term → Term → Outcome Bool

def failOps : Ops :=
  { validate := fun _ _ _ => .error "nesting depth exhausted (recursive shapes, 6.7.3)",
    conforms := fun _ _ _ => .error "nesting depth exhausted (recursive shapes, 6.7.3)",
    targets := fun _ _ => .error "nesting depth exhausted",
    focusOf := fun _ _ _ => .error "nesting depth exhausted" }

/-- The expression environment of a validation, with conformance and focus-of oracles. -/
def mkEnv (P : Params) (SG : Graph) (o : Ops) : ExprEnv :=
  { SG := SG, conforms := o.conforms, focusOf := o.focusOf, lib := P.lib,
    sparqlOn := P.sparqlOn, sparqlCall := P.sparqlCall, orderLt := P.orderLt,
    aggMin := P.aggMin, aggMax := P.aggMax, aggSum := P.aggSum, select := P.select }

/-- 6.8 "A focus node conforms to a shape if and only if the set of results of the validation of
    the focus node against the shape does not contain any validation results with a severity
    level of the set of disallowed levels and no failure has been reported by it." -/
def conformsOf (P : Params) (r : Outcome (List Result)) : Outcome Bool :=
  r.map (fun rs => !rs.any (fun x => decide (x.severity ∈ P.disallowed)))

/-- Conformance used as a boolean where a failure counts as non-conformance (6.8 "and no
    failure has been reported by it"), for components that do not say a failure must be
    produced (sh:memberShape, where targets): Observation 7. -/
def conformsBool (r : Outcome Bool) : Bool := match r with | .ok b => b | .error _ => false

/-- 3.1.3 the target of a shape in data graph `DG`, using operations `o` of the previous depth
    (for node expressions and where targets).
    * 3.1.3.1 node targets: "the output nodes of evalExpr(expr, data graph, s, {})";
    * 3.1.3.2 class-based targets; 3.1.3.3 implicit class targets and sh:ShapeClass;
    * 3.1.3.4/5 subjects-of / objects-of targets;
    * 3.1.3.6 where targets: "the set of nodes in a data graph DG that conform to w";
    * 3.1.3.7 explicit shape targets: "If n has value s for sh:shape in the data graph". -/
def targetsWith (P : Params) (SG : Graph) (o : Ops) (DG : Graph) (s : Term) : Outcome (List Term) := do
  let env := mkEnv P SG o
  let subG := if P.subClassOfInShapesGraph then DG ++ SG else DG
  let tn ← mapM' (fun e => evalExprD env DG (some s) [] e) (values SG s (sh "targetNode"))
  let tc := (values SG s (sh "targetClass")).flatMap (shaclInstancesIn DG subG)
  let implicit :=
    if ((isShaclInstance SG s (sh "NodeShape") || isShaclInstance SG s (sh "PropertyShape")) &&
        isShaclInstance SG s (rdfs "Class")) || isShaclInstance SG s (sh "ShapeClass")
    then shaclInstancesIn DG subG s else []
  let tso := (values SG s (sh "targetSubjectsOf")).flatMap (allSubjectsOf DG)
  let too := (values SG s (sh "targetObjectsOf")).flatMap (allValuesOf DG)
  let tw ← mapM' (fun w => pure ((nodes DG).filter (fun n => conformsBool (o.conforms DG n w))))
    (values SG s (sh "targetWhere"))
  let tsh := subjectsOf DG (sh "shape") s
  pure (dedup (tn.flatten ++ tc ++ implicit ++ tso ++ too ++ tw.flatten ++ tsh))

/-- 6.9.4.2 value nodes of a property shape with path `p`: "1. Add all nodes in the data graph
    that can be reached from the focus node with the path mapping of p. 2. If e is the value of
    sh:values at the property shape, then add the output nodes of evalExpr(e, data graph, focus
    node, {}). 3. If the set is still empty and d is the value of sh:defaultValue at the property
    shape, then add the output nodes of evalExpr(d, data graph, focus node, {})."
    6.9.4.1 node shapes: the focus node. -/
def valueNodesWith (env : ExprEnv) (SG DG : Graph) (s f : Term) : Outcome (List Term) :=
  match values SG s (sh "path") with
  | [] => .ok [f]
  | pt :: _ =>
    match pathOf SG pt with
    | none => .error "ill-formed path"
    | some path => do
      let s1 := pathValues DG path f
      let s2 ← mapM' (fun e => evalExprD env DG (some f) [] e) (values SG s (sh "values"))
      let s12 := dedup (s1 ++ s2.flatten)
      if s12.isEmpty then do
        let s3 ← mapM' (fun e => evalExprD env DG (some f) [] e) (values SG s (sh "defaultValue"))
        pure (dedup s3.flatten)
      else pure s12

/-- Is the node expression output exactly `( true )`? -/
def isTrueOut (r : Outcome (List Term)) : Outcome Bool := r.map (· = [trueT])

/-- Sibling shapes (6.10.8.4 "TEXTUAL DEFINITION of Sibling Shapes"), unchanged from 1.0. -/
def siblingShapes (SG : Graph) (q : Term) : List Term :=
  if decide (trueT ∈ values SG q (sh "qualifiedValueShapesDisjoint")) then
    let ps := subjectsOf SG (sh "property") q
    let all := ps.flatMap (fun p => (values SG p (sh "property")).flatMap (fun x => values SG x (sh "qualifiedValueShape")))
    dedup (all.filter (fun x => !decide (x ∈ values SG q (sh "qualifiedValueShape"))))
  else []

/-- 6.10.9.1 collectProperties for sh:closed sh:ByTypes, with a visited list ("implementations
    need to avoid infinite loops ... by preventing it from visiting the same S twice").
    Worklist algorithm; fuel = |SG| + 1 rounds. -/
def collectProperties (SG : Graph) (starts : List Term) : List Term :=
  let next := fun (S : Term) =>
    (if isShaclInstance SG S (rdfs "Class") then
      values SG S (rdfs "subClassOf") ++ subjectsOf SG (sh "targetClass") S else []) ++
    (if isShaclInstance SG S (sh "NodeShape") then values SG S (sh "node") else [])
  let visited := reachRounds next (SG.length + 1) starts
  dedup ((visited.flatMap (fun S => (values SG S (sh "property")).flatMap (fun x => values SG x (sh "path")))).filter Term.isIRI)

/-- The node itself as an `Outcome` result list builder. -/
def okL (rs : List Result) : Outcome (List Result) := .ok rs

/-! ## SHACL-SPARQL result production (3.3.2, 5) -/

/-- SHACL-SPARQL 5: result annotations of the subject `q` of the sh:select / sh:ask triple:
    "1. Use the value of the property sh:annotationVarName 2. If no such value exists, use the
    local name of the value of sh:annotationProperty as the variable name. ... If the variable
    has no binding in the result set solution, then the values of sh:annotationValue are
    used". -/
def annotationsFor (SG : Graph) (q : Term) (μ : Solution) : List (Term × Term) :=
  (values SG q (sh "resultAnnotation")).flatMap (fun ra =>
    match values SG ra (sh "annotationProperty") with
    | [prop] =>
      let vn := match (values SG ra (sh "annotationVarName")).head?.bind lexOf with
        | some n => some n
        | none => prop.iriStr.bind localName
      match vn.bind μ.get with
      | some b => [(prop, b)]
      | none => (values SG ra (sh "annotationValue")).map (fun v => (prop, v))
    | _ => [])

/-- The string representation of a term used in message templates: the lexical form of a literal,
    the IRI, `_:` and the label of a blank node; a triple term has none (the block stays). -/
def termString : Term → Option String
  | .lit l => some l.lex
  | .iri u => some u
  | .bnode b => some ("_:" ++ b)
  | .triple .. => none

/-- Characters of a variable name inside `{?varName}` / `{$varName}`. -/
def isVarChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- SHACL-SPARQL 3.3.2: "These message literals may include the names of any SELECT result
    variables via {?varName} or {$varName} ... These blocks SHOULD be replaced with suitable
    string representations of the values of said variables."  A block whose variable is unbound
    (or bound to a triple term) is kept. -/
def substBlocks (μ : Solution) : Nat → List Char → List Char
  | 0, cs => cs
  | fuel + 1, '{' :: m :: rest =>
    if m == '?' || m == '$' then
      let name := rest.takeWhile isVarChar
      let after := rest.dropWhile isVarChar
      match after with
      | '}' :: tl =>
        match (μ.get (String.ofList name)).bind termString with
        | some r => r.toList ++ substBlocks μ fuel tl
        | none => '{' :: m :: name ++ '}' :: substBlocks μ fuel tl
      | _ => '{' :: substBlocks μ fuel (m :: rest)
    else '{' :: substBlocks μ fuel (m :: rest)
  | fuel + 1, c :: rest => c :: substBlocks μ fuel rest
  | _, [] => []

/-- A message literal with its `{?var}` / `{$var}` blocks replaced (datatype, language and base
    direction are kept); other terms are unchanged. -/
def substMessage (μ : Solution) : Term → Term
  | .lit l => .lit { l with lex := String.ofList (substBlocks μ (l.lex.length + 1) l.lex.toList) }
  | t => t

/-- SHACL-SPARQL 3.3.2 "Mapping of Solution Bindings to Result Properties", top to bottom.
    `msgs` = the second and third message sources; `fallbackMsgs` = the default mechanism. -/
def resultFromSolution (SG : Graph) (s f : Term) (pathT : Option Term) (valueNode : Option Term)
    (comp : Term) (sev : Term) (msgs fallbackMsgs : List Term) (sc : Option Term) (annQ : Term)
    (μ : Solution) (pre : Solution := []) : Result :=
  { focus := (μ.get "this").getD f,
    path := (match μ.get "path" with
      | some (.iri u) => some (.iri u)
      | _ => pathT),
    value := (match μ.get "value" with | some v => some v | none => valueNode),
    source := s, comp := comp, severity := sev,
    messages := (match μ.get "message" with
      | some m => [substMessage (μ ++ pre) m]
      | none => (if msgs.isEmpty then fallbackMsgs else msgs).map (substMessage (μ ++ pre))),
    sourceConstraint := sc,
    annotations := annotationsFor SG annQ μ }

/-! ## The validators (6.10, NE 7, SPARQL 3-4) -/

/-- Run one constraint `c` of shape `s` for focus node `f` with value nodes `vns`.
    `o` = operations at the previous depth (nested conformance and validation), `env` = the
    expression environment, `pvs` = the parameter values after list expansion (or Dynamic
    SHACL evaluation). -/
def runConstraint (P : Params) (SG DG : Graph) (o : Ops) (env : ExprEnv) (s f : Term)
    (vns : List Term) (c : Constraint) (pvs : List (Term × PV)) : Outcome (List Result) :=
  let isProp := isPropertyShape SG s
  let pathT := if isProp then (values SG s (sh "path")).head? else none
  let sev := resultSeverity SG s c
  let msgs := resultMessages SG s c
  let mk : Option Term → Result := fun v =>
    { focus := f, path := pathT, value := v, source := s, comp := c.comp, severity := sev, messages := msgs }
  let pv := fun (p : String) => ((pvs.find? (·.1 = sh p)).map (·.2))
  let one := fun (p : String) => (pv p).bind (fun x => match x with | .one t => some t | .many ts => ts.head?)
  let lst := fun (p : String) => ((pv p).map PV.toList).getD []
  let cf := fun (v sh' : Term) => o.conforms DG v sh'
  let subG := if P.subClassOfInShapesGraph then DG ++ SG else DG
  let name := match c.comp with
    | .iri u => if strPrefix shNS u then String.ofList (u.toList.drop shNS.length) else ""
    | _ => ""
  match name with
  | "ClassConstraintComponent" =>
    -- 6.10.1.1 "For each value node that is either a literal, or a non-literal that is not a
    -- SHACL instance of any of the classes in the data graph, there is a validation result"
    let cls := lst "class"
    okL ((vns.filter (fun v => v.isLiteral || !cls.any (isShaclInstanceIn DG subG v))).map (mk ∘ some))
  | "DatatypeConstraintComponent" =>
    -- 6.10.1.2 (list of datatypes new in 1.2)
    let dts := (lst "datatype").filterMap Term.iriStr
    let ok := fun (v : Term) => match v with
      | .lit l => dts.any (fun d => l.dt = d &&
          !(decide (d ∈ P.supportedDatatypes) && (illTypedBuiltin l || P.illTypedExt l)))
      | _ => false
    okL ((vns.filter (fun v => !ok v)).map (mk ∘ some))
  | "NodeKindConstraintComponent" =>
    let ks := lst "nodeKind"
    okL ((vns.filter (fun v => !ks.any (nodeKindMatches v))).map (mk ∘ some))
  | "MinCountConstraintComponent" =>
    match (one "minCount").bind intVal with
    | some n => okL (if (vns.length : Int) < n then [mk none] else [])
    | none => .error "sh:minCount: not an integer"
  | "MaxCountConstraintComponent" =>
    match (one "maxCount").bind intVal with
    | some n => okL (if (vns.length : Int) > n then [mk none] else [])
    | none => .error "sh:maxCount: not an integer"
  | "MinExclusiveConstraintComponent" =>
    match one "minExclusive" with
    | some b => okL ((vns.filter (fun v => P.lt b v ≠ some true)).map (mk ∘ some))
    | none => .error "minExclusive"
  | "MinInclusiveConstraintComponent" =>
    match one "minInclusive" with
    | some b => okL ((vns.filter (fun v => P.le b v ≠ some true)).map (mk ∘ some))
    | none => .error "minInclusive"
  | "MaxExclusiveConstraintComponent" =>
    match one "maxExclusive" with
    | some b => okL ((vns.filter (fun v => P.lt v b ≠ some true)).map (mk ∘ some))
    | none => .error "maxExclusive"
  | "MaxInclusiveConstraintComponent" =>
    match one "maxInclusive" with
    | some b => okL ((vns.filter (fun v => P.le v b ≠ some true)).map (mk ∘ some))
    | none => .error "maxInclusive"
  | "MinLengthConstraintComponent" =>
    match (one "minLength").bind intVal with
    | some n => okL ((vns.filter (fun v => v.isBlank ||
        (match strOf v with | some x => (x.length : Int) < n | none => false))).map (mk ∘ some))
    | none => .error "minLength"
  | "MaxLengthConstraintComponent" =>
    match (one "maxLength").bind intVal with
    | some n => okL ((vns.filter (fun v => v.isBlank ||
        (match strOf v with | some x => (x.length : Int) > n | none => false))).map (mk ∘ some))
    | none => .error "maxLength"
  | "PatternConstraintComponent" =>
    match (one "pattern").bind lexOf with
    | some pat =>
      let fl := (one "flags").bind lexOf
      okL ((vns.filter (fun v => v.isBlank ||
        (match strOf v with | some x => !P.regex x pat fl | none => true))).map (mk ∘ some))
    | none => .error "pattern"
  | "SingleLineConstraintComponent" =>
    -- 6.10.4.4 (new) "If $singleLine is true, then, for each value node that is a literal where
    -- the lexical form contains any of the characters ... there is a validation result."
    if one "singleLine" = some trueT then
      okL ((vns.filter (fun v => match v with | .lit l => hasLineBreak l.lex | _ => false)).map (fun _ => mk none))
    else okL []
  | "LanguageInConstraintComponent" =>
    let ranges := (lst "languageIn").filterMap lexOf
    okL ((vns.filter (fun v => match v with
      | .lit l => !ranges.any (langMatches l.lang)
      | _ => true)).map (mk ∘ some))
  | "UniqueLangConstraintComponent" =>
    -- 6.10.4.6 (changed): base direction included in the uniqueness condition
    if one "uniqueLang" = some trueT then
      let keys := vns.filterMap (fun v => match v with
        | .lit l => if l.lang = "" then none else some (lowerAscii l.lang, l.dir)
        | _ => none)
      okL ((dedup keys).filter (fun k => (keys.filter (· = k)).length ≥ 2) |>.map (fun _ => mk none))
    else okL []
  | "MemberShapeConstraintComponent" =>
    -- 6.10.5.1 (new)
    match one "memberShape" with
    | some ms => okL ((vns.filter (fun v => match listMembers DG v with
        | none => true
        | some mems => mems.any (fun m => !conformsBool (cf m ms)))).map (mk ∘ some))
    | none => .error "memberShape"
  | "MinListLengthConstraintComponent" =>
    match (one "minListLength").bind intVal with
    | some n => okL ((vns.filter (fun v => match listMembers DG v with
        | none => true | some mems => (mems.length : Int) < n)).map (mk ∘ some))
    | none => .error "minListLength"
  | "MaxListLengthConstraintComponent" =>
    match (one "maxListLength").bind intVal with
    | some n => okL ((vns.filter (fun v => match listMembers DG v with
        | none => true | some mems => (mems.length : Int) > n)).map (mk ∘ some))
    | none => .error "maxListLength"
  | "UniqueMembersConstraintComponent" =>
    let on := one "uniqueMembers" = some trueT
    okL ((vns.filter (fun v => match listMembers DG v with
      | none => true | some mems => on && (dedup mems).length ≠ mems.length)).map (mk ∘ some))
  | "EqualsConstraintComponent" | "DisjointConstraintComponent" | "SubsetOfConstraintComponent"
  | "LessThanConstraintComponent" | "LessThanOrEqualsConstraintComponent" =>
    -- 6.10.6 (1.2: parameters are SHACL property paths)
    let pname := if name = "EqualsConstraintComponent" then "equals"
      else if name = "DisjointConstraintComponent" then "disjoint"
      else if name = "SubsetOfConstraintComponent" then "subsetOf"
      else if name = "LessThanConstraintComponent" then "lessThan" else "lessThanOrEquals"
    match (one pname).bind (pathOf SG) with
    | none => .error "property pair: ill-formed path"
    | some path =>
      let other := pathValues DG path f
      if pname = "equals" then
        okL ((vns.filter (fun v => !decide (v ∈ other))).map (mk ∘ some) ++
             (other.filter (fun v => !decide (v ∈ vns))).map (mk ∘ some))
      else if pname = "disjoint" then okL ((vns.filter (fun v => decide (v ∈ other))).map (mk ∘ some))
      else if pname = "subsetOf" then okL ((vns.filter (fun v => !decide (v ∈ other))).map (mk ∘ some))
      else
        let cmp := if pname = "lessThan" then P.lt else P.le
        okL (vns.flatMap (fun v => (other.filter (fun w => cmp v w ≠ some true)).map (fun _ => mk (some v))))
  | "NotConstraintComponent" =>
    match one "not" with
    | some sn => do
      let bs ← mapM' (fun v => (cf v sn).map (fun b => (v, b))) vns
      pure ((bs.filter (·.2)).map (fun vb => mk (some vb.1)))
    | none => .error "not"
  | "AndConstraintComponent" | "OrConstraintComponent" | "XoneConstraintComponent" => do
    let pn := if name = "AndConstraintComponent" then "and" else if name = "OrConstraintComponent" then "or" else "xone"
    let shs := lst pn
    let rs ← mapM' (fun v => do
      let bs ← mapM' (cf v) shs
      let n := (bs.filter id).length
      let bad := if pn = "and" then n ≠ shs.length else if pn = "or" then n = 0 else n ≠ 1
      pure (if bad then [mk (some v)] else [])) vns
    pure rs.flatten
  | "NodeConstraintComponent" =>
    match one "node" with
    | some sn => do
      let bs ← mapM' (fun v => (cf v sn).map (fun b => (v, b))) vns
      pure ((bs.filter (fun vb => !vb.2)).map (fun vb => mk (some vb.1)))
    | none => .error "node"
  | "PropertyConstraintComponent" =>
    -- 6.10.8.2 "the validation results are the results of validating v as focus node against
    -- the property shape $property"
    match one "property" with
    | some ps => do let rs ← mapM' (fun v => o.validate DG ps v) vns; pure rs.flatten
    | none => .error "property"
  | "SomeValueConstraintComponent" =>
    -- 6.10.8.3 (new)
    match one "someValue" with
    | some sv =>
      let outs := vns.map (fun v => cf v sv)
      if outs.any (fun r => match r with | .ok true => true | _ => false) then okL []
      else if outs.any isFail then .error "sh:someValue: conformance check failed"
      else okL [mk none]
    | none => .error "someValue"
  | "QualifiedMinCountConstraintComponent" | "QualifiedMaxCountConstraintComponent" =>
    match one "qualifiedValueShape" with
    | none => .error "qualifiedValueShape"
    | some q => do
      let sibs := siblingShapes SG s
      let cs ← mapM' (fun v => do
        let b ← cf v q
        let bs ← mapM' (cf v) sibs
        pure (b && !bs.any id)) vns
      let C : Int := (cs.filter id).length
      if name = "QualifiedMinCountConstraintComponent" then
        match (one "qualifiedMinCount").bind intVal with
        | some n => pure (if C < n then [mk none] else [])
        | none => .error "qualifiedMinCount"
      else
        match (one "qualifiedMaxCount").bind intVal with
        | some n => pure (if C > n then [mk none] else [])
        | none => .error "qualifiedMaxCount"
  | "ReifierShapeConstraintComponent" =>
    -- 6.10.8.5 (new)
    match one "reifierShape", pathT with
    | some rs, some (.iri u) => do
      let req := one "reificationRequired" = some trueT
      let out ← mapM' (fun v => do
        let rfs := subjectsOf DG (rdf "reifies") (.triple f (.iri u) v)
        let bs ← mapM' (fun r => cf r rs) rfs
        pure ((bs.filter (! ·)).map (fun _ => mk (some v)) ++
              (if req && rfs.isEmpty then [mk (some v)] else []))) vns
      pure out.flatten
    | _, _ => .error "sh:reifierShape: sh:path is not an IRI"
  | "ClosedConstraintComponent" =>
    -- 6.10.9.1 (sh:ByTypes new in 1.2)
    let ign := lst "ignoredProperties"
    match one "closed" with
    | some cv =>
      let allowed : Option (Term → List Term) :=
        if cv = trueT then some (fun _ => (values SG s (sh "property")).flatMap (fun x => (values SG x (sh "path")).filter Term.isIRI))
        else if cv = sh "ByTypes" then some (fun v => rdf "type" :: collectProperties SG (values DG v (rdf "type")))
        else none
      match allowed with
      | none => okL []
      | some Pf => okL (vns.flatMap (fun v =>
          let Pv := Pf v ++ ign
          (DG.filter (fun t => t.s = v && !decide (t.p ∈ Pv))).map (fun t =>
            { focus := f, path := some t.p, value := some t.o, source := s, comp := c.comp,
              severity := sev, messages := msgs })))
    | none => .error "closed"
  | "HasValueConstraintComponent" =>
    match one "hasValue" with
    | some hv => okL (if decide (hv ∈ vns) then [] else [mk none])
    | none => .error "hasValue"
  | "InConstraintComponent" =>
    let allowedVals := lst "in"
    okL ((vns.filter (fun v => !decide (v ∈ allowedVals))).map (mk ∘ some))
  | "RootClassConstraintComponent" =>
    -- 6.10.9.4 (new)
    let cls := lst "rootClass"
    okL ((vns.filter (fun v => !v.isIRI || !cls.any (fun cl => v = cl || isShaclSubclass DG v cl))).map (mk ∘ some))
  | "UniqueValuesForConstraintComponent" => do
    -- 6.10.9.5 (new)
    let props := lst "uniqueValuesFor"
    let tn ← o.targets DG s
    pure ((vns.filter (fun v =>
      !(props.all (fun p => (values DG v p).isEmpty)) &&
      tn.any (fun t => t ≠ v && props.all (fun p => setEq (values DG t p) (values DG v p))))).map (fun _ => mk none))
  | "ExpressionConstraintComponent" =>
    -- Node Expressions 7.1
    match one "expression" with
    | some ex => do
      let rs ← mapM' (fun v => do
        let out ← evalExprD env DG (some f) [(strLit "value", v)] ex
        pure (if out = [trueT] then [] else [{ mk (some v) with sourceConstraint := some ex }])) vns
      pure rs.flatten
    | none => .error "expression"
  | "NodeByExpressionConstraintComponent" =>
    -- Node Expressions 7.2
    match one "nodeByExpression" with
    | some ex => do
      let rs ← mapM' (fun v => do
        let shs ← evalExprD env DG (some v) [] ex
        let r ← mapM' (fun s' =>
          if !s'.isIRI || !isShape SG (allParams (componentsFor P SG [])) s' then
            .error "sh:nodeByExpression: output node is not the IRI of a shape"
          else do
            let b ← cf v s'
            pure (if b then [] else [{ mk (some v) with sourceConstraint := some s' }])) shs
        pure r.flatten) vns
      pure rs.flatten
    | none => .error "nodeByExpression"
  | "SPARQLConstraintComponent" =>
    -- SHACL-SPARQL 3.3
    match one "sparql" with
    | none => .error "sparql"
    | some q => do
      let deact ← mapM' (fun e => isTrueOut (evalExprD env DG (some f) [] e)) (values SG q (sh "deactivated"))
      if deact.any id then pure [] else
      match (oneVal SG q (sh "select")).bind lexOf with
      | none => .error "SPARQL constraint without a single sh:select"
      | some txt =>
        let qt := prefixedQuery SG q txt
        let qt' := if isProp then
            (match (values SG s (sh "path")).head?.bind (pathOf SG) with
             | some p => P.substPATH qt p.toSparql
             | none => none)
          else some qt
        match qt' with
        | none => .error "SPARQL constraint: PATH substitution failed"
        | some qs =>
          match P.sparqlSelect qs DG [("this", f)] with
          | none => .error "SPARQL constraint: query does not parse"
          | some sols =>
            if sols.any (fun μ => μ.get "failure" = some trueT) then .error "SPARQL constraint reported failure"
            else
              let sev' := (values SG q (sh "severity")).head?.getD sev
              pure (sols.map (fun μ =>
                resultFromSolution SG s f pathT (if isProp then none else some f) c.comp sev'
                  (values SG q (sh "message")) msgs (some q) q μ))
  | _ =>
    -- SHACL-SPARQL 4.3: SPARQL-based constraint components declared in the shapes graph
    if !P.sparqlOn then .error "unknown constraint component" else
    let comp := c.comp
    let pre := c.params.filterMap (fun pv => (pv.1.iriStr.bind localName).map (fun n => (n, pv.2)))
    let μ0 : Solution := ("this", f) :: pre
    let nodeV := (values SG comp (sh "nodeValidator")).head?
    let propV := (values SG comp (sh "propertyValidator")).head?
    let askV := (values SG comp (sh "validator")).head?
    let selV := if isProp then propV else nodeV
    let compMsgs := values SG comp (sh "message")
    match selV with
    | some vdr =>
      match (oneVal SG vdr (sh "select")).bind lexOf with
      | none => .error "SELECT validator without sh:select"
      | some txt =>
        let qt := prefixedQuery SG vdr txt
        let qt' := if isProp then
            (match (values SG s (sh "path")).head?.bind (pathOf SG) with
             | some p => P.substPATH qt p.toSparql | none => none)
          else some qt
        match qt'.bind (fun qs => P.sparqlSelect qs DG μ0) with
        | none => .error "SPARQL-based component: query failure"
        | some sols =>
          if sols.any (fun μ => μ.get "failure" = some trueT) then .error "SPARQL-based component reported failure"
          else pure (sols.map (fun μ => resultFromSolution SG s f pathT (if isProp then none else some f) comp sev
            (values SG vdr (sh "message") ++ compMsgs) msgs none vdr μ pre))
    | none =>
      match askV with
      | none => okL []   -- 4.2.3 "If no suitable validator can be found, a SHACL-SPARQL processor ignores the constraint."
      | some vdr =>
        match (oneVal SG vdr (sh "ask")).bind lexOf with
        | none => .error "ASK validator without sh:ask"
        | some txt => do
          let qt := prefixedQuery SG vdr txt
          let sols ← mapM' (fun v => match P.sparqlAsk qt DG (("value", v) :: μ0) with
            | some true => pure []
            | some false => pure [[("this", f), ("value", v)]]
            | none => .error "ASK query failure") vns
          pure (sols.flatten.map (fun μ => resultFromSolution SG s f pathT none comp sev
            (values SG vdr (sh "message") ++ compMsgs) msgs none vdr μ pre))

/-- Parameter values of a constraint for focus node `f`: static list expansion, or (Dynamic
    SHACL, NE 8) evaluation as node expressions: "For a parameter that takes a SHACL list as its
    value, the output nodes are the members of that list, in their order.  For any other
    parameter, the output nodes must consist of exactly one node". -/
def paramValues (P : Params) (SG DG : Graph) (env : ExprEnv) (f : Term) (c : Constraint) :
    Outcome (List (Term × PV)) :=
  mapM' (fun (pv : Term × Term) =>
    let p := pv.1
    let v := pv.2
    let listy := decide (p ∈ listTaking) || decide (p ∈ listTakingWhenList)
    if P.dynamic && P.lib && !decide (p ∈ blankAllowedParams) then do
      let out ← evalExprD env DG (some f) [] v
      let r : PV ← if listy then pure (.many out) else
        (match out with | [t] => pure (.one t) | _ => .error "Dynamic SHACL: parameter value is not exactly one node")
      if pvSyntaxOK p r then pure (p, r) else .error "Dynamic SHACL: computed value violates the syntax rules"
    else
      pure (p, if isListTakingFor SG p v then PV.many (members SG v) else PV.one v)) c.params

/-- The conditions of a shape, with 3.1.7 "If a condition C is a SHACL instance of both
    sh:NodeShape and rdfs:Class, then the focus node also needs to conform to the SHACL
    superclasses of C that are SHACL instances of both sh:NodeShape and rdfs:Class." -/
def conditionsOf (SG : Graph) (s : Term) : List Term :=
  let cs := values SG s (sh "condition")
  let nc := fun (x : Term) => isShaclInstance SG x (sh "NodeShape") && isShaclInstance SG x (rdfs "Class")
  dedup (cs ++ cs.flatMap (fun c => if nc c then (shaclSuperclasses SG c).filter nc else []))

/-- One depth step: the operations at depth n+1 from those at depth n. -/
def stepOps (P : Params) (SG : Graph) (o : Ops) : Ops :=
  let env := mkEnv P SG o
  let comps := componentsFor P SG (sparqlComponentsOf SG)
  let validate := fun (DG : Graph) (s f : Term) => do
    if P.failOnRecursion && isRecursiveShape SG s then .error "recursive shape (6.7.3)" else
    -- 3.1.6 deactivated shapes
    let deact ← mapM' (fun e => isTrueOut (evalExprD env DG (some f) [] e)) (values SG s (sh "deactivated"))
    if deact.any id then pure [] else
    -- 3.1.7 conditions
    let conds ← mapM' (fun c => o.conforms DG f c) (conditionsOf SG s)
    if conds.any (! ·) then pure [] else
    let vns ← valueNodesWith env SG DG s f
    let rs ← mapM' (fun (c : Constraint) => do
        let cd ← mapM' (fun e => isTrueOut (evalExprD env DG (some f) [] e)) (reifierDeactivations SG s c)
        if cd.any id then pure [] else do
        let pvs ← paramValues P SG DG env f c
        runConstraint P SG DG o env s f vns c pvs)
      (constraintsOf SG comps s)
    pure rs.flatten
  let targets := fun (DG : Graph) (s : Term) => targetsWith P SG o DG s
  { validate := validate,
    conforms := fun DG v s => conformsOf P (validate DG s v),
    targets := targets,
    focusOf := fun DG p n => do
      let t1 ← targets DG p
      if decide (n ∈ t1) then pure true else do
      let ts ← mapM' (fun s' => targets DG s') (subjectsOf SG (sh "property") p)
      pure (ts.any (fun l => decide (n ∈ l))) }

/-- The operations at depth `n`. -/
def opsAt (P : Params) (SG : Graph) : Nat → Ops
  | 0 => failOps
  | n + 1 => stepOps P SG (opsAt P SG n)

/-- Default depth: |SG| + 2 (enough for every non-recursive shapes graph whose nesting is
    bounded by the number of its triples). -/
def opsD (P : Params) (SG : Graph) : Ops := opsAt P SG (SG.length + 2)

/-- The parameters in use (for the definition of shapes, 3.1). -/
def paramsInUse (P : Params) (SG : Graph) : List Term :=
  allParams (componentsFor P SG (sparqlComponentsOf SG))

/-- 6.7 "Validation of a focus node against a shape". -/
def validateFocus (P : Params) (SG DG : Graph) (s f : Term) : Outcome (List Result) :=
  (opsD P (withVocab P.vocab SG)).validate DG s f

/-- 6.8 conformance checking of a focus node against a shape. -/
def conformsTo (P : Params) (SG DG : Graph) (f s : Term) : Outcome Bool :=
  (opsD P (withVocab P.vocab SG)).conforms DG f s

/-- 3.1.3 "The target of a shape is the union of all RDF terms produced by the individual
    targets that are declared for the shape." -/
def targetOf (P : Params) (SG DG : Graph) (s : Term) : Outcome (List Term) :=
  (opsD P (withVocab P.vocab SG)).targets DG s

/-- 6.7 "Validation of a data graph against a shape: ... the union of the results of the
    validation of all focus nodes that are in the target of the shape in the data graph."
    Returns the assignments (shape, focus node) and the results. -/
def validateShape (P : Params) (SG DG : Graph) (s : Term) : Outcome (List (Term × Term) × List Result) := do
  let SGv := withVocab P.vocab SG
  let o := opsD P SGv
  let ts ← o.targets DG s
  let rs ← mapM' (fun f => o.validate DG s f) ts
  pure (ts.map (fun f => (s, f)), rs.flatten)

/-- 6.7 "Validation of a data graph against a shapes graph: ... the union of results of the
    validation of the data graph against all shapes in the shapes graph." -/
def validateGraph (P : Params) (SG DG : Graph) : Outcome (List (Term × Term) × List Result) := do
  let SGv := withVocab P.vocab SG
  let shapes := shapesOf SGv (paramsInUse P SGv)
  let per ← mapM' (validateShape P SG DG) shapes
  pure ((per.map (·.1)).flatten, (per.map (·.2)).flatten)

end Owl2Verify.SemWeb.Full.Shacl12
