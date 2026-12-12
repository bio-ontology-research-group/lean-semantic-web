import Owl2Verify.SemWeb.Full.ShaclAf.Core

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Targets

  SHACL Advanced Features (W3C WG Note 08 June 2017):
  * Sec. 2 conformance classes, the processor parameters;
  * Sec. 3 custom targets (sh:target), 3.1 SPARQL-based targets (sh:SPARQLTarget, sh:select,
    sh:ask and the recommended SELECT/ASK agreement), 3.2 SPARQL-based target types
    (sh:TargetType, sh:SPARQLTargetType, parameters, sh:labelTemplate);
  * Sec. 4 annotation properties (sh:resultAnnotation and its three properties);
  * the validation-result record shared by Sec. 4 and Sec. 7.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-! ## 2 Conformance; extension points of other languages -/

/-- Extension points that "can also be used with other languages than SPARQL, such as
    JavaScript" (Sec. 2).  Each hook answers `none` when the extension cannot handle the item.
    * `customTarget SG DG t`: target nodes of custom target t (3: "other types of targets can be
      supported by other extension languages").
    * `function SG DG f args`: result of calling SHACL function f; `some none` = the call
      produced no result node (an error / unbound in SPARQL).
    * `ruleType T`: execution instructions of rule type T (8.2: "Other documents ... can define
      additional types of rules"): `exec SG DG rule focus` returns the inferred triples or a
      failure. -/
structure Ext where
  customTarget : Graph → Graph → Term → Option (List Term) := fun _ _ _ => none
  function : Graph → Graph → Term → List (Option Term) → Option (Option Term) := fun _ _ _ _ => none
  ruleType : Term → Option (Graph → Graph → Term → Term → Except String Graph) := fun _ => none

/-- The parameters of an Advanced SHACL-SPARQL processor: SPARQL 1.1, SHACL Core validation,
    and the extension hooks. -/
structure Params where
  sparql : SparqlEngine
  core : ShaclCore
  ext : Ext := {}

/-- Sec. 2 "A SHACL-SPARQL processor that also supports all features defined in this document
    and is called an Advanced SHACL-SPARQL processor."  The features, as flags. -/
structure Features where
  customTargets : Bool
  annotationProperties : Bool
  shaclFunctions : Bool
  nodeExpressions : Bool
  expressionConstraints : Bool
  rules : Bool
  shaclSparql : Bool
deriving DecidableEq, Repr

/-- Sec. 2 Advanced SHACL-SPARQL processor: SHACL-SPARQL plus every feature of the document. -/
def Features.isAdvanced (f : Features) : Bool :=
  f.shaclSparql && f.customTargets && f.annotationProperties && f.shaclFunctions &&
  f.nodeExpressions && f.expressionConstraints && f.rules

/-! ## 3 Custom targets -/

/-- 3 "Custom targets are the values of the property sh:target in the shapes graph." -/
def customTargetsOf (SG : Graph) (s : Term) : List Term := values SG s (sh "target")

/-- 3 "all subjects of sh:target triples are also shapes". -/
def isShapeByTarget (SG : Graph) (s : Term) : Bool := decide (s ∈ allSubjectsOf SG (sh "target"))

/-- 3 syntax rule target-nodeKind: "The values of sh:target at a shape are IRIs or blank
    nodes." -/
def targetNodeKindOk (SG : Graph) : Bool := (allValuesOf SG (sh "target")).all Term.isResource

/-- 3 "The class sh:Target is the recommended base class for such extensions."  Vocabulary
    triples stated in Sec. 3 / 3.2 (sh:SPARQLTargetType rdfs:subClassOf sh:TargetType). -/
def targetVocabulary : Graph :=
  [ ⟨sh "SPARQLTargetType", rdfs "subClassOf", sh "TargetType"⟩ ]

/-! ### 3.1 SPARQL-based targets -/

/-- 3.1 "Custom targets that are SHACL instances of sh:SPARQLTarget are called SPARQL-based
    targets." -/
def isSparqlTarget (SG : Graph) (t : Term) : Bool := isShaclInstance SG t (sh "SPARQLTarget")

/-- 3.1 syntax rules SPARQLTarget-select-count ("exactly one value for the property
    sh:select"), SPARQLTarget-prefixes-nodeKind ("values for the property sh:prefixes ... are
    IRIs or blank nodes"), SPARQLTarget-ask-count ("at most one value for the property
    sh:ask") and SPARQLTarget-select-sparql ("Using the values of sh:prefixes ..., the values of
    sh:select must be valid SPARQL 1.1 SELECT queries with a single result variable this"). -/
def sparqlTargetSelectCount (SG : Graph) (t : Term) : Bool := (values SG t (sh "select")).length = 1
def sparqlTargetPrefixesNodeKind (SG : Graph) (t : Term) : Bool := (values SG t (sh "prefixes")).all Term.isResource
def sparqlTargetAskCount (SG : Graph) (t : Term) : Bool := (values SG t (sh "ask")).length ≤ 1

/-- The SELECT query text of a SPARQL-based target (or target type), with prefixes prepended. -/
def selectText (SG : Graph) (t : Term) : Option String :=
  match values SG t (sh "select") with
  | [v] => (stringValue v).map (withPrefixes SG t)
  | _ => none

/-- The ASK query text (sh:ask), with prefixes prepended. -/
def askText (SG : Graph) (t : Term) : Option String :=
  match values SG t (sh "ask") with
  | [v] => (stringValue v).map (withPrefixes SG t)
  | _ => none

/-- 3.1 SPARQLTarget-select-sparql: valid SELECT with the single result variable this
    (parsing is the SPARQL engine's; checked on the empty graph). -/
def sparqlTargetSelectValid (E : SparqlEngine) (SG : Graph) (t : Term) : Bool :=
  match selectText SG t with
  | some q => match E.select [] [] q with
    | some (vs, _) => vs = ["this"]
    | none => false
  | none => false

/-- 3.1 "The target nodes of T are the bindings of the variable this returned by Q against the
    data graph."  `none`: the query could not be derived or parsed. -/
def sparqlTargetNodes (E : SparqlEngine) (SG DG : Graph) (t : Term) : Option (List Term) :=
  match selectText SG t with
  | some q => (E.select DG [] q).map (fun r => dedup (r.2.filterMap (fun μ => μ.get "this")))
  | none => none

/-- 3.1 "let A be a SPARQL ASK query that is produced by replacing the SelectClause with ASK in
    the outermost SELECT query.  Let rs be the set of RDF terms returned as bindings for the
    variable this in the solutions of the SELECT query.  Then A returns true if and only if
    the variable this is pre-bound with a value from rs."  The recommended semantic
    restriction, as a proposition over all candidate nodes. -/
def selectAskAgree (E : SparqlEngine) (SG DG : Graph) (t : Term) : Prop :=
  ∃ q a rs, selectText SG t = some q ∧ E.selectToAsk q = some a ∧
    sparqlTargetNodes E SG DG t = some rs ∧
    ∀ n : Term, E.ask DG [("this", n)] a = some (decide (n ∈ rs))

/-- 3.1 "A SHACL engine can then determine whether a given shape applies to a given node by
    executing the ASK query with the variable this pre-bound to the node.  If the ASK query
    evaluates to true then the node is in the target of the shape."  Uses sh:ask when present
    ("If the SELECT query ... does not fulfill this requirement, it needs to be accompanied by
    a SPARQL ASK query as the value for sh:ask"), else the derived ASK query. -/
def sparqlTargetApplies (E : SparqlEngine) (SG DG : Graph) (t n : Term) : Option Bool :=
  let a := match askText SG t with
    | some a => some a
    | none => (selectText SG t).bind E.selectToAsk
  a.bind (fun a => E.ask DG [("this", n)] a)

/-! ### 3.2 SPARQL-based target types -/

/-- 3.2 "Instances of the class sh:SPARQLTargetType specify a SPARQL SELECT query via the
    property sh:select". -/
def isSparqlTargetType (SG : Graph) (y : Term) : Bool := isShaclInstance SG y (sh "SPARQLTargetType")

/-- The SPARQL-based target types of a custom target t: its SHACL types that are SHACL
    instances of sh:SPARQLTargetType. -/
def sparqlTargetTypesOf (SG : Graph) (t : Term) : List Term :=
  (shaclTypes SG t).filter (isSparqlTargetType SG)

/-- 3.2 parameters of a target type: its sh:parameter declarations (as for SPARQL-based
    constraint components). -/
def targetTypeParams (SG : Graph) (y : Term) : List Term := parameterDecls SG y

/-- 3.2 "The parameter values of such targets cannot not be blank nodes, and the same target
    cannot have more than one value per parameter."  (Syntax condition on target t of type y.) -/
def targetParamValuesOk (SG : Graph) (y t : Term) : Bool :=
  (targetTypeParams SG y).all (fun d =>
    match declPath SG d with
    | some p => let vs := values SG t p; vs.length ≤ 1 && vs.all (fun v => !v.isBlank)
    | none => true)

/-- 3.2 "Similar to SPARQL-based constraint components, such targets take parameters and the
    parameter values become pre-bound variables in the associated SPARQL queries."  The
    pre-binding (parameter name ↦ value); `none` when "A target ... lacks a value for a
    non-optional parameter". -/
def targetPrebinding (SG : Graph) (y t : Term) : Option Solution :=
  let ds := targetTypeParams SG y
  let step (acc : Option Solution) (d : Term) : Option Solution :=
    acc.bind (fun μ =>
      match declPath SG d, parameterName SG d with
      | some p, some nm =>
        match values SG t p with
        | v :: _ => some (μ ++ [(nm, v)])
        | [] => if declOptional SG d then some μ else none
      | _, _ => none)
  ds.foldl step (some [])

/-- 3.2 "The set of focus nodes produced by such a target type consists of all bindings of
    the variable this in the result set, when the SPARQL SELECT query has been executed with
    the pre-bound parameter values."  "A target that lacks a value for a non-optional
    parameter is ignored, producing no target nodes." -/
def targetTypeNodes (E : SparqlEngine) (SG DG : Graph) (y t : Term) : Option (List Term) :=
  match targetPrebinding SG y t with
  | none => some []
  | some μ =>
    match selectText SG y with
    | some q => (E.select DG μ q).map (fun r => dedup (r.2.filterMap (fun ν => ν.get "this")))
    | none => none

/-- 3.2 "target types may also have values for the property sh:labelTemplate": the label of a
    target t of type y, from the first label template, with the parameter values filled in. -/
def targetLabel (SG : Graph) (y t : Term) : Option String :=
  match (values SG y (sh "labelTemplate")).head?, targetPrebinding SG y t with
  | some tmpl, some μ => (stringValue tmpl).map (fillTemplate μ)
  | _, _ => none

/-! ### 3 Target computation with custom targets -/

/-- 3 "A SHACL engine that supports custom targets uses the values of the custom target node
    to compute the target nodes for the associated shape.  The algorithm that is used for this
    computation depends on the rdf:type of the custom target."  Tried in order: SPARQL-based
    target (3.1), SPARQL-based target types (3.2, the union over all its types), the
    extension hook.  `none` = the engine is unable to handle it. -/
def customTargetNodes (P : Params) (SG DG : Graph) (t : Term) : Option (List Term) :=
  if isSparqlTarget SG t then sparqlTargetNodes P.sparql SG DG t
  else
    match sparqlTargetTypesOf SG t with
    | [] => P.ext.customTarget SG DG t
    | ys =>
      let rs := ys.map (fun y => targetTypeNodes P.sparql SG DG y t)
      if rs.all Option.isSome then some (dedup (rs.flatMap (·.getD []))) else none

/-- 3 "The behavior of a SHACL engine that is unable to handle a given custom target is left
    undefined. ... Engines that are aware of this property and cannot handle a given custom
    target SHOULD at least report a warning."  The target of a shape (Core targets plus every
    custom target that can be handled) together with the custom targets that produced a
    warning. -/
def targetOf (P : Params) (SG DG : Graph) (s : Term) : List Term × List Term :=
  let cs := customTargetsOf SG s
  let handled := cs.filterMap (fun t => customTargetNodes P SG DG t)
  let warns := cs.filter (fun t => (customTargetNodes P SG DG t).isNone)
  (dedup (coreTargetOf SG DG s ++ handled.flatten), warns)

/-! ## 4 Annotation properties -/

/-- A validation result (SHACL 3.6.2), with the properties used by this document. -/
structure Result where
  focusNode : Term
  value : Option Term := none
  resultPath : Option Term := none
  sourceShape : Term
  sourceConstraint : Option Term := none
  sourceConstraintComponent : Term
  severity : Term := sh "Violation"
  messages : List Term := []
  /-- Extra (property, value) pairs, e.g. result annotations (Sec. 4). -/
  extra : List (Term × Term) := []
deriving DecidableEq, Repr

/-- 4 "Any such annotation property needs to be declared via a value of sh:resultAnnotation at
    the subject of the sh:select or sh:ask triple."  "The values of sh:resultAnnotation are
    called result annotations". -/
def resultAnnotations (SG : Graph) (x : Term) : List Term := values SG x (sh "resultAnnotation")

/-- 4 syntax rules resultAnnotation-nodeKind ("either IRIs or blank nodes"), annotationProperty
    ("exactly one value for the property sh:annotationProperty and this value is an IRI"),
    annotationVarName ("at most 1 value for the property sh:annotationVarName and this value
    is literal with datatype xsd:string"). -/
def resultAnnotationNodeKindOk (SG : Graph) : Bool := (allValuesOf SG (sh "resultAnnotation")).all Term.isResource
def annotationPropertyOk (SG : Graph) (a : Term) : Bool :=
  match values SG a (sh "annotationProperty") with
  | [p] => p.isIRI
  | _ => false
def annotationVarNameOk (SG : Graph) (a : Term) : Bool :=
  let vs := values SG a (sh "annotationVarName")
  vs.length ≤ 1 && vs.all isXsdString

/-- 4 "The mapping from result annotations to SPARQL variables uses the following rules: Use
    the value of the property sh:annotationVarName.  If no such value exists, use the local
    name of the value of sh:annotationProperty as the variable name." -/
def annotationVar (SG : Graph) (a : Term) : Option String :=
  match (values SG a (sh "annotationVarName")).head? with
  | some v => litLex v
  | none =>
    match (values SG a (sh "annotationProperty")).head? with
    | some (.iri s) => localName s
    | _ => none

/-- 4 "If a variable name could be determined, then the SHACL processor copies the binding for
    the given variable as a value for the property specified using sh:annotationProperty into
    the validation result that is being produced for the current solution.  If the variable
    has no binding in the result set solution, then the values of sh:annotationValue is used,
    if present."  The (property, value) pairs contributed by result annotation a for solution
    μ.  When no variable name can be determined the text adds nothing; sh:annotationValue is
    then not used either (literal reading, Observation 4). -/
def annotationPairs (SG : Graph) (a : Term) (μ : Solution) : List (Term × Term) :=
  match (values SG a (sh "annotationProperty")).head? with
  | none => []
  | some p =>
    match annotationVar SG a with
    | none => []
    | some v =>
      match μ.get v with
      | some t => [(p, t)]
      | none => (values SG a (sh "annotationValue")).map (fun d => (p, d))

/-- 4 "For each solution of a SELECT result set, a SHACL processor that supports annotations
    walks through the declared result annotations."  Adds the annotation values to the result
    produced for solution μ by the constraint (or validator) x. -/
def annotateResult (SG : Graph) (x : Term) (μ : Solution) (r : Result) : Result :=
  { r with extra := r.extra ++ (resultAnnotations SG x).flatMap (fun a => annotationPairs SG a μ) }

end Owl2Verify.SemWeb.Full.ShaclAf
