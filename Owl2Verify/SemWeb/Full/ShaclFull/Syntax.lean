import Owl2Verify.SemWeb.Full.ShaclFull.Validate

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Syntax

  SHACL 2017, Appendix B "Summary of SHACL Syntax Rules" (and the rules it summarises from
  Sec. 1.1, 1.5, 2, 3.3, 4, 5, 6 and Appendix A) as one decidable check on a shapes graph.
  1.3: "Nodes that violate any of these rules are called ill-formed.  Nodes that violate
  none of these rules are called well-formed.  A shapes graph is ill-formed if it contains
  at least one ill-formed node."

  Each rule is a function returning the offending nodes; `syntaxViolations` lists
  (rule id, node) pairs, using the rule ids of Appendix B.  Rules that are definitions
  rather than conditions (SHACL-list, shape, PropertyShape, path-metarule,
  path-non-recursive, path-sequence ... path-zero-or-one, ConstraintComponent) are
  implemented as the definitions they are (Rdf.lean, Paths.lean, Shapes.lean) and enter the
  check through the rules that use them (e.g. path-node uses all path rules).
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

set_option linter.unusedVariables false

/-- A literal with the given datatype. -/
def hasDatatype (dt : String) : Term → Bool
  | .lit l => decide (l.dt = dt)
  | _ => false

/-- "xsd:string literals or literals with a language tag". -/
def isStringOrLang : Term → Bool
  | .lit l => decide (l.dt = xsd "string") || decide (l.lang ≠ "")
  | _ => false

/-- One rule: id and offending nodes. -/
abbrev RuleCheck := String × List Term

section
variable (P : Params) (SG : Graph)

/-- The shapes of the shapes graph (2.1). -/
def S : List Term := shapesOf P.sparqlOn SG
def PS : List Term := (S P SG).filter (isPropertyShape P.sparqlOn SG)
def NS : List Term := (S P SG).filter (isNodeShape P.sparqlOn SG)

/-- "The values of `p` in a shape (among `xs`) satisfy `ok`." -/
def valuesAre (xs : List Term) (p : String) (ok : Term → Bool) : List Term :=
  xs.filter (fun s => !(values SG s (sh p)).all ok)

/-- "A shape (among `xs`) has at most one value for `p`." -/
def atMostOne (xs : List Term) (p : String) : List Term :=
  xs.filter (fun s => decide ((values SG s (sh p)).length > 1))

/-- "... cannot have any value for `p`." -/
def noValue (xs : List Term) (p : String) : List Term :=
  xs.filter (fun s => !(values SG s (sh p)).isEmpty)

/-- B multiple-parameters: "Some constraint components such as sh:PatternConstraintComponent
    declare more than one parameter.  Shapes that have more than one value for any of the
    parameters of such components are ill-formed." -/
def multipleParameters : List Term :=
  let multi := (components P.sparqlOn SG).filter (fun c => decide (c.params.length > 1))
  (S P SG).filter (fun s => multi.any (fun c => c.params.any (fun p => decide ((values SG s p).length > 1))))

/-- The SPARQL-based constraints of the shapes graph (5.2: values of sh:sparql of shapes). -/
def sparqlConstraints : List Term := dedup ((S P SG).flatMap (fun s => values SG s (sh "sparql")))

/-- The SPARQL-based constraint components and their parameter declarations. -/
def comps : List Term := sparqlComponentIRIs SG
def paramDecls : List Term := dedup ((comps SG).flatMap (parameterDecls SG))

/-- Validators of SPARQL-based components (values of sh:nodeValidator, sh:propertyValidator,
    sh:validator anywhere in the shapes graph). -/
def selectValidators : List Term :=
  dedup (allValuesOf SG (sh "nodeValidator") ++ allValuesOf SG (sh "propertyValidator"))
def askValidators : List Term := allValuesOf SG (sh "validator")

/-- B select-query-valid / select-query-this / PATH-position / pre-binding-limitations for a
    SELECT query at node `x` with potentially pre-bound variables `pre`. -/
def selectQueryProblems (x : Term) (pre : List String) : List String :=
  match singleString SG x "select" with
  | none => []
  | some qs =>
    match P.engine.parse (withPrefixes SG x qs) with
    | none => ["select-query-valid"]
    | some q =>
      (match q.form with
       | .select _ vs => if decide ("this" ∈ vs) then [] else ["select-query-this"]
       | .ask => ["select-query-valid"]) ++
      (if pathPositionOK q then [] else ["PATH-position"]) ++
      (if (prebindingViolations q pre).isEmpty then [] else ["pre-binding-limitations"])

/-- B ask-sparql / pre-binding-limitations for an ASK validator. -/
def askQueryProblems (x : Term) (pre : List String) : List String :=
  match singleString SG x "ask" with
  | none => []
  | some qs =>
    match P.engine.parse (withPrefixes SG x qs) with
    | none => ["ask-sparql"]
    | some q =>
      (match q.form with | .ask => [] | _ => ["ask-sparql"]) ++
      (if (prebindingViolations q pre).isEmpty then [] else ["pre-binding-limitations"])

/-- Parameter names of the component that declares validator `x`. -/
def namesForValidator (x : Term) : List String :=
  let cs := (comps SG).filter (fun c => SG.any (fun t => t.s = c ∧ t.o = x ∧
    t.p ∈ [sh "nodeValidator", sh "propertyValidator", sh "validator"]))
  cs.flatMap (fun c => (parameterDecls SG c).filterMap (parameterName SG))

/-- Prefix declarations reachable from SPARQL-based constraints and validators. -/
def allPrefixDecls : List Term := dedup (allValuesOf SG (sh "declare"))

def coreRules1 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  [
    -- "The values of the property sh:entailment are IRIs."
    ("entailment-nodeKind", (allSubjectsOf SG (sh "entailment")).filter (fun x => !(values SG x (sh "entailment")).all isIRI)),
    ("multiple-parameters", multipleParameters P SG),
    -- "Each value of sh:targetNode in a shape is either an IRI or a literal."
    ("targetNode-nodeKind", valuesAre SG s "targetNode" (fun v => v.isIRI || v.isLiteral)),
    ("targetClass-nodeKind", valuesAre SG s "targetClass" isIRI),
    -- "If s is a SHACL instance of sh:NodeShape or sh:PropertyShape in an RDF graph G and s is
    -- also a SHACL instance of rdfs:Class in G and s is not an IRI then s is an ill-formed
    -- shape in G."
    ("implicit-targetClass-nodeKind", (nodes SG).filter (fun x =>
        (isShaclInstance SG x (sh "NodeShape") || isShaclInstance SG x (sh "PropertyShape")) &&
        isShaclInstance SG x (rdfs "Class") && !x.isIRI)),
    ("targetSubjectsOf-nodeKind", valuesAre SG s "targetSubjectsOf" isIRI),
    ("targetObjectsOf-nodeKind", valuesAre SG s "targetObjectsOf" isIRI),
    ("severity-maxCount", atMostOne SG s "severity"),
    ("severity-nodeKind", valuesAre SG s "severity" isIRI),
    ("message-datatype", valuesAre SG s "message" isStringOrLang),
    ("deactivated-maxCount", atMostOne SG s "deactivated"),
    ("deactivated-datatype", valuesAre SG s "deactivated" (fun v => v = trueT ∨ v = falseT)),
    -- "SHACL instances of sh:NodeShape cannot have a value for the property sh:path."
    ("NodeShape-path-maxCount", (nodes SG).filter (fun x =>
        isShaclInstance SG x (sh "NodeShape") && !(values SG x (sh "path")).isEmpty)),
    ("path-maxCount", atMostOne SG s "path"),
    -- "Each value of sh:path in a shape must be a well-formed SHACL property path."
    ("path-node", valuesAre SG s "path" (wfPath SG)),
    -- "SHACL instances of sh:PropertyShape have one value for the property sh:path."
    ("PropertyShape-path-minCount", (nodes SG).filter (fun x =>
        isShaclInstance SG x (sh "PropertyShape") && (values SG x (sh "path")).length != 1)),
    -- 3.3 "Every value of sh:shapesGraph is an IRI"
    ("shapesGraph-nodeKind", (allValuesOf SG (sh "shapesGraph")).filter (fun v => !v.isIRI))
  ]

def coreRules2 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  [
    ("class-nodeKind", valuesAre SG s "class" isIRI),
    ("datatype-nodeKind", valuesAre SG s "datatype" isIRI),
    ("datatype-maxCount", atMostOne SG s "datatype"),
    ("nodeKind-in", valuesAre SG s "nodeKind" (fun v => decide (v ∈ nodeKinds))),
    ("nodeKind-maxCount", atMostOne SG s "nodeKind"),
    ("minCount-scope", noValue SG ns "minCount"),
    ("minCount-maxCount", atMostOne SG ps "minCount"),
    ("minCount-datatype", valuesAre SG ps "minCount" isInt),
    ("maxCount-scope", noValue SG ns "maxCount"),
    ("maxCount-maxCount", atMostOne SG ps "maxCount"),
    ("maxCount-datatype", valuesAre SG ps "maxCount" isInt)
  ]

def coreRules3 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  [
    ("minExclusive-nodeKind", valuesAre SG s "minExclusive" isLit),
    ("minExclusive-maxCount", atMostOne SG s "minExclusive"),
    ("minInclusive-nodeKind", valuesAre SG s "minInclusive" isLit),
    ("minInclusive-maxCount", atMostOne SG s "minInclusive"),
    ("maxExclusive-nodeKind", valuesAre SG s "maxExclusive" isLit),
    ("maxExclusive-maxCount", atMostOne SG s "maxExclusive"),
    ("maxInclusive-nodeKind", valuesAre SG s "maxInclusive" isLit),
    ("maxInclusive-maxCount", atMostOne SG s "maxInclusive"),
    ("minLength-datatype", valuesAre SG s "minLength" isInt),
    ("minLength-maxCount", atMostOne SG s "minLength"),
    ("maxLength-datatype", valuesAre SG s "maxLength" isInt),
    ("maxLength-maxCount", atMostOne SG s "maxLength"),
    ("pattern-datatype", valuesAre SG s "pattern" isStr),
    -- "The values of sh:pattern in a shape are valid pattern arguments for the SPARQL REGEX
    -- function." (parameter)
    ("pattern-regex", valuesAre SG s "pattern" (fun v => match v with
        | .lit l => P.validRegex l.lex
        | _ => false)),
    ("flags-datatype", valuesAre SG s "flags" isStr),
    ("languageIn-node", valuesAre SG s "languageIn" (isShaclList SG)),
    -- "Each member of such a list is a literal with datatype xsd:string."
    ("languageIn-members-datatype", valuesAre SG s "languageIn" (fun l => (members SG l).all isStr)),
    ("languageIn-maxCount", atMostOne SG s "languageIn"),
    ("uniqueLang-datatype", valuesAre SG s "uniqueLang" isBool),
    ("uniqueLang-maxCount", atMostOne SG ps "uniqueLang"),
    ("uniqueLang-scope", noValue SG ns "uniqueLang"),
    ("equals-nodeKind", valuesAre SG s "equals" isIRI),
    ("disjoint-nodeKind", valuesAre SG s "disjoint" isIRI),
    ("lessThan-nodeKind", valuesAre SG s "lessThan" isIRI),
    ("lessThan-scope", noValue SG ns "lessThan"),
    ("lessThanOrEquals-nodeKind", valuesAre SG s "lessThanOrEquals" isIRI),
    ("lessThanOrEquals-scope", noValue SG ns "lessThanOrEquals")
  ]

def coreRules4 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  [
    ("and-node", valuesAre SG s "and" (isShaclList SG)),
    ("or-node", valuesAre SG s "or" (isShaclList SG)),
    ("xone-node", valuesAre SG s "xone" (isShaclList SG)),
    -- "The values of sh:node in a shape must be well-formed node shapes." (node-shape half;
    -- the well-formedness half is in `referentialRules`)
    ("node-node", valuesAre SG s "node" (fun v => (values SG v (sh "path")).isEmpty)),
    -- "Each value of sh:property in a shape must be a well-formed property shape."
    ("property-node", valuesAre SG s "property" (fun v => !(values SG v (sh "path")).isEmpty)),
    ("qualifiedValueShape-scope", noValue SG ns "qualifiedValueShape"),
    ("qualifiedValueShapesDisjoint-datatype", valuesAre SG s "qualifiedValueShapesDisjoint" isBool),
    ("qualifiedMinCount-datatype", valuesAre SG s "qualifiedMinCount" isInt),
    ("qualifiedMaxCount-datatype", valuesAre SG s "qualifiedMaxCount" isInt),
    ("closed-datatype", valuesAre SG s "closed" isBool),
    ("ignoredProperties-node", valuesAre SG s "ignoredProperties" (isShaclList SG)),
    ("ignoredProperties-members-nodeKind", valuesAre SG s "ignoredProperties" (fun l => (members SG l).all isIRI)),
    ("in-node", valuesAre SG s "in" (isShaclList SG)),
    ("in-maxCount", atMostOne SG s "in")
  ]

def sparqlRules1 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  let spc := sparqlConstraints P SG
  [
    -- "Shapes may have values for the property sh:sparql, and these values are either IRIs or
    -- blank nodes."
    ("sparql-nodeKind", valuesAre SG s "sparql" Term.isResource),
    ("SPARQLConstraint-select-count", spc.filter (fun x => (values SG x (sh "select")).length != 1)),
    ("SPARQLConstraint-select-datatype", valuesAre SG spc "select" isStr),
    ("select-query-valid", (spc ++ selectValidators SG).filter (fun x =>
        decide ("select-query-valid" ∈ selectQueryProblems P SG x []))),
    ("select-query-this", (spc ++ selectValidators SG).filter (fun x =>
        decide ("select-query-this" ∈ selectQueryProblems P SG x []))),
    ("SPARQLConstraint-message-datatype", valuesAre SG spc "message" isStringOrLang),
    ("SPARQLConstraint-deactivated-maxCount", atMostOne SG spc "deactivated"),
    ("PATH-position", (spc ++ selectValidators SG).filter (fun x =>
        decide ("PATH-position" ∈ selectQueryProblems P SG x [])))
  ]

def sparqlRules2 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  let spc := sparqlConstraints P SG
  [
    ("declare-nodeKind", (allValuesOf SG (sh "declare")).filter (fun v => !v.isResource)),
    ("prefix-count", (allPrefixDecls SG).filter (fun d => (values SG d (sh "prefix")).length != 1)),
    ("prefix-datatype", (allValuesOf SG (sh "prefix")).filter (fun v => !isStr v)),
    ("namespace-count", (allPrefixDecls SG).filter (fun d => (values SG d (sh "namespace")).length != 1)),
    ("namespace-datatype", (allValuesOf SG (sh "namespace")).filter (fun v => !hasDatatype (xsd "anyURI") v)),
    ("prefixes-nodeKind", (allValuesOf SG (sh "prefixes")).filter (fun v => !v.isResource)),
    ("prefixes-duplicates", (spc ++ selectValidators SG ++ askValidators SG).filter (prefixConflict SG))
  ]

def sparqlRules3 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  let spc := sparqlConstraints P SG
  [
    ("Parameter-predicate-count", (paramDecls SG).filter (fun d => (values SG d (sh "path")).length != 1)),
    -- "At parameter declarations, the value of sh:path is an IRI."
    ("Parameter", (paramDecls SG).filter (fun d => !(values SG d (sh "path")).all Term.isIRI)),
    ("parameter-name-VARNAME", (paramDecls SG).filter (fun d => match parameterName SG d with
        | some n => !isVarname n
        | none => true)),
    ("parameter-name-not-in", (paramDecls SG).filter (fun d => match parameterName SG d with
        | some n => decide (n ∈ ["this", "shapesGraph", "currentShape", "path", "PATH", "value"])
        | none => false)),
    -- "A constraint component where two or more parameter declarations use the same parameter
    -- names is ill-formed."
    ("parameter-name-unique", (comps SG).filter (fun c =>
        let ns := (parameterDecls SG c).filterMap (parameterName SG)
        decide ((dedup ns).length ≠ ns.length))),
    ("optional-datatype", (paramDecls SG).filter (fun d => !(values SG d (sh "optional")).all isBool)),
    ("optional-maxCount", atMostOne SG (paramDecls SG) "optional"),
    -- "Every constraint component has at least one non-optional parameter."
    ("ConstraintComponent-parameter", (comps SG).filter (fun c =>
        !(parameterDecls SG c).any (fun d => !declOptional SG d)))
    -- "The values of sh:labelTemplate are strings (possibly with language tag)"
  ]

def sparqlRules4 : List RuleCheck :=
  let s := S P SG
  let ps := PS P SG
  let ns := NS P SG
  let isIRI : Term → Bool := Term.isIRI
  let isLit : Term → Bool := Term.isLiteral
  let isInt := hasDatatype (xsd "integer")
  let isBool := hasDatatype (xsd "boolean")
  let isStr := hasDatatype (xsd "string")
  let spc := sparqlConstraints P SG
  [
    ("labelTemplate-datatype", (allValuesOf SG (sh "labelTemplate")).filter (fun v => !isStringOrLang v)),
    ("nodeValidator-class", (allValuesOf SG (sh "nodeValidator")).filter (fun v =>
        !isShaclInstance SG v (sh "SPARQLSelectValidator"))),
    ("propertyValidator-class", (allValuesOf SG (sh "propertyValidator")).filter (fun v =>
        !isShaclInstance SG v (sh "SPARQLSelectValidator"))),
    ("SPARQLSelectValidator-select-count", (selectValidators SG).filter (fun x => (values SG x (sh "select")).length != 1)),
    ("validator-class", (askValidators SG).filter (fun v => !isShaclInstance SG v (sh "SPARQLAskValidator"))),
    ("ask-count", (askValidators SG).filter (fun x => (values SG x (sh "ask")).length != 1)),
    ("ask-datatype", valuesAre SG (askValidators SG) "ask" isStr),
    ("ask-sparql", (askValidators SG).filter (fun x => decide ("ask-sparql" ∈ askQueryProblems P SG x []))),
    ("pre-binding-limitations",
      (spc.filter (fun x => decide ("pre-binding-limitations" ∈
          selectQueryProblems P SG x ["this", "shapesGraph", "currentShape"]))) ++
      ((selectValidators SG).filter (fun x => decide ("pre-binding-limitations" ∈
          selectQueryProblems P SG x (["this", "shapesGraph", "currentShape"] ++ namesForValidator SG x)))) ++
      ((askValidators SG).filter (fun x => decide ("pre-binding-limitations" ∈
          askQueryProblems P SG x (["this", "shapesGraph", "currentShape", "value"] ++ namesForValidator SG x)))))
  ]

/-- Rules whose violation does not depend on other nodes being ill-formed.  Rule texts are
    quoted from Appendix B. -/
def directRules : List RuleCheck :=
  coreRules1 P SG ++ coreRules2 P SG ++ coreRules3 P SG ++ coreRules4 P SG ++
  (if P.sparqlOn then sparqlRules1 P SG ++ sparqlRules2 P SG ++ sparqlRules3 P SG ++ sparqlRules4 P SG else [])

/-- B Parameter-conformance: "Shapes that do not conform with the constraints declared for the
    parameters are ill-formed."  6.2.1: "The class sh:Parameter is defined as a SHACL subclass
    of sh:PropertyShape, and all properties that are applicable to property shapes may also be
    used for parameters."  Read as: a shape that has a value for the parameter of a declared
    component must conform, as focus node in the shapes graph, to the parameter declaration
    taken as a property shape (whose path is the parameter). -/
def parameterConformance : List Term :=
  if !P.sparqlOn then [] else
  (S P SG).filter (fun s => (paramDecls SG).any (fun d =>
    match declPath SG d with
    | some p => !(values SG s p).isEmpty &&
        (match conformsTo P SG SG (defaultFuel P SG) s d with
          | .ok true => false
          | _ => true)
    | none => false))

/-- Nodes violating some direct rule. -/
def directIllFormed : List Term :=
  dedup (((directRules P SG).flatMap (·.2)) ++ parameterConformance P SG)

/-- The shape-valued parameters whose values must be well-formed shapes: not-node,
    and-members-node, or-members-node, xone-members-node, node-node, property-node,
    qualifiedValueShape-node ("must be well-formed shapes"). -/
def shapeValues (s : Term) : List Term :=
  ["not", "node", "property", "qualifiedValueShape"].flatMap (fun p => values SG s (sh p)) ++
  ["and", "or", "xone"].flatMap (fun p => (values SG s (sh p)).flatMap (members SG))

/-- Ill-formedness propagated through the rules "... must be well-formed shapes": a node is
    ill-formed if it violates a direct rule or has an ill-formed shape as value of a
    shape-expecting parameter (closure in rounds). -/
def illFormedRounds : Nat → List Term → List Term
  | 0, acc => acc
  | n + 1, acc =>
    let nxt := dedup (acc ++ (S P SG).filter (fun s => (shapeValues SG s).any (fun v => decide (v ∈ acc))))
    if nxt.length = acc.length then acc else illFormedRounds n nxt

/-- The ill-formed nodes of the shapes graph. -/
def illFormedNodes : List Term := illFormedRounds P SG ((nodes SG).length + 2) (directIllFormed P SG)

/-- All violations as (rule id, node); the referential rules report the shape whose value is
    ill-formed. -/
def syntaxViolations : List (String × Term) :=
  let direct := (directRules P SG).flatMap (fun r => r.2.map (fun n => (r.1, n)))
  let pc := (parameterConformance P SG).map (fun n => ("Parameter-conformance", n))
  let ill := illFormedNodes P SG
  let refRule (id : String) (p : String) (viaList : Bool) : List (String × Term) :=
    ((S P SG).filter (fun s => (values SG s (sh p)).any (fun v =>
        if viaList then (members SG v).any (fun m => decide (m ∈ ill)) else decide (v ∈ ill)))).map
      (fun n => (id, n))
  direct ++ pc ++ refRule "not-node" "not" false ++ refRule "and-members-node" "and" true ++
    refRule "or-members-node" "or" true ++ refRule "xone-members-node" "xone" true ++
    refRule "node-node" "node" false ++ refRule "property-node" "property" false ++
    refRule "qualifiedValueShape-node" "qualifiedValueShape" false

/-- 1.3 "A shapes graph is ill-formed if it contains at least one ill-formed node." -/
def wellFormed : Bool := (illFormedNodes P SG).isEmpty

end

end Owl2Verify.SemWeb.Full.ShaclFull
