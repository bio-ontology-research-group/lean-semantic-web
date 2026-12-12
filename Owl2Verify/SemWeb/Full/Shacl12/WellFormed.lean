import Owl2Verify.SemWeb.Full.Shacl12.Rules

/-!
  Owl2Verify.SemWeb.Full.Shacl12.WellFormed

  The syntax rules of the SHACL 1.2 documents, as one executable checker returning the
  violated rules (rule id from the documents' summary tables, offending node):
  * SHACL 1.2 Core 6.12 "Summary of SHACL Syntax Rules" (shapes-graph rules; the few
    data-graph rules are in `dataGraphViolations`), and 1.3 "well-formed shapes graph";
  * SHACL 1.2 SPARQL Appendix B; Node Expressions Appendix A; Inference Rules Appendix A.
  1.3 "Nodes that violate any of these rules are called ill-formed. ... A shapes graph is
  well-formed if ... It contains no ill-formed nodes ... Its import closure ... satisfies the
  constraints defined by Section 3.4 of the OWL 2 syntax specification".
  Rules stated with SHOULD (xone-minListLength, in-minListLength) are returned separately by
  `recommendations`: "nodes that only violate such rules are not ill-formed".
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-- SPARQL query checks the syntax rules need (parameter: SPARQL 1.2 parsing).
    `selectThis`: valid SELECT projecting `this`; `selectOne`: valid SELECT projecting exactly
    one variable; `ask`, `construct`: valid queries; `pathOK`: PATH only in predicate
    positions; `info`: the pre-binding summary (Sparql.lean). -/
structure SparqlSyntax where
  selectThis : String → Bool := fun _ => true
  selectOne : String → Bool := fun _ => true
  ask : String → Bool := fun _ => true
  construct : String → Bool := fun _ => true
  pathOK : String → Bool := fun _ => true
  info : String → QueryInfo := fun _ => { hasMinus := false, valuesVars := [], asVars := [], hasService := false }
  permitService : Bool := true

/-- Literal datatype test. -/
def litDt (ds : List String) : Term → Bool
  | .lit l => decide (l.dt ∈ ds)
  | _ => false

def textDts : List String := [xsd "string", rdfNS ++ "dirLangString", rdfNS ++ "langString", rdfNS ++ "HTML"]

/-- "either IRIs or blank nodes that are well-formed SHACL lists where all members are IRIs" -/
def iriOrIriList (G : Graph) (v : Term) : Bool :=
  v.isIRI || (v.isBlank && match listMembers G v with | some ms => ms.all Term.isIRI | none => false)

def isIntLit (v : Term) : Bool := (intVal v).isSome
def isNonNegInt (v : Term) : Bool := match intVal v with | some i => 0 ≤ i | none => false

/-- 6.10.1.3 nodeKind-in. -/
def sevenKinds : List Term :=
  [sh "BlankNode", sh "IRI", sh "Literal", sh "BlankNodeOrIRI", sh "BlankNodeOrLiteral", sh "IRIOrLiteral", sh "TripleTerm"]
def fourKinds : List Term := [sh "BlankNode", sh "IRI", sh "Literal", sh "TripleTerm"]

/-- Expression environment for syntax checks (no oracles needed). -/
def syntaxEnv (P : Params) (SG : Graph) : ExprEnv := mkEnv P SG failOps

/-- Core 6.12 rules on shapes, as (id, checker on a shape).  The checker returns `true` when
    the shape satisfies the rule. -/
def coreShapeRules (P : Params) (SG : Graph) (params : List Term) : List (String × (Term → Bool)) :=
  let v := fun s p => values SG s (sh p)
  let le1 := fun s p => decide ((v s p).length ≤ 1)
  let all := fun s p (f : Term → Bool) => (v s p).all f
  let env := syntaxEnv P SG
  let wfE := isWfExpr env
  let isShp := fun x => x.isResource && isShape SG params x
  let nodeS := fun s => isNodeShape SG s
  let noVal := fun s p => (v s p).isEmpty
  let isList := fun x => isShaclList SG x
  let mem := fun x => members SG x
  [ ("multiple-parameters", fun s => (coreComponents.filter (fun c => c.params.length > 1)).all (fun c =>
        c.params.all (fun p => (values SG s p).length ≤ 1))),
    ("targetNode-nodeKind", fun s => all s "targetNode" wfE),
    ("targetClass-nodeKind", fun s => all s "targetClass" Term.isIRI),
    ("targetSubjectsOf-nodeKind", fun s => all s "targetSubjectsOf" Term.isIRI),
    ("targetObjectsOf-nodeKind", fun s => all s "targetObjectsOf" Term.isIRI),
    ("targetWhere-node", fun s => all s "targetWhere" isShp),
    ("severity-maxCount", fun s => le1 s "severity"),
    ("severity-nodeKind", fun s => all s "severity" Term.isIRI),
    ("severity-reifier-maxCount", fun s => (constraintsOf SG coreComponents s).all (fun c =>
        (reifierValues SG s c (sh "severity")).length ≤ 1)),
    ("message-datatype", fun s => all s "message" (litDt textDts)),
    ("deactivated-maxCount", fun s => le1 s "deactivated"),
    ("deactivated-datatype", fun s => all s "deactivated" (fun e => wfE e &&
        (!isConstantExpr e || e = trueT || e = falseT))),
    ("deactivated-reifier-maxCount", fun s => SG.all (fun t => t.s ≠ s || !decide (t.p ∈ params) ||
        ((reifiersOf SG t).filter (fun r => !(values SG r (sh "deactivated")).isEmpty)).length ≤ 1)),
    ("condition-node", fun s => all s "condition" isShp),
    ("path-maxCount", fun s => le1 s "path"),
    ("path-node", fun s => all s "path" (isWfPath SG)),
    ("path-values", fun s => le1 s "values" && all s "values" wfE),
    ("path-defaultValue", fun s => le1 s "defaultValue" && all s "defaultValue" wfE),
    ("path-values-iri", fun s => (noVal s "values" && noVal s "defaultValue") || all s "path" Term.isIRI),
    ("class-nodeKind", fun s => all s "class" (iriOrIriList SG)),
    ("datatype-maxCount", fun s => le1 s "datatype"),
    ("datatype-nodeKind", fun s => all s "datatype" (iriOrIriList SG)),
    ("nodeKind-maxCount", fun s => le1 s "nodeKind"),
    ("nodeKind-nodeKind", fun s => all s "nodeKind" (iriOrIriList SG)),
    ("nodeKind-in", fun s => all s "nodeKind" (fun k =>
        if k.isIRI then decide (k ∈ sevenKinds) else (mem k).all (fun m => decide (m ∈ fourKinds)))),
    ("minCount-scope", fun s => !nodeS s || noVal s "minCount"),
    ("minCount-maxCount", fun s => le1 s "minCount"),
    ("minCount-datatype", fun s => all s "minCount" isIntLit),
    ("maxCount-scope", fun s => !nodeS s || noVal s "maxCount"),
    ("maxCount-maxCount", fun s => le1 s "maxCount"),
    ("maxCount-datatype", fun s => all s "maxCount" isIntLit),
    ("minExclusive-nodeKind", fun s => all s "minExclusive" Term.isLiteral),
    ("minExclusive-maxCount", fun s => le1 s "minExclusive"),
    ("minInclusive-nodeKind", fun s => all s "minInclusive" Term.isLiteral),
    ("minInclusive-maxCount", fun s => le1 s "minInclusive"),
    ("maxExclusive-nodeKind", fun s => all s "maxExclusive" Term.isLiteral),
    ("maxExclusive-maxCount", fun s => le1 s "maxExclusive"),
    ("maxInclusive-nodeKind", fun s => all s "maxInclusive" Term.isLiteral),
    ("maxInclusive-maxCount", fun s => le1 s "maxInclusive"),
    ("minLength-datatype", fun s => all s "minLength" isIntLit),
    ("minLength-maxCount", fun s => le1 s "minLength"),
    ("maxLength-datatype", fun s => all s "maxLength" isIntLit),
    ("maxLength-maxCount", fun s => le1 s "maxLength"),
    ("pattern-datatype", fun s => all s "pattern" isStringLit),
    ("flags-datatype", fun s => all s "flags" isStringLit),
    ("singleLine-datatype", fun s => all s "singleLine" isBoolLit),
    ("singleLine-maxCount", fun s => le1 s "singleLine"),
    ("languageIn-node", fun s => all s "languageIn" isList),
    ("languageIn-members-datatype", fun s => all s "languageIn" (fun l => (mem l).all isStringLit)),
    ("languageIn-maxCount", fun s => le1 s "languageIn"),
    ("uniqueLang-datatype", fun s => all s "uniqueLang" isBoolLit),
    ("uniqueLang-maxCount", fun s => le1 s "uniqueLang"),
    ("uniqueLang-scope", fun s => !nodeS s || noVal s "uniqueLang"),
    ("memberShape-node", fun s => all s "memberShape" (fun x => isShp x && isNodeShape SG x)),
    ("minListLength-datatype", fun s => all s "minListLength" isIntLit),
    ("minListLength-minInclusive", fun s => all s "minListLength" isNonNegInt),
    ("minListLength-maxCount", fun s => le1 s "minListLength"),
    ("maxListLength-datatype", fun s => all s "maxListLength" isIntLit),
    ("maxListLength-minInclusive", fun s => all s "maxListLength" isNonNegInt),
    ("maxListLength-maxCount", fun s => le1 s "maxListLength"),
    ("uniqueMembers-datatype", fun s => all s "uniqueMembers" isBoolLit),
    ("uniqueMembers-maxCount", fun s => le1 s "uniqueMembers"),
    ("equals-nodeKind", fun s => all s "equals" (isWfPath SG)),
    ("disjoint-nodeKind", fun s => all s "disjoint" (isWfPath SG)),
    ("subsetOf-nodeKind", fun s => all s "subsetOf" (isWfPath SG)),
    ("lessThan-nodeKind", fun s => all s "lessThan" (isWfPath SG)),
    ("lessThan-scope", fun s => !nodeS s || noVal s "lessThan"),
    ("lessThanOrEquals-nodeKind", fun s => all s "lessThanOrEquals" (isWfPath SG)),
    ("lessThanOrEquals-scope", fun s => !nodeS s || noVal s "lessThanOrEquals"),
    ("not-node", fun s => all s "not" isShp),
    ("and-node", fun s => all s "and" isList),
    ("and-members-node", fun s => all s "and" (fun l => (mem l).all isShp)),
    ("or-node", fun s => all s "or" isList),
    ("or-members-node", fun s => all s "or" (fun l => (mem l).all isShp)),
    ("xone-node", fun s => all s "xone" isList),
    ("xone-members-node", fun s => all s "xone" (fun l => (mem l).all isShp)),
    ("node-node", fun s => all s "node" (fun x => isShp x && isNodeShape SG x)),
    ("property-node", fun s => all s "property" (fun x => isShp x && isPropertyShape SG x)),
    ("someValue-shape", fun s => all s "someValue" isShp),
    ("qualifiedValueShape-node", fun s => all s "qualifiedValueShape" isShp),
    ("qualifiedValueShape-scope", fun s => !nodeS s || noVal s "qualifiedValueShape"),
    ("qualifiedValueShapesDisjoint-datatype", fun s => all s "qualifiedValueShapesDisjoint" isBoolLit),
    ("qualifiedMinCount-datatype", fun s => all s "qualifiedMinCount" isIntLit),
    ("qualifiedMaxCount-datatype", fun s => all s "qualifiedMaxCount" isIntLit),
    ("reifierShape-node", fun s => all s "reifierShape" (fun x => isShp x && isNodeShape SG x) &&
        (noVal s "reifierShape" || all s "path" Term.isIRI)),
    ("reificationRequired-datatype", fun s => all s "reificationRequired" isBoolLit),
    ("closed-datatype", fun s => all s "closed" (fun x => isBoolLit x || x = sh "ByTypes")),
    ("ignoredProperties-node", fun s => all s "ignoredProperties" isList),
    ("ignoredProperties-members-nodeKind", fun s => all s "ignoredProperties" (fun l => (mem l).all Term.isIRI)),
    ("in-node", fun s => all s "in" isList),
    ("in-maxCount", fun s => le1 s "in"),
    ("rootClass-nodeKind", fun s => all s "rootClass" (iriOrIriList SG)),
    ("uniqueValuesFor-node", fun s => all s "uniqueValuesFor" (iriOrIriList SG)) ]

/-- Core 6.12 rules that are not about a single shape's values. -/
def coreGraphRules (SG : Graph) : List (String × Term) :=
  ((allSubjectsOf SG (sh "entailment")).filter (fun s => !(values SG s (sh "entailment")).all Term.isIRI)).map (("entailment-nodeKind", ·)) ++
  ((nodes SG).filter (fun s =>
      (isShaclInstance SG s (sh "NodeShape") || isShaclInstance SG s (sh "PropertyShape")) &&
      isShaclInstance SG s (rdfs "Class") && !s.isIRI)).map (("implicit-targetClass-nodeKind", ·)) ++
  ((nodes SG).filter (fun s => isShaclInstance SG s (sh "NodeShape") && !(values SG s (sh "path")).isEmpty)).map
    (("NodeShape-path-maxCount", ·)) ++
  ((nodes SG).filter (fun s => isShaclInstance SG s (sh "PropertyShape") && (values SG s (sh "path")).length ≠ 1)).map
    (("PropertyShape-path-minCount", ·)) ++
  ((allSubjectsOf SG (sh "dataGraph")).filter (fun s => !(values SG s (sh "dataGraph")).all Term.isIRI)).map
    (("dataGraph-nodeKind", ·))

/-- Core 6.12 rules that apply to the data graph ("A few rules, such as those for sh:shapesGraph
    and sh:shape, apply to triples in the data graph instead"). -/
def dataGraphViolations (DG : Graph) : List (String × Term) :=
  let bad := fun (id : String) (p : Term) (f : Term → Bool) =>
    ((allSubjectsOf DG p).filter (fun s => !(values DG s p).all f)).map ((id, ·))
  bad "shape-nodeKind" (sh "shape") Term.isIRI ++
  bad "shapesGraph-nodeKind" (sh "shapesGraph") Term.isIRI ++
  bad "incomplete-datatype" (sh "incomplete") isBoolLit ++
  bad "incompleteURIStart-datatype" (sh "incompleteURIStart") isBoolLit ++
  ((allSubjectsOf DG (sh "incompleteURIStart")).filter (fun s => !s.isIRI)).map (("incompleteURIStart-subject", ·))

/-- Node Expressions Appendix A and 7: node expressions in the shapes graph are well-formed;
    custom function declarations are well-formed. -/
def nodeExprViolations (P : Params) (SG : Graph) : List (String × Term) :=
  let env := syntaxEnv P SG
  let chk := fun (id : String) (p : Term) =>
    ((allSubjectsOf SG p).filter (fun s => !(values SG s p).all (isWfExpr env))).map ((id, ·))
  chk "expression-scope" (sh "expression") ++ chk "nodeByExpression-scope" (sh "nodeByExpression") ++
  ((customNamedFns SG).filter (fun f => !customNamedFnOK SG f)).map (("CustomNamedParameterFunction-syntax", ·)) ++
  ((customListFns SG).filter (fun f => !customListFnOK SG f)).map (("CustomListParameterFunction-syntax", ·)) ++
  (if keyParamsDisjoint SG then [] else [("CustomNamedParameterFunction-syntax", sh "keyParameter")])

/-- SHACL-SPARQL Appendix B. -/
def sparqlViolations (P : Params) (SS : SparqlSyntax) (SG : Graph) : List (String × Term) :=
  let v := fun s p => values SG s (sh p)
  let decls := allValuesOf SG (sh "declare")
  let cons := allValuesOf SG (sh "sparql")
  let selVals := allValuesOf SG (sh "nodeValidator") ++ allValuesOf SG (sh "propertyValidator")
  let askVals := allValuesOf SG (sh "validator")
  let comps := (nodes SG).filter (fun c => c.isIRI && isShaclInstance SG c (sh "ConstraintComponent"))
  let queryNodes := cons ++ selVals ++ askVals
  let txt := fun (q : Term) (p : String) => ((v q p).head?.bind lexOf).map (prefixedQuery SG q)
  let r := fun (id : String) (xs : List Term) (f : Term → Bool) => (xs.filter (fun x => !f x)).map ((id, ·))
  r "prefix-count" decls (fun d => (v d "prefix").length = 1) ++
  r "prefix-datatype" decls (fun d => (v d "prefix").all isStringLit) ++
  r "namespace-count" decls (fun d => (v d "namespace").length = 1) ++
  r "namespace-datatype" decls (fun d => (v d "namespace").all (litDt [xsd "anyURI", xsd "string"])) ++
  r "declare-nodeKind" decls (isPrefixDecl SG) ++
  r "prefixes-nodeKind" (allValuesOf SG (sh "prefixes")) Term.isResource ++
  r "prefixes-duplicates" (queryNodes ++ allSubjectsOf SG (sh "select")) (fun q => !prefixesClash SG q) ++
  r "sparql-nodeKind" cons Term.isResource ++
  r "SPARQLConstraint-select-count" cons (fun q => (v q "select").length = 1) ++
  r "SPARQLConstraint-select-datatype" cons (fun q => (v q "select").all isStringLit) ++
  r "select-query-valid / select-query-this" cons (fun q => match txt q "select" with
    | some t => SS.selectThis t | none => true) ++
  r "SPARQLConstraint-message-datatype" cons (fun q => (v q "message").all (litDt textDts)) ++
  r "SPARQLConstraint-deactivated-maxCount" cons (fun q => (v q "deactivated").length ≤ 1) ++
  r "SPARQLConstraint-severity" cons (fun q => (v q "severity").length ≤ 1 && (v q "severity").all Term.isIRI) ++
  r "PATH-position" (cons ++ selVals) (fun q => match txt q "select" with
    | some t => SS.pathOK t | none => true) ++
  r "Parameter / parameter-name-* / optional-* / ConstraintComponent-parameter" comps (componentParamsOK SG) ++
  r "labelTemplate-datatype" comps (fun c => (v c "labelTemplate").all
      (litDt [xsd "string", rdfNS ++ "langString", rdfNS ++ "dirLangString"])) ++
  r "nodeValidator-class / propertyValidator-class" selVals (fun x => isShaclInstance SG x (sh "SPARQLSelectValidator")) ++
  r "SPARQLSelectValidator-select-count" selVals (fun q => (v q "select").length = 1) ++
  r "SPARQLSelectValidator-select-datatype" selVals (fun q => (v q "select").all isStringLit) ++
  r "SPARQLSelectValidator-select-query-*" selVals (fun q => match txt q "select" with
    | some t => SS.selectThis t | none => true) ++
  r "validator-class" askVals (fun x => isShaclInstance SG x (sh "SPARQLAskValidator")) ++
  r "ask-count" askVals (fun q => (v q "ask").length = 1) ++
  r "ask-datatype" askVals (fun q => (v q "ask").all isStringLit) ++
  r "ask-sparql" askVals (fun q => match txt q "ask" with | some t => SS.ask t | none => true) ++
  r "resultAnnotation-nodeKind" (allValuesOf SG (sh "resultAnnotation")) Term.isResource ++
  r "annotationProperty" (allValuesOf SG (sh "resultAnnotation")) (fun a =>
      (v a "annotationProperty").length = 1 && (v a "annotationProperty").all Term.isIRI) ++
  r "annotationVarName" (allValuesOf SG (sh "resultAnnotation")) (fun a =>
      (v a "annotationVarName").length ≤ 1 && (v a "annotationVarName").all isStringLit) ++
  r "pre-binding-limitations" queryNodes (fun q =>
      let pnames := comps.flatMap (fun c => (v c "parameter").filterMap (paramName SG))
      let pb := potentiallyPrebound (decide (q ∈ askVals)) pnames []
      match txt q "select", txt q "ask" with
      | some t, _ => prebindingOK SS.permitService pb (SS.info t)
      | none, some t => prebindingOK SS.permitService pb (SS.info t)
      | none, none => true) ++
  -- 4.2.1 "Shapes that do not conform with the constraints declared for the parameters are
  -- ill-formed." (the parameter declarations are property shapes; checked with the shapes
  -- graph as data graph)
  (comps.flatMap (fun c => (v c "parameter").flatMap (fun d =>
    (v d "path").flatMap (fun p => (allSubjectsOf SG p).filter (fun s =>
      !(match conformsTo { P with sparqlOn := false } SG SG s d with | .ok b => b | .error _ => false)))))).map
    (("Parameter-conformance", ·))

/-- Inference Rules Appendix A. -/
def rulesViolations (P : Params) (SS : SparqlSyntax) (SG : Graph) : List (String × Term) :=
  let v := fun s p => values SG s (sh p)
  let env := syntaxEnv P SG
  let rules := rulesOf SG
  let r := fun (id : String) (xs : List Term) (f : Term → Bool) => (xs.filter (fun x => !f x)).map ((id, ·))
  let sparqlRules := rules.filter (fun x => isShaclInstance SG x (sh "SPARQLRule"))
  let tripleRules := rules.filter (fun x => isShaclInstance SG x (sh "TripleRule"))
  let tmpls := (nodes SG).filter (fun x => isShaclInstance SG x (sh "SPARQLRuleTemplate"))
  let numDt := litDt [xsd "integer", xsd "decimal"]
  r "rule-type" rules (fun x => (values SG x (rdf "type")).any Term.isIRI) ++
  r "rule" (allSubjectsOf SG (sh "rule")) Term.isIRI ++
  r "rule-object" (allValuesOf SG (sh "rule")) (fun x => isShaclInstance SG x (sh "Rule")) ++
  r "deactivated-maxCount" rules (fun x => (v x "deactivated").length ≤ 1) ++
  r "deactivated-in" rules (fun x => (v x "deactivated").all (fun t => t = trueT || t = falseT)) ++
  r "rule-layer-maxCount" rules (fun x => (v x "layer").length ≤ 1) ++
  r "rule-layer-datatype" rules (fun x => (v x "layer").all numDt) ++
  r "rule-order-maxCount" rules (fun x => (v x "order").length ≤ 1) ++
  r "rule-order-datatype" rules (fun x => (v x "order").all numDt) ++
  r "run-once-maxCount" rules (fun x => (v x "runOnce").length ≤ 1) ++
  r "run-once-datatype" rules (fun x => (v x "runOnce").all isBoolLit) ++
  r "expectedPredicate-nodeKind" rules (fun x => (v x "expectedPredicate").all Term.isIRI) ++
  r "RuleSet-nodeKind" ((nodes SG).filter (fun x => isShaclInstance SG x (sh "RuleSet"))) Term.isIRI ++
  r "hasRule" (allValuesOf SG (sh "hasRule")) (fun x => isShaclInstance SG x (sh "Rule")) ++
  r "includesRuleSet-nodeKind" (allValuesOf SG (sh "includesRuleSet")) Term.isIRI ++
  r "ruleProcessor" (allValuesOf SG (sh "ruleProcessor")) (fun x => x.isIRI || isStringLit x) ++
  r "construct-count" sparqlRules (fun x => (v x "construct").length = 1) ++
  r "construct-datatype" sparqlRules (fun x => (v x "construct").all isStringLit) ++
  r "construct-query-valid" sparqlRules (fun x => match (v x "construct").head?.bind lexOf with
    | some t => SS.construct (prefixedQuery SG x t) | none => true) ++
  r "TripleRule-subject/predicate/object" tripleRules (fun x =>
    ["subject", "predicate", "object"].all (fun p => (v x p).length ≤ 1 && (v x p).all (isWfExpr env))) ++
  r "SPARQLRuleTemplate-nodeKind" tmpls Term.isIRI ++
  r "SPARQLRuleTemplate-subClassOf" tmpls (fun x => isShaclSubclass SG x (sh "Rule")) ++
  r "SPARQLRuleTemplate-construct" tmpls (fun x => (v x "construct").length = 1 && (v x "construct").all isStringLit) ++
  r "SPARQLRuleTemplate-parameter" tmpls (fun x => (v x "parameter").all (fun d =>
      match paramName SG d with
      | some n => isVarname n && !decide (n ∈ reservedParamNames)
      | none => false))

/-- All syntax-rule violations of a shapes graph (Core always; the other documents when the
    processor supports them; rules when `rulesOn`). -/
def violations (P : Params) (SS : SparqlSyntax) (rulesOn : Bool) (SG0 : Graph) : List (String × Term) :=
  let SG := withVocab P.vocab SG0
  let params := paramsInUse P SG
  let shapes := shapesOf SG params
  let perShape := (coreShapeRules P SG params).flatMap (fun rl =>
    (shapes.filter (fun s => !rl.2 s)).map (fun s => (rl.1, s)))
  perShape ++ coreGraphRules SG ++
  (if P.lib then nodeExprViolations P SG else []) ++
  (if P.sparqlOn then sparqlViolations P SS SG else []) ++
  (if rulesOn then rulesViolations P SS SG else [])

/-- The SHOULD rules (not making nodes ill-formed): xone-minListLength, in-minListLength. -/
def recommendations (P : Params) (SG0 : Graph) : List (String × Term) :=
  let SG := withVocab P.vocab SG0
  let shapes := shapesOf SG (paramsInUse P SG)
  (shapes.filter (fun s => (values SG s (sh "xone")).any (fun l => (members SG l).isEmpty))).map (("xone-minListLength", ·)) ++
  (shapes.filter (fun s => (values SG s (sh "in")).any (fun l => (members SG l).isEmpty))).map (("in-minListLength", ·))

/-- Core 1.3 "A shapes graph is well-formed if all of the following conditions hold: 1. It
    contains no ill-formed nodes ... 2. Its import closure ... satisfies the constraints defined
    by Section 3.4 of the OWL 2 syntax specification".  The shapes graph is the merged import
    closure of `root` in the store. -/
def wellFormedShapesGraph (P : Params) (SS : SparqlSyntax) (rulesOn : Bool) (st : Store) (root : Term) : Bool :=
  (violations P SS rulesOn (importedGraph st root)).isEmpty && importClosureOK st root

/-- Core 6.11.4 (informative) "The value of sh:codeIdentifier is a literal with datatype
    xsd:string where the string matches the regular expression ^[a-zA-Z_][a-zA-Z0-9_]*$." -/
def codeIdentifierOK (v : Term) : Bool :=
  isStringLit v && match (lexOf v).map String.toList with
  | some (c :: cs) => (c.isAlpha || c = '_') && cs.all (fun d => d.isAlphanum || d = '_')
  | _ => false

/-- Core 6.11 (informative) recommendations on non-validating properties: sh:name, sh:intent,
    sh:agentInstruction text datatypes, sh:description text datatypes, at most one
    sh:codeIdentifier matching the pattern, at most one IRI sh:codeType, sh:unit string /
    language-tagged literals or IRIs, sh:order xsd:decimal or xsd:integer. -/
def nonValidatingIssues (SG : Graph) : List (String × Term) :=
  let r := fun (id : String) (p : String) (f : Term → Bool) =>
    ((allSubjectsOf SG (sh p)).filter (fun s => !(values SG s (sh p)).all f)).map ((id, ·))
  let txt3 := litDt [xsd "string", rdfNS ++ "dirLangString", rdfNS ++ "langString"]
  r "name" "name" txt3 ++ r "description" "description" (litDt textDts) ++
  r "intent" "intent" txt3 ++ r "agentInstruction" "agentInstruction" txt3 ++
  ((allSubjectsOf SG (sh "codeIdentifier")).filter (fun s => match values SG s (sh "codeIdentifier") with
    | [v] => !codeIdentifierOK v | _ => true)).map (("codeIdentifier", ·)) ++
  ((allSubjectsOf SG (sh "codeType")).filter (fun s => match values SG s (sh "codeType") with
    | [v] => !v.isIRI | _ => true)).map (("codeType", ·)) ++
  r "unit" "unit" (fun v => v.isIRI || txt3 v) ++
  r "order" "order" (litDt [xsd "decimal", xsd "integer"])

end Owl2Verify.SemWeb.Full.Shacl12
