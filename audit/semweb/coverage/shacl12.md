# SHACL 1.2 (Core, SPARQL-Related Features, Node Expressions, Inference Rules): Lean translation coverage

Scope, as set by the task: everything that is new or changed in SHACL 1.2 relative to SHACL 1.0
(W3C Recommendation 20 July 2017), with SHACL 1.2 Core as the main document, then the SPARQL,
Node Expressions and Inference Rules documents. Unchanged SHACL 1.0 material is translated only
where the new material needs it (value nodes, paths, the 1.0 components that 1.2 changes or that
the examples use); the full SHACL 1.0 translation is the separate ShaclFull module.

## Documents

All four are W3C Working Drafts (not Recommendations); the versions saved and translated are:

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| SHACL 1.2 Core | W3C Working Draft 4 December 2026 | https://www.w3.org/TR/shacl12-core/ | semweb-audit-scratch/full/shacl12/src/shacl12-core.html |
| SHACL 1.2 SPARQL-Related Features | W3C Working Draft 19 November 2026 | https://www.w3.org/TR/shacl12-sparql/ | src/shacl12-sparql.html |
| SHACL 1.2 Node Expressions | W3C Working Draft 16 November 2026 | https://www.w3.org/TR/shacl12-node-expr/ | src/shacl12-node-expr.html |
| SHACL 1.2 Inference Rules | W3C Working Draft 9 December 2026 | https://www.w3.org/TR/shacl12-inference-rules/ | src/shacl12-inference-rules.html |
| Shapes Constraint Language (SHACL), baseline for the diff | W3C Recommendation 20 July 2017 | https://www.w3.org/TR/shacl/ | src/shacl.html |

Notes on the addresses: https://www.w3.org/TR/shacl12-rules/ (named in the task) now redirects
to "SPARQL 1.2 RL" (W3C Working Draft 7 December 2026, saved as src/shacl12-rules.html), a
separate Datalog-style rule language that is not part of SHACL; it is not translated (omitted:
not a SHACL document). The SHACL rules document is "SHACL 1.2 Inference Rules" at the address
above; its editor's draft address https://w3c.github.io/data-shapes/shacl12-rules/ returned 404
(src/shacl12-rules-ed.html). Text dumps used for line references: src/*.s.txt.

Definitions copied (not imported) from Owl2Verify/SemWeb/Full/ShaclFull/Rdf.lean and adapted:
`dedup`, `reachRounds`, `listMembersAux`, the SHACL subclass/type/instance functions, the
VARNAME and NCName character classes (Shacl12/Rdf.lean); the `Params`-as-structure design and
"fuel exhausted = failure" convention follow ShaclFull/Validate.lean.

### Section-by-section diff against SHACL 1.0 (what 1.2 adds or changes)

Core (from 6.18 "Changes" plus reading the sections): node expressions in Core (sh:targetNode,
sh:deactivated, sh:defaultValue, new sh:values); new components sh:singleLine, sh:someValue,
sh:memberShape, sh:minListLength, sh:maxListLength, sh:uniqueMembers, sh:subsetOf,
sh:reifierShape (+ sh:reificationRequired), sh:rootClass, sh:uniqueValuesFor; sh:ShapeClass;
where targets (sh:targetWhere) and explicit shape targets (sh:shape); property pair components
take paths; sh:closed sh:ByTypes; list values for sh:class, sh:datatype, sh:nodeKind; node kind
sh:TripleTerm; subClassOfInShapesGraph (6.4); sh:order integers; sh:conformanceDisallows and the
conformance-disallow set; severities sh:Trace, sh:Debug; per-constraint sh:severity, sh:message,
sh:deactivated on reifiers; conditions (sh:condition); sh:conformsToShapesGraph, sh:dataGraph,
sh:DataGraph / sh:ShapesGraph; sh:uniqueLang with base direction; incomplete data;
sh:nodeAssignmentCount, sh:assignment, sh:ShapeAssignment; well-formedness with OWL import
closure, owl:versionIRI; "refers" extended (sh:targetWhere, sh:condition) and the shape-expecting
list (sh:memberShape, sh:reifierShape, sh:someValue); SPARQL validators moved out of Core;
sh:codeIdentifier, sh:codeType, sh:unit, sh:intent, sh:agentInstruction (informative); changed
meaning of sh:name/sh:description; SHACL-AF features moved to the other three documents.
SPARQL (Appendix F): SPARQL targets and sh:SPARQLFunction removed; custom functions via node
expressions (7); rules moved out; rdf:HTML / rdf:dirLangString messages; sh:SelectExpression and
sh:SPARQLExprExpression; result annotations; VALUES restriction only for pre-bound variables;
SERVICE conditional; $shapesGraph/$currentShape removed; sh:severity on SPARQL constraints;
default prefixes from sh:ShapesGraph.  Node Expressions and Inference Rules are new documents.

## Summary

- Items: 169 rows (normative items, or groups of syntax rules); 159 are normative and 10 are informative.
- Status: full 133, simplified 13, parameter 13, omitted 0, informative 10.
- Lean: 3,767 lines in 13 files (Owl2Verify/SemWeb/Full/Shacl12.lean and
  Owl2Verify/SemWeb/Full/Shacl12/{Rdf, Syntax, NodeExpr, Validate, Sparql, Rules, WellFormed,
  Report, ExamplesCore, ExamplesExpr, ExamplesRules, Facts}.lean); largest file 839 lines.
- Checks: 8 theorems and 69 `example`s (all by `decide`, `decide +kernel`, `rfl` or `simp`).
- Three most important limits:
  1. Recursion is unfolded to a bounded depth (|shapes graph| + 2); beyond that the result is a
     failure. For non-recursive shapes graphs this bound is enough except for the
     sibling-shape gap (Observation 3), where the documents themselves fix no result.
  2. SPARQL is a parameter: parsing, SELECT/ASK/CONSTRUCT evaluation, SPARQL functions,
     ordering, comparisons (`<`, `<=`), REGEX and aggregates are supplied by the caller; only the
     glue (pre-binding restrictions, Values Insertion on a small algebra, result mapping,
     prefixes, PATH substitution as a parameter) is translated.
  3. Results are Lean records, not an RDF results graph: no sh:detail, sh:resultPath points to the
     shapes-graph path node instead of a deep copy, and message templates ({?var}) are not
     substituted; datatype well-typedness is built in only for xsd:integer, xsd:decimal and
     xsd:boolean (the rest is a parameter).

## Coverage table

Files: Rdf = Shacl12/Rdf.lean, Syn = Syntax.lean, NE = NodeExpr.lean, Val = Validate.lean,
Sp = Sparql.lean, Ru = Rules.lean, WF = WellFormed.lean, Rep = Report.lean.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Core 1.3 | well-formed shapes graph (no ill-formed nodes, import closure) | WF.wellFormedShapesGraph | full | syntax rules + importClosureOK |
| Core 1.4 | RDF 1.2 terms: triple terms, base direction | Rdf.Term, Rdf.Literal | full | |
| Core 1.4 | SHACL lists | Rdf.listMembers, isShaclList | full | copied, cycle-safe |
| Core 1.4 | SHACL type / instance / subclass | Rdf.shaclTypesIn, isShaclInstanceIn, isShaclSubclass | full | copied |
| Core 1.4 | vocabulary subclass axioms (sh:ShapeClass ⊑ sh:NodeShape, rdfs:Class; sh:Parameter ⊑ sh:PropertyShape; rule classes) | Syn.vocabAxioms, withVocab | simplified | Params.vocab, default on; Observation 1 |
| Core 3.1 | definition of shape (incl. sh:condition values, sh:targetWhere subjects) | Syn.isShape, shapesOf | full | Observation 2 |
| Core 3.1.1 | constraints, parameters, mandatory/optional | Syn.Constraint, constraintsOf, Component | simplified | multi-parameter components take first values |
| Core 3.1.2 | focus nodes | Val.Ops.focusOf, ruleFocusNodes | full | |
| Core 3.1.3 | target = union of targets | Val.targetsWith, targetOf | full | |
| Core 3.1.3.1 | node targets as node expressions | Val.targetsWith | full | evalExpr with focus = shape |
| Core 3.1.3.2 | class-based targets (with 6.4) | Val.targetsWith | full | |
| Core 3.1.3.3 | implicit class targets and sh:ShapeClass | Val.targetsWith | full | Examples 10, 11 |
| Core 3.1.3.4 | subjects-of targets | Val.targetsWith | full | Example 12 |
| Core 3.1.3.5 | objects-of targets | Val.targetsWith | full | Example 13 |
| Core 3.1.3.6 | where targets | Val.targetsWith | full | all nodes of DG; Example 14 |
| Core 3.1.3.7 | explicit shape targets sh:shape | Val.targetsWith | full | Example 15 |
| Core 3.1.4 | shape severity, at most one | Val.shapeSeverity, WF severity-* | full | |
| Core 3.1.4 | severity on reifiers of constraint triples | Val.reifierValues, resultSeverity | full | Example 17 |
| Core 3.1.4 | severities sh:Trace, sh:Debug, any IRI | Val.Params.disallowed | full | any IRI accepted |
| Core 3.1.5 | messages of shape copied to results | Val.resultMessages | full | Example 16 |
| Core 3.1.5 | messages on reifiers, precedence | Val.resultMessages, Facts.messages_reifier_first | full | Example 18 |
| Core 3.1.6 | deactivated shapes (node expression) | Val.stepOps | full | Example 19 |
| Core 3.1.6 | deactivated constraints via reifiers | Val.reifierDeactivations | full | Example 20 |
| Core 3.1.7 | conditions: meet all, else empty results | Val.stepOps, conditionsOf | full | Examples 21, 22 |
| Core 3.1.7 | failure of a condition check propagates | Val.stepOps | full | |
| Core 3.1.7 | superclass conditions for NodeShape+Class conditions | Val.conditionsOf | full | |
| Core 3.2 / 3.3 | node shapes, property shapes | Syn.isNodeShape, isPropertyShape | full | |
| Core 3.3.1 | property paths (all forms) | Syn.Path, parsePath, isWfPath | full | sequence base case per SHACL-4 |
| Core 3.3.1 | path mapping | Syn.pathValues | full | |
| Core 3.3.1 | SPARQL path syntax | Syn.Path.toSparql | full | |
| Core 3.3.2 | non-validating property shape characteristics | WF.nonValidatingIssues | informative | Core 6.11 (the section that holds these characteristics) states "This section is non-normative"; the checks in WF.nonValidatingIssues are kept as extra |
| Core 6.1 | shapes graph, owl:imports closure, owl:versionIRI resolution | Syn.Store, importClosure, seriesIRI, importedGraph | full | |
| Core 6.1 | OWL 2 Structural Spec 3.4 import closure constraints | Syn.importClosureOK | simplified | version-series uniqueness only |
| Core 6.2 | data graph, sh:DataGraph; owl:imports not followed | Rep.linkedDataGraph | full | |
| Core 6.3 | results graph | Rep.Report | simplified | Lean record, not RDF |
| Core 6.4 | subClassOfInShapesGraph | Val.Params.subClassOfInShapesGraph | full | |
| Core 6.5 | sh:shapesGraph links (with version IRIs, imports) | Rep.linkedShapesGraph | full | |
| Core 6.6 | sh:dataGraph links (imports not followed) | Rep.linkedDataGraph | full | |
| Core 6.7 | validation of focus node / data graph / shapes graph | Val.validateFocus, validateShape, validateGraph | full | |
| Core 6.7.1 | failures | Rdf.Outcome | full | Except String |
| Core 6.7.3 | refers (incl. targetWhere, condition, new shape params) | Syn.refers, isRecursiveShape | full | Observation 3 |
| Core 6.7.3 | recursion undefined, may fail | Val.Params.failOnRecursion, opsAt | parameter | the text defines "refers" and "recursive shape" (translated) and leaves validation with recursion undefined ("may ... produce a failure"); Val.Params.failOnRecursion and the bounded unfolding are one allowed behaviour (Observation 3) Status parameter: the text leaves this to implementations; the implementation's choice is an explicit argument. |
| Core 6.8 | conformance with disallowed set, failure | Val.conformsOf, conformsTo | full | |
| Core 6.8 | same set for nested checks | Val.stepOps | full | |
| Core 6.8.1 | sh:conformsToShapesGraph | — | informative | a MAY for data graphs to declare the property, with domain and range; the semantics are in SHACL 1.2 Profiling, not in the saved texts |
| Core 6.9 | validation report | Rep.validationReport, mkReport | simplified | record |
| Core 6.9.1.1 | sh:conforms | Rep.mkReport | full | |
| Core 6.9.1.2 | conformance-disallow set, default, listed when non-default | Rep.mkReport, Facts | full | Example 29 |
| Core 6.9.1.3 | sh:result | Rep.Report.results | full | |
| Core 6.9.1.4 | sh:shapesGraphWellFormed | Rep.validationReportChecked | full | |
| Core 6.9.1.5 | sh:nodeAssignmentCount | Rep.mkReport | full | Example 31 |
| Core 6.9.1.6 | sh:assignment | Rep.mkReport | full | |
| Core 6.9.2 | validation result, mandatory properties | Val.Result | full | |
| Core 6.9.2.2 | sh:resultPath deep copy | Val.Result.path | simplified | path node, Rdf.deepCopyTriples unused |
| Core 6.9.2.6 | sh:detail | — | informative | MAY ("may link"); a processor-capability option |
| Core 6.9.2.7 | sh:resultMessage, reified precedence | Val.resultMessages | full | |
| Core 6.9.2.8 | sh:resultSeverity rules in order | Val.resultSeverity, Facts.severity_* | full | theorems |
| Core 6.9.3 | sh:ShapeAssignment | Rep.Report.assignments | full | |
| Core 6.9.3.1 | incompleteness values | Rep.incompletenessValues | full | |
| Core 6.9.3.1 | incomplete nodes (incl. URI start, literals never) | Rep.isIncomplete | full | Examples 32-34 |
| Core 6.9.4.1 | value nodes of node shapes | Val.valueNodesWith | full | |
| Core 6.9.4.2 | value nodes of property shapes with sh:values, sh:defaultValue | Val.valueNodesWith | full | NE Example 5, 24 |
| Core 6.10.1.1 | sh:class (IRI or list) | Val.runConstraint | full | |
| Core 6.10.1.2 | sh:datatype (IRI or list), ill-typed literals | Val.runConstraint, illTypedBuiltin | parameter | ill-typed literals: the lexical spaces of the XSD datatypes are the explicit arguments Params.supportedDatatypes and Params.illTypedExt; integer/decimal/boolean (illTypedBuiltin) are only the default instance |
| Core 6.10.1.3 | sh:nodeKind (IRI or list, sh:TripleTerm) | Val.nodeKindMatches | full | theorem tripleTerm_kind |
| Core 6.10.2.1-2 | sh:minCount, sh:maxCount | Val.runConstraint | full | |
| Core 6.10.3 | value range components | Val.runConstraint | parameter | SPARQL `<`, `<=` |
| Core 6.10.4.1-2 | sh:minLength, sh:maxLength | Val.runConstraint | simplified | triple terms: no result (Observation 8) |
| Core 6.10.4.3 | sh:pattern, sh:flags | Val.runConstraint | parameter | REGEX; triple terms give a result |
| Core 6.10.4.4 | sh:singleLine | Val.runConstraint | full | |
| Core 6.10.4.5 | sh:languageIn | Val.langMatches | full | basic filtering |
| Core 6.10.4.6 | sh:uniqueLang with base direction | Val.runConstraint | full | |
| Core 6.10.5.1 | sh:memberShape | Val.runConstraint | simplified | failure = non-conformance (Observation 7) |
| Core 6.10.5.2 | sh:minListLength | Val.runConstraint | full | Example 50 not run; textual definition |
| Core 6.10.5.3 | sh:maxListLength | Val.runConstraint | full | |
| Core 6.10.5.4 | sh:uniqueMembers | Val.runConstraint | full | non-list gives result even if false |
| Core 6.10.6.1 | sh:equals with paths | Val.runConstraint | full | |
| Core 6.10.6.2 | sh:disjoint with paths | Val.runConstraint | full | |
| Core 6.10.6.3 | sh:subsetOf | Val.runConstraint | full | |
| Core 6.10.6.4-5 | sh:lessThan, sh:lessThanOrEquals with paths | Val.runConstraint | parameter | comparison |
| Core 6.10.7 | sh:not, sh:and, sh:or, sh:xone | Val.runConstraint | full | |
| Core 6.10.8.1 | sh:node | Val.runConstraint | full | |
| Core 6.10.8.2 | sh:property | Val.runConstraint | full | |
| Core 6.10.8.3 | sh:someValue (failures ignored unless no success) | Val.runConstraint | full | |
| Core 6.10.8.4 | qualified value shapes, sibling shapes | Val.runConstraint, siblingShapes | full | |
| Core 6.10.8.5 | sh:reifierShape, sh:reificationRequired | Val.runConstraint | full | |
| Core 6.10.9.1 | sh:closed true / sh:ByTypes, collectProperties | Val.runConstraint, collectProperties | full | |
| Core 6.10.9.2 | sh:hasValue | Val.runConstraint | full | |
| Core 6.10.9.3 | sh:in | Val.runConstraint | full | |
| Core 6.10.9.4 | sh:rootClass | Val.runConstraint | full | |
| Core 6.10.9.5 | sh:uniqueValuesFor | Val.runConstraint | full | targets of S |
| Core 6.11 | sh:name/sh:description (changed meaning), intent, agentInstruction, codeIdentifier, codeType, unit, order, group | WF.nonValidatingIssues, codeIdentifierOK | informative | Core 6.11 states "This section is non-normative" and its properties are ignored by validation; WF.nonValidatingIssues and codeIdentifierOK check the stated shapes of the values as extra |
| Core 6.12 | shape rules: targets, severity, message, deactivated (+reifier counts), condition | WF.coreShapeRules | full | |
| Core 6.12 | path rules, values/defaultValue rules | WF.coreShapeRules | full | |
| Core 6.12 | class, datatype, nodeKind (incl. nodeKind-in) | WF.coreShapeRules | full | |
| Core 6.12 | cardinality, range, string rules | WF.coreShapeRules | full | |
| Core 6.12 | list rules (memberShape, min/maxListLength, uniqueMembers) | WF.coreShapeRules | full | |
| Core 6.12 | property pair rules, scopes | WF.coreShapeRules | full | |
| Core 6.12 | logical and shape-based rules (incl. someValue, reifierShape) | WF.coreShapeRules | full | |
| Core 6.12 | closed, in, rootClass, uniqueValuesFor, multiple-parameters | WF.coreShapeRules | full | |
| Core 6.12 | graph rules: entailment, implicit target IRI, NodeShape-path, PropertyShape-path, dataGraph | WF.coreGraphRules | full | |
| Core 6.12 | data-graph rules: shape, shapesGraph, incomplete, incompleteURIStart | WF.dataGraphViolations | full | |
| Core 6.12 | SHOULD rules xone-/in-minListLength | WF.recommendations | full | not ill-formed |
| SPARQL 1.2 | prefix declarations, sh:prefixes path with version IRIs, default hosts | Syn.prefixDeclsOf, prefixedQuery | full | |
| SPARQL 1.2 | prefix clash failure | Syn.prefixesClash | full | |
| SPARQL 3.2 | syntax of SPARQL-based constraints | WF.sparqlViolations | parameter | SPARQL query parsing and the validity of the query forms are the explicit argument SparqlSyntax (SPARQL 1.2); all other syntax rules of 3.2 are translated |
| SPARQL 3.3 | validation with SPARQL constraints, deactivation, failure variable | Val.runConstraint (SPARQLConstraintComponent) | parameter | SELECT engine |
| SPARQL 3.3 | sh:severity on SPARQL constraint | Val.runConstraint | full | Observation 5 |
| SPARQL 3.3 | $PATH substitution | Val.Params.substPATH | parameter | |
| SPARQL 3.3.1 | pre-bound $this | Val.runConstraint | full | |
| SPARQL 3.3.2 | mapping of solution bindings to result properties | Val.resultFromSolution | full | Observation 10 |
| SPARQL 3.3.2 | {?var} substitution in messages | Val.substMessage, Val.substBlocks, Val.resultFromSolution, Facts example | full | {?varName} and {$varName} blocks of message literals are replaced by the lexical form (literals), IRI or "_:"-label of the binding, parameters included for components; unbound names are kept; datatype, language and direction are kept |
| SPARQL 4.2 | SPARQL-based constraint components | Val.sparqlComponentsOf | full | |
| SPARQL 4.2.1 | parameter declarations, names, conformance of shapes to parameters | Sp.componentParamsOK, paramName, WF Parameter-conformance | full | |
| SPARQL 4.2.2 | label templates | WF labelTemplate-datatype | full | the normative content is the datatype of label templates (checked in WF); "The remainder of this section is non-normative" covers the rendering |
| SPARQL 4.2.3 | validator selection, ignore if none | Val.runConstraint | full | |
| SPARQL 4.2.3.1-2 | SELECT / ASK validators | Val.runConstraint | parameter | engines |
| SPARQL 4.3 | parameter pre-binding, ASK solutions | Val.runConstraint | full | |
| SPARQL 5 | result annotations | Val.annotationsFor | full | |
| SPARQL 6.1 | select expressions | NE.evalExpr (selectE) | parameter | Params.select |
| SPARQL 6.2 | SPARQL expr expressions | NE.evalExpr (sparqlExprE) | parameter | |
| SPARQL 7 | custom SPARQL functions from list parameter functions | Sp.evalCustomSparqlFunction | simplified | Observation 6 reading |
| SPARQL 7.3 | registration rules | Sp.registerFunctions | full | |
| SPARQL A | potentially pre-bound variables, restrictions (MINUS, VALUES, AS, SERVICE) | Sp.potentiallyPrebound, prebindingOK | full | query summary is a parameter |
| SPARQL A | Values Insertion Replace(X, μ) | Sp.replaceAlg, evalPrebound, Facts.replace_tables | simplified | small algebra |
| SPARQL B | syntax rules | WF.sparqlViolations | full | parse checks via parameter |
| SPARQL C | potential SPARQL definitions of Core validators | — | informative | informative |
| NE 1.3 | conformance classes (lib / SPARQL / Dynamic) | Val.Params.lib, sparqlOn, dynamic | full | |
| NE 3.1 | constant expressions (IRI, literal, triple term) | NE.evalExpr | full | |
| NE 3.2.1 | named parameter functions, matching rules | NE.namedTable, tableMatch, classify | full | |
| NE 3.2.2 | list parameter functions (rules 1-3) | NE.listCall | full | |
| NE 3.3 | failures | NE.evalExpr (Outcome) | full | |
| NE 3.4 | shapes graph context | NE.ExprEnv.SG | full | |
| NE 4.1 | empty, var, list, path values, exists, if | NE.evalExpr | full | NE Examples 5, 12 |
| NE 4.2 | distinct, intersection, concat, remove, filterShape, limit, offset, orderBy | NE.evalExpr | full | orderBy uses Params.orderLt; Examples 11-13 |
| NE 4.3 | flatMap, findFirst, matchAll | NE.evalExpr | full | Example 17 |
| NE 4.4 | count, min, max, sum | NE.evalExpr | parameter | count is built in; min, max and sum are the explicit arguments Params.aggMin, aggMax and aggSum (SPARQL aggregates over XSD value spaces); Example 20 is checked |
| NE 4.5 | instancesOf, nodesMatching, conformsToShape | NE.evalExpr | full | Example 24 |
| NE 5 | SPARQL functions as node expressions (names, errors, unbound) | NE.sparqlFunctionNames, evalExpr | parameter | function semantics |
| NE 6.1 | custom named parameter functions | NE.customNamedFns, customNamedFnOK | full | |
| NE 6.2 | custom list parameter functions | NE.customListFns, customListFnOK | full | |
| NE 6.3 | arg expressions | NE.evalExpr (argE) | full | |
| NE 7.1 | sh:expression | Val.runConstraint | full | |
| NE 7.2 | sh:nodeByExpression | Val.runConstraint | full | |
| NE 8 | Dynamic SHACL parameter evaluation, failures, syntax of computed values | Val.paramValues, pvSyntaxOK | simplified | syntax check by kind; Observation 11 |
| NE A | syntax rules | NE.isWfExpr, WF.nodeExprViolations | full | |
| IR 3 / 3.1 | rules, rule types, execute(rule, focusNodes) | Ru.rulesOf, executeRule | full | |
| IR 3.2 | shape rules and global rules | Ru.isShapeRule, executeOne | full | |
| IR 3.3 | conditions of shape rules | Ru.ruleFocusNodes | full | Example 12 |
| IR 3.4 | deactivated rules | Ru.ruleDeactivated | full | |
| IR 3.5 | layers | Ru.ruleLayer, executeRuleSet | full | |
| IR 3.6 | order groups, same-order concurrency | Ru.iterateOnce | full | |
| IR 3.7 | run-once rules | Ru.isRunOnce, executeRuleSet | full | Example 13 |
| IR 3.8 | expected derived triples, removal at end of layer | Ru.derivedTriples, executeRuleSet | full | Example 7 |
| IR 4 | rule sets, sh:hasRule, sh:includesRuleSet, default rule set | Ru.ruleSetRules | full | Example 8 |
| IR 5 | rules graph, sh:RulesGraph | Syn.vocabAxioms | full | |
| IR 6 | rule entailment, evaluation graph, unsupported regime failure | Ru.entailedRules, evaluationGraph | full | |
| IR 7 | temporary triples | Ru.temporaryTriples, deleteWithAnnotations | full | |
| IR 8 | general execution algorithm, max iteration failure | Ru.executeRuleSet, iterateFix | full | RuleParams.maxIterations |
| IR 9 | sh:sourceRule tracking | — | informative | a MAY option ("An implementation MAY"); not a requirement |
| IR 10 | custom rule processors: failure if unsupported (rules and included sets) | Ru.executeRuleSet, evaluationGraph | simplified | custom algorithms not modelled |
| IR 11.1 | SPARQL rules, urn:graph:base | Ru.executeRule | parameter | CONSTRUCT engine |
| IR 11.2 | triple rules, ill-formed triples skipped | Ru.executeRule, wellFormedTriple | full | |
| IR 12 | SPARQL rule templates, missing parameter failure | Ru.executeRule | simplified | CONSTRUCT engine |
| IR A | syntax rules | WF.rulesViolations | full | |
| SPARQL 1.2 RL | (document behind /TR/shacl12-rules/) | — | informative | a separate document (SPARQL 1.2 RL) that is not part of SHACL 1.2; no SHACL requirement |
| SHACL 1.2 Profiling | referenced by Core 6.3, 6.8.1, 6.9 | — | omitted | SHACL 1.2 Profiling is not among the saved texts and is not translated; Core only refers to it Status omitted: SHACL 1.2 Profiling is a normative SHACL 1.2 document that is not translated. |
| SHACL 1.2 UI, Compact Syntax | other 1.2 documents | — | omitted | SHACL 1.2 UI and Compact Syntax are not among the saved texts and are not translated Status omitted: SHACL 1.2 UI and Compact Syntax are SHACL 1.2 documents that are not translated. |
| Core 2 / NE 2 / IR 2 | getting-started sections | — | informative | informative |

## Validation

- ExamplesCore.lean: Core Examples 10-22 and 32-34 with the outcomes stated in the text
  (targets, where targets, explicit shape targets, severities and messages on shapes and
  reifiers, deactivation, conditions, incomplete data incl. URI-start rule and its "not the
  subject itself" note).
- ExamplesExpr.lean: Node Expressions Examples 5, 11, 12, 13, 17, 20, 24 and the "( 1 1 1 2 2 )
  minus ( 1 ) = ( 2 2 )" statement of 4.2.4, using the evaluation traces in the document.
- ExamplesRules.lean: Inference Rules Examples 7, 8, 12, 13 (Example 7 with a one-query CONSTRUCT
  stub and integer multiplication as SPARQL parameters), the unsupported-entailment failure,
  pre-binding restrictions and Replace, and syntax-rule checks (nodeKind-in with sh:TripleTerm).
- Facts.lean: 8 theorems (severity order, reified message precedence, empty disallowed set, a failure is never conformance,
  disallowed result forces sh:conforms false, Replace inserts one Table(μ) per leaf, triple-term
  node kind), report Examples 29 and 31, datatype well-typedness, NE Example 34 (Dynamic SHACL
  sh:in), and the observation checks.
- A bug found by the checks and fixed during the work: the built-in xsd:integer well-typedness
  test was inverted (Inference Rules Example 12 failed until it was fixed).
- Not run: Core Examples 36, 40, 46, 49-52, 56, 70, 74-76 are not encoded (their components are
  translated; time); SPARQL examples need a SPARQL engine; no SHACL 1.2 test-suite files were
  used.

## Stated claims not proved

- Core 6.7.3 rationale: leaving recursion undefined lets processors "issue a static set of SPARQL
  queries". Not proved; Observation 3 shows it fails for sibling shapes.
- That the bounded depth |SG| + 2 suffices for every non-recursive shapes graph (no general
  proof; holds in all examples).
- Inference Rules 3.6: with increasing sh:order "all triples are inferred in the first iteration"
  (Example 5) — needs a SPARQL engine; not checked.
- SPARQL 4.3 "SHACL processors may choose alternative approaches as long as the outcome is
  equivalent" — no equivalence proof.
- NE 4.1.3 "all well-formed list expressions have at least one member" — true by construction
  (rdf:nil is an IRI expression), not stated as a theorem.

## Observations

1. "The class sh:ShapeClass is an rdfs:subClassOf of both sh:NodeShape and rdfs:Class." (Core
   3.1.3.3) and 3.1 "s is a SHACL instance of sh:NodeShape or sh:PropertyShape". SHACL type is
   computed from the shapes graph's own triples, so `ex:Person a sh:ShapeClass` alone is not a
   shape unless the SHACL vocabulary's subclass triples are in the graph (the document only
   recommends `owl:imports sh:`). Choice: add the vocabulary axioms (Params.vocab, on by
   default); without it Example 11 has no focus nodes (checked in ExamplesCore and Facts).
   Rating: narrow (ambiguity).
2. "s is subject of a triple that has sh:targetClass, sh:targetNode, sh:targetObjectsOf,
   sh:targetSubjectsOf or sh:targetWhere as predicate ... s is a value of sh:condition." (Core
   3.1). The values of sh:targetWhere are not listed (sh:shape targets are not listed either),
   while 3.1.3.6 requires them to be "well-formed shape[s]". A where shape with no constraints
   is then not a shape (Facts). Choice: literal definition; validation does not depend on it.
   Rating: narrow.
3. "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as value for some
   non-list-taking, shape-expecting parameter ... or if it has s2 as value for sh:targetWhere or
   sh:condition." (Core 6.7.3). Restates earlier finding SHACL-1 (audit/semweb/shacl.md) on the
   1.2 text: 1.2 extends "refers" but still not to sibling shapes of
   sh:qualifiedValueShapesDisjoint. The liar graph has no recursive shape, yet ex:P depends on
   its own negation; this translation reports a failure (Facts: `isRecursiveShape` false for all
   four shapes, `siblingShapes` of ex:P = [ex:P], validation fails). Choice: bounded unfolding,
   failure. Rating: possible defect in normative text (already reported for 1.0; unchanged in
   1.2).
4. "for each property shape in the shapes graph that has $pathValues as its value of sh:path and
   that has n as a focus node" (Node Expressions 4.1.4, step 2; same wording in Core
   incompleteness values). "Has n as a focus node" is not a computable notion in general
   (property shapes get focus nodes from targets of their parents and from nesting). Choice:
   targets of the property shape or of a shape that has it as sh:property (the reading Core
   6.9.3.1 spells out). Rating: narrow (ambiguity).
5. "If $sparql has a value for sh:severity then the validation result MUST have that value as
   its (only) sh:resultSeverity." (SPARQL 3.3) versus Core 6.9.2.8 "1. the value of sh:severity
   at a reifier of any of the triples containing the parameters of the constraint". Both MUSTs
   apply when the `s sh:sparql q` triple has a reifier with a severity. Choice: the SPARQL
   constraint's own severity wins. Rating: narrow (ambiguity).
6. "Let rs be the output nodes of evalExpr(function, focusGraph, f, scope)" (SPARQL 7.3), where
   "function be the corresponding custom list parameter function ... with f as its IRI". Read
   literally, `function` is an IRI, and an IRI expression outputs itself (NE 3.1.1), so every
   custom SPARQL function would return its own IRI. Choice: evaluate the function's
   sh:bodyExpression (Sparql.evalCustomSparqlFunction). Rating: possible defect in normative
   text (wording).
7. "If any member m of the SHACL list v does not conform to $memberShape, there is a validation
   result with v as sh:value." (Core 6.10.5.1). Unlike sh:node, sh:not, sh:reifierShape it does
   not say that a failure during the conformance check must be a failure. Choice: a failure
   counts as non-conformance (6.8 "and no failure has been reported by it"). Rating: narrow.
8. "the lexical form contains any of the characters" (6.10.4.4) and sh:minLength / sh:maxLength /
   sh:pattern "string representation (as defined by the SPARQL str function)". RDF 1.2 triple
   terms have no lexical form and SPARQL STR is an error on them; the 1.0 wording covers blank
   nodes only. Choice: minLength/maxLength give no result, sh:pattern gives a result (error =
   not matched), singleLine ignores them. Rating: narrow.
9. "For each value node V for which there exists another node in $targetNodes that has exactly
   the same values for all properties in $properties as V there is a validation result." (Core
   6.10.9.5). The result has no sh:value specified, unlike almost every other component.
   Choice: no sh:value. Rating: narrow.
10. SPARQL 3.3.2, sh:value: "2. The value node". For a SPARQL-based constraint at a property
    shape there are many value nodes and the query is run once per focus node. Choice: no
    sh:value unless bound in the solution (node shapes: the focus node). Rating: narrow.
11. "For a parameter that takes a SHACL list as its value, the output nodes are the members of
    that list" (Node Expressions 8). In Dynamic SHACL every parameter value is a node
    expression; a static list `( "a" "b" )` is a list expression and keeps its meaning, but the
    empty list `()` is rdf:nil, an IRI expression with output ( rdf:nil ). So `sh:in ()`
    rejects every value in Core but accepts rdf:nil in Dynamic SHACL (Facts: 1 result vs 0
    results for focus node rdf:nil). Choice: literal reading. Rating: narrow.
12. "A shape is ignored during the validation of a focus node that does not meet its
    conditions" and (Inference Rules 3.3) rule focus nodes are "target nodes of the linked and
    non-deactivated shapes"; shape deactivation (3.1.6) is evaluated per focus node, but the
    rules text needs it before focus nodes are known. Choice: evaluate sh:deactivated of a
    linked shape without a focus node. Rating: narrow.
