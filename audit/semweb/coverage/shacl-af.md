# SHACL Advanced Features (with SHACL JavaScript Extensions): Lean translation coverage

## Documents

- Main: SHACL Advanced Features, W3C Working Group Note 08 June 2017 (RDF Data Shapes Working
  Group; editors Knublauch, Allemang, Steyskal). This version
  https://www.w3.org/TR/2017/NOTE-shacl-af-20170608/ , fetched from https://www.w3.org/TR/shacl-af/ .
  A Working Group Note, not a Recommendation: its status section calls it "a draft document"
  that "may be updated, replaced or obsoleted". The version saved on 11 December 2026 is the one
  translated. Saved: `semweb-audit-scratch/full/shacl-af/src/shacl-af.html`, text dump
  `shacl-af.txt`.
- Secondary (interfaces only): SHACL JavaScript Extensions, W3C Working Group Note 08 June 2017
  (editors Knublauch, Maria), https://www.w3.org/TR/2017/NOTE-shacl-js-20170608/ , fetched from
  https://www.w3.org/TR/shacl-js/ . Saved: `src/shacl-js.html`, `src/shacl-js.txt`.
- No errata page exists for either Note. There is no earlier fragment module or audit report for
  these documents (`audit/semweb/` has none), so no earlier finding is restated.
- Lean: `Owl2Verify/SemWeb/Full/ShaclAf.lean` importing 12 parts under
  `Owl2Verify/SemWeb/Full/ShaclAf/`: Rdf, Core, Targets, Expressions, Rules, Syntax, Js,
  ExampleEngine, Examples, ExamplesExpr, ExamplesRules, ExamplesJs; namespace
  `Owl2Verify.SemWeb.Full.ShaclAf`.
- Copied definitions (not imported, as the task allows): from `ShaclFull/Rdf.lean` the RDF
  layer (terms, triples, graphs, values, SHACL lists, SHACL types/instances, bindings and
  solutions, character classes, local names, integer parsing); from `ShaclFull/Paths.lean` the
  SHACL property paths (syntax rules, path mapping, SPARQL 1.1 18.4 evaluation, path values);
  from `ShaclFull/Shapes.lean` the five Core target kinds, the 5.2.1 prefix mechanism, parameter
  declarations and parameter names, and the 6.2.3 validator-selection rule (restricted to
  JavaScript validators in `Js.lean`).

## Summary

- Inventory: 165 items (117 in SHACL-AF including the borrowed SHACL terminology, 48 in
  SHACL-JS).
- Status: 147 full, 5 simplified, 11 parameter, 2 informative.
  SHACL-AF: 108 full, 1 simplified, 6 parameter, 2 informative.
  SHACL-JS: 39 full, 4 simplified, 5 parameter, 0 informative.
- Lean: 3,421 lines in 14 files; 71 theorems (no separate `example`s), closed by
  `decide +kernel`, `simp`, `rfl` or short proofs. `#print axioms` on the 65 earlier theorems: only `propext`,
  `Classical.choice`, `Quot.sound` (scratch file `semweb-audit-scratch/full/shacl-af/axioms.lean`).
- Executable core: `runRules` (the 8.4 procedure with its three visibility policies, triple
  rules, SPARQL rules and extension rule types), `eval` (node expressions), `parseNE` (the
  syntax rules of 6.1-6.7 read off an RDF shapes graph), `targetOf` (Core plus custom targets),
  `callFunction` (SPARQL-based and extension functions), `syntaxViolations` (Appendix A), and on
  the SHACL-JS side `jsConstraintResults`, `jsComponentResults`, `callJsFunction`, `execJsRule`,
  `jsExt` (SHACL-JS plugged into the SHACL-AF extension points).
- Three most important limits, in plain words:
  1. SPARQL itself is a parameter: query parsing, SELECT/ASK/CONSTRUCT evaluation and the
     SELECT-to-ASK rewrite are supplied from outside. The examples run on a hand-written table
     that knows only the document's own queries, so SPARQL-based targets, functions and rules are
     checked only on those queries.
  2. SHACL Core validation (whether a node conforms to a shape, whether a shape is well-formed,
     which nodes are value nodes) is a parameter too. The examples use a small hand-written Core
     fragment (property shapes with sh:minCount, sh:maxCount, sh:datatype, sh:equals,
     sh:hasValue), not the full SHACL translation.
  3. JavaScript is a parameter: the interpreter, HTTP loading of libraries and the conversion of
     JavaScript Numbers (modelled as exact decimals, not IEEE doubles). The SHACL-JS examples run
     on hand transcriptions of their JavaScript functions into Lean.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Conv. | "true denotes the RDF term "true"^^xsd:boolean", false likewise | `trueT`, `falseT` (Rdf) | full | copied |
| Term. | RDF term, triple, graph, value, node, SHACL list, member, SHACL instance / subclass / type, local name, binding, solution | `Term`, `Triple`, `Graph`, `values`, `nodes`, `listMembers`, `isShaclInstance`, `shaclTypes`, `localName`, `Solution` (Rdf) | full | copied from the SHACL translation |
| Term. | property path, path values | `SPath`, `wfPath`, `pathOf`, `pathValues` (Rdf) | full | copied |
| Term. | target (Core: targetNode, targetClass, implicit class, subjectsOf, objectsOf) | `coreTargetOf` and parts (Core) | full | copied |
| Term. | conformance, well-formed shape, value nodes, validation report (SHACL Core) | `ShaclCore.conforms`, `ShaclCore.wfShape`; value nodes as arguments | parameter | another specification |
| Term. | validation result (properties used here) | `Result` (Targets) | informative | Terminology entry only: the term is used for the results this document sets (`Result`); it states no requirement. |
| 2 | Advanced SHACL-SPARQL processor = SHACL-SPARQL + all features of the document | `Features`, `Features.isAdvanced` | full | |
| 2 | extension mechanisms "can also be used with other languages than SPARQL" | `Ext` (customTarget, function, ruleType) | full | filled by SHACL-JS in `jsExt` |
| 3 | "Custom targets are the values of the property sh:target" | `customTargetsOf` | full | |
| 3 | "all subjects of sh:target triples are also shapes" | `isShapeByTarget` | full | |
| 3 | target-nodeKind | `targetNodeKindOk`, `syntaxViolations` | full | |
| 3 | algorithm chosen by the rdf:type of the custom target | `customTargetNodes` | full | SPARQLTarget, then SPARQL target types, then extension hook |
| 3 | "The class sh:Target is the recommended base class" | `targetVocabulary` | full | no behaviour attached |
| 3 | unable to handle: undefined; "SHOULD at least report a warning" | `targetOf` (second component) | full | |
| 3 | target of a shape = Core targets ∪ custom targets | `targetOf` | full | |
| 3.1 | SPARQL-based target = SHACL instance of sh:SPARQLTarget | `isSparqlTarget` | full | |
| 3.1 | SPARQLTarget-select-count | `sparqlTargetSelectCount` | full | |
| 3.1 | SPARQLTarget-prefixes-nodeKind | `sparqlTargetPrefixesNodeKind` | full | |
| 3.1 | SPARQLTarget-select-sparql (valid SELECT, single result variable this) | `sparqlTargetSelectValid` | parameter | parsing by `SparqlEngine.select` |
| 3.1 | SPARQLTarget-ask-count | `sparqlTargetAskCount` | full | |
| 3.1 | query derived from sh:select and sh:prefixes | `selectText`, `withPrefixes` | full | 5.2.1 copied |
| 3.1 | "The target nodes of T are the bindings of the variable this returned by Q" | `sparqlTargetNodes` | full | SPARQL evaluation is the parameter |
| 3.1 | ASK derived by "replacing the SelectClause with ASK" | `SparqlEngine.selectToAsk` | parameter | a syntactic rewrite of SPARQL text |
| 3.1 | recommended agreement of A and rs | `selectAskAgree` | full | a proposition |
| 3.1 | applicability test by ASK with this pre-bound (sh:ask if given) | `sparqlTargetApplies` | full | |
| 3.2 | sh:TargetType, sh:SPARQLTargetType rdfs:subClassOf sh:TargetType | `targetVocabulary`, `isSparqlTargetType` | full | |
| 3.2 | target types of a target (its SHACL types that are SPARQL target types) | `sparqlTargetTypesOf` | full | |
| 3.2 | sh:select "has to fulfill the same syntactic and semantic rules as SPARQL-based targets" | `selectText` reused | full | |
| 3.2 | parameters (sh:parameter), parameter values pre-bound | `targetTypeParams`, `targetPrebinding` | full | |
| 3.2 | parameter values not blank nodes, at most one per parameter | `targetParamValuesOk`, `proseViolations` | full | |
| 3.2 | missing non-optional parameter: target ignored, no target nodes | `targetPrebinding`, `targetTypeNodes` | full | |
| 3.2 | focus nodes = bindings of this with pre-bound parameter values | `targetTypeNodes` | full | |
| 3.2 | sh:labelTemplate on target types | `targetLabel`, `fillTemplate` | simplified | first template, {$x}/{?x} replaced by the str of the value |
| 3.2 | other languages may define execution instructions for target types with the same IRI | `Ext.customTarget` | parameter | |
| 4 | annotation properties injected into results of SPARQL-based constraints / components | `annotateResult` | full | the base result itself comes from SHACL-SPARQL (parameter, built by hand in the example) |
| 4 | declared via sh:resultAnnotation at the subject of sh:select / sh:ask | `resultAnnotations` | full | |
| 4 | resultAnnotation-nodeKind | `resultAnnotationNodeKindOk` | full | |
| 4 | annotationProperty rule | `annotationPropertyOk` | full | |
| 4 | annotationVarName rule | `annotationVarNameOk` | full | |
| 4 | sh:annotationValue default values | `annotationPairs` | full | Observation 4 |
| 4 | variable name: sh:annotationVarName, else local name of sh:annotationProperty | `annotationVar` | full | |
| 4 | copy the binding, else sh:annotationValue | `annotationPairs` | full | |
| 5 | SHACL function: IRI, RDF term from parameters and data graph, several execution languages | `callFunction` | full | |
| 5 | functions callable in SPARQL FILTER / BIND (Extensible Value Testing) | — | parameter | how a SPARQL engine calls installed functions is inside `SparqlEngine` |
| 5.2 | parameters via sh:parameter, same syntax rules as SHACL-SPARQL | `functionParams`, `paramDeclOk` | full | SHACL 6.2.1 rules for sh:path and sh:optional |
| 5.2 | order by numeric sh:order (default 0) if any parameter has one | `orderedParams`, `orderOf` | full | Observation 7 (ties) |
| 5.2 | otherwise order by local names of the sh:path values | `orderedParams` | full | code-point order |
| 5.2 | sh:optional; missing mandatory parameter: no result node | `mandatoryPresent` | full | |
| 5.3 | returnType-maxCount | `returnTypeMaxCountOk` | full | |
| 5.3 | returnType-nodeKind | `returnTypeNodeKindOk` | full | |
| 5.3 | return type for documentation, cast in JavaScript | `jsFunctionResult` | full | used by SHACL-JS 8.2 |
| 5.4 | SPARQL-based function = IRI, SHACL instance of sh:SPARQLFunction | `isSparqlFunction` | full | |
| 5.4 | SPARQLFunction-query (exactly one of sh:ask / sh:select; parseable; one result variable; no SELECT *) | `functionQuery`, `sparqlFunctionQueryOk` | full | parsing and SELECT * detection by the SPARQL parameter |
| 5.4 | arguments pre-bound to the parameter variables | `functionPrebinding` | full | |
| 5.4 | ASK: result true / false | `callSparqlFunction` | full | |
| 5.4 | SELECT: binding of the single result variable in the first solution; unbound = error | `callSparqlFunction` | full | |
| 6 | the seven node expression types | `NodeExpr` | full | |
| 6 | node-expressions-recursion | `parseNE` (`stk`) | full | |
| 6 | Eval($expr, $this) produces a set of nodes | `eval`, `evalList`, `evalNode` | full | |
| 6.1 | sh:this is the only focus node expression | `parseNE` | full | |
| 6.1 | Eval(sh:this, $this) = { $this } | `eval` | full | |
| 6.2 | any literal or IRI except sh:this is a constant term expression | `parseNE` | full | |
| 6.2 | Eval = { $expr } | `eval` | full | |
| 6.3 | FilterShapeExpression syntax rule | `parseNE` | full | well-formed shape via `ShaclCore.wfShape` |
| 6.3 | Eval: nodes of N that conform to S | `eval` | full | conformance via `ShaclCore.conforms` |
| 6.4 | FunctionExpression syntax rule | `parseNE` | full | Observations 8, 10 |
| 6.4 | Eval: function results over all combinations of argument nodes | `eval`, `combinations` | full | |
| 6.4 | empty argument set at a non-optional parameter: empty result | `argChoices` | full | empty set at an optional parameter = argument omitted |
| 6.5 | PathExpression syntax rule | `parseNE` | full | |
| 6.5 | Eval: values of P for the nodes of N; N defaults to the focus node | `eval` | full | |
| 6.6 | intersection syntax rule (list of at least two) | `parseNE` | full | |
| 6.6 | Eval: nodes in all result sets | `eval` | full | |
| 6.7 | union syntax rule | `parseNE` | full | |
| 6.7 | Eval: nodes in any result set | `eval` | full | |
| 6 | a blank node fulfilling several type rules | `parseNE` (`theOnly`) | full | rejected, Observation 9 |
| 7 | sh:ExpressionConstraintComponent, parameter sh:expression | `expressionComponent` | full | |
| 7 | expression-scope | `expressionScopeOk` | full | |
| 7 | result for each value node whose Eval is not { true }; sh:value, sh:sourceConstraint | `expressionResults` | full | Observation 1 (argument order) |
| 7 | sh:message of the expression becomes the only sh:resultMessage | `expressionResults` | full | |
| 7 | value nodes of the shape | argument `valueNodes` | parameter | SHACL Core 3.7 |
| 8 | rules framework with extension mechanism for rule types | `Ext.ruleType`, `execRule` | full | |
| 8.2 | "The values of the property sh:rule at a shape are called SHACL rules" | `rulesOf` | full | |
| 8.2 | "Rule R has rule type T if R is a SHACL instance of T" | `hasRuleType` | full | |
| 8.2 | rule-type | `ruleTypeOk` | full | Observation 13 |
| 8.2 | several rule types with consistent semantics | `execRule`, `ruleExecutions`, `SameOutcome`, `RuleTypesConsistent`, `RuleConsistent`, `execRule_mem`, `execRule_sameOutcome` | full | The authors' duty "to make sure that such rules have consistent semantics" is the predicate `RuleTypesConsistent` (all supported types of the rule give the same set of triples, or all fail); the engine's choice is shown to be one of the executions, so for consistent rules the choice does not matter. |
| 8.2.1 | sh:condition: focus nodes must conform before the rule runs | `ruleFocusNodes` | full | |
| 8.2.1 | condition-node | `conditionNodeOk` | full | well-formedness via parameter |
| 8.2.2 | rule-order-maxCount | `orderMaxCountOk` | full | |
| 8.2.2 | rule-order-datatype | `orderDatatypeOk`, `isNumericDatatype` | full | |
| 8.2.2 | default order 0, larger values executed later | `orderOf`, `ruleGroups`, `shapeGroups` | full | xsd:decimal and integer types native; float/double values via `ShaclCore.numeric` |
| 8.2.3 | deactivated rules ignored | `isDeactivated`, `ruleGroups` | full | |
| 8.2.3 | deactivated-maxCount | `deactivatedMaxCountOk` | full | |
| 8.2.3 | deactivated-in | `deactivatedInOk` | full | |
| 8.3 | sh:entailment sh:Rules | `requestsRules` | full | |
| 8.3 | engines without rules support MUST signal a failure | `validateWithEntailment` | full | |
| 8.3 | engines with rules support run the rules before validation | `validateWithEntailment` | full | validation itself is a parameter |
| 8.4 | rules engine: data graph and shapes graph in, inferred triples added | `runRules`, `inferredTriples` | full | |
| 8.4 | optional separate inferences graph | `inferredTriples` | full | returned separately |
| 8.4 | pseudo-code: shapes by order, non-deactivated rules by order, target nodes conforming to all conditions | `runAllGroups`, `runShapeGroups`, `ruleFocusNodes` | full | Observation 11 |
| 8.4 | a single iteration over all rules | `runRules` | full | |
| 8.4 | same-order shapes do not see each other's triples | `runAllGroups` | full | |
| 8.4 | same-order rules do not see each other's triples | `runRuleGroup`, `runRuleGroup_swap` | full | |
| 8.4 | one rule on several target nodes: not visible to each other | `runRule` | full | |
| 8.4 | unsupported rule type: failure | `execRule` | full | |
| 8.4 | inferred triples never visible to the shapes graph | `runRules` (SG unchanged) | full | |
| 8.5 | sh:TripleRule | `tripleRuleType` | full | |
| 8.5 | TripleRule-subject | `tripleRulePartOk` | full | |
| 8.5 | TripleRule-predicate | `tripleRulePartOk` | full | |
| 8.5 | TripleRule-object | `tripleRulePartOk` | full | |
| 8.5 | execution: all combinations of S, P, O | `execTripleRule`, `tripleCombos`, `mem_tripleCombos` | full | Observation 12 |
| 8.6 | sh:SPARQLRule | `sparqlRuleType` | full | |
| 8.6 | construct-count | `constructCountOk` | full | |
| 8.6 | construct-datatype | `constructDatatypeOk` | full | |
| 8.6 | sh:prefixes for sh:construct | `withPrefixes` | full | copied 5.2.1 |
| 8.6 | execution: CONSTRUCT with this pre-bound, infer constructed triples | `execSparqlRule` | full | SPARQL evaluation is the parameter |
| A | all 24 syntax rules of the summary table | `syntaxViolations`, `wellFormedAf` | full | the six node-expression rules are reported together as "node-expressions" |
| B | security and privacy considerations | — | informative | no formal content |
| JS 3 | objects immutable during validation | Lean values | full | immutable by construction |
| JS 3.1 | term Objects: factory, test functions, attributes (table) | `jsIsURI`, `jsIsBlankNode`, `jsIsLiteral`, `jsAttr` | full | |
| JS 3.1 | attributes undefined for other node kinds | `jsAttr` | full | |
| JS 3.1 | .equals(other) | `jsTermEquals` | full | |
| JS 3.1.1 | NamedNode, attribute uri | `jsAttr` | full | |
| JS 3.1.2 | BlankNode, id consistent during validation | `jsAttr`, `jsBlankId_eq`, `jsBlankId_consistent`, `jsBlankId_injective` | full | The id is the blank node label, a function of the node; theorems show equal nodes have equal ids and the id determines the node. |
| JS 3.1.3 | Literal: lowercase language, datatype (rdf:langString for tagged), lex | `jsAttr`, `lowerAscii` | full | |
| JS 3.1.4 | TermFactory.namedNode | `tfNamedNode` | full | |
| JS 3.1.4 | TermFactory.blankNode (generated unique id) | `tfBlankNode` | parameter | the generator |
| JS 3.1.4 | TermFactory.literal (non-empty language or datatype other than rdf:langString) | `tfLiteral` | full | |
| JS 3.2 | Triple Object, attributes, equals | `jsTripleAttr`, `jsTripleEquals` | full | |
| JS 3.3 | Graph.find with optional parameters | `jsFind`, `jsIter` | full | |
| JS 3.3 | iterator next(), close(), exception after close | `JsIterator.next`, `JsIterator.close`, `walk_fresh` | full | |
| JS 3.3 | "close() MUST always be called unless ... walked to completion" | `JsIterator.mustClose` | simplified | stated as a predicate; not enforced on JavaScript code |
| JS 3.3.1-3.3.2 | $data and $shapes | `JsCtx` | full | |
| JS 3.4 | SHACL.nodeConformsToShape | `nodeConformsToShape` | parameter | SHACL conformance |
| JS 4 | sh:JSExecutable, its instances | `jsExecutables`, `jsVocabulary` | full | |
| JS 4.1 | jsFunctionName-count, jsFunctionName-datatype | `jsSyntaxViolations`, `jsFunctionName` | full | |
| JS 4.2 | jsLibrary-minCount, -nodeKind, -class | `jsSyntaxViolations` | full | Observation 14 |
| JS 4.3 | sh:JSLibrary; jsLibraryURL-datatype | `jsSyntaxViolations`, `isAnyURILit` | full | |
| JS 5 | execution of a function: names matched to "$" + variable name, unmatched undefined | `bindArgs` | full | |
| JS 5 | invocation of JavaScript | `JsEngine.call`, `JsEngine.paramNames` | parameter | the JavaScript language |
| JS 5 | execution of an executable: libraries, then the named function | `execExecutable`, `execExecutablePos` | full | |
| JS 5 | a library MUST NOT be executed more than once | `execLibraries`, `JsState` | full | Observation 17 |
| JS 5 | URLs resolved by HTTP GET (or redirected locally) | `JsEngine.resolve` | parameter | |
| JS 5 | failure on cyclic library dependencies | `execLibraries` | full | |
| JS 6 | sh:JSConstraintComponent, sh:js, constraints are executables | `jsConstraintComponent`, `jsExecutables` | full | |
| JS 6.2 | validator: deactivated → none; { this, value } per focus and value node; exception → failure | `jsConstraintResults` | full | |
| JS 6.3 | R a String | `jsResults` | full | |
| JS 6.3 | R an Array: object rule per member | `jsResults` | full | |
| JS 6.3 | R an Object: value, message (else shape's), path for node shapes | `jsObjectResult` | full | |
| JS 6.3 | R false | `jsResults` | full | Observation 18 (other results) |
| JS 6.3 | creating a result: focus node, severity, path, component, shape, sourceConstraint | `jsBaseResult` | simplified | sh:resultPath = the shape's sh:path node; messages from the shape, else the constraint |
| JS 7 / 7.2 | sh:JSValidator subclass of sh:JSExecutable; components like SHACL-SPARQL | `jsVocabulary`, `selectJsValidator` | full | |
| JS 7.3 | validator selection by SHACL 6.2.3 | `selectJsValidator` | full | copied rule, restricted to JS validators |
| JS 7.3 | property validator: { this, path } per focus node; else { this, value } | `jsComponentResults` | full | Observation 19; variant with parameter values added |
| JS 7.3 | messages of component results | `jsComponentResults` | simplified | shape's sh:message, else validator's with {$param} filled |
| JS 8.2 | sh:JSFunction IRIs declare functions; parameters as components; sh:returnType | `isJsFunction`, `callJsFunction` | full | |
| JS 8.2 | result conversion: String, RDF node, Boolean, otherwise none | `jsFunctionResult` | full | |
| JS 8.2 | result conversion: Number with sh:returnType T, else xsd:decimal | `jsFunctionResult` | simplified | Numbers are exact decimals; lexical form and well-formedness via `JsEngine.numberLex`, `JsEngine.wellFormed` |
| JS 8.2 | $shapes undefined during functions | `callJsFunction` (`shapes := none`) | full | |
| JS 9 | sh:JSRule rule type | `jsRuleType`, `jsExt` | full | |
| JS 9.2 | libraries first; focus node as first and only argument; Array result | `execJsRule` | full | |
| JS 9.2 | member an Array [s, p, o] or an Object with subject / predicate / object | `jsTripleOf` | full | |
| JS 10.1 | sh:JSTarget: target nodes = the Array returned | `jsTargetNodes`, `jsArrayTerms` | full | |
| JS 10.2 | sh:JSTargetType rdfs:subClassOf sh:TargetType; parameters by local name | `jsTargetTypesOf`, `jsTargetTypeNodes` | full | |
| JS A | JSTarget / JSTargetType syntax ("same syntax rules as JavaScript executables"; Array of terms) | `jsExecutables`, `jsArrayTerms` | full | the Array condition is checked at run time |
| JS | JavaScript Numbers, IEEE doubles | `JsVal.num` over `Dec` | parameter | modelled as finite decimals |

## Validation

Spec examples (all by `decide +kernel` with the example parameters of `ExampleEngine.lean` and
the toy JavaScript engine of `ExamplesJs.lean`):

- 3.1 SPARQL-based target: target of ex:USCitizenShape (`ex_us_targets`), derived ASK test
  (`ex_us_ask`), syntax rules (`ex_us_wellformed`).
- 3.2 target type with ex:country: targets for Germany, USA and a missing parameter
  (`ex_tt_targets`), the document's type name mismatch (`ex_tt_as_written`), label template
  (`ex_tt_label`).
- 4 annotation example: ex:time added (`ex_annotation`); local-name variable and
  sh:annotationValue default (`ex_annotation_defaults`); syntax (`ex_annotation_wellformed`).
- 5.1 / 5.2 ex:multiply(7, 8) = 56 (`ex_multiply`), missing mandatory parameter
  (`ex_multiply_missing`), parameter order by names and by sh:order (`ex_param_order_names`,
  `ex_param_order_numeric`), syntax (`ex_multiply_wellformed`).
- 6 node expressions: display-label example parsed and evaluated (`ex_display_parse`,
  `ex_display_eval`); focus and constants (`ex_focus_const`); ex:concat and its empty case
  (`ex_concat`, `ex_concat_empty`); path (`ex_path`); `sh:nodes ex:children` as written and
  repaired (`ex_children_as_written`, `ex_children_repaired`); union (`ex_union`); intersection
  (`ex_intersection`); one-member union (`ex_union_one_member`); recursion rule
  (`ex_recursion`).
- 7 ex:FilterExampleShape: short and long names (`ex_expression_constraint`), no names
  (`ex_expression_noname`), syntax (`ex_filter_wellformed`).
- 8.1 squares triple rule: exactly ex:SquareRectangle rdf:type ex:Square (`ex_square`,
  `ex_square_wellformed`); areas by SPARQL rule and by triple rule with ex:multiply
  (`ex_area_sparql`, `ex_area_triple`, `ex_area_wellformed`).
- 8.2.2 uncles and cousins with orders 1/2, equal orders, reversed orders (`ex_order_12`,
  `ex_order_equal`, `ex_order_21`); 8.2.3 deactivation (`ex_deactivated`); 8.4 unsupported rule
  type (`ex_unsupported`); 8.3 entailment regime (`ex_entailment`); Appendix A violation
  (`ex_syntax_violation`).
- SHACL-JS: term API (`ex_term_api`), TermFactory (`ex_term_factory`), iterator after close
  (`ex_iterator_closed`), 6.1 constraint as written and with the data's namespace
  (`ex_german_as_written`, `ex_german_report`), its syntax rules (`ex_german_syntax`),
  deactivation (`ex_german_deactivated`), 7.1 component as specified and with parameters
  (`ex_maxlen_as_specified`, `ex_maxlen_with_params`), 8.1 ex:square directly and inside a
  SHACL-AF node expression (`ex_square_fn`, `ex_square_node_expr`), 8.2 conversions
  (`ex_js_result_conversion`), 9.1 rule (`ex_js_rule`, `ex_js_rule_as_written`,
  `ex_js_rule_untyped`), 5 libraries (`ex_libraries`), 10.1 / 10.2 targets with toy functions
  (`ex_js_targets`; the document has no example code for these).

Structural theorems: `mem_tripleCombos` (8.5 triples are exactly the combinations),
`addTriples_superset`, `runAllGroups_superset`, `runRules_superset` (the rules engine only adds
triples), `runRuleGroup_swap` (8.4: swapping two same-order rules does not change the inferred
triples), `walk_fresh` (SHACL-JS 3.3: walking a fresh iterator yields exactly the triples found).

No official test suite exists for either Note (the SHACL test suite covers SHACL Core and
SHACL-SPARQL only); none was used.

## Stated claims not proved

- 3.1 "SHACL Full processors should be able to derive an equivalent ASK query from the SELECT
  query": stated as the proposition `selectAskAgree`; no general proof (the rewrite is a
  parameter).
- 8.4 "These policies reduce the likelihood of race conditions and better support parallel
  execution": only the swap lemma for two rules of the same order is proved; independence of
  the result from the order of shapes within a group, or of rules beyond two, is not proved.
- 8.4 "or a different algorithm as long as the result is the same as specified": no
  characterisation of equivalent algorithms.
- 6 node expressions "comparable to SPARQL BIND / basic graph patterns / UNION": checked only on
  the examples (and the children example disagrees, Observation 6).
- SHACL-JS 3.3.3 synchronous queries, 7.2 "the same constraint component may serve as a
  declaration of both a SPARQL-based and a JavaScript-based constraint component": not modelled.

## Observations

1. "For each value node v where Eval(v, $expression) returns a node set that is not equal to
   { true } there is a validation result" (7, textual definition). Section 6 defines
   "Eval($expr, $this) where the first argument $expr is the given expression, $this is the
   current focus node"; the textual definition swaps the arguments. Choice: Eval($expression, v)
   (`expressionResults`). Possible defect in normative text.
2. "In the evaluation of these node expressions is repeated for all value nodes of the shape as
   the focus node." (7). The sentence is garbled; read as "the evaluation is repeated for each
   value node, which becomes the focus node". Choice: as read. Narrow (wording).
3. `ex: sh:declare [ sh:prefix "ex" ; sh:namespace <http://example.com/ns#> ]` (3.1 example).
   SHACL requires sh:namespace to be a literal of datatype xsd:anyURI, so the SHACL 5.2.1
   mechanism collects no mapping (`ex_prefix_iri_ignored`). Choice: examples run without PREFIX
   lines. Narrow (example).
4. "If a variable name could be determined ... If the variable has no binding in the result set
   solution, then the values of sh:annotationValue is used, if present." (4). Whether
   sh:annotationValue applies when no variable name can be determined is not said. Choice: no
   value added (`annotationPairs`). Narrow (ambiguity).
5. `ex:PeopleBornInCountryTarget a sh:SPARQLTargetType` but the shapes use
   `sh:target [ a ex:BornInCountryTarget ; ex:country ex:Germany ]` (3.2 example). As written
   the targets have an undeclared type, so no target nodes are produced
   (`ex_tt_as_written`). Choice: checked with the declared name. Narrow (example).
6. `[ sh:nodes ex:children ; sh:path rdfs:label ]` "comparable to" `$this ex:children ?a . ?a
   rdfs:label ?result` (6.5 example). By 6.2 the IRI ex:children is a constant term expression,
   so the expression gives the labels of the node ex:children itself
   (`ex_children_as_written`); `sh:nodes [ sh:path ex:children ]` gives the stated result
   (`ex_children_repaired`). Narrow (example).
7. "all of them are ordered in ascending order by the parameters' numeric values of sh:order"
   / "in ascending order of the local names" (5.2). Ties (equal orders, equal local names) are
   not ordered by the text, and a graph has no order of its own. Choice: stable sort in the
   order the declarations are listed. Narrow (ambiguity).
8. "the subject of exactly one triple T where the object is a well-formed SHACL list" (6.4).
   Can be read as "exactly one triple at all, and its object is a list" or "exactly one of its
   triples has a list as object". Choice: the first (`parseNE`). Narrow (ambiguity).
9. "Each node expression has one of the following types" (6) with rules 6.3, 6.5, 6.6, 6.7 that
   can hold together (a blank node with sh:filterShape, sh:nodes and sh:path satisfies both 6.3
   and 6.5). Choice: such a node is not a well-formed node expression. Narrow (ambiguity).
10. "A function expression is a blank node that does not fulfill any of the syntax rules of the
    other node expression types and which is the subject of exactly one triple T where the
    object is a well-formed SHACL list" (6.4). An ill-formed union or intersection with a
    one-member list satisfies this rule, so it is read as a call of a function named sh:union
    (`ex_union_one_member`) instead of being ill-formed. Choice: literal. Narrow (ambiguity).
11. "for each target node T of S that conforms to all conditions of R" (8.4 pseudo-code). The
    graph in which targets and conditions are evaluated is not named; nor is it said whether the
    rules of a deactivated shape run. Choice: the current data graph including the triples
    already visible to that shape; rules of deactivated shapes run (only deactivated rules are
    skipped). Narrow (ambiguity).
12. "For each combination of members s of S, p of P and o of O, infer a triple with subject s,
    predicate p and object o." (8.5). Node expressions can yield literals as subjects or
    non-IRIs as predicates; no filter is stated. Choice: no filter (`tripleCombos`). Narrow
    (ambiguity).
13. `sh:rule [ a sh:JSRule ; # This triple is optional` (SHACL-JS 9.1 example) against
    SHACL-AF 8.2 rule-type "Each SHACL rule has at least one rdf:type which is a IRI" and 8.4
    "does not support any of the rule types of the rule, then it reports a failure". Without the
    triple, execution fails (`ex_js_rule_untyped`). Choice: AF rules followed. Narrow (example).
14. `sh:jsLibrary [ sh:jsLibraryURL "http://example.org/js/germanLabel.js" ]` (SHACL-JS 6.1;
    7.1, 8.1, 9.1 likewise without rdf:type). Violates jsLibrary-class ("well-formed SHACL
    instances of the class sh:JSLibrary"), and in 6.1 also jsLibraryURL-datatype (a plain
    string, not xsd:anyURI) (`ex_german_syntax`). Narrow (example).
15. `var p = TermFactory.namedNode("http://example.org/ns#germanLabel");` (SHACL-JS 6.1) while
    the data uses ex: = http://example.com/ns#. As written the function finds no values and the
    shown report is not produced (`ex_german_as_written`). Narrow (example).
16. `var NS = "http://datashapes.org/js/tests/rules/rectangle.test#";` (SHACL-JS 9.1) while the
    data uses ex:. As written `it.next()` returns null and `.object` throws, so the rule fails
    (`ex_js_rule_as_written`). Narrow (example).
17. "executing any JavaScript libraries that are values of sh:jsLibrary (including the libraries
    referenced by those libraries)" (SHACL-JS 5). The order in which libraries and their
    dependencies run is not fixed. Choice: dependencies first, then in the order listed.
    Narrow (ambiguity).
18. SHACL-JS 6.3 gives rules for a String, an Array, an Object and false, but none for true,
    undefined, null or a Number. Choice: no result (true is the "no violation" value of the 7.1
    example). Narrow (ambiguity).
19. "Otherwise, for each focus node F and each value node V, execute ?E using a mapping
    { "this" : F, "value" : V }." (SHACL-JS 7.3). The mapping omits the component's parameter
    values, yet the document's own validator `hasMaxLength($value, $maxLength)` needs
    $maxLength; read literally the call throws and validation fails
    (`ex_maxlen_as_specified`). With the parameter values added it works
    (`ex_maxlen_with_params`). Choice: both variants modelled (`withParams`). Possible defect in
    normative text.
20. SHACL-JS 6.1 report shows `sh:resultPath ex:germanLabel` for a node shape whose function
    returns only `{ value : object }`; by 6.3 a node-shape result gets sh:resultPath only from
    R.path. Choice: no path (`ex_german_report`). Narrow (example).
21. `return label.value;` (SHACL-JS 3.3 example) while 3.1.3 names the attribute `lex`; `value`
    is undefined on Literal objects. Not modelled. Narrow (example).
