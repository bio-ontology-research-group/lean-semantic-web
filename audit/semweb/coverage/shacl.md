# Shapes Constraint Language (SHACL): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| Shapes Constraint Language (SHACL) | W3C Recommendation, 20 July 2017 | https://www.w3.org/TR/shacl/ | `semweb-audit-scratch/full/shacl/src/shacl.html` (text: `shacl.txt`) |
| SHACL Errata | page as of 10 Dec 2026 | https://www.w3.org/2017/shacl/errata | `semweb-audit-scratch/full/shacl/src/errata.html` (it only points to the GitHub issue list; no errata text to apply) |

Grammars the document cites for its syntax rules were transcribed from the cited specifications,
not from memory of SHACL: SPARQL 1.1 VARNAME / PN_CHARS_BASE, XML NCName, RFC 4647 basic filtering
(SPARQL langMatches), SPARQL 1.1 Sec. 18.4 property-path evaluation, SPARQL 1.1 Sec. 17.1 operand
types, XSD integer-type ranges.

Lean: `Owl2Verify/SemWeb/Full/ShaclFull.lean` importing `Owl2Verify/SemWeb/Full/ShaclFull/*.lean`
(namespace `Owl2Verify.SemWeb.Full.ShaclFull`).

## Summary

- Inventory: 150 normative items (rows below). Status: 121 full, 8 simplified, 16 parameter,
  5 omitted.
- Lean: 12 files, 3799 lines; 85 theorems (67 checks of the document's examples, the
  earlier findings and Appendix C by `decide +kernel`; 18 general lemmas proved for all
  inputs). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`; main theorems depend only on
  `propext`, `Classical.choice`, `Quot.sound` (see Axioms check).
- The executable validator is `validate : Params → Graph → Graph → Bool → Except String
  ValidationReport` (Report.lean): data graph and shapes graph in, validation report or failure
  out. It reproduces exactly the report of the document's first example (1.4) and of the
  examples of 2.1.4, 4.7.1, 4.8.1, 5.1, 6.2.3.1, 6.2.3.2.
- Three most important limits, in plain words:
  1. SPARQL itself is a parameter. SHACL-SPARQL is translated (pre-binding, restrictions, PATH,
     prefixes, result mapping), but query parsing and evaluation must be supplied; the SPARQL
     examples run on a small evaluator for a fragment of SPARQL, with queries written as syntax
     trees, and the $PATH substitution is done on the syntax tree rather than on the query text.
  2. Regular expressions, ill-typedness of datatypes other than string, boolean and the integer
     types, and `<`/`<=` beyond integers and strings are parameters, so sh:pattern, sh:datatype
     on such types and the range / lessThan components are only as good as the supplied
     functions.
  3. Recursion is handled the way the document permits but does not define: a recursive shapes
     graph is refused with a failure, and the mutual unfolding of validation and conformance has
     a depth bound (number of shapes plus two) whose exhaustion is a failure. That the bound is
     enough for every non-recursive graph without sibling loops is not proved.

## Coverage table

Lean names are in the files `Rdf`, `Paths`, `Sparql`, `Shapes`, `Validate`, `Syntax`, `Report`
under `Owl2Verify/SemWeb/Full/ShaclFull/`.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1 | RDF term, triple, graph, IRI, literal, blank node, datatype (RDF 1.1) | `Term`, `Literal`, `Triple`, `Graph` | full | graph = finite list read as a set; literals carry datatype and language tag |
| 1.1 | Language tags (BCP47) | `Literal.lang` | simplified | tags are strings; BCP47 well-formedness not checked (not needed by any rule) |
| 1.1 | Property; "has a value v for property p" | `values` | full | |
| 1.1 | "Every value of P in graph G" | `allValuesOf` | full | |
| 1.1 | Value for a SPARQL property path (`SELECT ?s ?o WHERE { ?s p' ?o }`) | `pathValues`, `evalPairs` | full | SPARQL 18.4 with both ends variables; zero-length steps range over nodes(G) |
| 1.1 | SHACL list and its members | `listMembersAux`, `listMembers`, `isShaclList`, `members` | full | cycle check = "not itself a value of rdf:rest+"; Observation O4 |
| 1.1 | Binding, solution | `Binding`, `Solution` | full | |
| 1.1 | SHACL subclass / superclass | `shaclSuperclasses`, `isShaclSubclass` | full | closure in rounds (fuel = graph size + 1) |
| 1.1 | SHACL type | `shaclTypes` | full | |
| 1.1 | SHACL class | `isShaclClass` | full | |
| 1.1 | SHACL instance (RDFS subclass reasoning over the given graph) | `isShaclInstance`, `shaclInstances` | full | only rdf:type / rdfs:subClassOf triples of that graph, as the text says |
| 1.1 | SHACL Core vs SHACL-SPARQL | `Params.sparqlOn`, `components` | full | |
| 1.2 | Prefixes; true / false | `rdf`, `rdfs`, `sh`, `xsd`, `owl`, `trueT`, `falseT` | full | |
| 1.3 | Ill-formed / well-formed nodes; ill-formed shapes graph | `illFormedNodes`, `wellFormed`, `syntaxViolations` | full | |
| 1.3 | Core processors ignore SHACL-SPARQL constructs (informative) | `components false` | full | checked by `ex_core_ignores_sparql` |
| 1.5 | sh:entailment: failure if unsupported, else provide entailments | `applyEntailments`, `Params.entailment` | parameter | regimes are closure functions supplied by the caller |
| 2.1 | Shape (four conditions) | `isShape`, `shapesOf` | full | |
| 2.1 | sh:Shape / sh:NodeShape / sh:PropertyShape as SHACL types | `isShape` | full | |
| 2.1.1 | Constraint component, mandatory and optional parameters | `Component`, `coreComponents` | full | |
| 2.1.1 | Constraint declared by a shape (one value per mandatory parameter, all optional values) | `declaredConstraintsOf`, `combos`, `Constraint` | full | |
| 2.1.1 | Each value of a single-parameter component is its own constraint (conjunction) | `combos` | full | |
| 2.1.1 | Multi-parameter components: more than one value is ill-formed | `multipleParameters` | full | |
| 2.1.1 | Validate against each constraint with values for all mandatory parameters | `declaredConstraints`, `validateFocus` | full | |
| 2.1.2 | Focus node | argument of `validateFocus` | full | |
| 2.1.3 | Target declarations; target of a shape = union | `targetOf` | full | lemmas `nodeTarget_mem_target` etc. |
| 2.1.3.1 | Node targets | `nodeTargets` | full | |
| 2.1.3.2 | Class-based targets | `classTargets` | full | |
| 2.1.3.3 | Implicit class targets | `implicitClassTargets` | full | |
| 2.1.3.3 | implicit-targetClass-nodeKind | `coreRules1` | full | |
| 2.1.3.4 | Subjects-of targets | `subjectsOfTargets` | full | |
| 2.1.3.5 | Objects-of targets | `objectsOfTargets` | full | |
| 2.1.3.x | Target value node kinds (targetNode IRI or literal; others IRIs) | `coreRules1` | full | |
| 2.1.4 | Severity: at most one, IRI, default sh:Violation; sh:Info / sh:Warning / sh:Violation | `severityOf`, `builtinSeverities`, rules | full | |
| 2.1.5 | sh:message values are string or language-tagged; copied to results | `messagesOf`, `mkRes`, rule message-datatype | full | |
| 2.1.5 | "should not have more than one value for sh:message with the same language tag" | none | omitted | SHOULD, not a syntax rule (not in Appendix B) |
| 2.1.6 | Deactivation: at most one value, true or false; all terms conform | `isDeactivated`, `validateFocus`, `deactivated_conforms` | full | |
| 2.2 | Node shape; sh:NodeShape instances have no sh:path | `isNodeShape`, rule NodeShape-path-maxCount | full | |
| 2.3 | Property shape; at most one sh:path; path well-formed; sh:PropertyShape instances have one sh:path | `isPropertyShape`, rules path-maxCount, path-node, PropertyShape-path-minCount | full | disjointness: `node_property_disjoint` |
| 2.3.1 | Path mapping path(p,G); equivalent paths | `pathOf`, `equivalentPaths` | full | |
| 2.3.1 | Well-formed path: satisfies exactly one rule | `wfPathAux`, `wfPath` | full | counts the seven rules |
| 2.3.1 | Not well-formed if a blank node references itself transitively | `wfPathAux` (branch stack) | full | |
| 2.3.1.1 | Predicate path and its mapping | `wfPathAux`, `pathMapAux` | full | |
| 2.3.1.2 | Sequence path syntax | `wfPathAux` | full | |
| 2.3.1.2 | Sequence path mapping | `pathMapAux`, `pathMapLiteral` | simplified | literal text has no base case (Observation O3, earlier SHACL-4); `pathMapLiteral` keeps the literal reading, the validator uses the evident one |
| 2.3.1.3 | Alternative path: syntax and mapping | `wfPathAux`, `pathMapAux`, `altOf` | full | right-nested as the text says |
| 2.3.1.4 | Inverse path | same | full | |
| 2.3.1.5 | Zero-or-more path | same | full | |
| 2.3.1.6 | One-or-more path | same | full | |
| 2.3.1.7 | Zero-or-one path | same | full | |
| 2.3.2 | Non-validating characteristics (sh:name, sh:description, sh:order, sh:group, sh:defaultValue) | none | omitted | section is non-normative; processors ignore these properties, as the translation does |
| 3 | Validation results use the report vocabulary; mandatory properties | `ValidationResult` | full | |
| 3.1 | Shapes graph | `Graph` | full | |
| 3.1 | owl:imports closure (informative SHOULD) | `importsClosure` | parameter | dereferencing graph names (`load`) is a parameter |
| 3.2 | Data graph: any RDF graph | `Graph` | full | |
| 3.3 | sh:shapesGraph: suggested graphs, values are IRIs | `suggestedShapesGraph`, rule shapesGraph-nodeKind | parameter | `load` parameter; Observation O15 on where the rule applies |
| 3.4 | Validation of a data graph against a shapes graph | `validateGraph`, `validate` | full | |
| 3.4 | Validation of a data graph against a shape | `validateShape` | full | |
| 3.4 | Validation of a focus node against a shape (deactivated: empty) | `validateFocus` | full | |
| 3.4 | Validation of a focus node against a constraint | `validateConstraint` | full | |
| 3.4 | Data and shapes graph immutable; idempotent | all functions pure | full | holds by construction |
| 3.4.1 | Failures (implementation-specific channel) | `Outcome` = `Except String` | full | |
| 3.4.2 | Ill-formed shapes graph: result undefined, SHOULD fail | `validate` step 1 | full | this processor fails |
| 3.4.3 | Shape-expecting parameters | `shapeExpecting` | full | |
| 3.4.3 | List-taking parameters | `listTaking` | full | |
| 3.4.3 | "refers" | `refersTo` | full | |
| 3.4.3 | Recursive shape | `refersPlus`, `isRecursiveShape`, `hasRecursiveShape` | full | |
| 3.4.3 | Validation with recursive shapes left to implementations | `Params.failOnRecursion`, fuel in `validateFocus` | simplified | one permitted implementation (fail on recursion; fuel exhaustion = failure) |
| 3.5 | Conformance of a focus node; conformance checking | `conformsTo`, `conformsTo_iff` | full | |
| 3.5 | Conformance-checking results kept out of the report | `validateConstraint` (`conf`) | full | only emptiness is used |
| 3.6 | Report = conformance + all results | `ValidationReport`, `validate` | full | |
| 3.6 | MAY limit the number of results | none | omitted | optional processor argument |
| 3.6.1 | Results graph with exactly one sh:ValidationReport | `reportGraph` | full | fresh blank nodes `_:report`, `_:result<i>` |
| 3.6.1.1 | sh:conforms iff no results | `validate`, `validate_conforms_iff` | full | |
| 3.6.1.2 | sh:result per result (except conformance-checking ones) | `reportGraph` | full | |
| 3.6.1.3 | sh:shapesGraphWellFormed | `ValidationReport.shapesGraphWellFormed` | full | `some true` exactly when the processor checked |
| 3.6.2 | sh:ValidationResult (subclass of sh:AbstractResult); mandatory focusNode, resultSeverity, sourceConstraintComponent | `ValidationResult` | full | |
| 3.6.2.1 | sh:focusNode | `ValidationResult.focusNode` | full | |
| 3.6.2.2 | sh:resultPath (equivalent to sh:path) | `mkRes`, `reportGraph` | full | the sh:path node itself; blank-node paths copied into the results graph |
| 3.6.2.3 | sh:value (at most one) | `ValidationResult.value` | full | |
| 3.6.2.4 | sh:sourceShape | `ValidationResult.sourceShape` | full | |
| 3.6.2.5 | sh:sourceConstraintComponent | `ValidationResult.sourceConstraintComponent` | full | |
| 3.6.2.6 | sh:detail (MAY) | none | omitted | the processor produces no details, which the MAY allows |
| 3.6.2.7 | sh:resultMessage from sh:message | `mkRes`, `solutionToResult` | full | no automatic messages (MAY) |
| 3.6.2.8 | sh:resultSeverity | `severityOf`, `mkRes` | full | |
| 3.7 | Value nodes of node shapes and property shapes | `valueNodes` | full | uses 1.1 path values (earlier SHACL-2 reproduced) |
| 4 | Core component table; parameter-table rules make shapes ill-formed | `coreComponents`, `Syntax` | full | |
| 4 | Validators define the only results; each result is a new node | `validateConstraint` (list multiplicity) | full | |
| 4.1.1 | sh:class validator; class-nodeKind | `validateConstraint` "Class" | full | |
| 4.1.2 | sh:datatype validator (SPARQL datatype function; ill-typed for supported types) | `datatypeMatches`, `illTyped` | parameter | supported list and ill-typedness beyond string/boolean/integers are parameters (earlier SHACL-3) |
| 4.1.2 | datatype-nodeKind, datatype-maxCount | `coreRules2` | full | |
| 4.1.3 | sh:nodeKind validator; nodeKind-in, -maxCount | `nodeKindMatches`, `nodeKinds` | full | `nodeKind_three` |
| 4.2.1 | sh:minCount validator; scope, maxCount, datatype rules | "MinCount" | full | `minCount_zero` proves the stated remark |
| 4.2.2 | sh:maxCount validator; rules | "MaxCount" | full | |
| 4.3.1 | sh:minExclusive (`$minExclusive < v` not true) | "MinExclusive", `sparqlLt` | parameter | integers and strings computed; other operand types parameter |
| 4.3.2 | sh:minInclusive | "MinInclusive", `sparqlLe` | parameter | as above |
| 4.3.3 | sh:maxExclusive | "MaxExclusive" | parameter | as above |
| 4.3.4 | sh:maxInclusive | "MaxInclusive" | parameter | as above |
| 4.3.x | Range parameter rules (literals, at most one) | `coreRules2` | full | |
| 4.4.1 | sh:minLength (STRLEN of str; blank nodes fail) | "MinLength" | full | |
| 4.4.2 | sh:maxLength | "MaxLength" | full | |
| 4.4.3 | sh:pattern / sh:flags (SPARQL REGEX) | "Pattern", `Params.regex` | parameter | |
| 4.4.3 | pattern-datatype, flags-datatype; pattern-regex | `coreRules2` | parameter | validity of a pattern is `Params.validRegex` |
| 4.4.4 | sh:languageIn (langMatches basic filtering) | "LanguageIn", `langMatches` | full | RFC 4647 basic filtering implemented |
| 4.4.5 | sh:uniqueLang | "UniqueLang" | full | |
| 4.5.1 | sh:equals (both directions) | "Equals" | full | |
| 4.5.2 | sh:disjoint | "Disjoint" | full | |
| 4.5.3 | sh:lessThan (one result per failing pair) | "LessThan" | parameter | comparison as in 4.3 |
| 4.5.4 | sh:lessThanOrEquals | "LessThanOrEquals" | parameter | as above |
| 4.5.x | Property-pair rules (IRIs; node shapes cannot use lessThan / lessThanOrEquals) | `coreRules3` | full | |
| 4.6.1 | sh:not (failure propagation) | "Not" | full | |
| 4.6.2 | sh:and | "And" | full | |
| 4.6.3 | sh:or | "Or" | full | |
| 4.6.4 | sh:xone | "Xone" | full | |
| 4.6.x | Logical rules (lists; members well-formed shapes) | `coreRules3`, `illFormedRounds`, `syntaxViolations` | full | well-formedness propagates through shape values |
| 4.7.1 | sh:node (well-formed node shapes) | "Node" | full | |
| 4.7.2 | sh:property (results of the property shape; fresh results per reach) | "Property" | full | component IRI: Observation O1 |
| 4.7.3 | Sibling shapes | `siblingShapes` | full | |
| 4.7.3 | sh:qualifiedMinCount / sh:qualifiedMaxCount validators | "QualifiedMinCount", "QualifiedMaxCount" | full | sibling loops end in a failure (earlier SHACL-1) |
| 4.7.3 | Qualified rules (node shapes cannot use; datatypes) | `coreRules4` | full | |
| 4.8.1 | sh:closed / sh:ignoredProperties (result path = predicate) | "Closed" | full | |
| 4.8.2 | sh:hasValue | "HasValue" | full | |
| 4.8.3 | sh:in; in-node, in-maxCount | "In" | full | |
| 5 | sh:SPARQLConstraintComponent with parameter sh:sparql | `sparqlComponent` | full | |
| 5.2 | SPARQL-based constraint syntax (sparql nodeKind, exactly one sh:select string, message, deactivated) | `sparqlRules1` | full | |
| 5.2 | sh:select is a valid SELECT query projecting this | `selectQueryProblems` | parameter | validity = `SparqlEngine.parse` |
| 5.2 | PATH only in predicate position of a triple pattern | `pathPositionOK` | full | |
| 5.2.1 | Prefix declarations (sh:declare / sh:prefix / sh:namespace rules) | `sparqlRules2` | full | |
| 5.2.1 | Collection via sh:prefixes/owl:imports*/sh:declare; conflicting namespaces ill-formed | `prefixDecls`, `prefixMappings`, `prefixConflict` | full | |
| 5.2.1 | Prepend PREFIX lines; failure if the result does not parse | `withPrefixes`, `prepareQuery` | full | parse itself is the parameter |
| 5.3 | Validator of SPARQL-based constraints (deactivated, pre-binding, PATH substitution, one result per solution, ?failure) | `validateSparqlConstraint`, `substituteShapePath` | simplified | $PATH substituted on the algebra tree, not in the query string |
| 5.3.1 | Pre-bound this / shapesGraph / currentShape; unsupported → failure | `standardBindings`, `prepareQuery` | full | |
| 5.3.2 | Mapping of solution bindings to result properties | `solutionToResult` | full | Observations O6, O7 |
| 5.3.2 | {?var} / {$var} message templates (SHOULD) | `fillTemplate` | simplified | string representation = SPARQL str |
| 6.2 | SPARQL-based constraint component = IRI with SHACL type sh:ConstraintComponent | `isSparqlComponent`, `sparqlComponentIRIs`, `declaredComponent` | full | |
| 6.2.1 | Parameter declarations: one sh:path IRI, sh:optional boolean at most once, at least one mandatory parameter | `sparqlRules3` | full | |
| 6.2.1 | Local name; parameter name; VARNAME; not-in list; unique names | `localName`, `parameterName`, `isVarname`, rules | full | local name read literally (Observation O5) |
| 6.2.1 | Parameter-conformance (sh:Parameter subclass of sh:PropertyShape) | `parameterConformance` | simplified | read as: the shape, as focus node in the shapes graph, conforms to the declaration (Observation O11) |
| 6.2.2 | sh:labelTemplate values are strings | rule labelTemplate-datatype | full | rendering is informative |
| 6.2.3 | Validator selection (nodeValidator / propertyValidator / validator; none → ignore) | `selectValidator` | full | "one of the values" = the first |
| 6.2.3.1 | SELECT-based validators (type, exactly one sh:select, valid SELECT projecting this) | rules, `selectQueryProblems` | parameter | query validity via `parse` |
| 6.2.3.2 | ASK-based validators (type, exactly one sh:ask string, valid ASK) | rules, `askQueryProblems` | parameter | query validity via `parse` |
| 6.3 | Validation with SPARQL-based components (ASK: solution per failing value node; SELECT: PATH; parameter pre-binding; same result rules) | `validateSparqlComponent` | simplified | PATH on the algebra tree; ?failure applied to components too (Observation O17) |
| A | Restrictions: no MINUS, SERVICE, VALUES, AS ?var for pre-bound vars; subqueries return pre-bound vars | `prebindingViolations` | full | |
| A | Table(μ), Values insertion Replace(X, μ) | `replaceP`, `Pattern.table` | full | inside Graph(?v, …) and EXISTS too (Observation O9) |
| A | Pre-binding = evaluation of (Replace(E, μ), DS, QF) | `evalSelectPrebound`, `evalAskPrebound` | full | |
| A / 1.6 | SPARQL 1.1 parsing and evaluation | `SparqlEngine` | parameter | `toyEngine` evaluates a fragment for the examples only |
| B | All 95 syntax rules | `coreRules1`–`coreRules4`, `sparqlRules1`–`sparqlRules4`, `parameterConformance`, `syntaxViolations` | full | definitional rules enter through the rules that use them; pattern-regex, select-query-valid, ask-sparql use parameters (rows above) |
| C | SHACL shapes to validate shapes graphs | `listShapes`, `pathShapes` (ShaclShacl.lean) | simplified | list and path shapes transcribed and run; ShapeShape etc. not transcribed |
| D | Summary of Core validators | as Sec. 4 | full | same texts as Sec. 4 |
| E | Security and privacy | none | omitted | non-normative |

## Validation

All by `decide +kernel` on the executable functions unless noted; files `Examples.lean`,
`ExamplesSparql.lean`, `ShaclShacl.lean`, `Facts.lean`.

- 1.4 first example: `ex14_report` (the four results of the document's report, in its order),
  `ex14_wellFormed`.
- 2.1.3 targets: `ex_targetNode`, `ex_targetClass`, `ex_targetClass_subclass` (ex:Who only),
  `ex_implicitTarget`, `ex_targetSubjectsOf`, `ex_targetObjectsOf`.
- 2.1.4 / 2.1.5 severity and messages: `ex_severity` (the two full results of the document's
  report). 2.1.6: `ex_deactivated`, `ex_not_deactivated`.
- 2.3.1 paths: `ex_paths` (all five rows of the document's path table), `ex_path_sparql`,
  `ex_paths_illformed`, `ex_equivalent_paths`.
- 3.4.3 recursion: `ex_recursive`, `ex_recursive_fuel`.
- Sec. 4, one per component, using the document's example data where it has any: `ex_class`,
  `ex_datatype`, `ex_nodeKind`, `ex_minCount`, `ex_maxCount`, `ex_range`, `ex_exclusive`,
  `ex_length`, `ex_pattern`, `ex_languageIn`, `ex_uniqueLang`, `ex_equals_disjoint`,
  `ex_equals_both`, `ex_lessThan`, `ex_not`, `ex_and`, `ex_or`, `ex_xone`, `ex_node` (full
  result of the document's report), `ex_node_graph` (results graph), `ex_qualified`,
  `ex_siblings`, `ex_hand` (thumb/finger example, with a digit that is both), `ex_closed` (full
  result), `ex_hasValue_in`.
- Appendix B: `ex_illformed_targetClass`, `ex_multiple_parameters` (both 2.1.1 examples),
  `ex_illformed_scope` (with not-node propagation), `ex_illformed_failure`.
- Appendix A and 5.2: `ex_replace_bgp` (proved for all μ by `rfl`), `ex_prebinding_restrictions`,
  `ex_path_position`.
- Sec. 5 / 6: `ex_prefixes` (PREFIX lines of the 5.2.1 example), `ex_sparql_constraint` (the
  document's 5.1 report, all properties), `ex_sparql_constraint_path`, `ex_core_ignores_sparql`,
  `ex_sparql_deactivated`, `ex_parameter_name`, `ex_select_component` (6.2.3.1, message template
  filled with the parameter), `ex_ask_component` (6.2.3.2), `ex_parameter_conformance`,
  `ex_parameter_name_not_in`.
- Appendix C (partial): `shaclShacl_wellFormed`, `shaclShacl_lists`, `shaclShacl_paths` (agrees
  with the 2.3.1 rules on the document's paths and two ill-formed ones),
  `shaclShacl_misses_path_recursion`.
- General lemmas (all inputs): `validate_conforms_iff` (3.6.1.1), `conformsTo_iff` (3.5),
  `deactivated_conforms`, `deactivated_no_results` (2.1.6), `validateFocus_zero`,
  `nodeTarget_mem_target`, `classTarget_mem_target`, `subjectsOf_mem_target`,
  `objectsOf_mem_target` (2.1.3 union), `nodeKind_three` (4.1.3 table), `datatypeMatches_dt`,
  `langMatches_star`, `instance_of_type`, `node_property_disjoint` (2.3 remark), `minCount_zero`
  (4.2.1 remark), `localName_literal`, `nil_members_empty`, `mem_dedup`.
- Earlier fragment audit (`audit/semweb/shacl.md`) reproduced against the full model:
  `shacl1_reproduced` (well-formed, no recursive shape by 3.4.3, P is its own sibling, the
  validator can only fail; liar and truth-teller variants), `shacl2_reproduced` (empty value
  nodes at a target outside the data graph, minCount result, versus {ex:a} when the path is
  evaluated from the focus node), `shacl3_reproduced` (two readings of "datatypes supported by
  SPARQL 1.1" disagree on "2017-02-30"^^xsd:date; "300"^^xsd:byte refused),
  `shacl4_reproduced` (literal sequence mapping undefined, repaired mapping defined).
- No official test suite case was run (the W3C data-shapes test suite was not downloaded); the
  document's examples above are the validation set.
- Axioms: `#print axioms` on `validate_conforms_iff`, `ex14_report`, `shacl1_reproduced`,
  `ex_sparql_constraint`, `minCount_zero`, `conformsTo_iff`, `ex_hand` (scratch file outside the
  repository): see the final section of this file.

## Stated claims not proved

- 2.3 "the definitions of well-formed property shapes and node shapes make these two sets of
  nodes disjoint": proved (`node_property_disjoint`).
- 4.2.1 "If the minimum cardinality value is 0 then this constraint is always satisfied":
  proved (`minCount_zero`).
- 4.4.1 note "if the value of sh:minLength is 0 ... the constraint is still violated if the
  value node is a blank node": follows from the validator text; not stated as a theorem.
- 4.6.2-4.6.4 "the order of those shapes does not impact the validation results": not proved
  (would need permutation invariance of the list folds).
- 3.4 "SHACL processing is thus idempotent": holds by construction (pure functions); no theorem.
- 5.3 / 6.3 "processors may choose alternative approaches as long as the outcome is
  equivalent": not formalised.
- Modelling claims of this translation, not of the document, also not proved: that the default
  fuel (number of shapes plus two) is enough whenever the dependency relation (refers plus
  sibling shapes) is acyclic; that the round bounds of `reachRounds` (number of nodes plus one
  or two) reach the full closure; that `pathValues` agrees with `evalFrom` for nodes of the
  data graph (checked on examples only).

## Observations

- O1. 4.7.2 heading: "Constraint Component IRI: sh:PropertyShapeComponent", while Appendix D
  and the SHACL vocabulary use "sh:PropertyConstraintComponent". Choice: the latter. Not in the
  earlier audit (editorial).
- O2. Non-normative example slips: the 1.4 report has "sh:sourceShape sh:PersonShape" (should
  be ex:PersonShape) and its prose speaks of "sh:regex"; the informative SPARQL definition of
  4.5.4 uses "$lessThan" instead of "$lessThanOrEquals". No effect on the translation. Not in
  the earlier audit (editorial, non-normative).
- O3. 2.3.1.2 "path(p,G) is a SPARQL SequencePath of path(v1,G) as elt1, and the results of the
  path mapping of the list node of v2 as elt2": for two members the list node of v2 is a
  one-member list, which is no SHACL property path, so the mapping is undefined. Choice: map
  the remaining members (for n = 2, path(v2,G)); the literal reading is kept as
  `pathMapLiteral`. Already in the earlier audit (SHACL-4), reproduced.
- O4. 1.1 SHACL list: "either rdf:nil (provided that rdf:nil has no value for either rdf:first
  or rdf:rest), or has exactly one value for the property rdf:first ...". Whether rdf:nil with
  rdf:first/rdf:rest values can be a list by the second branch is not said. Choice: no. New,
  minor.
- O5. 6.2.1 "The local name of an IRI is defined as the longest NCNAME at the end of the IRI,
  not immediately preceded by the first colon in the IRI." Read literally, the local name of
  "urn:lang" is "ang" (the longest NCName suffix whose preceding character is not the first
  colon), which is surely not intended; the text does not say what the local name is when the
  whole part after the scheme is an NCName. Choice: literal reading (`localName_literal`).
  New; possible small specification defect (affects parameter names of components declared
  with IRIs such as "urn:lang").
- O6. 5.3.2 sh:value fallback "The value node": for SELECT-based constraints and validators on
  property shapes there are several value nodes and the text does not say which one. Choice:
  focus node for node shapes (3.7), no sh:value for property shapes. New.
- O7. 2.1.5 "all validation results produced as a result of the shape will have exactly these
  messages as their value of sh:resultMessage" conflicts with 5.3.2, which takes the binding of
  ?message or the sh:message of the SPARQL-based constraint / validator / component first.
  Choice: 5.3.2 for SPARQL-based results, the shape's messages when 5.3.2 yields none. New.
- O8. 6.2.3 "use one of the values of sh:nodeValidator ..." leaves the choice open when there
  are several. Choice: the first. New, minor (results may differ between validators).
- O9. Appendix A Replace(X, μ) "replace each occurence Y of a Basic Graph Pattern, Property
  Path Expression, Graph(Var, pattern) in X": does not say whether occurrences inside a replaced
  Graph(Var, pattern) or inside EXISTS expressions count. Choice: all occurrences, including
  inside EXISTS (needed for $this inside FILTER EXISTS). The earlier audit judged pre-binding
  well defined for the queries the document uses, without formalising it; this choice is new.
- O10. 5.3 / 6.3 "substitute the variable PATH ... with a valid SPARQL surface syntax string":
  a textual substitution. Choice: the translation substitutes on the algebra tree after
  parsing (equivalent when parsing commutes with the substitution). Modelling choice, not a
  defect.
- O11. 6.2.1 "Shapes that do not conform with the constraints declared for the parameters are
  ill-formed": the text does not say against which data graph, or with which focus node.
  Choice: the shape is the focus node, the shapes graph is the data graph, and the parameter
  declaration is the property shape. New.
- O12. 3.4 "Given a focus node in the data graph" versus targets outside the data graph
  (2.1.3 note) and 1.1 + 3.7 value nodes: already in the earlier audit (SHACL-2), reproduced
  (`shacl2_reproduced`).
- O13. 3.4.3 "refers" ignores the dependency through sibling shapes (4.7.3), so a shapes graph
  with no recursive shape can make a shape depend on itself: already in the earlier audit
  (SHACL-1), reproduced (`shacl1_reproduced`: the validator can only report a failure).
- O14. 4.1.2 "for the datatypes supported by SPARQL 1.1" is undefined: already in the earlier
  audit (SHACL-3), reproduced; the supported list is a parameter.
- O15. Rule shapesGraph-nodeKind ("Every value of sh:shapesGraph is an IRI") is listed among the
  shapes-graph syntax rules, but 3.3 places sh:shapesGraph triples in the data graph. Choice:
  checked on the shapes graph, as Appendix B says. New, minor.
- O16. Appendix C ("should be understood as normative") does not check path-non-recursive:
  shsh:PathShape accepts [ sh:inversePath _:loop ] with _:loop its own subject
  (`shaclShacl_misses_path_recursion`). The appendix presents itself as covering "many" rules,
  so this is a gap, not a contradiction. New, minor.
- O17. 6.3 "The production rules for the validation results are identical to those for
  SPARQL-based constraints": whether the ?failure rule of 5.3 also applies to components is
  not said. Choice: yes. New, minor.
- O18. Integer-valued parameters: a literal such as "abc"^^xsd:integer passes the syntax rules
  ("literals with datatype xsd:integer") but has no integer value, so sh:minCount etc. have no
  meaning. Choice: failure at validation time. New, minor.
- O19. The 1.1 definition of SHACL instance needs the rdfs:subClassOf triples in the graph
  where the instance is sought (data graph for sh:class and class targets, shapes graph for
  shape typing); the translation follows this literally, so a shape typed with a subclass of
  sh:NodeShape declared only in the SHACL vocabulary graph is not recognised. Consistent with
  the text; noted because sh:Parameter is declared a SHACL subclass of sh:PropertyShape only in
  the vocabulary.

## Axioms check

Scratch file `semweb-audit-scratch/full/shacl/t/Axioms.lean` (outside the repository), run after
the full rebuild of all 12 files with zero errors:

- `validate_conforms_iff`, `conformsTo_iff`, `minCount_zero`, `ex14_report`, `ex_hand`,
  `ex_sparql_constraint`, `ex_select_component`, `shacl1_reproduced`, `shacl2_reproduced`,
  `shacl3_reproduced`, `shaclShacl_paths`: [propext, Classical.choice, Quot.sound]
- `node_property_disjoint`, `mem_dedup`, `shacl4_reproduced`: [propext]
- `ex_replace_bgp`: no axioms.
