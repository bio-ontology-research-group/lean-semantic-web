# SPARQL 1.2 RL and LD Patch: Lean translation coverage

## Documents

* Main document: **SPARQL 1.2 RL, W3C Working Draft 07 December 2026** (a draft, not a Recommendation), `https://www.w3.org/TR/sparql12-rl/`, this version `https://www.w3.org/TR/2026/WD-sparql12-rl-20261207/`, editors David, Habgood, Seaborne, Steyskal (Data Shapes Working Group). Saved as `$DATA/semweb-audit-scratch/full/sparql-rl/src/rl.html` (text dump `rl.txt`). Called "RL" below. The document has no RDF syntax for rules; Appendix A (translation to SPARQL) contains only Issue 1303.
* Test suite of RL from the Working Group repository (`w3c/data-shapes`, folder of the SPARQL-RL tests): `src/ts/` with `wellformed/` (86 rule files and a manifest), `stratification/` (21 rule files), `eval/` (185 files: 61 rule files with data and expected results), `README.md`.
* Secondary document: **Linked Data Patch Format, W3C Working Group Note 28 July 2015**, `https://www.w3.org/TR/ldpatch/`, saved as `src/ldpatch.html` (text `ldpatch.txt`). Called "LD Patch" below.
* Consulted, not translated: XML 1.0 section 6 (EBNF notation used by both grammars), SPARQL 1.1/1.2 Query (expression semantics, set functions), Turtle (productions borrowed by LD Patch), RFC 5789 (PATCH).
* Lean: the umbrella `Owl2Verify/SemWeb/Full/SparqlRl.lean` and the parts under `Owl2Verify/SemWeb/Full/SparqlRl/`: `Syntax`, `WellFormed`, `Depend`, `Eval`, `Process`, `TestEnv`, `Examples`, `Worked`, `TestSuite`, `Ebnf`, `Grammar`, `GrammarChecks`, `GrammarExamples1`-`3`, and `LdPatch/{Core,Examples,Grammar,GrammarChecks}`. No other `Owl2Verify/SemWeb/Full/` module is imported; RDF terms are defined afresh in `Syntax` (no copied definitions).
* Scratch material (compile script, axioms check, fuel experiments) is under `$DATA/semweb-audit-scratch/full/sparql-rl/scratch/`.

## What is a parameter

| Parameter | Delegated to | Sample instance |
|---|---|---|
| `Env.apply` | SPARQL 1.2 Query functions and operators (53 built-ins, arithmetic, comparison, casts, IRI functions) | `TestEnv.tEnv`: exact decimal arithmetic (division to 6 fraction digits), numeric and string comparison, `xsd:integer` cast; everything else is an error |
| `Env.ebv`, `Env.boolLit` | SPARQL effective boolean value | `tEnv` |
| `Env.setMin`, `setMax`, `setSum` | SPARQL set functions MIN, MAX, SUM (COUNT is translated) | `tEnv` |
| `Env.WF` | the hypotheses RL places on functions: NOW constant in an evaluation, functions other than BNODE/UUID/STRUUID independent of the solution | proved for `tEnv` (`tEnv_wf`) |
| `ImportEnv.support`, `ImportEnv.read` | 4.5 "Support for importing rule sets is optional"; retrieving and parsing an imported document | `noImports`; tables in the import theorems |
| `processPrologue` resolve function | RFC 3986 IRI resolution (7.4) | none needed in the checks |
| fuel arguments | termination of the fixpoint loop, the import loop, the stratification loop and the recogniser | numbers chosen per check; running out is an explicit error value, never a wrong answer |

No `axiom`, `opaque`, `partial` or `sorry` is used.

## Summary

* Inventory: 97 rows (RL 70, LD Patch 27). Full: 74; simplified: 8; parameter: 7; omitted: 0; informative: 8. The 8 informative rows state no requirement (introductions, relation to SPARQL and Turtle, security, acknowledgements, the empty Appendix A, the "may evaluate only the needed rules" freedom of query). The simplified rows are the open points listed below (query goal, matching decision procedure, one direction of the stratification note, rule heads that are not triples, isomorphism claim, longest-match tokenisation, LL(1)/LALR(1) claim, slice order).
* Lean: 5,016 lines in 23 files (with the top file); 197 theorems, all checked by the kernel (evaluation checks by `decide +kernel`, the general results by ordinary proofs). No `example` blocks and no `#guard`.
* The three most important limits: (1) the grammar is checked as a recogniser only: there is no parser from SPARQL-RL text to the abstract syntax, so all examples and tests were translated by hand (the document defines no such mapping, Observation 1); (2) SPARQL functions, the effective boolean value and MIN/MAX/SUM are parameters, with a small exact-decimal instance used in the checks; (3) only one direction of the stratification note is proved (a stratification implies the condition), the stratification algorithm is proved only to respect the dependency edges.
* Possible new specification defects: Observation 7 (rule heads can instantiate to non-triples), Observation 8 (the goal pattern of query is undefined), Observation 15 (LD Patch says `_:b2` where its own example gives `_:b1`). All others are narrow or none.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| RL 1, 1.1, 1.2 | Introduction, terminology, document conventions | - | informative | no formal content |
| RL 2 | Conforming SPARQL-RL document: conforms to the grammar of 7.6 | `Grammar.ConformingDocument`, `Ebnf.Conforms` | full |  |
| RL 2 | Processor: evaluation not defined for non-conforming documents, rule sets not well-formed or without stratification | `prepare`, `prepare_requires_wf` | full | errors `RLError.notWellFormed`, `noStratification` |
| RL 3.1-3.10 | Overview Examples 1-11 (rules, recursion, FILTER, NOT, SET/BNODE, GROUP BY/COUNT, IMPORTS, DATA, ground matching) | `Examples.example1`-`example11`, `example3_recursive`, `example6_7`, `example10_without_ground` | full | inferred data compared with the boxes of the document |
| RL 3.5 | "rules ... that create blank nodes ... do not loop back to themselves" | `constant_head_general`, `assignment_error_rejects`, `Rule.runOnce` | full |  |
| RL 4.1 | RDF terms, triple terms, literals with language and direction, triples, graphs | `Term`, `Literal`, `Triple`, `Triple.wf`, `Graph`, `ConceptsParams`, `Literal.valid`, `Term.valid`, `Triple.valid`, `Graph.valid`, `concepts_examples` | parameter | the terms are those of RDF 1.2 Concepts: IRI syntax (RFC 3987), language tags (BCP 47) and lexical spaces are the arguments of `ConceptsParams`; the structural conditions on literals and triples are stated; graphs are lists read as sets |
| RL 4.1 | Variable, triple pattern, triple template, pattern/template for a triple term, "second element is an IRI or a variable" | `Var`, `PTerm`, `TriplePattern`, `TripleTemplate`, `TriplePattern.predOK` | full |  |
| RL 4.1 | Expression, function call, built-in functions and their arities | `Expr`, `Args`, `Op`, `BuiltIn`, `BuiltIn.arityOK`, `Expr.arityOK` | full | 53 built-ins as listed |
| RL 4.1 | Filter, negation (with evalground flag), assignment | `RuleElement.filter`, `.neg`, `.assign`, `InnerElt` | full |  |
| RL 4.1 | Group: keys, group pattern, aggregations; aggregation function (name, argument, distinct) | `RuleElement.group`, `AggFunc`, `AggAssign`, `AggName`, `AggArg` | full |  |
| RL 4.1 | "Only ... COUNT can have an aggregation argument of *, or have a distinct flag with value true" | `AggFunc.ok` | full |  |
| RL 4.1 | Allowed nesting: no NOT inside NOT, no group inside group, assignments only at top level | `InnerElt.shapeOK`, `RuleElement.shapeOK` | full | enforced by the two-level type `InnerElt`/`RuleElement` |
| RL 4.1 | Rule (id, head, body, evalground) and rule set (rules, data blocks, imports) | `Rule`, `RuleSet`, `RuleSet.dataGraph` | full |  |
| RL 4.1 | Run-once and general rules (assignment, blank node in head, aggregation, triple term with variable in head) | `Rule.runOnce`, `Rule.general`, `Rule.general_head_noBnodes` | full |  |
| RL 4.1 | Operations infer and query | `infer`, `query` | simplified | query: goal read as triple patterns (Observation 8) |
| RL 4.1 | "The query operation may ... only evaluate rules that are necessary" | - | informative | a freedom (MAY), not a requirement; `query` evaluates all rules |
| RL 4.2.1 | inScope (definition by recursion over the rule elements) | `inScopeStep`, `inScopeAt`, `inScope`, `inScopeI`, `inScope_eq_foldl`, `inScopeStep_mono` | full |  |
| RL 4.2.2 | inUse | `inUseStep`, `inUseFold`, `inUseAt`, `inUse`, `inUseI`, `inUse_map_toRE` | full |  |
| RL 4.2.3 | Triple pattern blocks tpBlocks | `tpStep`, `tpBlocks`, `tpBlocksI`, `closeBlock`, `tpBlocks_map_toRE` | full |  |
| RL 4.2.3 | Localized blank nodes: a blank node appears in only one block | `TPBlock.bnodes`, `localizedBlankNodes` | full |  |
| RL 4.2.4 | Well-formed rule: filter/assignment variables in scope, assigned variable not in scope, group conditions, head variables in scope | `wfSeq`, `wfSeqI`, `groupOK`, `basicOK`, `Rule.WellFormed`, `Rule.WellFormed.head_vars` | full | decidable version `Rule.wellFormedB` |
| RL 4.2.4 | Well-formed rule set | `RuleSet.WellFormed` | full |  |
| RL 4.3 | Matching of a triple pattern by a triple template ("replacing variables by RDF terms ... including inside triple terms") | `TPMatchesTT`, `TTGenerates`, `PTerm.inst` | full | Prop-level definitions |
| RL 4.3 | Decision procedure for that matching | `unify`, `matchesB` | simplified | by unification with fuel; agreement with `TPMatchesTT` not proved, checked on the examples |
| RL 4.3 | Rule dependency, open and closed dependency (NOT, GROUP, evalground) | `DependsOn`, `OpenDep`, `ClosedDep`, `dependsB`, `closedB`, `evalground_no_dependency` | full |  |
| RL 4.3 | Examples 12 and 13 | `Examples.example12`, `example13`, `example12_prop` | full |  |
| RL 4.3.1 | Dependency graph, labelled edges, paths, transitive and recursive dependency | `DepGraph`, `IsDependencyGraph`, `Path`, `TransitiveDep`, `RecursiveDep` | full |  |
| RL 4.3.2 | Dependency graph algorithm | `buildDependencyGraph`, `mergeLabel`, `setEdge` | full | checked on the worked example (`worked_dependency_graph`) |
| RL 4.4 | Stratification: layers, run-once and general rules per layer, edge constraints | `Layer`, `Stratification`, `IsStratification`, `isStratificationB` | full |  |
| RL 4.4.1 | Stratification condition | `StratificationCondition` | full |  |
| RL 4.4.1 note | "a stratification ... can be formed if and only if no cyclic path ... contains a closed dependency" | `stratification_condition_of_stratification` | simplified | only the direction "stratification ⇒ condition" is proved |
| RL 4.4.2 | Stratification algorithm | `stratificationAlg`, `pass`, `loop`, `loop_edgesOK` | full | output proved to respect all edges; layering checked on examples |
| RL 4.5 | Optional import support, partial support MUST signal an error, unresolvable import is an error | `ImportSupport`, `ImportEnv`, `no_support_rejects`, `partial_rejects`, `unresolvable_rejects` | parameter | retrieval and parsing of imported documents are the parameter `ImportEnv.read` |
| RL 4.5, App. B | Imports algorithm: visited set, cycles, rule set merge, blank node standardisation apart | `importsAlg`, `importsLoop`, `ruleSetMerge`, `standardizeApart`, `importsAlg_resolved`, `importsLoop_skip` | full |  |
| RL 5 | Relationship between SPARQL-RL and SPARQL | - | informative | non-normative |
| RL 6.1 | Solution mapping, compatible, merge, solution sequence | `Solution`, `solEq`, `compatible`, `merge`, `mergeSeq` | full |  |
| RL 6.1 | Substitution, replaceBlankNodes (fresh blank nodes) | `PTerm.subst`, `TriplePattern.subst`, `replaceBlankNodes` | full | fresh blank nodes from a counter |
| RL 6.2 | Preparation: well-formedness, stratification, imports | `prepare`, `resolveImports` | full |  |
| RL 6.3 | Evaluation of an expression; errors; functional forms (logical or/and, IN, IF, COALESCE, BOUND) | `evalFunction`, `evalArgs`, `applyOp`, `logicalOr`, `logicalAnd`, `inForm` | full | functional forms translated; the other functions via `Env.apply` |
| RL 6.3 | SPARQL functions and operators, effective boolean value | `Env.apply`, `Env.ebv` | parameter |  |
| RL 6.3 | NOW constant in an evaluation; BNODE/UUID/STRUUID the only solution-dependent functions | `Env.WF` | parameter | hypotheses on the parameter |
| RL 6.4 | Aggregate functions: COUNT(*), COUNT(DISTINCT), COUNT(?v); errors drop the group | `evalAggregate`, `dedupSol` | full |  |
| RL 6.4 | MIN, MAX, SUM ("SPARQL set functions") | `Env.setMin`, `setMax`, `setSum` | parameter |  |
| RL 6.5 | Blank nodes in the body treated as variables | `bnodesToVars`, `RuleElement.bnodesToVars` | full |  |
| RL 6.5 | evalRuleElements (triple patterns, FILTER, NOT, NOT GROUND, SET, GROUP) | `evalRuleElements`, `stepBasic`, `evalInner`, `evalGroupOne`, `addToGroup`, `restrict`, `evalRuleElements_map_toRE` | full |  |
| RL 6.5 | evalRule: body, head instantiation with fresh blank nodes | `evalRule`, `addAll` | simplified | instantiations that are not RDF triples are dropped (Observation 7) |
| RL 6.6 | Rule set evaluation: data blocks, strata in order, run-once rules, general rules to a fixpoint | `evalRuleSet`, `evalStratum`, `generalLoop`, `generalPass`, `applyRule`, `initState` | full | the while loop has fuel; running out gives `none` |
| RL 6.6 | Result GI disjoint from the base graph; fixpoint reached | `evalRuleSet_disjoint`, `infer_disjoint`, `generalLoop_closed`, `pass_finished` | full |  |
| RL 6.6 note | "Using BNODE ... will produce inference graphs that are graph isomorphic" | - | simplified | not proved; the model is deterministic (fresh nodes by counter) |
| RL 6.7 | Worked example: data, rules R1-R5, dependencies, stratification, evaluation of strata, result | `Worked.worked_wf`, `worked_dependency_graph`, `worked_R4_type_not_R5`, `worked_R2_matches_R1`, `worked_run_once`, `worked_stratification`, `worked_stratification_ok`, `worked_inference`, `worked_without_stratification` | full | 13 inferred triples as in the text |
| RL 7.1 | VERSION directive, version labels, "applies to the part of the document following" | `versionLabels`, `currentVersion`, `PrologueState`, `processPrologue` | full |  |
| RL 7.2 | White space, significant inside terminals | `Ebnf.run` (skip), `Grammar.skipGE` | full |  |
| RL 7.3 | Comments | `Grammar.skipGE` | full |  |
| RL 7.4 | IRI references, BASE, PREFIX, prefixed names | `processPrologue`, `expandPName` | parameter | IRI resolution is a parameter |
| RL 7.5 | Escape sequences: numeric escapes (strings, IRIs), string escapes, reserved-character escapes in local names; surrogates excluded | `unescape`, `unescapeAux`, `numericEscapeOK`, `stringEscape`, `reservedEscapeChars`, `EscContext`, `GrammarChecks.escapes` | full |  |
| RL 7.6 | Grammar productions [1]-[126] | `Grammar.prodsSyntax`, `production_numbers` | full |  |
| RL 7.6 | Terminal productions [127]-[161] | `Grammar.prodsTerminals`, `GrammarChecks.terminals_ok`, `terminals_bad` | full |  |
| RL 7.6 note 1 | Rules use EBNF of XML 1.0 | `Ebnf.GE`, `Derives` | full |  |
| RL 7.6 note 2 | Keywords case-insensitive except `a` | `Grammar.k`, `grammar_keywords_ci`, `grammar_a_cs` | full |  |
| RL 7.6 notes 3-4 | Escapes processed before parsing in IRIs/strings; no variables in DATA | `grammar_data_no_vars` | full |  |
| RL 7.6 note 5 | "the longest match is chosen" | `Ebnf.recognize` | simplified | not modelled: any split into tokens is accepted (Observation 3) |
| RL 7.6 note 6 | "The SPARQL-RL grammar is LL(1) and LALR(1)" | - | simplified | stated, not proved (listed below) |
| RL 7.6 | Example texts of Sections 3 and 6.7 conform to the grammar | `GrammarExamples1`-`3` | full | nine example texts |
| RL 7.7 | Selected terminal literal strings | `Grammar.prodsTerminals` | full |  |
| RL App. A | Translation to SPARQL (Issue 1303) | - | informative | the section is empty (an issue note only) |
| RL App. C | Media type, file extension, optional parameters | `mediaType`, `fileExtension`, `mediaTypeOptionalParams` | full |  |
| RL App. D, E | Security and privacy | - | informative | non-normative |
| RL tests | Well-formedness tests (40 positive, 46 negative) | `TestSuite.wfGood`, `wfBad`, `wellformed_positive`, `wellformed_negative` | full | all 86 |
| RL tests | Stratification tests (11 positive, 10 negative) | `stratGood`, `stratBad`, `stratification_positive`, `stratification_negative`, `stratification_tests_wf` | full | all 21 |
| RL tests | Evaluation tests (66 entries of the manifest) | `TestSuite.eval_group_03`, `eval_group_05`, `eval_neg_ground_01`, `eval_where_ground_01`, `eval_data_01`, `eval_negation_01`, and 60 theorems `EvalTests.eval_*`, `EvalTests.isoEq` | full | all 66; the result graph is compared with the inference graph up to a bijection of blank nodes (searched and verified); the numeric instance writes 1/2 as 0.500000 |
| LDP 1-2 | Introduction; Example 1-3 full example | `LdPatch.Examples.ex1`, `patch2`, `ex3`, `full_example` | full | result compared as a set, with chosen fresh blank nodes |
| LDP 2.2 | rdf:List examples 4-18 | `example5_6` … `example17_18` | full |  |
| LDP 3 | Conformance: conforming document, conforming server handles errors as in 4.3.8 | `Grammar.ConformingDocument`, `serve` | full |  |
| LDP 3 | Format IRI | `Grammar.formatIRI` | full |  |
| LDP 4.1 | Argument graphs, variables and blank nodes in them; "scope of blank node identifiers is the whole LD Patch document" | `ANode`, `ATriple`, `ArgGraph`, `PState.argGraph`, `bnode_scope` | full |  |
| LDP 4.1 | Literals as lexical form with language tag or datatype | `Literal` (from `Syntax`) | full |  |
| LDP 4.2 | Path expressions: StepForward, StepBackward, StepAt (negative index), Filter (with equality), UnicityConstraint | `Step`, `PathElt`, `Path`, `stepFwd`, `stepBwd`, `stepAt`, `evalPath`, `evalElt`, `stepAt_examples` | full |  |
| LDP 4.3.1 | Bind: exactly one node, override earlier binding | `Stmt.bind`, `PState.exec`, `rebind`, `example20` | full |  |
| LDP 4.3.2 | Add | `Stmt.add`, `graphUnion`, `add_not_422` | full |  |
| LDP 4.3.3 | AddNew | `Stmt.addNew`, `addNew_deleteExisting_ok` | full |  |
| LDP 4.3.4 | Delete ("does not fail if ... did not exist") | `Stmt.delete`, `graphMinus`, `delete_not_422` | full |  |
| LDP 4.3.5 | DeleteExisting | `Stmt.deleteExisting` | full |  |
| LDP 4.3.6 | Cut: remove the blank node and everything reachable through blank nodes | `Stmt.cut`, `cutClosure`, `cutGraph` | full |  |
| LDP 4.3.7 | UpdateList, slices (0-based, negative, omitted index) | `Stmt.updateList`, `normSlice`, `sliceReplace`, `slices`, `slice_agreement` | full |  |
| LDP 4.3.7, App. A | UpdateList algorithm on reified lists; Fig. 1-2 | `updateListAlg`, `buildCollection`, `appendixA_figure` | full |  |
| LDP 4.3.8 | Atomicity (RFC 5789) | `serve`, `serve_atomic`, `atomic_example` | full |  |
| LDP 4.3.8 | 422 conditions (Bind, unicity, Cut twice, Cut on non-blank, DeleteExisting, AddNew, UpdateList without unique object or well-formed collection, index too large) | `Status`, `errors_422`, `node_err`, `argGraph_err` | full |  |
| LDP 4.3.8 | 400 conditions (slice order, undeclared prefix, unbound variable) | `Patch.staticOK`, `sliceOrderOK`, `prefixesDeclared`, `varsBoundBefore`, `errors_400`, `serve_codes` | simplified | slice order for mixed signs read as allowed (Observation 13) |
| LDP 4.3.8 | Other errors: RFC 5789 codes | `Status.code`, `serveWith`, `serveWith_atomic`, `serveWith_codes` | parameter | the error codes of RFC 5789 section 2 are the argument `rfc5789` of `serveWith`; a failure of that kind leaves the target unchanged |
| LDP 4.3.9 | Unambiguous blank node; Example 24 | `Unambiguous`, `example24_unambiguous`, `example24_b1_paths` | full | `_:b1` ambiguity checked only for two paths |
| LDP 6 | Grammar productions [1]-[26] and the borrowed SPARQL/Turtle productions | `LdPatch.Grammar.prods`, `labels` | full |  |
| LDP 6 | Example patches conform | `LdPatch.GrammarChecks.*` | full | Example 2 statement by statement |
| LDP 6 | Keywords and white space | `LdPatch.Grammar.grammar` | full | case-sensitive, no comments (Observation 14) |
| LDP 5 | LD Patch compared to Turtle and SPARQL | - | informative | non-normative |
| LDP App. B | Security considerations of the media type registration | - | informative | no formal content |
| LDP App. B | Media type, extension, Macintosh file type | `mediaType`, `fileExtension`, `macFileType` | full |  |
| LDP App. C-D | Acknowledgements, change log | - | informative | not normative |

## Validation

* Every file compiles with Lean 4.36.0, core only, one file at a time in dependency order (Syntax, WellFormed, Depend, Eval, Process, TestEnv, Examples, Worked, TestSuite, Ebnf, Grammar, GrammarChecks, GrammarExamples1-3, LdPatch/Core, LdPatch/Examples, LdPatch/Grammar, LdPatch/GrammarChecks, then `SparqlRl.lean`), each to its `.olean`.
* Expected values come from the documents: RL Examples 1-13 and 6.7 (inferred data boxes, dependency edges listed in 6.7.1, the stratification of 6.7.2, the 13 triples of 6.7.3); the RL test suite (positive/negative well-formedness and stratification tests, six evaluation tests with their result files); LD Patch Examples 1-24 and Fig. 1-2.
* A deliberately false claim about the worked example fails (scratch `Neg.lean`), so the checks are not vacuous.
* `#print axioms` in a scratch file outside the repository on 39 main theorems (general results, worked example, test-suite theorems, grammar and LD Patch checks): only `propext`, `Classical.choice`, `Quot.sound`.
* Grammar checks: the kernel check of a whole long text runs out of memory, so long texts are split (RL examples in three files; LD Patch Example 2 statement by statement, the last Add shortened to two levels of nesting with shorter literals).

## Stated claims not proved

* RL 4.4.1 note: the converse direction "condition ⇒ a stratification exists".
* RL 4.4.2: that the algorithm's output satisfies the full `IsStratification` (only the edge constraints, `loop_edgesOK`, are proved), and that the fuel `n*(n+2)+2` is enough.
* RL 4.3: that `matchesB` decides `TPMatchesTT`.
* RL 6.6: termination of the general-rule loop for a stratified rule set (fuel is used instead), and the isomorphism of results under different BNODE choices.
* RL 6.4: "Any order of the solution mappings of the group may be used" (order independence of the set functions); this is a hypothesis on the parameters, not stated as one.
* RL 7.6 note 6: the grammar is LL(1) and LALR(1).
* LD Patch: that `updateListAlg` agrees with `sliceReplace` in general (checked on examples only).

## Observations

1. RL 4 / 7: "SPARQL-RL Abstract Syntax" and "7.6 Grammar" are both given, but no section maps grammar derivations to abstract syntax (Appendix A is the empty "Issue 1303: SRL: Provide an algorithm to show a translation of SRL to SPARQL Query"). Choice: all example rule sets and tests are translated into the abstract syntax by hand. Rating: narrow.
2. RL 2: "This specification does not define evaluation for non-conforming SPARQL-RL documents or for rule sets that are not well-formed or do not have a stratification." Choice: `prepare` returns an error in these cases. Rating: none.
3. RL 7.6 note 5: "When tokenizing the input and choosing grammar rules, the longest match is chosen." Choice: the recogniser accepts a text if some split into tokens derives it; no case in the examples or tests depends on the difference. Rating: none.
4. RL 7.6 note 6: "The SPARQL-RL grammar is LL(1) and LALR(1) when the rules with uppercased names are used as terminals." Choice: not checked. Rating: none.
5. RL 4.4.1: "a stratification of a rule set can be formed if and only if no cyclic path in the dependency graph of the rule set contains a closed dependency." Choice: one direction proved. Rating: none.
6. RL 6.4: "A SPARQL set function takes a sequence of lists, whereas a solution sequence has no defined order. Any order of the solution mappings of the group may be used." Choice: groups are kept in first-seen order. Rating: none.
7. RL 6.5, `evalRule`: "let triple = subst(μ, TT) / add triple to S". When a head variable that appears in subject position is bound to a literal (or to a triple term in predicate position), `subst` does not give an RDF triple, and the text does not say whether such a triple is dropped, kept or an error. Choice: such instantiations are dropped (`Triple.wf`). Rating: possible defect in normative text.
8. RL 4.1, Query: "Query has the effect of performing an infer operation, followed by matching the goal pattern to the combined base graph and inference graph." The goal pattern is not defined (no abstract syntax, no grammar production). Choice: a sequence of triple patterns evaluated like a rule body. Rating: possible defect in normative text.
9. RL 6.6 note: "Using BNODE produces different blank nodes on each call. The result of rule set evaluation will produce inference graphs that are graph isomorphic." Choice: deterministic fresh blank nodes from a counter; the claim is not proved. Rating: none.
10. RL 4.5: "An implementation that provides partial support MUST signal an error if it encounters an import that it does not support." Choice: partial support is a predicate on import IRIs; unsupported imports give `RLError.importUnsupported`. Rating: none.
11. RL App. B: "where rdf_merge is the RDF merge operation." Choice: data blocks are concatenated after renaming the blank nodes of the imported set apart (`standardizeApart`). Rating: none.
12. RL test suite: `wellformed/inuse-04` and `wellformed/group-10` contain the same rule. Choice: one entry for both. Rating: none.
13. LD Patch 4.3.8: "If the indexes in a slice expression are in the wrong order (e.g. 2868..42), then the parsing fails and a 400 (Bad Request) error status code MUST be returned." With negative indexes (4.3.7 "A negative index denotes elements from the end"), the order of e.g. `2..-1` is known only after reading the list, so it cannot be a parse-time check. Choice: the 400 check compares only two indexes of the same sign; mixed-sign slices that are empty or reversed after normalisation give 422. Rating: narrow.
14. LD Patch 6: the grammar uses quoted keywords such as `("Bind" | "B")` and says nothing about case or comments (Turtle and SPARQL, from which productions are borrowed, have case-insensitive keywords and `#` comments). Appendix B: "LD Patch documents may have the string '@prefix' (case sensitive)". Choice: keywords case-sensitive; only `WS` is skipped. Rating: narrow.
15. LD Patch 4.3.1: "... following the path expression / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ] in order to identify the RDF Term to which this variable will be bound to – i.e. _:b2 in the target graph." In Example 1 the node with `schema:url <https://www.w3.org/2012/ldp/wiki/F2F5>` is `_:b1`; Example 3 adds `a schema:Event` to `_:b1`. Choice: `example20` expects `_:b1`. Rating: possible defect in normative text (an editorial slip, the examples are consistent).
16. LD Patch 6: the production labels `[17]` (INDEX, String), `[18]` (graph, IRIREF) and `[166s]` (VARNAME, PN_CHARS) each occur twice. Choice: transcribed as printed (`labels`). Rating: narrow.
17. LD Patch 6: `[4] bind ::= ("Bind" | "B") VAR1 value path? "."` while `[13] path ::= ( '/' step | constraint )*` already derives the empty string, so `path?` is redundant (the grammar is ambiguous for the empty path). Choice: transcribed as printed. Rating: none.
18. LD Patch 4.3.8: "if this object is not a well-formed collection" — "well-formed collection" is not defined. Choice: a chain of `rdf:first`/`rdf:rest` with exactly one of each per cell, ending in `rdf:nil`, without cycles. Rating: narrow.
