# SHACL (W3C Recommendation 2017, SHACL Core and SHACL-SPARQL): audit of translation observations

Inputs and raw outputs: `semweb_ext/newdefects/shacl/` (see its `README.txt`). Saved text: `full/shacl/src/shacl.txt`; SHACL 1.2 drafts (19 Nov 2026 working drafts of Core and SPARQL) in `shacl/src/`.

## Summary

19 observations (O1-O19; here NSH-1 to NSH-19).

Verdicts: CONFIRMED-NORMATIVE 3 (O5, O6, O7); CONFIRMED-NARROW 8 (O2, O4, O8, O11, O15, O16, O17, O18); KNOWN 2 (O1, O9); ALREADY AUDITED 4 (O3, O12, O13, O14); REFUTED 2 (O10, O19).

Impact classes: DIVERGENT-CONSTRUCTED 4 (O5, O6, O7, O18); FOLLOWS-TEXT 2 (O11, O16); NO-EFFECT 1 (O9); NOT-TESTED 6 (O1, O2, O4, O8, O15, O17); not applicable 6 (the four already audited, and the two refuted). No WRONG-OR-DIVERGENT-REAL case: no real published data or user report was found for any of them.

Results that matter most:
1. O7 (messages): with one input, the three engines that run sh:sparql give three different `sh:resultMessage` values. For a shape with its own `sh:message` and a SPARQL constraint with another `sh:message`, pySHACL returns both, Jena and TopBraid return only the shape's. When the query binds `?message`, TopBraid returns the bound text, Jena and pySHACL the shape's. Section 2.1.5 ("exactly these messages") and 5.3.2 (bound `?message` first) really contradict each other. The SHACL 1.2 SPARQL draft adds a fourth rule to 5.3.2, but the 1.2 Core text still says "exactly these messages".
2. O6 (`sh:value` of a SELECT-based constraint on a property shape that does not project `?value`): for a focus node with three values, pySHACL gives 1 result without `sh:value`, TopBraid 3 results without `sh:value`, Jena 9 results (3 solutions times 3 value nodes) with `sh:value` 1, 2 and 3. The text says only "The value node", which does not exist in the singular for property shapes. The W3C test suite always projects `?value`, so it does not catch this.
3. O5 (local name): no engine follows the literal text. Jena and TopBraid use "lang" for `urn:lang` (the sensible repair), pySHACL stops with "Cannot get a local name for urn:lang". The 1.2 draft repeats the sentence unchanged.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSH-1 (O1) | SHACL 4.7.2 | heading gives sh:PropertyShapeComponent, vocabulary has sh:PropertyConstraintComponent | KNOWN | w3c/data-shapes #103 (closed Feb 2025, errata); fixed in 1.2 draft | NOT-TESTED (typo; the IRI in the heading has no behaviour) |
| NSH-2 (O2) | 1.4, 4.5.4 examples | `sh:PersonShape`, "sh:regex", `$lessThan` slips | CONFIRMED-NARROW (sh:PersonShape slip KNOWN: #1298 item 3, about the 1.2 text) | #1298 | NOT-TESTED (typo) |
| NSH-3 (O3) | 2.3.1.2 | sequence path mapping has no base case | ALREADY AUDITED (SHACL-4) | | NOT-TESTED |
| NSH-4 (O4) | 1.1 SHACL list | rdf:nil with rdf:first/rdf:rest values: list or not | CONFIRMED-NARROW | none found | NOT-TESTED |
| NSH-5 (O5) | 6.2.1 | local name of `urn:lang` is "ang" read literally | CONFIRMED-NORMATIVE | unchanged in 1.2 WD; no tracker issue found | DIVERGENT-CONSTRUCTED |
| NSH-6 (O6) | 5.3.2, 6.3 | sh:value fallback "the value node" for property shapes | CONFIRMED-NORMATIVE | unchanged in 1.2 WD; not in the 1.2 AI reviews (#1320, #1298) | DIVERGENT-CONSTRUCTED |
| NSH-7 (O7) | 2.1.5 vs 5.3.2 | "exactly these messages" vs bound ?message / constraint message first | CONFIRMED-NORMATIVE | 1.2 SPARQL adds rule 4 in 3.3.2; Core 1.2 text unchanged | DIVERGENT-CONSTRUCTED |
| NSH-8 (O8) | 6.2.3 | "use one of the values of sh:nodeValidator" leaves choice open | CONFIRMED-NARROW | same wording in 1.2 | NOT-TESTED |
| NSH-9 (O9) | Appendix A | Replace(X, mu) in EXISTS and GRAPH not stated | KNOWN | w3c/data-shapes #999 (closed 22 Oct 2026); 1.2 WD still has the same definition | NO-EFFECT on the forms tested |
| NSH-10 (O10) | 5.3, 6.3 | substitution of PATH done on the algebra | REFUTED (modelling choice, no defect claimed) | | n/a |
| NSH-11 (O11) | 6.2.1 | "do not conform with the constraints declared for the parameters": context not given | CONFIRMED-NARROW | same wording in 1.2 | FOLLOWS-TEXT (3 of 3 engines ignore parameter constraints, as the MAY allows) |
| NSH-12 (O12) | 3.4 | focus node in data graph | ALREADY AUDITED (SHACL-2) | | n/a |
| NSH-13 (O13) | 3.4.3 | refers ignores sibling shapes | ALREADY AUDITED (SHACL-1) | | n/a |
| NSH-14 (O14) | 4.1.2 | datatypes supported by SPARQL | ALREADY AUDITED (SHACL-3) | | n/a |
| NSH-15 (O15) | Appendix B | shapesGraph-nodeKind is listed as a shapes-graph rule, 3.3 puts the triples in the data graph | CONFIRMED-NARROW | none found | NOT-TESTED |
| NSH-16 (O16) | Appendix C | SHACL-SHACL accepts a self-referencing blank-node path | CONFIRMED-NARROW | w3c/data-shapes #75, #124 are about other path-syntax gaps | FOLLOWS-TEXT |
| NSH-17 (O17) | 6.3 | whether the ?failure rule applies to components | CONFIRMED-NARROW | 1.2 SPARQL 3.3.2 names `failure` as reserved for both | NOT-TESTED |
| NSH-18 (O18) | Appendix B, parameter tables | ill-typed xsd:integer literal passes the syntax rule | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED (minor) |
| NSH-19 (O19) | 1.1 SHACL subclass | subclass declared only in vocabulary not seen | REFUTED (consistent with text; no defect claimed) | | n/a |

## Details

### NSH-5 (O5): local name of an IRI
- Source observation: `audit/semweb/coverage/shacl.md`, O5.
- Spec text: "The local name of an IRI is defined as the longest NCNAME at the end of the IRI, not immediately preceded by the first colon in the IRI. The parameter name of a parameter declaration is defined as the local name of the value of sh:path." (6.2.1, https://www.w3.org/TR/shacl/#constraint-components-parameters). The same text is in the SHACL 1.2 SPARQL WD of 19 Nov 2026, 4.2.1 (https://www.w3.org/TR/2026/WD-shacl12-sparql-20261119/).
- Review: for `urn:lang` the longest NCName suffix is "lang", but it is immediately preceded by the first colon, so it is excluded; the next one is "ang". The text has no rule for "the rest after the scheme is itself an NCName", and nothing else in 6.2.1 or in the examples resolves it (all examples use `http://example.com/ns#name` style IRIs where the clause has no effect). The literal result is surely not intended, but it is also what the words say, and the clause "not preceded by the first colon" has no use except in exactly this case, so the intended reading is not obvious (maybe it was meant to exclude, not to shorten). Normative text, a concrete input where readers differ, and engines differ: CONFIRMED-NORMATIVE. Only IRIs of the form scheme:NCName are affected (urn:, tag:, mailto: style), which is rare for parameter IRIs.
- Lean: `localName_literal` states the literal reading; it expresses the defect faithfully (it computes "ang").
- Prior knowledge: searched w3c/data-shapes issues for "local name", "NCNAME", "localname", "parameter name": nothing on this clause (https://github.com/w3c/data-shapes/issues). Not in the AI reviews #1320, #1298. Not fixed in the 1.2 WD.
- Minimal input: `comp-urnfull-*.ttl` (component with `sh:path <urn:lang>`, ASK validator using `$lang`), `comp-urnshort-*.ttl` (same, validator uses `$ang`), `comp-ctrl-*.ttl` (control with `http://example.org/lang`).
- Implementations (data: values 5 and 6 of ex:p, shape value 5; expected one violation, value 6):

| Tool | Version | Control (http IRI) | `$lang` for urn:lang | `$ang` for urn:lang |
|---|---|---|---|---|
| pySHACL | 0.40.2 | correct | Runtime Error "Cannot get a local name for urn:lang" | same error |
| Jena SHACL | 6.3.0 | correct | correct (name "lang") | parameter not bound; two results, message shows `{$ang}` |
| TopBraid SHACL | 1.5.0 | correct | correct (name "lang") | parameter not bound; two results |
| Corese | 4.6.2 | no result (see Not done) | no result | no result |

  None follows the literal text. RDF4J and rdf-validate-shacl have no SPARQL-based components.
- Field evidence: searched GitHub code for SPARQL-based components with `urn:` parameter paths: no hits (`gh search code`, limit 100, weak negative). No pySHACL or Jena issue found about this.
- Impact class: DIVERGENT-CONSTRUCTED (Jena and TopBraid repair the text in the same way, pySHACL fails). Affects authors of constraint components whose parameter IRIs are URNs.

### NSH-6 (O6): sh:value for SELECT-based constraints on property shapes
- Source observation: coverage `shacl.md`, O6.
- Spec text: sh:value: "The binding for the variable value" / "The value node" (5.3.2, https://www.w3.org/TR/shacl/#sparql-constraints-select). 6.3 says the production rules are the same for components. 1.2 SPARQL 3.3.2 has the same two lines.
- Review: "the value node" is defined (1.1, 3.7) for a focus node and a shape; for a property shape the focus node has a set of value nodes, and a SELECT solution does not say which one. For node shapes the single value node is the focus node, which is clear. Different readings produce different numbers of results and different `sh:value`. Normative, concrete, engines differ: CONFIRMED-NORMATIVE.
- Lean: `solutionToResult`: the translation chooses focus node for node shapes and no `sh:value` for property shapes; this is a modelling choice and the theorem does not claim more. Faithful as a statement of the choice.
- Prior knowledge: W3C tests (`data-shapes-test-suite/tests/sparql/property/sparql-001.ttl`, `component/propertyValidator-select-001.ttl`, copies in `suite-w3c-tests/`) always project `?value`, so the gap is not tested (https://github.com/w3c/data-shapes/tree/gh-pages/data-shapes-test-suite/tests/sparql). Issues #1320 and #1298 (AI reviews of 1.2) do not list it. Not fixed in the 1.2 WD.
- Minimal input: `value-shapes.ttl`, `value-data.ttl` (ex:a has ex:p 1, 2, 3; property shape with `SELECT $this WHERE { $this $PATH ?v . FILTER(?v > 0) }`; node-shape control).
- Implementations:

| Tool | Version | Property shape, focus ex:a (3 solutions, 3 value nodes) | Node shape control |
|---|---|---|---|
| pySHACL | 0.40.2 | 1 result, no sh:value | sh:value = focus node |
| Jena SHACL | 6.3.0 | 9 results, sh:value 1, 2, 3 (each three times) | sh:value = focus node |
| TopBraid SHACL | 1.5.0 | 3 results, no sh:value | sh:value = focus node |
| Corese | 4.6.2 | no result (see Not done) | no result |

  Raw: `value-out.txt`, `value-jena-full.txt`. pySHACL also merges the three identical solutions into one result, which differs from "one validation result for each solution" (5.3).
- Field evidence: none found; the issue trackers searched (w3c/data-shapes, apache/jena, RDFLib/pySHACL, TopQuadrant/shacl) have no report on sh:value without `?value`. Related but different: Jena #4514 "sh:closed on property shapes validates the focus node instead of value nodes" (open) (https://github.com/apache/jena/issues/4514).
- Impact class: DIVERGENT-CONSTRUCTED. Affects authors of `sh:sparql` constraints on property shapes who rely on the default `sh:value`; validation reports differ in length and content (conformance itself does not).

### NSH-7 (O7): messages
- Source observation: coverage `shacl.md`, O7.
- Spec text: "If a shape has at least one value for sh:message in the shapes graph, then all validation results produced as a result of the shape will have exactly these messages as their value of sh:resultMessage ... (Note that in SHACL-SPARQL, SPARQL-based constraints and SPARQL-based constraint components provide additional means to declare such messages.)" (2.1.5, https://www.w3.org/TR/shacl/#message). 5.3.2: sh:resultMessage is "The binding for the variable message", then "The values of sh:message of the SPARQL-based constraint" (and of the validator / component), "The rules are meant to be executed from top to bottom, so that the first bound value will be used."
- Review: for a shape with `sh:message` and a `sh:sparql` constraint with its own `sh:message` (or a query binding `?message`), 2.1.5 says the shape's messages and only those, 5.3.2 says the constraint's. The parenthetical note ("additional means") does not say which wins and could be read as "add to". Two normative statements, concrete input, engines differ: CONFIRMED-NORMATIVE. Weakening factor: 3.6.2.7 says implementations "MAY automatically generate other values" and result text is not mandated in the examples, but that concerns the absent-message case.
- Lean: `solutionToResult` (5.3.2 for SPARQL results, the shape's messages if that yields none). Faithful to the choice; it does not prove the contradiction.
- Prior knowledge: 1.2 SPARQL WD 3.3.2 now ends the message list with "4. The default mechanisms for declaring messages at the shape or constraint apply otherwise", so for SPARQL results the constraint's own message wins, and the shape's message is the fallback (https://www.w3.org/TR/2026/WD-shacl12-sparql-20261119/). 1.2 Core 2.1.5 still reads "exactly these messages" (https://www.w3.org/TR/shacl12-core/). Adjacent issues: w3c/data-shapes #843 (closed), Jena #3817 (closed, multiple `sh:message` on a SPARQL constraint), TopQuadrant/shacl #119 (closed).
- Minimal input: `msg-shapes.ttl`, `msg-data.ttl`. S1: shape message plus constraint message; S2: shape message plus `?message` bound; S3: shape message with a core constraint (control); S4: constraint message only; S5: shape message, constraint without message.
- Implementations (messages in the result):

| Case | pySHACL 0.40.2 | Jena 6.3.0 | TopBraid 1.5.0 | Corese 4.6.2 |
|---|---|---|---|---|
| S1 shape + constraint message | both messages | shape's only | shape's only | no result |
| S2 shape message + bound ?message | shape's | shape's | bound `?message` | no result |
| S3 control | shape's | shape's | shape's | shape's |
| S4 constraint message only | constraint's | constraint's | constraint's | no result |
| S5 shape message only | shape's | shape's | shape's | no result |

  By the 5.3.2 order (and by the 1.2 draft) S1 should give the constraint's message and S2 the bound text. Only TopBraid on S2 does that; no engine on S1.
- Field evidence: no report found that complains about the conflict itself. Issues above only touch the multiplicity of messages.
- Impact class: DIVERGENT-CONSTRUCTED. Affects tools that show `sh:resultMessage` to users, and tests that compare messages.

### NSH-9 (O9): Replace(X, mu), EXISTS and GRAPH
- Source observation: coverage `shacl.md`, O9.
- Spec text: "Define the Values Insertion function Replace(X, μ) to replace each occurence Y of a Basic Graph Pattern, Property Path Expression, Graph(Var, pattern) in X with join(Y, Table(μ))." (Appendix A, https://www.w3.org/TR/shacl/#pre-binding).
- Review: "each occurrence ... in X" naturally includes occurrences inside EXISTS expressions, since those are part of the algebra of X; the translator's choice is the natural one, and the text is not wrong, only brief. The deeper issue is already on record: in w3c/data-shapes #999 "Update pre-binding to align with SPARQL 1.2" (closed 22 Oct 2026), the editor Andy Seaborne says "The Values Insertion interacts with SPARQL 1.2 for EXISTS" and that Replace is a deep rewrite of the algebra that SPARQL protocol clients cannot do; the same thread notes that the sub-query rule of SHACL 1.0 ("Subqueries must return all potentially pre-bound variables") was dropped from the 1.2 text (https://github.com/w3c/data-shapes/issues/999). The 1.2 WD still contains the Replace definition unchanged. Verdict KNOWN.
- Lean: `ex_replace_bgp` covers the BGP case only.
- Minimal input: `pre-shapes.ttl` (Q1 FILTER NOT EXISTS with outer pattern, Q2 UNION whose second branch does not mention `$this`, Q3 `$this` only inside EXISTS), `pre4-shapes.ttl` (Q4 sub-select that does not project `$this`), `pre-data.ttl`.
- Implementations: Q1, Q2, Q3: Jena 6.3.0, TopBraid 1.5.0 and pySHACL 0.40.2 give the same results (a for each of Q1, Q2, Q3; b none). Q4: pySHACL reports a failure ("All potentially pre-bound variables must be selected from a nested SELECT query"), Jena and TopBraid silently produce no result (SHACL 1.0 Appendix A says a failure MUST be reported; the 1.2 draft dropped that rule). Corese: no result for any sh:sparql. (`pre-out.txt` was produced with all four queries in one shapes graph, so pySHACL aborted there; `pre-pyshacl-out.txt` has pySHACL on Q1-Q3 and on Q4 separately.) rdflib's initial bindings did not show a difference on these forms.
- Field evidence: #999 and the pre-binding tests `pre-binding-001..007`, `unsupported-sparql-001..006` in the W3C suite (https://github.com/w3c/data-shapes/tree/gh-pages/data-shapes-test-suite/tests/sparql/pre-binding).
- Impact class: NO-EFFECT for the observation as stated (EXISTS handled the same by all three engines on these inputs). The Q4 difference is a different matter (rule dropped in 1.2) and is recorded as a side result.

### NSH-11 (O11): parameter conformance
- Source observation: O11. Spec text: "Shapes that do not conform with the constraints declared for the parameters are ill-formed. Some implementations MAY use these constraint parameters to prevent the execution of constraint components with invalid parameter values." (6.2.1; same in 1.2 SPARQL 4.2.1.)
- Review: the text does not say which graph, which focus node, which shape is validated, but consequence is limited: an ill-formed shapes graph has undefined results (3.4, "The validation ... is undefined", line "SHOULD produce a failure"), and the second sentence makes using the declarations optional. So the gap leaves nothing observable that a conformant engine must do: CONFIRMED-NARROW.
- Minimal input: `param-shapes.ttl`, `param-data.ttl` (parameter with `sh:datatype xsd:string`, `sh:minLength 2`; uses "de" (good), "d" (too short), 5 (wrong type)).
- Implementations: pySHACL 0.40.2, Jena 6.3.0, TopBraid 1.5.0 all execute the validator for "d" and 5 (no failure, no check of the parameter constraints). Corese: no result.
- Impact class: FOLLOWS-TEXT (nobody checks; the MAY allows it).

### NSH-16 (O16): SHACL-SHACL and recursive paths
- Source observation: O16. Spec text: Appendix B "path-non-recursive: A node p is not a well-formed SHACL property path if p is a blank node and any path mappings of p directly or transitively reference p."; Appendix C: "enforce many of the syntactic constraints ... a machine-readable version of a subset of those constraints, and should be understood as normative" (https://www.w3.org/TR/shacl/#shacl-shacl).
- Review: the appendix says "subset", so accepting a loop path is a gap, not a contradiction. CONFIRMED-NARROW.
- Lean: `shaclShacl_misses_path_recursion`: states exactly that shsh:PathShape accepts the looping path; faithful.
- Minimal input: `loop-shapes.ttl` (`_:l sh:inversePath _:l`, used as a sh:path), control `control-bad-path.ttl`, SHACL-SHACL text in `shacl-shacl.ttl` (extracted verbatim from Appendix C), also `msg-shapes.ttl` as a well-formed control.
- Implementations (Appendix C shapes applied to the looping graph; `shsh-out.txt`): pySHACL 0.40.2, Jena 6.3.0, TopBraid 1.5.0, rdf-validate-shacl 0.7.0 all report "conforms" for the looping path, and all report violations for the control. Validating data against the looping shapes graph itself: Jena, TopBraid and Corese raise StackOverflowError, pySHACL a Runtime Error ("Path traversal depth is too much!" with `--metashacl`) (`loop-out.txt`, `loop-extra-out.txt`). With the SHACL 1.2 development shacl-shacl from the w3c/ns repository pySHACL reports non-conformance, but the trace shows pySHACL's own "recursion.too.deep" cutoff, so I do not count that as a check of path recursion.
- Field evidence: none for recursion; w3c/data-shapes #75 (path syntax too liberal, closed) and #124 are about other path-syntax gaps.
- Impact class: FOLLOWS-TEXT. Uniform: meta-validation does not protect against a path loop, and the engines then exhaust the stack or fail.

### NSH-18 (O18): ill-typed integer parameters
- Source observation: O18. Spec: syntax rules such as "the values of sh:minCount are literals with datatype xsd:integer" (4.4.x, Appendix B); an ill-formed lexical form such as "abc"^^xsd:integer passes the rule.
- Review: a gap, but the result is covered by 3.4 (ill-formed shapes graphs: undefined, failure allowed) only if the literal counts as ill-formed, which the rules do not say. CONFIRMED-NARROW.
- Minimal input: `int-shapes.ttl`, `int-data.ttl`.
- Implementations: pySHACL 0.40.2 stops with a Constraint Load Error (after printing a conversion traceback); Jena 6.3.0 aborts with DatatypeFormatException and no report; TopBraid 1.5.0 reports `dash:FailureResult` "Failed to create validator ..." and continues with the other shapes; Corese 4.6.2 reports a violation for `sh:maxLength "x"^^xsd:integer` and nothing for `sh:minCount "abc"^^xsd:integer`. Three of four signal a failure.
- Impact class: DIVERGENT-CONSTRUCTED (minor; mostly a difference in how failure is reported).

## Short notes (typos, ambiguities with no or only conceivable effect)

- NSH-1 (O1): KNOWN, https://github.com/w3c/data-shapes/issues/103, closed 15 Feb 2025, "recorded in the errata"; the 1.2 Core draft has `sh:PropertyConstraintComponent` in the heading. The engines I ran all use the vocabulary IRIs in reports.
- NSH-2 (O2): the three slips are present in the text (lines 622, 627, 2356 of the saved text); `sh:PersonShape` in the Getting Started report is listed in https://github.com/w3c/data-shapes/issues/1298 (item 3, for the 1.2 text). Non-normative.
- NSH-4 (O4): the list definition says "either rdf:nil (provided that rdf:nil has no value for either rdf:first or rdf:rest), or has exactly one value for rdf:first ..."; whether rdf:nil with such values falls under the second branch is not said, and the members sentence says rdf:nil "has no members in any RDF graph". Contrived input; not tested.
- NSH-8 (O8): "use one of the values of sh:nodeValidator" leaves the choice to the implementation; deliberate looseness, results can differ only for components with several validators. Not tested.
- NSH-10 (O10): REFUTED as a defect: the translation substitutes on the algebra tree; the text only demands the equivalent of substitution of a surface-syntax string, so this is a modelling choice. The behaviour of real engines on `$PATH` substitution is a separate question not examined here.
- NSH-15 (O15): sh:shapesGraph triples are, by 3.3, in the data graph, while Appendix B lists "shapesGraph-nodeKind" among the shapes-graph syntax rules; scope unclear, no effect found; not tested.
- NSH-17 (O17): 6.3 says the production rules are "identical to those for SPARQL-based constraints"; the failure rule sits in 5.3 text, not in the 5.3.2 table, so it is a reading question. The 1.2 SPARQL draft (3.3.2) states that `failure` is reserved without restricting it to constraints. Not tested.
- NSH-19 (O19): REFUTED: consistent with the text of "SHACL subclass" (a relation inside the given graph); the observation itself claims no defect.
- NSH-3, 12, 13, 14: ALREADY AUDITED as SHACL-4, SHACL-2, SHACL-1, SHACL-3 (`audit/semweb/shacl.md`, `audit/semweb/wild/shacl.md`).

## Tools and versions

pySHACL 0.40.2 (rdflib 7.6.0), venv at `$DATA/semweb-audit-scratch/shacl/wild/py/v`; Apache Jena SHACL (`bin/shacl validate`) 6.3.0; TopBraid SHACL 1.5.0 (`org.topbraid:shacl`, Jena core 6.0.0), driver `TB2.java` (prints the full report); Corese `corese-command` 4.6.2; rdf-validate-shacl 0.7.0 (node, script `shsh.mjs`); Java OpenJDK 21.0.11 with `-Xmx2g -Xss4m`. All installed by the earlier audit under `$DATA/semweb-audit-scratch/shacl/wild/`; commands in `semweb_ext/newdefects/shacl/run_all.sh`, `run_shsh.sh`, `run_bg.sh`, `run_bg2.sh`. The standard run used by `run_all.sh` for Jena: `shacl validate --shapes S --data D`; for pySHACL: `pyshacl -s S -df turtle -sf turtle -f turtle D`.

## Not done

- Corese 4.6.2 returned no result for any `sh:sparql` constraint or component in my inputs (core constraints work); I did not check whether it needs a different prefix declaration or does not support SHACL-SPARQL. Its columns are therefore empty, not evidence.
- RDF4J ShaclSail, rudof, dotNetRDF and shacl-js not run: RDF4J and rdf-validate-shacl have no SPARQL-based constraints, so O5, O6, O7, O9, O11 cannot be tested there; rudof was not set up for SPARQL mode here.
- O4, O8, O15, O17 not tested (contrived inputs or no clear behaviour to observe).
- GitHub searches for field evidence are capped at 100 results per query; mailing lists and Stack Overflow not searched. No real-world published component with a URN parameter IRI was found; "absence" here is weak.
- The 1.2 shacl-shacl was only run in pySHACL, and its result is inconclusive (see NSH-16).
