# SPARQL 1.1 Federated Query: Lean translation coverage

## Documents

- SPARQL 1.1 Federated Query, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-federated-query/ (fetched 11 Dec 2026; saved as `semweb-audit-scratch/full/sparql-federated/src/fq.html`, text `fq.txt`). Whole document: Sections 1 to 6 and appendices.
- Errata: https://www.w3.org/2013/sparql-errata (saved `src/errata.html`); the only entry for this document is errata-fq-1 (last query example of Section 2.4 lacks VALUES).
- Query grammar rules [53]-[68] of SPARQL 1.1 Query (the document defers its grammar to it; copy of the Query Recommendation in `src/sparql11-query-grammar-source.html`).
- Earlier working draft 17 Nov 2011 (`src/wd2011.html`, `wd2011.txt`), searched for boundedness: not there.
- SUPPLEMENT (not part of the Recommendation): C. Buil-Aranda, M. Arenas, O. Corcho, A. Polleres, "Federating Queries in SPARQL 1.1: Syntax, Semantics and Evaluation", preprint submitted to the Journal of Web Semantics, Oct 2012 (saved `src/paper.pdf`, text `paper_raw.txt`), Section 1 and Section 2 only: the source of boundedness, strong boundedness, service-boundedness and service-safeness. The Recommendation contains none of these (Observation 6).
- Lean: `Owl2Verify/SemWeb/Full/SparqlFederated.lean` (imports all parts) and `Owl2Verify/SemWeb/Full/SparqlFederated/{Core,Syntax,Props,Examples,Bounded,BoundedExamples}.lean`. No import of any other module of the repository (the sibling modules were being edited); the earlier fragment `Owl2Verify/SemWeb/SparqlQuery.lean` does not model SERVICE and was not imported.

## Summary

- Inventory: 73 items: 48 full, 14 simplified, 4 parameter, 7 omitted (omitted: namespaces, "intended for use with" sentence, security considerations, references/acknowledgements/change log, paper Theorems 1 and 2, paper Sections 3-5).
- Lean: 1,716 lines in 7 files; 94 theorems (the examples of the specification are theorems proved by `decide` or `rfl`). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`. Axioms: see Validation.
- Limits, in plain words: (1) The Recommendation is short and has no grammar section, no boundedness and no variable-endpoint semantics; the grammar is the abstract syntax of the Query grammar (no parser), and boundedness comes from a research paper, not from the specification. (2) The endpoint is a parameter (`Env.svc`: IRI to an optional function from patterns to results); the SPARQL protocol, serialisation of the pattern, results formats and the engine's choice of endpoints for `SERVICE ?x` (`Env.known`) are not modelled. (3) The local SPARQL algebra is only what the document needs: a small stand-in expression language, no blank nodes in basic graph patterns, no property paths, no aggregation; boundedness is a semantic definition over all datasets and is only proved sound (Proposition 1) and checked on the paper's examples, not decided (Theorems 1 and 2 not proved).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1.2 | Result descriptions: a binding is a pair (variable, RDF term); a solution is a row; variables need not be bound | `Mapping`, `Mapping.get`, `Mapping.dom`, `Mapping.WF` | full | tables are lists of mappings |
| 1.1.3 | Terminology reused from SPARQL 1.1 Query: IRI | `IRI`, `Term.iri` | simplified | IRIs are strings; RFC 3987 not checked |
| 1.1.3 | Terminology: Solution Mapping | `Mapping`, `Mapping.compat`, `Mapping.merge`, `Mapping.restrict` | full | defined locally, no import of the sibling SPARQL modules |
| 1.1.3 | Terminology: Solution Sequence | `List Mapping` read as multiset (`bagEq`, `bagCount`) | simplified | order is not modelled; Section 3.2 speaks of a multiset |
| 1.1.1 | Namespaces (as SPARQL 1.1 Query) | none | omitted | prefix handling belongs to the query language |
| 2 | The SERVICE keyword invokes a portion of a query against a remote endpoint | `Pattern.service`, `Elem.service`, `eval` | full | |
| 2.1 | Example: query of a remote endpoint joined with local data, data, query, one solution "Alice" | `Examples.q21`, `ex_2_1` | full | `FROM` modelled as the local default graph |
| 2.2 | Example: OPTIONAL with nested SERVICE to two endpoints, data, query, three solutions | `Examples.q22`, `ex_2_2`, `ex_2_2_printed_table_differs` | full | printed table differs from the query (Observation 3) |
| 2.3 | Failure causes: service down, IRI not dereferenceable, endpoint returns an error | `invocation`, `failure`, `Env.svc`, `Remote` | parameter | the web is a parameter; "no endpoint" and "endpoint answers `none`" are the two failure modes |
| 2.3 | Without SILENT the query fails as a whole | `invocation_failure_error`, `eval_join_error_left`, `eval_join_error_right` | full | `none` is the error outcome and propagates through every operator |
| 2.3 | SILENT: failure is a single solution with no bindings | `invocation_failure_silent`, `omega0`, `silent_service_no_error` | full | |
| 2.3 | Example with SILENT: result is one empty solution mapping when endpoint unavailable | `ex_2_3_silent_unavailable`, `ex_2_3_error_unavailable`, `ex_2_3_available`, `ex_2_3_endpoint_error(_silent)`, `ex_2_3_is_omega0` | full | the printed result table is one empty row |
| 2.4 | VALUES can constrain results from a remote endpoint (informative) | `Pattern.table`, `Other.values`, `valuesTable` | full | |
| 2.4 | Example data (local and remote) | `Examples.localDS24`, `remoteDS24` | full | the `foaf:mbox;` typo is not copied (Observation 4) |
| 2.4 | Query `SELECT ?s { ?s a foaf:Person }`, two solutions a and b | `q24local`, `ex_2_4_local` | full | |
| 2.4 | Naive call may return more than necessary | `ex_2_4_unconstrained_returns_more` | full | three solutions instead of two |
| 2.4 | Constrained query `SELECT * {?s foaf:knows ?o} VALUES (?s) {(:a) (:b)}` | `q24remote`, `ex_2_4_values_remote` | full | |
| 2.4 | Overall query, two solutions (a,b) and (b,c) | `q24`, `ex_2_4_overall`, `q24values`, `ex_2_4_constrained_same` | full | the printed final query lacks VALUES (errata-fq-1); both forms are checked |
| 3 | SERVICE is an additional type of GroupGraphPattern | `Elem.service`, `Grp` | full | abstract syntax, no parser |
| 3.1 | Transform extended for SERVICE; `FS := {}` | `transformLoop` (parameter `FS`) | full | |
| 3.1 | `G := Z`, the empty basic graph pattern | `transformGrp` (starts from `.bgp []`) | full | |
| 3.1 | `SilentOp` boolean | `Elem.service` field `silent`, `Pattern.service` field `silent` | full | |
| 3.1 | FILTER(expr): `FS := FS ∪ {expr}` | `transformLoop` case `filter`, `translate_filter_scope` | full | FS is a list in order of appearance |
| 3.1 | OPTIONAL{P}: `A := Transform(P)`; `Filter(F,A2)` gives `LeftJoin(G,A2,F)`, else `LeftJoin(G,A,true)` | `transformLoop` case `optional`, `translate_optional`, `translate_optional_filter` | full | |
| 3.1 | MINUS{P}: `G := Minus(G, Transform(P))` | `transformLoop` case `minus`, `translate_minus` | full | |
| 3.1 | BIND(expr AS var): `G := Extend(G,var,expr)` | `transformLoop` case `bind`, `translate_bind` | full | |
| 3.1 | Any other form: `G := Join(G, Transform(E))` | `transformOther`, `transformLoop` case `other` | full | triples block, group, union, GRAPH, VALUES |
| 3.1 | SERVICE [SILENT] IRI {P}: `G := Join(G, Service(IRI, Transform(P), SilentOp))` | `transformLoop` case `service`, `translate_service` | full | exclusive case (Observation 1) |
| 3.1 | FS non-empty: `X := Conjunction of expressions in FS; G := Filter(X, G)`; the result is G | `finishGroup`, `conj` | full | conjunction is left nested |
| 3.2 | The evaluation of SERVICE is defined through the SPARQL Results returned by a SPARQL Protocol execution of the nested pattern | `Env.svc`, `Remote` | parameter | the endpoint is a function from IRIs to an optional evaluation function; the protocol and the result format are not modelled |
| 3.2 | Definition: Evaluation of a Service Pattern; `iri`, `Ω0`, `SilentOp` | `omega0`, `eval` case `service`, `eval_service_iri` | full | |
| 3.2 | `eval(D(G), Service(IRI,P,SilentOp)) = Invocation(iri,P,SilentOp)` | `eval_service_iri` (by `rfl`) | full | |
| 3.2 | Invocation: multiset of solutions of `SELECT * WHERE Q` on a successful invocation | `invocation`, `invocation_success` | full | `Q` (the serialisation of P) is the pattern itself: the endpoint receives the algebra expression |
| 3.2 | Invocation: otherwise `Ω0` if SilentOp true | `invocation_failure_silent` | full | |
| 3.2 | Invocation: otherwise error | `invocation_failure_error` | full | |
| 3.2 | Serialisation of P in SPARQL syntax | none | simplified | the remote evaluation function takes the pattern, not a string |
| 3.2.1 | Example: SERVICE in a series of joins, printed algebra | `Examples.g321`, `doc321`, `translate_321`, `doc321_not_translation`, `doc321_differs_from_translation` | full | printed algebra differs from the translation (Observation 2) |
| 3.2.1 | Example: SERVICE SILENT in a series of joins | `g321 true`, `doc321 true`, `translate_321_silent_flag` | full | |
| 4 | SERVICE with a variable: the call depends on the variable's binding in each solution (informative, "no official evaluation semantics") | `VarOrIri.var`, `eval` case `service (.var x)` | simplified | informative section; semantics is one reading, not official |
| 4 | Data: three projects with `void:sparqlEndpoint` and DOAP data at two endpoints | `Examples.localDS4`, `proj2DS`, `proj3DS`, `web4` | full | endpoint 1 has no data in the text: empty graph |
| 4 | Query with FILTER regex and SERVICE ?service | `Examples.q4`, `outer4` | full | `regex` is a parameter (`Env.regex`), the example uses a substring test |
| 4 | Intuitive solutions: three rows | `ex_4_intuitive`, `ex_4_outer` | full | |
| 4 | Results of each invocation are combined using union | `eval_service_var` | full | union over `Env.known` |
| 4 | The engine must determine the possible target services; mechanism not defined | `Env.known` | parameter | |
| 4 | Execution order: evaluate the outside first, then one SERVICE call per `?service` value | `dependentService`, `ex_4_dependent_same`, `ex_4_depends_on_known` | simplified | one example, no general equivalence theorem |
| 4 | Blank nodes are unique to a document; unique between service calls | `Env.importMu`, `relabel`, `bnode_identity_boundary_joins`, `bnode_relabelled_boundary_no_join` | parameter | relabelling at the protocol boundary is a parameter, default identity |
| 5 | Conformance of query strings: grammar of the federated extension (reference is to a section that does not exist, Observation 5) | `Other`, `Elem`, `Grp` (abstract syntax of rules [53]-[68]) | simplified | no concrete syntax, no parser; the string-level check is a parameter of whoever parses |
| 5 | Conformance of results for the SERVICE keyword (Section 3.1/3.2) | `ConformsResults`, `conforms_eval` | full | formalised as agreement with `eval` up to multiset equality and the same error outcome |
| 5 | Intended for use with SPARQL 1.1 Query | none | omitted | no formal content |
| 6 | Security considerations (informative) | none | omitted | no formal content |
| App. A, B, C | References, acknowledgements, change log | none | omitted | no formal content |
| Grammar [59] | `ServiceGraphPattern ::= 'SERVICE' 'SILENT'? VarOrIri GroupGraphPattern` (SPARQL 1.1 Query, saved copy) | `Elem.service` | simplified | abstract syntax only |
| Grammar [56] | `GraphPatternNotTriples` alternatives incl. ServiceGraphPattern | `Elem`, `Other` | simplified | |
| Grammar [57],[58],[60],[61],[66],[67],[68] | OPTIONAL, GRAPH, BIND, VALUES, MINUS, UNION, FILTER productions | `Elem.optional`, `Other.graph`, `Elem.bind`, `Other.values`, `Elem.minus`, `Other.union`, `Elem.filter` | simplified | abstract syntax only; DataBlock reduced to variables plus rows with optional values |
| local algebra | Join, Union, Minus, LeftJoin, Filter, Extend, Table, Graph, Project, BGP evaluation, expression stand-in | `joinL`, `unionL`, `minusL`, `leftJoinL`, `filterOK`, `extendL`, `evalBGP`, `evalExpr`, `Pattern`, `Dataset` | simplified | local definitions needed by the REC; SPARQL 1.1 Query section 17/18 not translated here: expression language is a small stand-in, no blank nodes in BGPs, no property paths, no aggregation |
| concrete web | endpoints as datasets | `Federation`, `envOfFed` | simplified | nesting depth is a fuel (modelling note) |
| Supplement (paper) 1.1 | Syntax: AND, OPT, UNION, FILTER, GRAPH, SERVICE, BINDINGS, SELECT | `Pattern` (join, leftJoin, union, filter, graph, service, table, project) | simplified | BINDINGS is Join with Table; built-in conditions are `Expr` |
| Supplement 1.2 | Semantics rules (1)-(9), `ep`, `graph`, `names` | `eval`, `Dataset.graphOf`, `Dataset.names`, `Federation` | simplified | multisets instead of sets, error outcome, REC Service rule instead of rule (6) for IRIs; `paperService` states rule (6) |
| Supplement 1.2 | Rule (6) for `c ∈ I \ dom(ep)`: `{µ∅}` | `paperService`, `paperService_missing`, `paperService_success` | full | equals SILENT behaviour (Observation 6) |
| Supplement 2.1 | Definition 1 Boundedness | `BoundSem`, `Bound`, `Good`, `Pattern.consts`, `gdom` | full | quantifies over all datasets and graphs of the dataset, for the given endpoint environment |
| Supplement 2.1 | Theorem 1 (boundedness undecidable) | none | omitted | not proved: reduction from satisfiability of relational algebra |
| Supplement 2.1 | Definition 2 Strong boundedness `SB` | `SB` | full | Minus and Extend get the clause `SB(P1)` (not in the paper's language) |
| Supplement 2.1 | Proposition 1 (`SB(P) ⊆ bound`) | `sb_sound`, `proposition1` | full | proved for all constructors; the paper's proof is in its Appendix A |
| Supplement 2.1 | Definition 3 Service-boundedness; parse tree `T(P)` | `Pattern.children`, `Pattern.nodes`, `SvcOK`, `ServiceBound` | full | |
| Supplement 2.1 | Theorem 2 (service-boundedness undecidable) | none | omitted | not proved |
| Supplement 2.2 | Definition 4 Service-safeness | `ServiceSafe` | full | |
| Supplement 2.2 | Proposition 2 (safe implies service-bound) | `SvcOK_mono`, `proposition2` | full | |
| Supplement 2.2 | Bottom-up algorithm for safeness checking | `SvcOKb`, `safeB`, `svcOKb_sound` | simplified | one recursive pass with the ancestor list instead of two traversals; sound for the definition (the converse is not proved) |
| Supplement 2.1 | Query `P` (service addresses): `?Y` bound in `P1` and in `(SELECT {?X,?N,?E} P1)` | `pAB`, `pSel`, `y_bound_in_P1`, `y_bound_in_P`, `y_not_sb_in_P`, `P_service_safe` | full | |
| Supplement 2.1 | Example 1: `?Y` neither bound nor strongly bound in `P1`, bound in the sub-pattern | `ex1`, `ex1_sb`, `ex1_not_bound`, `ex1_sub_bound`, `ex1_service_safe` | full | |
| Supplement 2.1 | Figure 2 parse tree and `Q` service-bound | `qFig`, `figure2_nodes`, `figure2_u3_sb`, `figure2_service_safe`, `figure2_service_bound` | full | |
| Supplement 2.1 | Example 2: `?U2` bound in `P2` but not in the inner OPT pattern; `P2` not evaluable | `p2`, `inner2`, `p2_u2_bound`, `inner2_u2_not_bound`, `p2_not_safeB`, `p2_not_service_bound`, `p2_not_service_safe` | full | nesting of the parentheses fixed from the text |
| Supplement 3-5 | Optimisation (well-designed patterns), implementation, evaluation | none | omitted | outside the requested scope |

## Validation

Every worked example of the document is a theorem in `Examples.lean`, proved by `decide` or `rfl` (kernel evaluation of the algebra): 2.1 (`ex_2_1`), 2.2 (`ex_2_2`, `ex_2_2_printed_table_differs`), 2.3 (`ex_2_3_available`, `ex_2_3_silent_unavailable`, `ex_2_3_error_unavailable`, `ex_2_3_endpoint_error_silent`, `ex_2_3_endpoint_error`, `ex_2_3_is_omega0`), 2.4 (`ex_2_4_local`, `ex_2_4_values_remote`, `ex_2_4_overall`, `ex_2_4_constrained_same`, `ex_2_4_unconstrained_returns_more`), 3.2.1 (`translate_321`, `translate_321_silent_flag`, `doc321_not_translation`, `doc321_differs_from_translation`), 4 (`ex_4_intuitive`, `ex_4_outer`, `ex_4_depends_on_known`, `ex_4_dependent_same`, `bnode_identity_boundary_joins`, `bnode_relabelled_boundary_no_join`).  The Section 3.1 translation rules are checked by `rfl` (`translate_filter_scope`, `translate_two_filters`, `translate_optional`, `translate_optional_filter`, `translate_minus`, `translate_bind`, `translate_service`, `translate_empty`).  General facts in `Props.lean`: `eval_service_iri` (the definition of Service), `invocation_success`/`_failure_silent`/`_failure_error` (three cases of Invocation), `silent_service_no_error`, `silent_only_affects_failure`, error propagation through Join, `joinL_omega0_left/right`, `eval_join_Z` (`Join(Z, A)` is `A`), `conforms_eval` (Section 5).  Supplement: `sb_sound` and `proposition1` (Proposition 1, all constructors), `proposition2`, `svcOKb_sound`, `safeB_sound`, and the paper's examples in `BoundedExamples.lean`.  Official test suite: the W3C SPARQL 1.1 federation tests (`service/`) need a running remote endpoint and a parser; not used.

Axioms (`#print axioms` in a scratch file outside the repository, `semweb-audit-scratch/full/sparql-federated/scratch/ax.lean`): 17 main theorems checked (the definition of Service, Invocation cases, `eval_join_Z`, `conforms_eval`, examples 2.1, 2.2, 2.4, 4, `translate_321`, blank-node example, `sb_sound`, `proposition1`, `proposition2`, boundedness examples); all depend only on `propext`, `Classical.choice`, `Quot.sound` (some on `propext` alone).

## Stated claims not proved

- Paper Theorem 1 (boundedness undecidable) and Theorem 2 (service-boundedness undecidable): not proved (they reduce satisfiability of relational algebra).
- Converse of `safeB_sound` (a service-safe query passes the Boolean test): not proved; the test is one recursive pass instead of the paper's two traversals.
- Section 4: equivalence of the union-over-all-endpoints reading and the execution order "evaluate the outside, then one call per binding" is checked on the example only; the pushing of VALUES to the endpoint (Section 2.4) is checked on the example only, no general theorem.
- Section 5: conformance of query strings (grammar) is not formalised beyond the abstract syntax.

## Observations

1. Section 3.1, SERVICE case is also an "other form".  Quote: "If E is any other form: Let A := Transform(E); G := Join(G, A) End. If E is of the form SERVICE [SILENT] IRI {P}: Let G := Join(G, Service(IRI, Transform(P), SilentOp))".  The SERVICE test follows the "any other form" test as a separate `If`, and SERVICE is a form not otherwise listed, so read literally a SERVICE element is joined twice, once through `Transform(E)` (which is not defined for SERVICE). Choice: the SERVICE case is exclusive (`transformLoop`). New (the earlier audit did not model SERVICE).
2. Section 3.2.1, printed algebra. Quote: "... WHERE { { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2 ?v2 } { ?s :p3 ?v2 } }  Join( Service( <srvc>, BGP( ?s :p2 ?v2 ), false ), BGP( ?s :p3 ?v2 ) )". The `{ ?s :p1 ?v1 }` group does not occur in the algebra, and the `Join(Z, _)` wrappers that the Section 3.1 algorithm produces are dropped, as is the order of the joins.  Choice: `translate_321` states what the algorithm gives; `doc321_not_translation` and `doc321_differs_from_translation` show the printed form is not equivalent (on a dataset with no `p1` triple the translation is empty and the printed form is not). New.
3. Section 2.2, result table. Quote: "personinterestknown / "Alice" / "Bob" / "Charles" <http://www.w3.org/2001/sw/rdb2rdf/> <http://example.org/people19>". The query selects `?person`, which is bound to the IRIs `:people15` etc., not to the names; the table shows names. Choice: the result checked is with IRIs (`ex_2_2`); `ex_2_2_printed_table_differs` shows the printed table is not a result. New.
4. Section 2.4 and 4, editorial. (a) The data has `foaf:mbox;     "alan@example.org"` (a stray `;`). (b) The last query of 2.4 is printed without VALUES (errata-fq-1 of the SPARQL errata page says so); the VALUES form is checked as `q24values`. (c) The Section 4 result table has a column header `title` while the query selects `?projectName`; the data uses `xsd:date` without a prefix declaration; the data for `projects1` is not given (modelled as an empty graph). New (a, c); (b) is a published erratum.
5. Section 5, dangling references. Quote: "See section 4 SPARQL 1.1 Federated Query Grammar regarding conformance of SPARQL Query strings that include the SPARQL 1.1 Federated Query Extensions. See section 3.1 Definition of SERVICE for conformance of query results for the SERVICE keyword."  This document has no grammar section; Section 4 is "SERVICE Variables (Informative)" and the link points to the grammar of SPARQL 1.1 Query ([59] `ServiceGraphPattern`). The definition of the evaluation is in Section 3.2, not 3.1. Choice: grammar from SPARQL 1.1 Query [53]-[68] as abstract syntax; results conformance is `ConformsResults` against Section 3.2. New.
6. The task description lists "boundedness, service-safe / strongly bounded variables with formal definitions", "grammar changes" and "interplay with BINDINGS" as parts of this document.  The saved Recommendation (and its 2011 working draft, `wd2011.txt`) contains none of these: Section 4 says "we do not present official evaluation semantics for the SPARQL pattern SERVICE VAR".  The definitions come from Buil-Aranda, Arenas, Corcho, Polleres (JWS preprint, saved as `paper.pdf`), and are in the supplement files `Bounded.lean`, `BoundedExamples.lean`, marked as such. The text of 2.4 says BINDINGS was renamed VALUES (change log). New.
7. Section 3.2 against the paper's rule (6). The Recommendation gives an error for an unavailable endpoint unless SILENT; the paper's rule gives `{µ∅}` for `c ∈ I \ dom(ep)` without any SILENT. The two agree only when SILENT is on (`paperService_missing`). New.
8. Section 3.1 declares "Let SilentOp := boolean, indicating SERVICE error behavior" but no step sets it from the SILENT keyword. Choice: the flag is a field of the element. New.
9. Section 3.2: "Ω0 the solution set with one empty solution" and Section 2.3 "solution sequence of one empty solution mapping", while the invocation result is "the multiset of solution mappings". Choice: multiset (list read up to `bagEq`). New.
10. Section 4: the service call "depends on that variable's binding in that solution", but the evaluation sketched afterwards (invoke every endpoint and union) and the suggested execution order (evaluate the outside first, then invoke per binding) agree only when the set of endpoints the engine tries contains the endpoints bound in the outside part (`ex_4_depends_on_known`).  Solutions in which `?service` is unbound or bound to a non-IRI are not covered; `dependentService` drops them. New.
11. Paper, Definition 2: `SB((GRAPH c P1)) = ∅` for `c ∈ I`, although `SB(P1)` would also be sound; and SELECT excludes projected-away variables (`y_not_sb_in_P`) while Definition 1 still calls `?Y` bound in the SELECT query through its second bullet. Not defects, conservative. Paper, Example 2: the PDF text loses the parentheses of `P2`; the nesting was fixed from the sentence "(SERVICE ?U2 ...) is nested inside the first SERVICE operator". New.
