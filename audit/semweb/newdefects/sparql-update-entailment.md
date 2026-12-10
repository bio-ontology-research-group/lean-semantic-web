# SPARQL 1.1 Update and SPARQL 1.1 Entailment Regimes: audit of translation observations

Ids: NSUE-1..10 = Update OBS-1..10; NSUE-11..28 = Entailment O1..O18.

## Summary

28 observations. Verdicts: CONFIRMED-NORMATIVE 2 (NSUE-1, 2); CONFIRMED-NARROW 16; ALREADY AUDITED 4 (NSUE-5 = SE-4, 9 = SE-5, 18 = SE-1, 26 = SE-2); REFUTED 6 (12, 13, 16, 23, 24, 25); KNOWN 0 stand-alone (NSUE-6, 7 are partly covered by errata). Impact: DIVERGENT-CONSTRUCTED 4 (NSUE-2, 3, 4, 8); UNIFORM-REPAIR 2 (NSUE-1, 15); NO-EFFECT 1 (NSUE-6); the rest NOT-TESTED or no behavioural difference conceivable.

Results that matter:
1. NSUE-2: `WITH <g1> ... WHERE { GRAPH ?g {...} }` is said to equal `USING <g1>` (3.1.3) but 4.5 defines it by GRAPH wrapping. Real engines split: Jena (3 store types), rdflib and Oxigraph see all named graphs (wrapping reading); RDF4J sees none (USING reading). No test in the W3C suite covers it; the SPARQL 1.2 draft repeats the text unchanged.
2. NSUE-1: the formal definition makes `INSERT DATA { GRAPH <g> {} }` create `<g>`, the prose says it does not. All six stores follow the prose, so the formal model is what is wrong.
3. NSUE-4/3: COPY/MOVE with a missing or empty source differ across engines (Jena leaves the destination alone; RDF4J and Oxigraph drop it; rdflib empties it). The spec text leaves this open. The W3C "SILENT" tests do not decide it (checked: their graph IRIs differ between request and data).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSUE-1 | Update 3.1.1/3.1.3 vs 4.2.3, 4.3.1 | Formal model creates empty graph for `GRAPH <g> {}`, prose says not | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 draft | UNIFORM-REPAIR |
| NSUE-2 | Update 3.1.3 vs 4.5 | WITH "equivalent" to USING but defined by GRAPH wrapping; differ with `GRAPH ?g` | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 draft | DIVERGENT-CONSTRUCTED |
| NSUE-3 | Update 3.2.3 | COPY of empty/missing source creates no destination graph though text says it will | CONFIRMED-NARROW | none | DIVERGENT-CONSTRUCTED (weak, store-model dependent) |
| NSUE-4 | Update 3.2.4 | MOVE expansion ends in non-SILENT DROP; SILENT effect on store unspecified | CONFIRMED-NARROW | none | DIVERGENT-CONSTRUCTED |
| NSUE-5 | Update 4.2.4 | duplicate solutions: blank-node sharing | ALREADY AUDITED (SE-4) | | n/a |
| NSUE-6 | Update 3.1.3 Ex. 6, errata-update-1 | Corrected request does not give printed "Data after" | CONFIRMED-NARROW | errata-update-1 fixes request only; 1.2 draft same | NO-EFFECT |
| NSUE-7 | Update 4.2.1 | `irij`/`Gj` left unprimed after erratum | CONFIRMED-NARROW (typo) | errata-update-2 partial | n/a |
| NSUE-8 | Update 4.5 note to Table 2 | USING dataset construction implementation dependent; blank nodes lost if dereferenced | CONFIRMED-NARROW (allowed variability) | rdflib behaviour noted in starlayer issue 78 | DIVERGENT-CONSTRUCTED |
| NSUE-9 | Update 4 vs 3 | total formal ops vs failures in section 3 | ALREADY AUDITED (SE-5, refuted there) | | n/a |
| NSUE-10 | Update 4.3.4 | `{graph(documentIRI)}` is a graph, not a dataset | CONFIRMED-NARROW (typo) | none | n/a |
| NSUE-11 | Entailment 1.1.2 | `rif:` prefix IRI relative in table | CONFIRMED-NARROW (typo) | none | n/a |
| NSUE-12 | Entailment 1.3 vs App. C | "E-consistent" vs "consistent" | REFUTED (same reading) | | n/a |
| NSUE-13 | Entailment 2 | σ of (C1) vs σ of possible solution | REFUTED | | n/a |
| NSUE-14 | Entailment 3.4 | "four solution triples" for `?x a rdf:Property` on empty graph | CONFIRMED-NARROW (informative) | unchanged in 1.2 draft | NOT-TESTED as regime; reasoners give 14/16/16 |
| NSUE-15 | Entailment 4, 5.1 | rdfsV defined as rdfs: terms only (RDF Semantics 4.1), so rdf: terms excluded and rdf:_n removal vacuous | CONFIRMED-NARROW | unchanged in 1.2 draft | UNIFORM-REPAIR |
| NSUE-16 | Entailment 5.1 | canonical w.r.t. which datatype | REFUTED | | n/a |
| NSUE-17 | Entailment 5.1/6/7 | "canonical literal MUST be defined for all literals" impossible for ill-typed | CONFIRMED-NARROW | unchanged in 1.2 draft | NOT-TESTED |
| NSUE-18 | Entailment 5.1 (C2) | only canonical form constrained | ALREADY AUDITED (SE-1) | | n/a |
| NSUE-19 | Entailment 6.2, 7.3.2 | `"6"^^xsd:int` answer vs Lit(SG) canonical decimal | CONFIRMED-NARROW (informative) | unchanged in 1.2 draft | NOT-TESTED |
| NSUE-20 | Entailment 6.4.5 | `owl:ontology` lower case | CONFIRMED-NARROW (typo) | none | n/a |
| NSUE-21 | Entailment 8.3 | RIF example: rule uses stopsNoLaterThan, data stopsNoEarlierThan; answer does not follow | CONFIRMED-NARROW (informative) | unchanged in 1.2 draft | NOT-TESTED |
| NSUE-22 | Entailment 10 | zero-length path table omits ex:p2, ex:p3 | CONFIRMED-NARROW (not re-checked by me) | none | n/a |
| NSUE-23 | Entailment 7.1.2 vs B.1 | variable productions list | REFUTED | | n/a |
| NSUE-24 | Entailment 7.2 | entailment between ontology and triples | REFUTED (obvious reading) | | n/a |
| NSUE-25 | Entailment 2 | Skolem vocabulary vs rdfV-Minus | REFUTED (translator found no effect) | | n/a |
| NSUE-26 | Entailment multiplicity | unbounded σ | ALREADY AUDITED (SE-2) | | n/a |
| NSUE-27 | Entailment 5.1 example | XSD 1.0 canonical "1.0" decimal vs XSD 1.1 | CONFIRMED-NARROW (example) | none | n/a |
| NSUE-28 | Entailment 1.3 cond. 3 | σi vs renamed blank nodes | CONFIRMED-NARROW (not re-checked in depth) | none | n/a |

## Details

### NSUE-1: empty GRAPH block creates a graph in the formal model
- Source observation: sparql-update.md OBS-1
- Spec text: "INSERT DATA { GRAPH <g> {} } ... does not create <g>" (3.1.1; same for INSERT in 3.1.3). 4.2.3: "the Dataset consisting of an empty default graph, plus ... a named graph (mu(VarOrIri), G)" with G possibly empty; 4.2.1 Dataset-UNION keeps every graph name of both operands. https://www.w3.org/TR/sparql11-update/
- Review: Dataset-UNION in OpInsertData (4.3.1) adds the slot (g, {}), so the formal model creates g. Only the prose "no data, no graph" prevents it; the same holds for an INSERT template whose triples are all dropped (unbound variable). Section 3 and 4 are both normative, no sentence reconciles them. Confirmed.
- Lean: `obs_empty_graph_block_creates_graph` / `_prose` express it, with a policy switch; faithful.
- Prior knowledge: not in errata (https://www.w3.org/2013/sparql-errata); same prose and definitions in https://www.w3.org/TR/sparql12-update/.
- Minimal input: update/cases/insdata_emptyblock.ru, ins_emptyblock.ru, ins_unbound.ru
- Implementations (graph `<g>` exists afterwards?):

| Tool | Version | Result |
|---|---|---|
| Jena (in-memory map, TIM, TDB2) | 6.3.0 | no graph, all three |
| RDF4J MemoryStore | 5.3.2 | no graph |
| rdflib | 7.6.0 | no graph |
| pyoxigraph | 0.5.14 | no graph |
- Field evidence: none searched beyond the above.
- Impact: UNIFORM-REPAIR; anyone implementing the formal model literally.

### NSUE-2: WITH is "equivalent" to USING, but 4.5 defines it by GRAPH wrapping
- Source observation: sparql-update.md OBS-2
- Spec text: "WITH <g1> DELETE { a b c } INSERT { x y z } WHERE { ... } is considered equivalent to: DELETE { GRAPH <g1> { a b c } } INSERT { GRAPH <g1> { x y z } } USING <g1> WHERE { ... }" (3.1.3); the same section says WITH "may be viewed as syntactic sugar for wrapping ... the GroupGraphPattern in the WHERE clause into GRAPH patterns"; 4.5: WITH "replaced by wrapping ... into GRAPH patterns".
- Review: three descriptions in the same normative section. With USING <g1> the WHERE dataset has default graph g1 and no named graphs; with wrapping, `GRAPH <g1> { GRAPH ?g {...} }` evaluates the inner GRAPH over the whole store, so ?g ranges over all named graphs (verified on four engines for the wrapped query). The two differ on `GRAPH ?g` and on `GRAPH <other>` in the WHERE clause. The sentence "WITH clause will be ignored ... in the presence of USING" does not resolve it. Confirmed.
- Lean: `obs_with_vs_using_differ`, one request on two graphs; faithful.
- Prior knowledge: no erratum or issue found (searched errata, GitHub via web search); 1.2 draft repeats both texts. The W3C update test suite (delete-insert, basic-update directories, checked) has only one WITH test, insert-03, without GRAPH. https://w3c.github.io/rdf-tests/sparql/sparql11/basic-update/
- Minimal input: update/cases/with_graphvar.{trig,ru}; controls using_graphvar, wrap_graphvar, with_plain. Request: `WITH :g1 INSERT { ?s :seenIn ?g } WHERE { GRAPH ?g { ?s :p ?o } }` on g1{a p 1}, g2{b p 2}.
- Implementations:

| Tool | Version | Result for WITH + GRAPH ?g |
|---|---|---|
| Jena map / TIM / TDB2 | 6.3.0 | inserts (a seenIn g1) and (b seenIn g2) into g1: wrapping reading |
| rdflib | 7.6.0 | same as Jena |
| pyoxigraph | 0.5.14 | same as Jena |
| RDF4J | 5.3.2 | no insert: USING reading (equals its result for the explicit USING request) |
Explicit `USING :g1` form: Jena, RDF4J, Oxigraph insert nothing; rdflib raises an error (it fetches the IRI, see NSUE-8). Wrapped form: all four insert both triples.
- Field evidence: none found for this exact case (searched web). Related USING/WITH reports in other engines only (e.g. https://github.com/GrafeoDB/grafeo/issues/367).
- Impact: DIVERGENT-CONSTRUCTED; affects users who combine WITH with GRAPH ?g in WHERE and move between RDF4J and Jena/Oxigraph/rdflib.

### NSUE-3: COPY of an empty or missing source and "destination will be created"
- Source observation: OBS-3. Spec: "If the destination graph does not exist, it will be created." (3.2.3). The expansion `DROP SILENT <to>; INSERT ... WHERE` creates nothing when there are no solutions (see NSUE-1 for why the empty-graph prose is consistent with that).
- Review: real tension, but 3.2.3 also says "similar in operation", and an empty source cannot be represented in stores that do not record empty graphs (the spec says so for CLEAR/DROP/CREATE). CONFIRMED-NARROW.
- Minimal input: update/cases/copy_emptysrc.ru (`CREATE GRAPH <src>; COPY <src> TO <dst>`).
- Implementations: Jena 6.3.0 (all): error "No such graph: src" (CREATE not recorded); RDF4J 5.3.2: no error, no graph; pyoxigraph 0.5.14: src exists, dst not created; rdflib 7.6.0: CREATE not implemented. No tool creates dst.
- Impact: DIVERGENT-CONSTRUCTED, dominated by store model.

### NSUE-4: MOVE expansion and SILENT
- Source observation: OBS-4. Spec: the MOVE expansion ends in "DROP ( GRAPH IRIref_from | DEFAULT)" while "If SILENT is present, the result of the operation will always be success." (3.2.4)
- Review: the expansion is introduced by "is similar in operation to", and the SILENT sentence attaches to the operation, so the literal DROP is not a contradiction; but the text does not say what the store looks like after a SILENT failure (for LOAD it says "not specified"). Weak CONFIRMED-NARROW. The Lean asymmetry (MOVE SILENT leaves destination, COPY SILENT drops) is a modelling artefact; engines treat COPY and MOVE alike.
- Minimal input: update/cases/copy_missingsrc_silent, move_missingsrc_silent, move_missingsrc (dst holds one triple, source graph missing).
- Implementations (COPY SILENT / MOVE SILENT of a missing graph onto a populated dst): Jena 6.3.0 all stores: dst unchanged; RDF4J 5.3.2: dst dropped; pyoxigraph 0.5.14: dst dropped; rdflib 7.6.0: dst emptied (graph remains). Non-silent MOVE of missing source: Jena and Oxigraph raise an error and keep dst; RDF4J and rdflib succeed silently and empty dst (spec says "MAY return failure").
- Field evidence: the W3C update-silent tests (copy-silent, move-silent) do NOT decide it: their request names example.com graphs, the expected data graph is labelled example.org (checked), so no engine is shown wrong. https://w3c.github.io/rdf-tests/sparql/sparql11/update-silent/manifest.ttl
- Impact: DIVERGENT-CONSTRUCTED; data loss in the destination graph on three of four engines when the source name is mistyped with SILENT.

### NSUE-5, NSUE-9, NSUE-18, NSUE-26: ALREADY AUDITED (SE-4, SE-5, SE-1, SE-2).

### NSUE-6: Example 6 erratum
- Source observation: OBS-6. Spec: Example 6 "deletes all records of old books (with date before year 1970)", request with `FILTER ( ?date > "1970-01-01T00:00:00-02:00"^^xsd:dateTime )`; errata-update-1: should be `<`, "The text above and example data are correct." https://www.w3.org/2013/sparql-errata
- Review: confirmed. The printed "Data after" removes the 1977 book and keeps the 1948 book, which is the result of `>`, i.e. of the uncorrected request. With the corrected `<` the result deletes book2 (1948) and does not match the printed data. The erratum therefore repairs the request but leaves the example data inconsistent with it. The SPARQL 1.2 draft (https://www.w3.org/TR/sparql12-update/, Example 9) uses `<` and still prints the old "Data after". Typo-class example, informative.
- Minimal input: update/cases/ex6_gt, ex6_lt. All six stores produce the `>`-result for `>` and the `<`-result for `<`, as expected.
- Impact: NO-EFFECT on implementations; affects readers using the example as a test.

### NSUE-7, NSUE-10, NSUE-11, NSUE-20: typos
NSUE-7 `irij`/`Gj` left unprimed after errata-update-2 (partially known, no semantic effect). NSUE-10 OpLoad(GS, documentIRI) takes a graph where a dataset is needed (not in errata). NSUE-11 rif: IRI relative in table (not in errata). NSUE-20 `owl:ontology` in the 6.4.5 example (not in errata).

### NSUE-8: USING dataset from retrieved documents loses blank nodes
- Source observation: OBS-8. Spec: "How exactly an RDF Dataset is obtained from the USING and USING NAMED clauses (e.g. by dereferencing graph name IRIs and trying to retrieve them, or by picking those graphs from the existing Graph Store) is implementation dependent." (4.5, note under Table 2)
- Review: the spec explicitly permits both; the consequence (blank nodes of the store cannot be matched when the graph is fetched) is real but follows from a stated choice, with 4.2.4's wording about matching "against existing blank nodes in the Graph Store" in mild tension. CONFIRMED-NARROW.
- Minimal input: update/cases/using_remote.{trig,ru} (store graph g holds `_:b :p 1` and `:a :p 2`; USING names a local HTTP document with the same content; served from 127.0.0.1 by a throw-away http.server, stopped afterwards).
- Implementations: Jena 6.3.0 and RDF4J 5.3.2 pick USING graphs from the store (the unrelated IRI is an empty graph: nothing deleted). rdflib 7.6.0: dereferences; deleted `:a :p 2`, the blank-node triple survives; with an unreachable IRI it raises "Could not load http://e/g". pyoxigraph 0.5.14: same as rdflib with the server running (bnode triple survives); with no server (update/out/part2.txt, using_bnode) it deleted both triples, so it seems to fall back to the store; not investigated.
- Field evidence: https://github.com/hidden-graph/starlayer/issues/78 (a third-party report that USING tries to fetch the graph IRI; its rdflib claim I confirmed myself).
- Impact: DIVERGENT-CONSTRUCTED.

### NSUE-14, 15, 17, 19, 21: Entailment Regimes examples and tables
- NSUE-14 (3.4, informative): "four solution triples from rdfV-Minus" for `ASK { ?x rdf:type rdf:Property }` on the empty graph. RDF Semantics axiomatic triples `X rdf:type rdf:Property` for X in rdfV-Minus are seven (type, subject, predicate, object, first, rest, value). Confirmed, informative; still "four" in the 1.2 draft (https://www.w3.org/TR/sparql12-entailment/). The answer (true) is unaffected. Reasoner tests (not regime implementations, they materialise and do not enforce C2): subjects of `rdf:type rdf:Property` on the empty graph: Jena 6.3.0 RDFS rule reasoner 14, RDF4J 5.3.2 SchemaCachingRDFSInferencer 16, owlrl 7.6.2 RDFS 16; Jena simple RDFS and plain stores 0. None gives 4. Files entail/out/{jena,rdf4j,owlrl}.txt.
- NSUE-15 (4, 5.1): RDF Semantics 4.1 defines rdfsV as only rdfs: terms (rdf-mt-2004, section 4.1), so literally rdf:type, rdf:Property would not be in rdfsV-Minus and the RDFS regime would return fewer axiomatic answers than the RDF regime, and "minus rdf:_n" removes nothing. Intended reading: rdfsV includes rdfV. All three reasoners return rdf: terms under RDFS (rows above, `rdf:type rdf:type ?o` also gives rdf:Property). UNIFORM-REPAIR, with the caveat that reasoners are not regime implementations. Still unchanged in 1.2 draft.
- NSUE-17: "A canonical literal MUST be defined for all literals that use a datatype from the datatype map" cannot hold for ill-typed literals such as "abc"^^xsd:integer; intended reading is well-typed literals. Same text in the 1.2 draft. NOT-TESTED: no freely installable implementation of the D-entailment regime found.
- NSUE-19: 6.2 and 7.3.2 give `"6"^^xsd:int` as answer, but 5.1 suggests the canonical datatype is the primitive type (decimal), so Lit(SG) would hold `"6"^^xsd:decimal`. The canonical datatype is system defined ("Systems MUST provide a means to determine ..."), so the examples fit one admissible choice. Informative. NOT-TESTED.
- NSUE-21: 8.3 (informative) rule needs `ex:stopsNoLaterThan`, data uses `ex:stopsNoEarlierThan`; also "2000-11-31" is not a valid dateTime and the Forall variables do not match the rule's. Verified in text (lines of the saved spec; same in 1.2 draft). NOT-TESTED: no RIF Core regime engine installed.
- Impact for all five: no behavioural difference observable; NOT-TESTED means no implementation of the entailment regime was available (Stardog and GraphDB skipped as instructed).

### Others
NSUE-12, 13, 16, 24, 25 refuted: same reading / obvious reading (NSUE-13: P is bound once in the possible-solution sentence and (C1) refers to that P; NSUE-16: canonical literal of dc's own datatype is the only literal-valid reading). NSUE-23: editorial list mismatch, no effect. NSUE-22, 27, 28 accepted from the translator's text with only a light check (27 matches the XSD 1.0/1.1 discussion in 5.1 which I read; 22 and 28 I did not re-derive).

## Tools and versions
Apache Jena 6.3.0 (Java API, in-memory map dataset, TIM, TDB2; JDK 21.0.11); Eclipse RDF4J 5.3.2 (MemoryStore, SchemaCachingRDFSInferencer); rdflib 7.6.0; pyoxigraph 0.5.14; owlrl 7.6.2; Python 3.12 (venv from the earlier audit); javac -proc:none. Commands: semweb_ext/newdefects/sparql-update-entailment/COMMANDS.md; runner `update/runners/run_all.sh <case>`.

## Not done
- No implementation of the entailment regimes themselves (Stardog, GraphDB skipped; Jena/RDF4J/owlrl only materialise), so NSUE-14, 17, 19, 21 have no regime-level test; no RIF engine.
- Only the delete-insert, basic-update and update-silent test directories of the W3C update suite were inspected, not run; the engines' own implementation reports were not read.
- NSUE-22, 28 not independently re-derived; 1.2 entailment draft not checked for NSUE-11, 20, 22, 27.
- No GraphStore/HTTP engines (Fuseki server, Virtuoso, Blazegraph) tested; Jena was tested as a library only, with in-memory stores.
