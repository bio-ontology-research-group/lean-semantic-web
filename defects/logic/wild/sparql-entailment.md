# In the wild: sparql-entailment

Test inputs, scripts and captured outputs: `tests/logic/wild/sparql-entailment/` (RUN.txt lists commands; out-*.txt are the raw outputs). All runs on 10 Dec 2026.

## Tools tested (name, version, how obtained)
- Apache Jena 5.2.0 (Maven Central binary tarball), RDFS / RDFS-full / OWL-micro / OWL-full rule reasoners as InfModel, plus SPARQL Update (in-memory dataset).
- RDF4J 5.1.3 (Maven jars), MemoryStore, with and without SchemaCachingRDFSInferencer; SPARQL Update.
- rdflib 7.6.0 + owlrl 7.6.2 (pip), RDFS and OWL-RL closures queried with rdflib SPARQL; rdflib SPARQL Update.
- pyoxigraph 0.5.14 (pip): SPARQL Update only (no entailment).
- Comunica 4.5.0 (@comunica/query-sparql-rdfjs, npm, N3 store): SPARQL Update only (no entailment; version 5.x did not start on Node 20).
- Read, not run: W3C SPARQL 1.1 implementation report (https://www.w3.org/2009/sparql/implementations/), entailment test manifest (https://www.w3.org/2009/sparql/docs/tests/data-sparql11/entailment/manifest), sparql-dev issue 87, QLever issue 3471, w3c/sparql-entailment issue 37.

## SE-1: D-entailment (C2) admits non-canonical literal variants -> IMPLEMENTATIONS SILENTLY REPAIR
- Witness data `ex:s ex:p "0100"^^xsd:integer, "100"^^xsd:decimal, "1.0"^^xsd:double, "+1"^^xsd:integer`, query `ex:s ex:p ?x`, under inference.

| tool | version | result | matches spec text? |
|---|---|---|---|
| Jena RDFS/RDFS-full/OWL-micro/OWL-full | 5.2.0 | 4 rows, stored forms exactly ("0100", "+1" kept; no variants invented, no canonicalisation) | No: text admits infinitely many; prose says canonical |
| RDF4J MemoryStore, with RDFS inferencer | 5.1.3 | same 4 rows, stored forms | No (same) |
| rdflib + owlrl RDFS / OWL-RL | 7.6.0 / 7.6.2 | same 4 rows, stored forms | No (same) |

- No tested system canonicalises on load as 5.2 recommends ("0100" stays "0100"), and none emits any lexical variant that is not in the data. Bindings always range over terms of the graph, which is the finite behaviour of the repaired (C2). Matching by value differs: Jena matches `ex:p 100` to the stored "0100"^^xsd:integer and the decimal (2 rows); RDF4J, rdflib+owlrl return 0 rows. Neither is addressed by the spec text.
- No implementation of the D regime itself was available (Stardog, SPARQLing HermiT, Pellet in the W3C report; none obtained).
- Real data: none relevant; the pattern is only the constructed witness. W3C entailment suite: 37 of 72 tests list the D regime; the manifest descriptions mention no canonical-literal test.
- Reports: none found. w3c/sparql-entailment issues searched for "canonical": no hit (GitHub API then rate-limited).
- Repair hint: implementers take (C2) as "literal in Lit(SG)" (graph terms); write it as OWL sections 6 and 7.2 do.

## SE-2: unbounded multiplicity via blank nodes of the query -> IMPLEMENTATIONS SILENTLY REPAIR (counts diverge)
- Witness: empty graph, `SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdf:Property }` (spec: infinite via rdf:_n); also `[] rdf:type rdfs:Resource`. Data variant: `ex:s ex:p []` over four literals.

| tool | `[] a rdf:Property` | `[] a rdfs:Resource` | `ex:s ex:p []` (4 literals) |
|---|---|---|---|
| Jena 5.2.0 RDFS | 14 | 28 | 4 |
| Jena 5.2.0 RDFS-full | 16 | 60 | 4 |
| Jena OWL-micro / OWL-full | 26 / 23 | 84 / 81 | 4 |
| RDF4J 5.1.3 plain MemoryStore | 0 | 0 | 4 |
| RDF4J with RDFS inferencer | 16 | 30 | 4 |
| owlrl 7.6.2 RDFS (no datatype axioms) | 16 | 30 | 4 |
| owlrl RDFS with datatype axioms | 16 | 59 | 4 |
| owlrl OWL-RL | 0 | 0 | 4 |

- Every system returns a finite count; none reports "infinite" or errors. The spec's answer is undefined (no maximum). The counts differ because each system materialises a different finite set of axiomatic triples (no rdf:_n, differing rdfs:Resource members), and the regime text does not fix any of it. So the divergence is real, but its cause is the axiom set, which is related to, not identical with, the unbounded sigma defect.
- Real data / reports: none found for COUNT over blank-node patterns under entailment. The W3C suite has rdf03 (blank-node cardinality) but it counts matches against graph blank nodes (finite). Issue w3c/sparql-entailment 37 (infinite RDFS consequences) was closed "adequately addressed" by the editors.
- Repair hint: restrict sigma to the same finite vocabulary as (C2), or state that blank nodes of the BGP are existential and do not contribute multiplicity.

## SE-3: RIF regime has no vocabulary condition -> NOT TESTED
- No RIF-regime SPARQL implementation obtainable cheaply. Evidence from the W3C implementation report (read, not run): of 13 implementations reporting entailment results, only FuXi and SILK are listed as passing the RIF tests rif01, rif03, rif04, rif06 (rif02 and rif05 are NotClassified in the manifest; I could not read the last 17k characters of the report page). The 6 RIF tests are the only RIF coverage. No finiteness test exists.
- Real data and reports: none found.

## SE-4: INSERT with blank nodes and duplicate WHERE solutions -> WRONG ANSWERS IN THE WILD (spec is ambiguous, so "wrong" means disagreement with the majority/CONSTRUCT reading)
- Data `ex:a ex:p 1 . ex:b ex:p 1 .`; update `INSERT { ex:k ex:r [] } WHERE {...}`. Number of blank nodes created:

| WHERE | Jena 5.2.0 | RDF4J 5.1.3 | pyoxigraph 0.5.14 | Comunica 4.5.0 | rdflib 7.6.0 |
|---|---|---|---|---|---|
| `?s ex:p ?v` (2 distinct solutions) | 2 | 2 | 2 | 2 | 2 |
| `VALUES ?v {1 1}` (duplicate solutions) | not run | not run | 2 | 2 | 1 |
| `{ SELECT ?v {?s ex:p ?v} }` (witness, 2 identical rows) | 2 | 2 | 2 | 2 | 1 |
| UNION of two identical `BIND(1 AS ?v)` | not run | not run | 2 | 2 | 1 |
| UNION of two `SELECT DISTINCT ?v` | 2 | 2 | 2 | not run | 1 |
| labelled `_:x` in template, subselect witness | not run | not run | 2 | 2 | 1 |

- rdflib 7.6.0 follows the set reading: duplicate solutions give one blank node. The same WHERE as a SELECT returns both rows in rdflib, so the dedup happens on the update path; I did not isolate the exact cause (its template code does create fresh nodes per solution it sees). All others follow the CONSTRUCT/multiset reading. The two resulting stores are RDF-equivalent but differ in triple count, as the finding says.
- Real reports: (a) w3c-cg/sparql-dev issue 87 (open), same ambiguity for CONSTRUCT `{ _:s :p 1 } WHERE { {} UNION {} }`: Blazegraph gives one triple, Comunica, Jena, librdf, Rasqal, RDF4J, Virtuoso two; the reporter calls the spec unclear. (b) ad-freiburg/qlever issue 3471 (open): QLever v0.6.0 uses one blank node for all solutions of an INSERT template, Jena Fuseki 5.3.0 one per solution. That is a different bug (no fresh node per solution at all, contradicting spec prose 3.1.3 in every reading) but shows the area is implemented inconsistently. W3C tests insert-where-same-bnode(.ru, 2) exist for the distinct-solution case; no test for duplicate solutions was found.
- Real data: the pattern (INSERT template with blank node over WHERE with projection duplicates) appears only in my witness; no corpus search possible (GitHub code search rate-limited).
- Repair hint: say explicitly that the solution sequence is a multiset and one fresh blank node set is made per element, as the majority does.

## Not tested / could not obtain
- Real D, OWL Direct and RIF entailment-regime implementations (Stardog, GraphDB, RDFox, Virtuoso, SPARQLing HermiT/OWL-BGP, Openllet/Pellet SPARQL-DL, FuXi, SILK): not obtained within the time limit or not freely available; nothing inferred from documentation.
- Konclude and km do not offer SPARQL; not used.
- GitHub issue/code search was rate-limited after a few calls, so tracker searches for Jena, RDF4J, rdflib, Oxigraph were mostly empty and are not evidence of absence. Web search found issue 87 and 3471 only.
- Comunica 5.x does not run on the installed Node 20; 4.5.0 used.
