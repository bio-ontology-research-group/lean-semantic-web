# SPARQL 1.1 Protocol, Graph Store HTTP Protocol and Service Description: audit of translation observations

Ids: NSPP-1..22 = `coverage/sparql-protocol.md` Observations 1..22; NSPP-23..35 = `coverage/sparql-service-description.md` Observations 1..13. Both coverage files are new in `ebb49b9` (absent in `4147eed`), so every observation is in scope. Neither file has a "Completion pass" section; the only table-row defect claims ("conflicts with the stated equivalence", G 5.5) are the same as Observations 15 and 17 and are handled there.

Raw inputs, commands and outputs: `semweb_ext/newdefects/sparql-protocol/` (`commands.txt`, `run_tests.py`, `extra_probes.sh`, `seed.trig`, `out_*.txt`).

## Summary

35 observations. Verdicts: CONFIRMED-NORMATIVE 1 (NSPP-14); CONFIRMED-NARROW 16; KNOWN 4 (NSPP-5, 10, 23, 26); ALREADY AUDITED 0; REFUTED 14 (NSPP-4, 7, 9, 17, 18, 19, 22, 27, 28, 29, 30, 32, 33, 35). Impact: DIVERGENT-CONSTRUCTED 9 (NSPP-1, 3, 5, 6, 8, 13, 14, 16, 26); UNIFORM-REPAIR 2 (NSPP-2, 15); NO-EFFECT 2 (NSPP-24, 25); NOT-TESTED 1 (NSPP-31); n/a 21.

Implementations: Apache Jena Fuseki 6.3.0, Oxigraph server 0.5.14, Eclipse RDF4J server 5.3.2 (Tomcat 9.0.125), rdflib-endpoint 0.6.3 (only partly usable, see Tools), all on 127.0.0.1.

Results that matter:
1. NSPP-14 (Graph Store 5.1): "A request using an unsupported HTTP verb in conjunction with a malformed or unsupported request syntax MUST receive a response with a 405". Read as "or", it contradicts HTTP, which gives 501 for an unrecognised method; read as "and", it still requires 405 for, e.g., `PROPFIND ?graph=rel`. No server returns 405 for an unknown method: Fuseki 501, Oxigraph 404, RDF4J 500. Requests on the Graph Store IRI itself (no `graph`/`default`) are undefined and the servers split widely: `DELETE` empties the whole store on Oxigraph, is 405 on Fuseki and 400 on RDF4J. Unchanged in the SPARQL 1.2 drafts.
2. NSPP-3 (Protocol 2.1.4): when the protocol gives only `default-graph-uri` and the query has `FROM NAMED` (or the converse), Fuseki and Oxigraph replace the query's dataset as a whole, RDF4J combines the two parts. SPARQL Query 13.2 ("the protocol description overrides any description in the query itself") favours the first reading, so the verdict is narrow, but the divergence is real and the approved W3C test `query_multiple_dataset` cannot detect it.
3. NSPP-5 / NSPP-6 (Protocol 2.2.3): RDF4J silently ignores `using-graph-uri` when the update has `WITH`/`USING` (204; the approved W3C test `bad_update_dataset_conflict` expects 4xx; Fuseki and Oxigraph give 400; the 1.2 editor's draft now says MUST 4XX). With `DELETE WHERE`, which has no `USING` in the grammar, Fuseki ignores `using-graph-uri` while Oxigraph and RDF4J apply it, so the same request deletes different triples on each.

Also worth knowing: Observation 17 rests on text that is inside an HTML comment in the Recommendation and is not part of the published document (refuted); and SD Observations 2 and 3 are caused by the namespace document having been updated with SPARQL 1.2 terms, not by an error in the 1.1 Recommendation.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSPP-1 | Protocol 2.1, 2.2 | URL-encoded POST with both `query=` and `update=` fits both operations; text silent | CONFIRMED-NARROW (gap; only matters for a shared endpoint) | none; W3C tests cover only two `query` or two `update` strings | DIVERGENT-CONSTRUCTED: Fuseki `/ds` runs the query and drops the update; rdflib-endpoint 400 |
| NSPP-2 | Protocol 2.1 table vs 2.1.2 | Table says "Query String Parameters: None" for URL-encoded POST | CONFIRMED-NARROW (table/text wording) | unchanged in 1.2 ED | UNIFORM-REPAIR: Fuseki, Oxigraph, RDF4J all honour `default-graph-uri` in the URL |
| NSPP-3 | Protocol 2.1.4 | "RDF Dataset given in the protocol request" undefined when protocol gives only one part | CONFIRMED-NARROW (Query 13.2 favours whole replacement) | none found; unchanged in 1.2 WD/ED; W3C test `query_multiple_dataset` does not decide | DIVERGENT-CONSTRUCTED: Fuseki, Oxigraph replace; RDF4J merges |
| NSPP-4 | Protocol 2.1.4, 2.1.7 | Two uses of 400 indistinguishable for the client | REFUTED (both are client errors; body carries detail) | | n/a |
| NSPP-5 | Protocol 2.2.3 | No status code for `using-*` with `USING`/`WITH` | KNOWN (W3C test `bad_update_dataset_conflict` expects 4xx; 1.2 ED adds "MUST ... 4XX", w3c/sparql-protocol PR #50) | fixed in 1.2 ED | DIVERGENT-CONSTRUCTED: Fuseki 400, Oxigraph 400, RDF4J 204 and ignores the parameter |
| NSPP-6 | Protocol 2.2.3 | "as if a USING clause were included for every operation" meaningless where grammar has no USING | CONFIRMED-NARROW (the sentence's "should" is not an RFC 2119 keyword in the REC's markup) | unchanged (still lower-case "should") in 1.2 ED | DIVERGENT-CONSTRUCTED: `DELETE WHERE` + `using-graph-uri`: Fuseki ignores, Oxigraph and RDF4J apply |
| NSPP-7 | Protocol 2.2.2 | UTF-8 rule stated only for direct query POST | REFUTED (application/sparql-update registration: "The encoding is always UTF-8"; W3C test `bad_update_non_utf8`) | | n/a (RDF4J accepts non-UTF-8 anyway, see Details) |
| NSPP-8 | Protocol 2.1.6 vs CSV/TSV REC | CSV/TSV listed for ASK, but CSV/TSV REC covers SELECT only | CONFIRMED-NARROW | unchanged in 1.2 Protocol ED and 1.2 CSV/TSV WD; W3C test `query_content_type_ask` expects XML or JSON only | DIVERGENT-CONSTRUCTED: Fuseki `_askResult\ntrue`, Oxigraph `true`, RDF4J 406, rdflib-endpoint 422 |
| NSPP-9 | Protocol 5, 4 | Conformance clause on Section 4 constrains nothing | REFUTED (vacuous, not wrong) | | n/a |
| NSPP-10 | Protocol 3.2.5, 3.1.11 | `Content-Length: 130` for a 457-octet body; 9461 not reproducible | KNOWN (3.2.5 fixed by w3c/sparql-protocol PR #46, 1.2 WD has 457); 3.1.11 part not confirmable | 3.1.11 unchanged | n/a |
| NSPP-11 | Protocol 3.1.1, 3.1.2 | Printed query lacks the final newline that the encoded trace has (`%0A`) | CONFIRMED-NARROW (editorial) | none | n/a |
| NSPP-12 | GSP 3 | "section 7" for Security Considerations, which is section 6 | CONFIRMED-NARROW (typo) | unfixed in 1.2 WD and ED (Security is now Appendix D) | n/a |
| NSPP-13 | GSP 4.2 | `graph` twice, `graph`+`default`, extra parameters unspecified | CONFIRMED-NARROW (gap) | none | DIVERGENT-CONSTRUCTED: Fuseki/Oxigraph 400, RDF4J 200 (first `graph` wins, `default` ignored); `default&foo=bar`: Oxigraph 200, others 400 |
| NSPP-14 | GSP 5.1, 4.2 | 405 rule "in conjunction with" ambiguous and at odds with HTTP 501; methods on the store IRI undefined | CONFIRMED-NORMATIVE | none; unchanged in 1.2 WD/ED (open PR #37 does not touch it) | DIVERGENT-CONSTRUCTED: unknown verb 501/404/500, never 405; `DELETE` on store: 405/204 (store emptied)/400 |
| NSPP-15 | GSP 5.5 | POST to missing graph: INSERT DATA equivalence (creates) vs "should respond with a 404" | CONFIRMED-NARROW (404 sentence is lower-case advice; W3C GSP test accepts 200/201/204) | 1.2 ED keeps both sentences | UNIFORM-REPAIR: Fuseki 201, Oxigraph 201, RDF4J 204, all create the graph |
| NSPP-16 | GSP 5.5 | Empty POST to the Graph Store: MUST create + 201 vs SHOULD 204 | CONFIRMED-NARROW | unchanged in 1.2 ED | DIVERGENT-CONSTRUCTED: Fuseki 200, Oxigraph 201 + Location of a graph that then 404s, RDF4J 400; none 204 |
| NSPP-17 | GSP 5.5 example | Location host vs "http://www.example.com/rdf-graphs" | REFUTED (the example and the sentence are inside an HTML comment, not in the published text) | removed entirely in 1.2 drafts | n/a |
| NSPP-18 | GSP 5.4 | DELETE `?default` can never be 404 | REFUTED (rule simply never fires; no contradiction) | 1.2 ED rewrites the 404 rule for stores without empty graphs | n/a (all three servers: 204) |
| NSPP-19 | GSP 5.3 | Empty-graph creation delegated to SPARQL Update | REFUTED (deliberate delegation; Update leaves empty graphs to the store) | | n/a |
| NSPP-20 | GSP 5.7 | 422 and PATCH not in RFC 2616 | CONFIRMED-NARROW (informative section; reference gap) | PATCH linked to RFC 5789 (w3c/sparql-graph-store-protocol #12); 1.2 cites RFC 9110, which defines 422 | n/a |
| NSPP-21 | GSP (comments) | Commented-out sections; no conformance section | CONFIRMED-NARROW | 1.2 WD adds a Conformance section | n/a |
| NSPP-22 | Lean library | `String.toNat?` does not reduce in the kernel | REFUTED (not a specification claim) | | n/a |
| NSPP-23 | SD 3.4.3 | Text under `sd:SPARQL11Update` says "sd:SPARQLUpdate is ..." | KNOWN (fixed in 1.2 WD text; namespace file still has it) | 1.2 WD 4.4.3 | n/a |
| NSPP-24 | SD 3.3.3 vs namespace file | Three vs five `sd:Language` instances | CONFIRMED-NARROW (namespace document now carries the 1.2 vocabulary) | 1.2 WD defines the five; w3c/sparql-service-description PR #46 | NO-EFFECT |
| NSPP-25 | SD 3.2 vs namespace file | `sd:supportedVersion` only in the file | CONFIRMED-NARROW (same cause as NSPP-24) | 1.2 WD 4.2.11 | NO-EFFECT |
| NSPP-26 | SD 2 vs 5 | SHOULD return a description vs conformance MUST | KNOWN (w3c/sparql-service-description issue #52, open; PR #55 aligned the wording in the 1.2 ED; related issue #37) | addressed in 1.2 ED | DIVERGENT-CONSTRUCTED: Oxigraph, rdflib-endpoint return a description; Fuseki 404, RDF4J 400 |
| NSPP-27 | SD 2, 5 | No status code named | REFUTED (HTTP semantics; 1.2 example shows 200) | | n/a |
| NSPP-28 | SD 3.4.9 | Registries do not assert `sd:EntailmentRegime` membership | REFUTED (the SD Recommendation itself states membership) | | n/a |
| NSPP-29 | SD 4 prose | "supports OWL2 RL entailment" vs regime OWL-RDF-Based + profile RL | REFUTED (exactly the encoding prescribed by Entailment Regimes 6.4.4) | | n/a |
| NSPP-30 | SD 3.2.17, 3.3.8, 3.3.9 | MUST sentences not encoded as axioms in the RDFS file | REFUTED (an RDFS vocabulary is not expected to encode them) | | n/a |
| NSPP-31 | SD 3.3.8 | "belonging to an sd:GraphCollection" undefined | CONFIRMED-NARROW (clear intended reading) | 1.2 PR #54 reworded `sd:NamedGraph` | NOT-TESTED (no validator implements the rule) |
| NSPP-32 | SD 3.2.1, 3.2.12 | IFP gives owl:sameAs, not an error | REFUTED (the document does not call it a constraint) | | n/a |
| NSPP-33 | SD 3.2.4, 3.2.6 | Graph-level regime/profile not sub-properties of `sd:feature` | REFUTED (domain `sd:NamedGraph` vs `sd:Service`; intended) | | n/a |
| NSPP-34 | SD comments | Wording differences between document and namespace file comments | CONFIRMED-NARROW (editorial) | none | n/a |
| NSPP-35 | SD 3.1 | Ontology available by content negotiation | REFUTED (true; re-checked: Turtle served, identical to saved copy) | | n/a |

## Details

### NSPP-1: request carrying both `query` and `update`
- Source observation: sparql-protocol.md, Observation 1.
- Spec text: "Client requests for this operation must include exactly one SPARQL query string (parameter name: query)" (2.1) and "exactly one SPARQL update request string (parameter name: update)" (2.2), https://www.w3.org/TR/sparql11-protocol/#query-operation.
- Review: the tables list required parameters; nothing forbids extra parameters, and nothing says how a service with one endpoint for both operations decides. Real, but it only bites where query and update share a URL and the client sends a malformed mixture. The W3C test suite has `bad_multiple_queries` and `bad_multiple_updates` but nothing for this mix. Weaker verdict chosen.
- Lean: `exBothReq` shows the request is classified as both; faithful.
- Prior knowledge: none in the errata, w3c/sparql-protocol issues, or 1.2 ED (same wording).
- Minimal input: `run_tests.py` T1, `extra_probes.sh` X1.
- Implementations:

| Tool | Result |
|---|---|
| Fuseki 6.3.0, `/ds/sparql` / `/ds/update` | dispatch by path: query answered / update run, the other parameter ignored |
| Fuseki 6.3.0, combined `/ds` | 200, ASK answered, update not run (`out_extra.txt` X1) |
| Oxigraph 0.5.14 `/query` / `/update` | as Fuseki's separate endpoints |
| RDF4J 5.3.2 `/repositories/test` / `/statements` | as Fuseki's separate endpoints |
| rdflib-endpoint 0.6.3 `/` | 400 "Cannot do both query and update" |

- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. Only clients sending malformed mixed requests to a shared endpoint are affected.

### NSPP-2: "Query String Parameters: None" for URL-encoded POST
- Source observation: sparql-protocol.md, Observation 2.
- Spec text: table row "query via URL-encoded POST | POST | None | application/x-www-form-urlencoded" and 2.1.2 "include them as parameters within the request body" (https://www.w3.org/TR/sparql11-protocol/#query-via-post-urlencoded).
- Review: the table is a client-side description; the natural reading is that the parameters go in the body. Whether a server must reject, ignore, or use protocol parameters that also appear in the URL is unstated.
- Lean: the model treats such requests as non-conforming; a modelling choice, not a statement of the text.
- Prior knowledge: unchanged in 1.2 ED.
- Minimal input: `run_tests.py` T2 (query in the form body, `default-graph-uri=g1` in the URL).
- Implementations: Fuseki 6.3.0, Oxigraph 0.5.14 and RDF4J 5.3.2 all answer from g1 only (`x1`), so all three merge URL and body parameters (`out_fuseki.txt`, `out_oxigraph.txt`, `out_rdf4j.txt`, T2).
- Impact: UNIFORM-REPAIR. Servers accept the mix consistently; only a strict reading of the table would call such clients non-conforming.

### NSPP-3: partial dataset in the protocol request
- Source observation: sparql-protocol.md, Observation 3.
- Spec text: "If different RDF Datasets are specified in both the protocol request and the SPARQL query string, then the SPARQL service must execute the query using the RDF Dataset given in the protocol request." (2.1.4, https://www.w3.org/TR/sparql11-protocol/#dataset; "must" is marked as an RFC 2119 keyword.)
- Review: with only `default-graph-uri` in the protocol, "the RDF Dataset given in the protocol request" can be read as (default = g1, no named graphs) or as only overriding the default part. SPARQL 1.1 Query 13.2 says "the protocol description overrides any description in the query itself" (https://www.w3.org/TR/sparql11-query/#specifyingDataset), which favours whole replacement. With that sentence the intended reading is fairly clear, so CONFIRMED-NARROW rather than normative. Example 3.1.8 gives both parts on both sides and does not decide.
- Lean: `effectiveQueryDataset` / `effective_protocol_wins` encode whole replacement; this matches Fuseki and Oxigraph and rejects RDF4J's behaviour. Faithful to one reading, does not express the ambiguity.
- Prior knowledge: none in errata, w3c/sparql-protocol issues, eclipse-rdf4j/rdf4j issues (searched "default-graph-uri named-graph-uri"); 1.2 WD and ED unchanged. The approved W3C test `query_multiple_dataset` (protocol `named-graph-uri` ×2, query `FROM <data3>`) queries only `GRAPH ?g` patterns, so both readings pass it.
- Minimal input: `seed.trig`; `run_tests.py` T3; summary `out_T3_summary.txt`.
- Implementations (query `SELECT ?g ?s FROM NAMED <g2> WHERE {{?s ?p ?o} UNION {GRAPH ?g {?s ?p ?o}}}` + `default-graph-uri=g1`, and the converse):

| Tool | FROM NAMED g2 + protocol default g1 | FROM g1 + protocol named g2 |
|---|---|---|
| Fuseki 6.3.0 | (default x1) only | (g2 x2) only |
| Oxigraph 0.5.14 | (default x1) only | (g2 x2) only |
| RDF4J 5.3.2 | (default x1), (g2 x2) | (default x1), (g2 x2) |

- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. A client that puts the default graph in the protocol and named graphs in the query gets different answers from RDF4J than from Jena or Oxigraph.

### NSPP-4: two uses of 400
- Source observation: sparql-protocol.md, Observation 4.
- Review: 2.1.4's "may reject ... with 400" and 2.1.7's 400 for syntax errors are both client errors; the body is implementation-defined and may explain. No requirement says the client must tell them apart. REFUTED.

### NSPP-5: status code for `using-*` together with `USING`/`WITH`
- Source observation: sparql-protocol.md, Observation 5.
- Spec text: "It is an error to supply the using-graph-uri or using-named-graph-uri parameters when using this protocol to convey a SPARQL 1.1 Update request that contains an operation that uses the USING, USING NAMED, or WITH clause." (2.2.3, https://www.w3.org/TR/sparql11-protocol/#update-dataset)
- Review: true that no code is given. But the approved W3C test `bad_update_dataset_conflict` (rdf-tests `sparql/sparql11/protocol/manifest.ttl`, approved 2012-11-20) expects a 4xx, and PR #50 to the 1.2 Protocol (https://github.com/w3c/sparql-protocol/pull/50) adds "In such cases, the service MUST return a response with a 4XX HTTP response code" (present in the editor's draft). KNOWN, fixed in the 1.2 ED.
- Lean: `update_conflict_failure` allows any 4XX/5XX; faithful to 1.1.
- Minimal input: `run_tests.py` T4 (form POST), `extra_probes.sh` X2 (the W3C test request verbatim, direct POST).
- Implementations:

| Tool | WITH + using-graph-uri | USING + using-graph-uri | W3C test request |
|---|---|---|---|
| Fuseki 6.3.0 | 400, nothing changed | 400 | 400 |
| Oxigraph 0.5.14 | 400 | 400 | 400 |
| RDF4J 5.3.2 | 204, update run with `WITH <g1>`, parameter ignored | 204, `USING <g1>` used, parameter ignored | 204 |

- Field evidence: Jena issue https://github.com/apache/jena/issues/1758 (user confused by `using-graph-uri`; maintainer cites this rule as "not a Jena design decision").
- Impact: DIVERGENT-CONSTRUCTED. RDF4J fails an approved W3C protocol test; clients get success and an update that ignores the parameter they sent.

### NSPP-6: "as if a USING clause were included for every operation"
- Source observation: sparql-protocol.md, Observation 6.
- Spec text: "A SPARQL Update processor should treat each occurrence of the using-graph-uri=g parameter in an update protocol operation as if a USING <g> clause were included for every operation in the SPARQL 1.1 Update request." (2.2.3)
- Review: the translator's point (INSERT DATA, LOAD, CLEAR have no USING) is right but harmless there. The case that matters is `DELETE WHERE`, which has no USING in the grammar but is defined as a short form of `DELETE ... WHERE`. Note that in the REC's HTML this "should" is plain text, while the document's RFC 2119 keywords are marked `<strong>` (Section 1.1: keywords count when "emphasized"), so the sentence is advice, not a normative requirement. Hence CONFIRMED-NARROW. The 1.2 ED keeps lower-case "should" here, although 1.2 marks normative keywords in upper case.
- Lean: `applyProtocolDataset` adds the clause to every operation record; for `DELETE WHERE` the toy engine does not distinguish. Faithful to the literal sentence.
- Minimal input: `run_tests.py` T5 (`DELETE WHERE { ?s <p> ?o }` with `using-graph-uri=g1`; store has `d` in the default graph and `x1` in g1).
- Implementations:

| Tool | Status | Effect |
|---|---|---|
| Fuseki 6.3.0 | 200 | parameter ignored: deletes `d` from the default graph |
| Oxigraph 0.5.14 | 204 | parameter applied: matches `x1` in g1, deletes nothing (template targets the store default graph) |
| RDF4J 5.3.2 | 204 | parameter applied: matches `x1` and removes it from g1 |

  INSERT DATA and CLEAR DEFAULT with the parameter: same result on all three (parameter has no effect).
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. Three servers, three different stores after the same request.

### NSPP-7: charset of direct `application/sparql-update`
- Source observation: sparql-protocol.md, Observation 7.
- Review: the media type registration in SPARQL 1.1 Update (Appendix, application/sparql-update, "Encoding considerations: ... The encoding is always UTF-8") fixes it, and the approved W3C test `bad_update_non_utf8` expects 4xx for UTF-16. REFUTED.
- Side result (not a specification defect): RDF4J 5.3.2 accepts `charset=ISO-8859-1` and `charset=UTF-16` updates (204, `out_rdf4j.txt` T7, `out_extra.txt` X3), so it fails that W3C test; Fuseki and Oxigraph return 400.

### NSPP-8: ASK results in CSV/TSV
- Source observation: sparql-protocol.md, Observation 8.
- Spec text: "a SPARQL Results Document in XML, JSON, or CSV/TSV format (for SPARQL Query forms SELECT and ASK)" (2.1.6); CSV/TSV REC: "This document describes CSV and TSV formats for expressing the results of a SPARQL SELECT query." (https://www.w3.org/TR/sparql11-results-csv-tsv/)
- Review: the protocol sentence is a list, and the intended reading (each format where it applies) is plausible, but no format for ASK in CSV/TSV exists anywhere. The W3C protocol test `query_content_type_ask` is named "expect one of: XML, JSON", which shows the working group did not intend CSV/TSV for ASK. CONFIRMED-NARROW. Still present in the 1.2 Protocol ED; the 1.2 CSV/TSV WD (19 Nov 2026) is still SELECT only.
- Minimal input: `run_tests.py` T6 (`ASK {?s ?p ?o}` with `Accept: text/csv` and `text/tab-separated-values`).
- Implementations:

| Tool | text/csv | text/tab-separated-values |
|---|---|---|
| Fuseki 6.3.0 | 200 `_askResult\ntrue` | 200 `?_askResult\ntrue` |
| Oxigraph 0.5.14 | 200 `true` | 200 `true` |
| RDF4J 5.3.2 | 406 | 406 |
| rdflib-endpoint 0.6.3 | 422 "CSVSerializer can only serialize select query results" | 200 with XML body (falls back) |

- Impact: DIVERGENT-CONSTRUCTED. A client asking for CSV gets four different behaviours.

### NSPP-9: Section 4 and conformance
- Source observation: sparql-protocol.md, Observation 9.
- Review: Section 4.1 has only "may" statements for services and "Users of SPARQL must take care ..." for users; the conformance bullet is vacuous for services. Vacuous is not wrong. REFUTED. Same in 1.2 ED.

### NSPP-10: Content-Length in examples
- Source observation: sparql-protocol.md, Observation 10.
- Review: recomputed from the saved HTML: the 3.2.5 body is 457 octets, header says 130 (copied from 3.2.4). Fixed by https://github.com/w3c/sparql-protocol/pull/46 ("The request body with two named graph parameters is 457 bytes"); the 1.2 WD has 457. KNOWN. For 3.1.11 the body is shown only as `query=EncodedQuery&...`; percent-encoding the printed 5,517-character query gives 9,579 octets (`%20`) or 7,359 (`+`), neither 9,461, so the printed query differs from the traced one; not further checkable. Still 9461 in the 1.2 ED.

### NSPP-11: trailing newline in 3.1.1/3.1.2
- Source observation: sparql-protocol.md, Observation 11. CONFIRMED-NARROW (editorial): the `<pre>` query ends with `}`, the encoded trace ends with `%7D%0A`. No semantic effect.

### NSPP-12: "section 7"
- Source observation: sparql-protocol.md, Observation 12. CONFIRMED-NARROW (typo). In the rendered REC, Security Considerations is 6 and References 7. Unfixed in the 1.2 WD (19 Nov 2026) and the editor's draft, where Security Considerations has become Appendix D and "section 7" remains.

### NSPP-13: other query components on the Graph Store
- Source observation: sparql-protocol.md, Observation 13.
- Review: 4.2 defines `graph=<iri>` and `default` only. Repeated `graph`, `graph` with `default`, or extra parameters are not addressed. Gap; CONFIRMED-NARROW (no sentence is contradicted).
- Minimal input: `run_tests.py` T8.
- Implementations:

| Request | Fuseki 6.3.0 | Oxigraph 0.5.14 | RDF4J 5.3.2 |
|---|---|---|---|
| `graph=g1&graph=g2` | 400 (message says "Multiple ?default") | 400 | 200, g1 content |
| `graph=g1&default` | 400 | 400 | 200, g1 content |
| `default&foo=bar` | 400 | 200 | 400 |
| `default=` | 200 | 200 | 400 |
| `graph=g1` (relative) | 404 | 404 (resolved against the store IRI) | 400 |

  The relative-IRI row also shows that the MUST 400 for non-absolute `graph` values is met only by RDF4J.
- Impact: DIVERGENT-CONSTRUCTED.

### NSPP-14: 405 and requests on the Graph Store IRI itself
- Source observation: sparql-protocol.md, Observation 14.
- Spec text: "A request using an unsupported HTTP verb in conjunction with a malformed or unsupported request syntax MUST receive a response with a 405 Method Not Allowed." (5.1, https://www.w3.org/TR/sparql11-http-rdf-update/#status-codes); 5.5 "If the request IRI identifies the underlying Graph Store, ..." is the only method defined on the store IRI.
- Review: "in conjunction with" can mean "and" (both an unsupported verb and malformed syntax) or "or" ("together with" anything). On the "or" reading, it overrides HTTP, where an unrecognised method gets 501 (RFC 2616 10.5.2; RFC 9110 15.6.2 "This is the appropriate response when the server does not recognize the request method") and 405 is for a known method not allowed on the target. On the "and" reading, `PROPFIND ?graph=rel` still requires 405. This is a normative MUST with two readings and an observable consequence, so CONFIRMED-NORMATIVE. Separately, GET, PUT and DELETE on the store IRI are undefined.
- Lean: the model answers 405 for any method outside the six and for the other five on the store IRI: one reading, stated as a choice.
- Prior knowledge: none; text identical in the 1.2 WD and ED; open PR https://github.com/w3c/sparql-graph-store-protocol/pull/37 rewrites other status text but not this.
- Minimal input: `run_tests.py` T9, `extra_probes.sh` X4.
- Implementations:

| Request | Fuseki 6.3.0 | Oxigraph 0.5.14 | RDF4J 5.3.2 |
|---|---|---|---|
| `BREW ?default`, `PROPFIND ?default` | 501 | 404 | 500 |
| `PROPFIND ?graph=rel` (malformed and unsupported) | 501 | 404 | 500 |
| GET store IRI (Accept N-Triples) | 200, whole dataset as N-Quads | 400 | 400 |
| PUT store IRI (Turtle) | 200, whole dataset replaced | 204, whole dataset replaced | 400 |
| DELETE store IRI | 405 | 204, whole store emptied | 400 |

- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. No server follows the 405 rule on either reading, and a `DELETE` on the store IRI is harmless on two servers but empties the store on Oxigraph.

### NSPP-15: POST to a graph that does not exist
- Source observation: sparql-protocol.md, Observation 15.
- Spec text: "MUST be understood as a request that the origin server perform an RDF merge ... INSERT DATA { GRAPH <graph_uri> { .. } }" and "If the graph IRI does not identify either a Graph Store or RDF graph content, the origin server should respond with a 404 Not Found." (5.5)
- Review: the tension is real. The GSP sets RFC 2119 words in upper case (the REC's convention sentence asks for "emphasized" words, and in practice only upper case marks them), and the 404 "should" is lower case; 5.1's MUST 404 applies only "if ... the operation requires that it does", which POST does not. The approved W3C test `post_get_post_get_indirect` POSTs to a graph that no earlier request in the test creates and accepts 200/201/204. Intended reading: create. CONFIRMED-NARROW.
- Lean: `post_missing_404` encodes the 404 reading and `post_named_equiv` needs the graph to exist. No tested implementation behaves like the model.
- Minimal input: `run_tests.py` T10.
- Implementations: Fuseki 6.3.0 201, Oxigraph 0.5.14 201, RDF4J 5.3.2 204; all three create g3 with the posted triple.
- Impact: UNIFORM-REPAIR.

### NSPP-16: empty POST to the Graph Store
- Source observation: sparql-protocol.md, Observation 16.
- Spec text: "the origin server MUST create a new RDF graph comprised of the statements in the RDF payload and return a designated graph IRI ... should be specified in the Location HTTP header along with a 201 Created" and "In either case, if the request body is empty, the implementation SHOULD respond with 204 No Content." (5.5)
- Review: for an empty body the MUST (create and return an IRI) and the SHOULD (204) pull apart; 204 can still carry a Location header, so they are not strictly contradictory. CONFIRMED-NARROW.
- Minimal input: `run_tests.py` T11, `extra_probes.sh` X5c.
- Implementations: Fuseki 6.3.0 200 (treats POST to the dataset GSP URL as adding to the dataset; nothing created); Oxigraph 0.5.14 201 with `Location: .../store/<hash>`, but that graph does not exist afterwards (GET by direct and indirect IRI: 404); RDF4J 5.3.2 400 (POST to the store IRI is not supported). None answers 204. Empty POST to an existing graph: Oxigraph and RDF4J 204, Fuseki 200.
- Impact: DIVERGENT-CONSTRUCTED. Oxigraph's 201 pointing at a non-existent graph is the visible trace of the conflict.

### NSPP-17: example host in 5.5
- Source observation: sparql-protocol.md, Observation 17 (and the coverage row G 5.5 "POST on the Graph Store ... `post_new_equiv`").
- Review: in the REC source the whole passage from "Then the following are equivalent" through the `Location: http://example.com/rdf-graphs/newGraph1` trace, the `CREATE GRAPH <new_uri>; INSERT DATA` equivalence and the sentence "is different from http://www.example.com/rdf-graphs" sits inside `<!--p> ... </p-->`, an HTML comment. It is not rendered (checked on the live REC, byte-identical to the saved copy). REFUTED. The Lean theorem `post_new_equiv` therefore formalises unpublished text. The 1.2 drafts drop the passage entirely.

### NSPP-18: DELETE of the default graph
- Source observation: sparql-protocol.md, Observation 18.
- Review: the default graph always exists, so the 404 branch never applies and `DROP DEFAULT` gives success; this is consistent, not a defect. REFUTED. Observed: Fuseki, Oxigraph and RDF4J all answer 204, twice in a row (T12). Side result: DELETE of a missing named graph is 404 on Fuseki and Oxigraph but 204 on RDF4J, violating the 1.1 MUST; the 1.2 ED now allows success for stores that do not record empty graphs, and the W3C test `put_delete_get_delete_indirect` already accepts 200/202/204 for the second DELETE.

### NSPP-19: empty graph creation
- Source observation: sparql-protocol.md, Observation 19.
- Review: the delegation to SPARQL Update is deliberate (Update lets a store either record empty graphs or not), and GSP 5.3 states the empty-graph case for stores that support them. REFUTED. Observed for information (T13): Fuseki 201 yet the graph does not exist afterwards (GET 404); Oxigraph 201 and an empty graph exists; RDF4J 204.

### NSPP-20: 422 and PATCH outside RFC 2616
- Source observation: sparql-protocol.md, Observation 20. CONFIRMED-NARROW: 5.7 is informative; PATCH is linked to the IETF Patch Method (RFC 5789; link fixed in https://github.com/w3c/sparql-graph-store-protocol/issues/12); 422 comes from RFC 4918 and has no reference. The 1.2 drafts cite RFC 9110, which defines 422.

### NSPP-21: commented-out parts, no conformance section
- Source observation: sparql-protocol.md, Observation 21. CONFIRMED-NARROW: confirmed on the live REC (sections 4.3, 5.8, conditional requests and Conformance are in HTML comments). A related point: the GSP's convention gives RFC 2119 meaning to keywords that "appear as emphasized text", but outside that sentence none of its 29 MUST, 11 SHOULD or 5 MAY are emphasized (counted in the comment-free HTML); upper case is the de facto marker. The 1.2 WD adds a Conformance section.

### NSPP-22: library functions
- Source observation: sparql-protocol.md, Observation 22. REFUTED: a remark about Lean, not about the specifications.

### NSPP-23: `sd:SPARQL11Update` text
- Source observation: sparql-service-description.md, Observation 1. KNOWN/fixed: the 1.2 WD (2 Dec 2026) 4.4.3 reads "sd:SPARQL11Update is a sd:Language representing the SPARQL 1.1 Update language." The live namespace document still has the slip in the comment of `sd:SPARQL11Update` (fetched 11 Dec 2026, identical to `src/sd.ttl`).

### NSPP-24, NSPP-25: namespace file has five Language instances and `sd:supportedVersion`
- Source observations: sparql-service-description.md, Observations 2 and 3.
- Review: the namespace document `http://www.w3.org/ns/sparql-service-description` now serves the SPARQL 1.2 vocabulary: the 1.2 WD defines `sd:supportedVersion` (4.2.11, sub-property of `sd:feature`, domain `sd:Service`) and "five instances of sd:Language: sd:SPARQL10Query, sd:SPARQL11Query, sd:SPARQL11Update, sd:SPARQLQuery, and sd:SPARQLUpdate" (introduced by https://github.com/w3c/sparql-service-description/pull/46). So the file does not contradict the 1.1 REC by mistake; it is ahead of it. CONFIRMED-NARROW (file differs from its 1.1 document) for both.
- Implementations: the descriptions served by Oxigraph 0.5.14 (`sd:SPARQL10Query, sd:SPARQL11Query`) and rdflib-endpoint 0.6.3 (`sd:SPARQL11Query, sd:SPARQL11Update`) use only 1.1 terms that are in both (`out_sd.txt`). The additions are monotone.
- Impact: NO-EFFECT.

### NSPP-26: SHOULD in Section 2 vs MUST in Section 5
- Source observation: sparql-service-description.md, Observation 4.
- Review: strictly, a SHOULD for all services and a MUST for services that claim SD conformance do not contradict each other. But the WG itself flagged the discrepancy: https://github.com/w3c/sparql-service-description/issues/52 (open; "there's a discrepancy between the spec text and what we declare as the conformance requirements"), with the motivating case in https://github.com/w3c/sparql-service-description/issues/37 (a dataset URL that also serves GET). PR https://github.com/w3c/sparql-service-description/pull/55 aligned the Section 2 wording in the 1.2 ED, and the 1.2 WD adds the `service-desc` Link header route. KNOWN.
- Minimal input: GET on the query endpoint without a query string (`out_sd.txt`, `run_tests.py` T_sd).
- Implementations: Oxigraph 0.5.14 200 with a description (`sd:endpoint <>`); rdflib-endpoint 0.6.3 200 with a description, whose `sd:endpoint` is `http://127.0.0.1:8000/` although the server ran on port 38433 (fails SD Section 5 bullet 2); Fuseki 6.3.0 404 at `/ds/sparql` and the dataset itself at `/ds` (the issue #37 case); RDF4J 5.3.2 400 "Missing parameter: query".
- Impact: DIVERGENT-CONSTRUCTED (half the servers give no description; the inputs are plain GETs, but I found no user report beyond the WG issues).

### NSPP-27 to NSPP-30, NSPP-32, NSPP-33, NSPP-35: refuted
- NSPP-27 (Observation 5): "return a service description document" under HTTP means a successful response; the 1.2 examples show `200 OK`. Not a defect.
- NSPP-28 (Observation 6): SD 3.4.9 itself states that the registry IRIs are "members of the class sd:EntailmentRegime" (and `sd:EntailmentProfile`); the registries need not repeat it (they type nothing as `sd:` classes, and do not even type the regimes as `ent:Entailment`).
- NSPP-29 (Observation 7): SPARQL 1.1 Entailment Regimes 6.4.4 prescribes exactly this: the regime by `sd:entailmentRegime` and the OWL 2 RL checker by `sd:supportedEntailmentProfile prof:RL` (https://www.w3.org/TR/sparql11-entailment/, section 6.4.4). "Supports OWL2 RL entailment" is the informal summary of that pair.
- NSPP-30 (Observation 8): an RDFS vocabulary file does not and need not encode cardinality-style MUSTs; nothing claims it does.
- NSPP-32 (Observation 10): SD 3.2.1 and 3.2.12 only give the type `owl:InverseFunctionalProperty`; the document never says a description with a shared endpoint is an error. The owl:sameAs consequence is the intended meaning (same endpoint, same service). PR #54 reworded the IFP text in 1.2 without changing this.
- NSPP-33 (Observation 11): `sd:feature` has domain `sd:Service`; making the graph-level properties (domain `sd:NamedGraph`) sub-properties would type named graphs as services. Intended.
- NSPP-35 (Observation 13): re-checked: `Accept: text/turtle` on the namespace IRI returns Turtle identical to the saved copy.

### NSPP-31: "belonging to an sd:GraphCollection"
- Source observation: sparql-service-description.md, Observation 9. CONFIRMED-NARROW: the sentence is best read as "membership of a named graph description in a collection is expressed with `sd:namedGraph`". PR #54 to 1.2 reworded the `sd:NamedGraph` description. NOT-TESTED: no SD validator implementing the rule was found (the W3C SD test "conforms to schema" checks only the schema).

### NSPP-34: comment wording differences
- Source observation: sparql-service-description.md, Observation 12. CONFIRMED-NARROW (editorial). No effect.

## Tools and versions

| Tool | Version | How run |
|---|---|---|
| Apache Jena Fuseki | 6.3.0 (OpenJDK 21.0.11, -Xmx1g) | `fuseki-server.jar --localhost --port 38431 --mem --update /ds` |
| Oxigraph server | 0.5.14 (release binary x86_64 linux gnu) | `oxigraph serve --location ... --bind 127.0.0.1:38432` |
| Eclipse RDF4J server | 5.3.2 war on Apache Tomcat 9.0.125 (-Xmx1g), memory repository | Tomcat connector 127.0.0.1:38434 |
| rdflib-endpoint | 0.6.3 (rdflib 7.6.0, fastapi 0.167.0, uvicorn 0.56.0) | `rdflib-endpoint serve --host 127.0.0.1 --port 38433 --enable-update seed.trig` |
| W3C rdf-tests | checkout 5a757a5 (reused from the sparql-query audit) | manifests read only, not run |

Probe client: Python 3 standard library (`run_tests.py`) and curl (`extra_probes.sh`). All servers were stopped by process id at the end. Installs under `$DATA/semweb-audit-scratch/newdefects/sparql-protocol/` (Tomcat 10.1.63 also downloaded there; RDF4J 5.3.2 does not deploy on it, javax.servlet missing).

Documents: live W3C RECs (byte-identical to the saved copies), errata rev. 1.72 (no entries for Protocol or GSP; errata-sd-1 only for SD), SPARQL 1.2 WDs of Protocol (20 Nov 2026), GSP (19 Nov 2026), SD (2 Dec 2026), CSV/TSV (19 Nov 2026), and the editor's drafts on main of w3c/sparql-protocol, w3c/sparql-graph-store-protocol, w3c/sparql-service-description; issue and PR lists of those three repositories read in full (titles) and the relevant bodies read.

## Not done

- rdflib-endpoint 0.6.3 serves a single rdflib Graph: every dataset or named-graph test failed at setup there, so it contributes only to NSPP-1, NSPP-8 and NSPP-26. Running it with `--store Oxigraph` (dataset-capable) was not tried.
- No other servers (Virtuoso, GraphDB, Blazegraph, QLever, Stardog) were tested; Virtuoso and QLever would be the most useful next for NSPP-3, NSPP-6, NSPP-8 and NSPP-14.
- The W3C protocol and GSP test suites were read, not run, against the servers (the RDF4J failures of `bad_update_dataset_conflict` and `bad_update_non_utf8` were reproduced by sending those test requests by hand).
- The Lean theorems were read, not compiled.
- No search of mailing-list archives (public-rdf-dawg-comments, public-sparql-dev) beyond the errata page; GitHub issue search covered apache/jena, eclipse-rdf4j/rdf4j, oxigraph/oxigraph with a few keyword queries only.
- NSPP-10, 3.1.11: the original query text behind `Content-Length: 9461` could not be reconstructed.
