# SPARQL 1.1 Query sections 1-14 and grammar notes, Federated Query, Query Results formats (XML, JSON, CSV/TSV): audit of translation observations

## Summary

51 observations: 14 from `coverage/sparql-query-forms.md` (NSPF-1 to NSPF-14, same order), 11 from
`coverage/sparql-federated.md` (NSPF-15 to NSPF-25) and 26 from `coverage/sparql-results.md`
(NSPF-26 to NSPF-51). All three coverage files are new; no "Completion pass" section exists in
them, and no table row names a defect that is not also an observation.

Verdicts: CONFIRMED-NORMATIVE 1, CONFIRMED-NARROW 22, KNOWN 11, ALREADY AUDITED 3, REFUTED 14.

Impact: WRONG-OR-DIVERGENT-REAL 2, DIVERGENT-CONSTRUCTED 7, UNIFORM-REPAIR 5, FOLLOWS-TEXT 1,
NO-EFFECT 6, NOT-TESTED 0, n/a 30 (typos, examples, already audited, refuted).

Engines: Apache Jena 6.3.0, Eclipse RDF4J 5.3.2, rdflib 7.6.0, Oxigraph (pyoxigraph 0.5.14), Comunica
5.5.1 for queries; for result documents the readers/writers of Jena, RDF4J, rdflib, Oxigraph and the
Comunica-family parsers sparqljson-parse 3.3.0 / sparqlxml-parse 3.3.0.

What matters most:

1. **XML results: `<boolean>1</boolean>` (NSPF-29, new, the one normative defect).** The prose says
   the `boolean` element contains "either true or false"; the normative schema types it as
   `xsd:boolean`, which also admits `1`, `0` and surrounding whitespace. Readers split: Jena, RDF4J
   and Oxigraph reject `1`; rdflib and sparqlxml-parse return **false** for `1`, which is wrong under
   both readings. `" true "` is rejected by Jena and RDF4J, read as true by rdflib and Oxigraph and
   as **false** by sparqlxml-parse. Unchanged in the SPARQL 1.2 drafts.
2. **Uppercase `TRUE` in queries (NSPF-7, known).** Keywords are case-insensitive, and 4.1.2 gives a
   boolean token the lexical value of the token, so `TRUE` literally is the ill-typed
   `"TRUE"^^xsd:boolean`. Jena, RDF4J, rdflib and Comunica give `"true"`; Oxigraph 0.5.14 rejects the
   query (user report oxigraph#1720, fixed on main; W3C test added by rdf-tests PR #333). The
   sentence is still in the SPARQL 1.2 draft.
3. **The deployed XML results schema has the wrong namespace (NSPF-26, known).** The live
   https://www.w3.org/2007/SPARQL/result.xsd (fetched 2026-12-11) still has target namespace
   `http://www.w3.org/2007/SPARQL/results#`; the W3C's own `output.srx` and every engine's output
   fail validation against it. Readers split on a document in the schema's namespace (Jena,
   rdflib reject; RDF4J, Oxigraph, sparqlxml-parse accept). Erratum since 2013; the repository
   copy was fixed (sparql-results-xml PR #58) but the deployed file was not (issue #9, open).

Also: RDF4J rejects the specification's own section 12 example (it declares `PREFIX :` twice, which
19.5 forbids; the other four engines accept it, NSPF-4); a literal with both `xml:lang` and
`datatype` (schema-valid) is read three different ways (NSPF-31); CSV writers disagree on numeric
literals (RDF4J writes canonical `1` for `"01"^^xsd:integer`, Jena writes `01`; NSPF-41, clarified in
the 1.2 draft); rdflib drops CSV/TSV rows whose only column is unbound (NSPF-43).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSPF-1 | Query 2.2 | printed matching subsets use `foaf:box`, data uses `foaf:mbox` | CONFIRMED-NARROW (typo) | none; fixed in 1.2 WD | n/a (typo) |
| NSPF-2 | Query 8.3.3 | MINUS query uses `PREFIX : <http://example/>`, data `http://example.com/` | CONFIRMED-NARROW (typo) | none; still in 1.2 WD | n/a (printed result unaffected) |
| NSPF-3 | Query 9.4 | `PREFIX rdfs: <...> .` trailing dot is a syntax error | CONFIRMED-NARROW (typo) | none; still in 1.2 WD | FOLLOWS-TEXT (all five engines reject the printed query) |
| NSPF-4 | Query 12 vs 19.5 | example declares `PREFIX :` twice, 19.5 forbids re-declaration | CONFIRMED-NARROW | rule itself questioned in w3c/sparql-query#220 (open) | DIVERGENT-CONSTRUCTED (RDF4J rejects the example; 4 accept) |
| NSPF-5 | Query 13.1 Ex. 2 | alice graph `alice@work.example` vs `...example.org` | CONFIRMED-NARROW (typo) | none; still in 1.2 WD | n/a (typo) |
| NSPF-6 | Query 10.1, 18.2.1, 19.8 n.13 | three different BIND restrictions | CONFIRMED-NARROW | W3C syntax tests BINDscope1-8; rdflib#2287, PR #3782 | UNIFORM-REPAIR (all five use the 18.2.1 in-scope reading; rdflib also misses the in-scope check) |
| NSPF-7 | Query 4.1.2 vs 19.8 n.1 | `TRUE` denotes `"TRUE"^^xsd:boolean` | KNOWN | rdf-tests PR #333, oxigraph#1720; text unchanged in 1.2 WD | WRONG-OR-DIVERGENT-REAL (Oxigraph 0.5.14 rejects; user report) |
| NSPF-8 | Query 19.2 | codepoint escapes before parsing | ALREADY AUDITED | NSQ-49 | n/a |
| NSPF-9 | Query 18.4 / 9 | blank node as path end | ALREADY AUDITED | NSQ-10 | n/a |
| NSPF-10 | Query 11.5 | "removing the bindings" vs printed row with ?g | REFUTED | table and 18.2.4.1 settle it | n/a |
| NSPF-11 | Query 13.2 | unobtainable FROM / FROM NAMED graph unspecified | CONFIRMED-NARROW | none | DIVERGENT-CONSTRUCTED (error / empty / FROM ignored) |
| NSPF-12 | Query 5.1.1, 19.6 | bnode label reuse across property paths | KNOWN | errata-query-17; 1.2 WD still says "basic graph patterns" | UNIFORM-REPAIR (all five accept) |
| NSPF-13 | Query 18 | NPS dom, EXISTS/MINUS, empty grouping, simplification | ALREADY AUDITED | SPARQLQUERY-4, -6, -8, -9 | n/a |
| NSPF-14 | Query 10.2.2 | trailing VALUES example "same results" | REFUTED | translator itself: not a defect | n/a |
| NSPF-15 | Federated 3.1 | SERVICE also matches "any other form": joined twice | CONFIRMED-NARROW | none; unchanged in 1.2 WD | UNIFORM-REPAIR (Jena, rdflib translate SERVICE once) |
| NSPF-16 | Federated 3.2.1 | printed algebra drops `{ ?s :p1 ?v1 }` and the Z joins | CONFIRMED-NARROW | none; unchanged in 1.2 WD | NO-EFFECT (Jena, rdflib keep the group) |
| NSPF-17 | Federated 2.2 | result table shows names, query selects ?person IRIs | CONFIRMED-NARROW | none; unchanged in 1.2 WD | n/a (example) |
| NSPF-18 | Federated 2.4, 4 | `foaf:mbox;`, missing VALUES, `title` header, no xsd prefix | KNOWN (b, c); (a), (d) new typos | errata-fq-1 (fixed in 1.2 by #20); #29 fixed the header | n/a (examples) |
| NSPF-19 | Federated 5 | conformance points to a non-existent grammar section and to 3.1 | CONFIRMED-NARROW | none; unchanged in 1.2 WD | n/a (editorial) |
| NSPF-20 | Federated (task scope) | boundedness etc. not in the Recommendation | REFUTED | not a specification claim | n/a |
| NSPF-21 | Federated 3.2 vs paper | paper's rule gives {µ∅} without SILENT | REFUTED | paper is not the specification | n/a |
| NSPF-22 | Federated 3.1 | SilentOp declared but never set from SILENT | CONFIRMED-NARROW | none; unchanged in 1.2 WD | n/a (editorial) |
| NSPF-23 | Federated 2.3, 3.2 | Ω0 "set" vs "sequence" vs "multiset" | REFUTED | the three coincide for one empty mapping | n/a |
| NSPF-24 | Federated 4 (informative) | SERVICE ?var sketches disagree, unbound/non-IRI not covered | CONFIRMED-NARROW | section says it is not official semantics | DIVERGENT-CONSTRUCTED (Jena/Oxigraph vs RDF4J vs rdflib) |
| NSPF-25 | paper Def. 2, Ex. 2 | conservative SB, PDF parenthesis loss | REFUTED | paper, not the specification | n/a |
| NSPF-26 | XML 2.1 vs 4 (schemas) | schema namespace 2007 vs prose 2005 | KNOWN | errata-results-xml-1; sparql-results-xml #9 (open), PR #58 | WRONG-OR-DIVERGENT-REAL (deployed schema rejects W3C's output.srx; readers split) |
| NSPF-27 | XML 2.2 vs schema | ASK head with `variable` forbidden by prose, allowed by schema | CONFIRMED-NARROW | none; 1.2 repo schema unchanged | NO-EFFECT (all five readers accept) |
| NSPF-28 | XML schema | undocumented `index` attribute on `result` | CONFIRMED-NARROW | none; still in 1.2 repo schema | NO-EFFECT (all five readers ignore it) |
| NSPF-29 | XML 2.3.2 vs schema | boolean "true or false" vs xsd:boolean (`1`, `0`, spaces) | CONFIRMED-NORMATIVE | none found; unchanged in 1.2 WD and repo schema | DIVERGENT-CONSTRUCTED (reject / false / true) |
| NSPF-30 | XML 4 | `xsi:schemaLocation` with one URI | KNOWN | errata-results-xml-2; fixed in 1.2 WD | n/a |
| NSPF-31 | XML 2.3.1, JSON 3.2.2 | RDF 1.0 literal kinds; `xml:lang` + `datatype` schema-valid | CONFIRMED-NARROW | none; 1.2 repo schema unchanged | DIVERGENT-CONSTRUCTED (error / lang wins / datatype wins) |
| NSPF-32 | XML 3.1 | data.n3 and output.srx differ | CONFIRMED-NARROW (example) | none | n/a (example) |
| NSPF-33 | XML 2.3.1 | binding order "no particular order" | REFUTED | translator: no conflict | n/a |
| NSPF-34 | JSON 3 | "head" value said to be an array | KNOWN | sparql-results-json #53, fixed in 1.2 WD | UNIFORM-REPAIR (no reader accepts an array head as vars) |
| NSPF-35 | JSON 3.1 | `"head" {` missing colon | KNOWN (typo) | fixed by sparql-results-json #53 | n/a (typo) |
| NSPF-36 | JSON 5 | example is not a serialization of output.srx | CONFIRMED-NARROW (example) | errata-json-results-2 is about the link only; unchanged in 1.2 WD | n/a (example) |
| NSPF-37 | JSON 2 vs 3.2 | "single key" vs "Other keys may be present" | REFUTED | "other keys" is about the top-level object | n/a (field: Virtuoso adds keys inside `results`; all readers accept) |
| NSPF-38 | JSON (tests) | `typed-literal` | KNOWN | errata-json-results-1 | UNIFORM-REPAIR (all five readers accept it) |
| NSPF-39 | JSON 4.1 | ASK head with `vars` not addressed | REFUTED | nothing forbids it; translator's symmetry choice | n/a (all five readers accept) |
| NSPF-40 | JSON | duplicate keys not addressed | CONFIRMED-NARROW | none | NO-EFFECT (all five take the last value) |
| NSPF-41 | CSV 3, 3.2 | numbers vs STR / lexical form | KNOWN | sparql-results-csv-tsv #46, PR #47; 1.2 WD says "lexical value" | DIVERGENT-CONSTRUCTED (RDF4J writes canonical form, Jena lexical) |
| NSPF-42 | CSV 3.1 | header names not said to be quoted | REFUTED | VARNAME has no character that needs quoting | n/a |
| NSPF-43 | CSV/TSV | zero variables; one-column row with unbound value | KNOWN (part) | sparql-results-csv-tsv #9 (open), oxigraph#406 | DIVERGENT-CONSTRUCTED (row counts differ; rdflib drops rows) |
| NSPF-44 | CSV 2 | final CRLF | REFUTED | RFC 4180 and section 2 "cope with" advice | n/a |
| NSPF-45 | TSV 4 | "single quoted" means non-long forms | REFUTED | contrast with "triple quoted" in the same sentence | n/a |
| NSPF-46 | TSV 4.2 | backslash and quote escapes not listed | KNOWN | sparql-results-csv-tsv #10 (open) | NO-EFFECT (all writers escape, all readers decode) |
| NSPF-47 | TSV 4.2 | IRIs with characters Turtle IRIREF excludes | REFUTED | such strings are not IRIs (RFC 3987); 1.2 WD adds MUST | n/a |
| NSPF-48 | TSV 4.2 | number abbreviation may change the datatype | CONFIRMED-NARROW | none; same SHOULD in 1.2 WD | NO-EFFECT (no writer abbreviates a mismatching form) |
| NSPF-49 | CSV/TSV 1.1, 3.3, 4.3 | inconsistent example tables and labels | CONFIRMED-NARROW (example) | related #45 (open) | n/a (example) |
| NSPF-50 | TSV 4.1 | `$` variables | REFUTED | text says `?`; no conflict | n/a |
| NSPF-51 | CSV/TSV refs | RFC 4180 cited as "RFC 3987" | CONFIRMED-NARROW (typo) | none; fixed in 1.2 WD | n/a (typo) |

## Details

Sources used throughout. SPARQL 1.1 Query https://www.w3.org/TR/sparql11-query/ (saved copy
`full/sparql-query-forms/src/query.txt`); Federated Query https://www.w3.org/TR/sparql11-federated-query/
(`full/sparql-federated/src/fq.txt`); XML results https://www.w3.org/TR/rdf-sparql-XMLres/, JSON
https://www.w3.org/TR/sparql11-results-json/, CSV/TSV https://www.w3.org/TR/sparql11-results-csv-tsv/
(`full/sparql-results/src/*.txt`); errata https://www.w3.org/2013/sparql-errata (fetched again
2026-12-11: revision 1.72 of 2023-02-09, same entries as the saved copy). SPARQL 1.2 drafts fetched
2026-12-11: https://www.w3.org/TR/sparql12-query/, .../sparql12-federated-query/,
.../sparql12-results-xml/, .../sparql12-results-json/, .../sparql12-results-csv-tsv/. Trackers: all
issues and PRs of github.com/w3c/sparql-results-json (57), sparql-results-xml (66),
sparql-results-csv-tsv (50), sparql-federated-query (33) and sparql-12 (212), downloaded with
`gh api` on 2026-12-11, plus the earlier audit's full downloads of w3c/sparql-query and
w3c-cg/sparql-dev; searched by keyword. Test suite: github.com/w3c/rdf-tests (main, copy of the
earlier audit). The saved copies and the live documents agree on every quoted passage.

All inputs are under `semweb_ext/newdefects/sparql-forms/`; raw outputs in `outputs/`; commands in
`COMMANDS.md`.

### NSPF-4: `PREFIX :` declared twice in the section 12 example

- Source observation: `sparql-query-forms.md`, Observation 4.
- Spec text: 19.5: "A prefix declared with the PREFIX keyword may not be re-declared in the same
  query." Section 12 example: "PREFIX : <http://people.example/> / PREFIX : <http://people.example/>".
- Review: both passages are as quoted, in 1.1 and in the 1.2 draft. 19.5 is normative; the example
  is not. The example is simply invalid under 19.5. The rule itself differs from Turtle, which
  allows re-declaration, and the WG has an open issue on it.
- Lean: `prefixNotRedeclaredOK` applied to `q12` gives `false` (ExamplesDatasets.lean:212): faithful.
- Prior knowledge: w3c/sparql-query#220 "Mis-alignment of prefix handling" (open) questions the
  rule (Turtle alignment, Update); it does not mention the example. No erratum.
- Minimal input: `cases/qf04a_prefix_twice_same.rq` (the spec example with its data),
  `cases/qf04b_prefix_twice_different.rq` (two different IRIs).
- Implementations (`outputs/q_*.txt`):

  | Tool | Same IRI twice (spec example) | Different IRIs |
  |---|---|---|
  | Jena 6.3.0 | accepted, 2 rows as printed | accepted, last wins |
  | RDF4J 5.3.2 | MalformedQueryException "Multiple prefix declarations" | rejected |
  | rdflib 7.6.0 | accepted, 2 rows | accepted, last wins |
  | Oxigraph 0.5.14 | accepted, 2 rows | accepted, last wins |
  | Comunica 5.5.1 | accepted, 2 rows | accepted, last wins |

- Field evidence: none beyond #220.
- Impact: DIVERGENT-CONSTRUCTED. RDF4J enforces 19.5 and so rejects the specification's own
  example; the other four ignore the rule. Users of RDF4J who copy prologues together hit it.

### NSPF-6: three statements of the BIND restriction

- Source observation: `sparql-query-forms.md`, Observation 6.
- Spec text: 10.1 "The variable introduced by the BIND clause must not have been used in the group
  graph pattern up to the point of use in BIND."; 18.2.1 "BIND (expr AS v) requires that the variable
  v is not in-scope from the preceeding elements in the group graph pattern in which it is used.";
  19.8 note 13 "The variable assigned in a BIND clause must not be already in-use within the
  immediately preceding TriplesBlock within a GroupGraphPattern." All three unchanged in the 1.2
  draft (note 13 is now note 12).
- Review: the three do differ. "Used" (10.1) covers a variable that occurs only in an earlier FILTER,
  MINUS right side or NOT EXISTS, which are not "in-scope" (18.2.1 table). Note 13 covers only the
  adjacent TriplesBlock. The W3C syntax tests settle part of it: syntax-BINDscope7 (variable bound
  in an earlier nested group, not a TriplesBlock) and BINDscope8 are negative tests, so the
  note-13 reading is too weak; 18.2.1 is the reading the tests use. No test covers the FILTER-only
  case, where 10.1 and 18.2.1 differ. Because 18.2.1 is the formal definition and the tests follow
  it, the intended reading is reasonably clear: CONFIRMED-NARROW rather than NORMATIVE (borderline).
- Lean: `Query.wf` uses 10.1, so the translation rejects queries every engine accepts; the
  observation itself is faithful.
- Prior knowledge: no issue on the three wordings. rdflib#2287 (open, 2023) reports that rdflib
  accepts BIND to an in-scope variable; PR #3782 (open, 2026-12-05) implements the 18.2.1 rule.
- Minimal input: `cases/qf06a..e`.
- Implementations:

  | Query | Jena | RDF4J | rdflib | Oxigraph | Comunica |
  |---|---|---|---|---|---|
  | a: `?z` only in earlier FILTER | accepted | accepted | accepted | accepted | accepted |
  | b: `?z` only in MINUS | accepted | accepted | accepted | accepted | accepted |
  | d: `?z` only in NOT EXISTS | accepted | accepted | accepted | accepted | accepted |
  | c: `?z` in-scope via OPTIONAL, not adjacent | rejected | rejected | accepted | rejected | rejected |
  | e: W3C BINDscope7 (negative) | rejected | rejected | accepted, 0 rows | rejected | rejected |

- Field evidence: rdflib#2287 https://github.com/RDFLib/rdflib/issues/2287.
- Impact: UNIFORM-REPAIR for the defect itself: all five engines take 18.2.1, none the literal 10.1.
  rdflib's acceptance of c and e is a missing check (it accepts even `BIND(1 AS ?x) BIND(2 AS ?x)`),
  not a consequence of the note-13 wording.

### NSPF-7: `TRUE` and the lexical value of a boolean token

- Source observation: `sparql-query-forms.md`, Observation 7.
- Spec text: 4.1.2 "Tokens matching the productions INTEGER, DECIMAL, DOUBLE and BooleanLiteral are
  equivalent to a typed literal with the lexical value of the token and the corresponding datatype";
  19.8 note 1 "Keywords are matched in a case-insensitive manner with the exception of the keyword
  'a'". Grammar `BooleanLiteral ::= 'true' | 'false'` (quoted strings are keywords).
- Review: the literal reading gives `"TRUE"^^xsd:boolean`, which is not in the xsd:boolean lexical
  space. Nothing else in the text maps the token to lower case. A real gap; the community has
  recognised it as such by adding a test.
- Lean: the translation keeps the token text (checked); faithful to the literal reading.
- Prior knowledge: w3c/rdf-tests PR #333 (merged 2026-05-21) adds
  `sparql12/expression/case-insensitive-booleans` (status Proposed), expecting `"true"` and `"false"`;
  its description says the test must ensure they "are not returned as ill-typed literal (e.g.
  "TRUE"^^xsd:boolean)". oxigraph#1720 (open, 2026-05-16) "boolean keywords are case-sensitive",
  fixed on main by #1721. The 1.2 draft still has the 4.1.2 sentence (line "A token matching one of
  the productions ... BooleanLiteral is equivalent to a literal with the lexical value of the token").
- Minimal input: `cases/qf07a..d`.
- Implementations: Jena, RDF4J, rdflib, Comunica: `(TRUE AS ?b)` is `"true"^^xsd:boolean`,
  `STR(TRUE)` is `"true"`, `?s :q TRUE` matches data `true`. Oxigraph 0.5.14: SyntaxError on all four
  queries.
- Field evidence: https://github.com/oxigraph/oxigraph/issues/1720,
  https://github.com/w3c/rdf-tests/pull/333.
- Impact: WRONG-OR-DIVERGENT-REAL. Four engines repair the text the same way; the released Oxigraph
  rejects valid queries (user report). The specification text still needs the fix.

### NSPF-11: FROM / FROM NAMED graph that cannot be obtained

- Source observation: `sparql-query-forms.md`, Observation 11.
- Spec text: 13.2 "they indicate that the dataset should include graphs that are obtained from
  representations of the resources identified by the given IRIs ... A query service may refuse a
  query request if the dataset description is not acceptable to the service."
- Review: what happens when retrieval fails is not stated; refusal is allowed, the rest is left to
  implementations, and many treat FROM as a selection of graphs from their store rather than as
  retrieval. Deliberate latitude, so CONFIRMED-NARROW.
- Minimal input: `cases/qf11a_from_missing.rq`, `cases/qf11b_fromnamed_missing.rq` (graph
  `file:///nonexistent-dir-xyz/none.ttl`, store holds one triple).
- Implementations: Jena command line `sparql --query` (retrieves FROM): RiotNotFoundException. Jena
  with a given dataset, RDF4J, Oxigraph, Comunica: 0 rows (empty default graph). rdflib `Graph.query`:
  FROM ignored, 1 row from the store (contrary to "used in place of any dataset"); FROM NAMED: error
  "requiring a dataset". rdflib `Dataset.query`: "Could not load file:///...".
  (`outputs/q_*.txt`, `q11_jena_cli.txt`, `q11_rdflib_dataset.txt`).
- Field evidence: none searched beyond the trackers (no issue found).
- Impact: DIVERGENT-CONSTRUCTED: the same query errs, returns nothing, or returns the store's data.

### NSPF-12: blank node labels across property paths (errata-query-17)

- Source observation: `sparql-query-forms.md`, Observation 12. KNOWN: errata-query-17. The 1.2 draft
  still says "two separate basic graph patterns".
- Minimal input: `cases3/qf12_bnode_label_path.rq` `{ _:a :p+ ?x . _:a :q ?y }`.
- Implementations: all five accept and return the joined row (`outputs/q12_all.txt`).
- Impact: UNIFORM-REPAIR (engines follow the erratum).

### NSPF-10: section 11.5 wording

- Source observation: `sparql-query-forms.md`, Observation 10. Text: "the bindings for the :y group is
  not included in the results as the evaluation of Avg(...) ... is an error, removing the bindings
  from the solution." Read with the printed table (row `:y` with ?g bound, ?avg and ?c empty) the
  "bindings" are those of the aggregates. REFUTED.

### NSPF-15, NSPF-16: SERVICE in the translation algorithm and the 3.2.1 example

- Source observation: `sparql-federated.md`, Observations 1 and 2.
- Spec text: 3.1 "If E is any other form / Let A := Transform(E) / G := Join(G, A) / End / If E is of
  the form SERVICE [SILENT] IRI {P} / Let G := Join(G, Service(IRI, Transform(P), SilentOp))"; 3.2.1
  "... WHERE { { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2 ?v2 } { ?s :p3 ?v2 } } Join( Service( <srvc>,
  BGP( ?s :p2 ?v2 ), false ), BGP( ?s :p3 ?v2 ) )". Identical in the 1.2 draft.
- Review: Obs 1 is a pseudo-code ordering slip; "any other form" is meant to exclude the cases
  listed, including SERVICE. Obs 2 is a wrong example (the first group is lost). Both
  CONFIRMED-NARROW. `doc321_differs_from_translation` exhibits a dataset where the printed algebra
  and the algorithm differ: faithful.
- Implementations: `jena qparse --print=op` and rdflib `prepareQuery` on `cases_fed/fq01_321.rq`
  give `(join (join (bgp ?s :p1 ?v1) (service :srvc ...)) (bgp ?s :p3 ?v2))`: SERVICE once, the
  `:p1` group kept (`outputs/fq01_algebra.txt`).
- Impact: NSPF-15 UNIFORM-REPAIR; NSPF-16 NO-EFFECT (engines follow the algorithm, not the example).

### NSPF-17, NSPF-18, NSPF-19, NSPF-22: Federated editorial

- NSPF-17 (Obs 3): the 2.2 table shows `"Alice"` etc. under `person` while `?person` binds IRIs;
  unchanged in 1.2. CONFIRMED-NARROW.
- NSPF-18 (Obs 4): (a) `foaf:mbox;     "alan@example.org"` still in 1.2; (b) errata-fq-1, fixed in
  1.2 (sparql-federated-query PR #20, listed in the 1.2 change log); (c) the `title` header was fixed
  by PR #29 ("Correct table name to match SPARQL query"); the missing `xsd:` prefix and the absent
  `projects1` data remain. Verdict KNOWN for (b) and (c), typos for the rest.
- NSPF-19 (Obs 5): section 5 refers to "section 4 SPARQL 1.1 Federated Query Grammar" (section 4 is
  "SERVICE Variables (Informative)") and to 3.1 for results; still so in 1.2 ("See section 4 SPARQL
  Federated Query Grammar ..."). CONFIRMED-NARROW.
- NSPF-22 (Obs 8): "Let SilentOp := boolean, indicating SERVICE error behavior." is never assigned
  from the SILENT keyword; the 3.2.1 SILENT example shows the intended value. CONFIRMED-NARROW.

### NSPF-20, NSPF-21, NSPF-23, NSPF-25: refuted (Federated)

- NSPF-20 (Obs 6): the boundedness notions come from the Buil-Aranda et al. paper, not the
  Recommendation; the observation is about the translation task, not a specification defect.
- NSPF-21 (Obs 7): a difference between the paper and the Recommendation is not a defect of the
  Recommendation.
- NSPF-23 (Obs 9): a set, a sequence and a multiset containing exactly one empty solution mapping are
  the same thing for every algebra operator; no observable consequence.
- NSPF-25 (Obs 11): the translator states these are not defects (paper, conservative definitions;
  PDF extraction artefact).

### NSPF-24: SERVICE with a variable (informative section 4)

- Source observation: `sparql-federated.md`, Observation 10.
- Spec text: section 4 "In the this section we do not present official evaluation semantics for the
  SPARQL pattern SERVICE VAR."
- Review: the section is informative and disclaims semantics, so the gap is deliberate.
  CONFIRMED-NARROW.
- Minimal input: `cases/fq10a_service_unbound.rq`, `fq10b_service_unbound_silent.rq`,
  `fq10c_service_literal_silent.rq`.
- Implementations: unbound, no SILENT: Jena "Service URI not bound", Oxigraph "variable encoding the
  service name is unbound", RDF4J "SERVICE variables must be bound", rdflib 0 rows without error.
  Unbound with SILENT: Jena and Oxigraph one empty row (Ω0), RDF4J the same error, rdflib 0 rows.
  Bound to a literal with SILENT: Jena, RDF4J, Oxigraph one row with only ?svc; rdflib 0 rows.
  Comunica (rdfjs-lite build): no SERVICE actor, error on all three.
- Impact: DIVERGENT-CONSTRUCTED (three behaviours on the same query).

### NSPF-26: XML results schema namespace

- Source observation: `sparql-results.md`, Observation 1.
- Spec text: XML 2.1 `<sparql xmlns="http://www.w3.org/2005/sparql-results#">`; section 4 "There are
  normative XML schemas provided"; live https://www.w3.org/2007/SPARQL/result.xsd (fetched
  2026-12-11): `targetNamespace="http://www.w3.org/2007/SPARQL/results#"`.
- Review: real, normative, and long known.
- Lean: `output_invalid_in_schemaTargetNs`: faithful.
- Prior knowledge: errata-results-xml-1 "Incorrect XML namespaces" (2013). sparql-results-xml #9
  "Deployed schema files need updating" (open); PR #58 fixed `result.xsd` in the repository; the 1.2
  repository RNC uses the 2005 namespace. The deployed file is still wrong.
- Minimal input: `results/x01_ns2007.srx`, `results/live_result.xsd`, `results/schema_ns2007/`.
- Implementations: JDK XML Schema validator against the live schema: W3C `output.srx` and
  `output2.srx` INVALID ("Cannot find the declaration of element 'sparql'"); the same documents with
  the 2007 namespace VALID (`outputs/xsd_validation.txt`). Readers on a 2007-namespace document:
  Jena error "Unexpected tag", rdflib "No RDF result-bindings or boolean answer found"; RDF4J,
  Oxigraph, sparqlxml-parse read it normally (they ignore the namespace).
- Impact: WRONG-OR-DIVERGENT-REAL: validation of any real result document against the published
  normative schema fails, the W3C's own example included.

### NSPF-27, NSPF-28: schema looser than prose (head variables in ASK, `index`)

- Source observation: `sparql-results.md`, Observations 2 and 3.
- Spec text: 2.2 "For a boolean query result, no elements are required inside head and variable must
  not be present."; schema `head = element res:head { varName*, link* }`; `result = element res:result
  { indexAttr?, binding* }`, `index` mentioned nowhere in the prose. Unchanged in the 1.2 repository
  schema (`spec/result.rnc`, fetched via the GitHub API).
- Review: a schema is not claimed to capture every prose constraint; the prose rule is explicit, so
  the intended reading is clear. `index` is an undocumented schema feature. Both CONFIRMED-NARROW.
- Implementations: `results/x02_ask_head_variable.srx` read as `true` by all five readers;
  `results/x03_index_attr.srx` read normally by all five (attribute ignored).
- Impact: NO-EFFECT for both.

### NSPF-29: XML boolean lexical space

- Source observation: `sparql-results.md`, Observation 4.
- Spec text: 2.3.2 "A boolean result is written as the element content of a boolean child-element of
  the sparql element directly after a head, containing either true or false"; schema (normative,
  section 4) `boolean = element res:boolean { xsd:boolean }`. Same in the 1.2 draft and the 1.2
  repository schema.
- Review: both texts are normative and they differ: a document with `<boolean>1</boolean>` is valid
  against the normative schema and violates the prose. Unlike NSPF-27 the prose is not an explicit
  prohibition ("containing either true or false") and the schema states a type, so a writer can
  reasonably take either reading. Readers then give different answers. CONFIRMED-NORMATIVE.
- Lean: `parseXsBoolean` accepts the schema's space (trims, accepts 1/0): the translator chose the
  schema reading; the observation is faithful.
- Prior knowledge: none in errata, sparql-results-xml issues, or rdf-tests.
- Minimal input: `results/x04a_boolean_1.srx`, `x04b_boolean_ws.srx` (`" true "`),
  `x04c_boolean_0.srx`; schema-validity checked in `outputs/xsd_validation.txt` (VALID).
- Implementations (`outputs/res_read_*.txt`):

  | Tool | `1` | `" true "` | `0` |
  |---|---|---|---|
  | Jena 6.3.0 | error | error | error |
  | RDF4J 5.3.2 | error | error | error |
  | rdflib 7.6.0 | **false** | true | false |
  | Oxigraph 0.5.14 | error | true | error |
  | sparqlxml-parse 3.3.0 | **false** | **false** | false |

- Field evidence: none found; no engine tested writes `1`.
- Impact: DIVERGENT-CONSTRUCTED. Two readers turn a schema-valid `true` into `false`.

### NSPF-31: literal kinds under RDF 1.1; `xml:lang` together with `datatype`

- Source observation: `sparql-results.md`, Observation 6.
- Spec text: XML 2.3.1 lists "RDF Literal S", "RDF Literal S with language L", "RDF Typed Literal S
  with datatype URI D"; schema `literal = element res:literal { datatypeAttr?, xmlLang?, text }`.
- Review: RDF 1.0 terminology; under RDF 1.1 `<literal>S</literal>` and
  `<literal datatype="xsd:string">S</literal>` denote the same term, so the translator's separate
  `plain` kind is a modelling choice. The real gap is that the schema admits both attributes and the
  prose gives such an element no meaning. Under RDF 1.1 a language-tagged literal has datatype
  `rdf:langString`, so a correct writer never produces this; CONFIRMED-NARROW.
- Minimal input: `results/x06_lang_and_datatype.srx` (`xml:lang="en"` and `datatype=xsd:string`;
  schema-valid).
- Implementations: Jena error "Datatype is not rdf:langString but a language was given"; Oxigraph
  error; RDF4J and sparqlxml-parse `"a"@en`; rdflib `"a"^^xsd:string`.
- Impact: DIVERGENT-CONSTRUCTED.

### NSPF-34, NSPF-35: JSON "head" is an object

- Source observation: `sparql-results.md`, Observations 9 and 10. KNOWN: sparql-results-json #53
  "Describe the SELECT head member as an object and fix its diagram" (closed), which also supplies the
  missing colon; the 1.2 draft now says "The value of the "head" member is an object containing a
  "vars" array".
- Implementations (`results/j09_head_array.srj`): Jena, RDF4J, rdflib, Oxigraph reject an array head;
  sparqljson-parse ignores `head` and reads the bindings. UNIFORM-REPAIR (nobody implements the
  literal sentence).

### NSPF-37: keys in the `results` object

- Source observation: `sparql-results.md`, Observation 12.
- Spec text: JSON 2 "Other keys, with different names, may be present in the JSON Results Object
  but are not defined by this specification."; 3.2 "The value of the "results" member is an object
  with a single key, "bindings"."
- Review: "JSON Results Object" is the top-level object, so the two sentences do not conflict:
  REFUTED. Practice ignores 3.2, though.
- Field evidence: DBpedia (Virtuoso/08.03.3334) answers `SELECT ?x WHERE { VALUES ?x { 1 } }` with
  `"results": { "distinct": false, "ordered": true, "bindings": [...] }`
  (`outputs/field_dbpedia_virtuoso_json.txt`); all five readers accept such a document
  (`results/j12_results_extra_keys.srj`).

### NSPF-38: `typed-literal`

- Source observation: `sparql-results.md`, Observation 13. KNOWN: errata-json-results-1 (applies to
  the tests). All five readers accept `"type": "typed-literal"` as a typed literal
  (`results/j13_typed_literal.srj`). UNIFORM-REPAIR (tolerated everywhere).

### NSPF-39, NSPF-40: ASK head with vars, duplicate keys

- NSPF-39 (Obs 14): nothing in JSON 4.1 forbids `vars` in an ASK head; the translator's rejection is
  a design choice for symmetry with XML. REFUTED. All five readers accept
  `results/j14_ask_with_vars.srj`.
- NSPF-40 (Obs 15): duplicate JSON member names are not addressed (RFC 4627 says names SHOULD be
  unique). CONFIRMED-NARROW. All five readers take the last value (`"second"`) on
  `results/j15_duplicate_value_key.srj`, whereas the translation takes the first: NO-EFFECT among
  implementations.

### NSPF-41: CSV numbers versus lexical form

- Source observation: `sparql-results.md`, Observation 16.
- Spec text: CSV 3 "Values in the results are strings, for URIs, literals and blank nodes, together
  with numbers when the literals are of numeric XSD datatype."; 3.2 "The entry in each field is the
  string corresponding to the RDF term value. (c.f. SPARQL STR())".
- Review: "term value" and "numbers" suggest the value, STR the lexical form. KNOWN: the CSV/TSV
  editors discussed it in sparql-results-csv-tsv #46 and merged PR #47; the 1.2 draft says "Literals
  are represented by their lexical value alone".
- Minimal input: `writers/terms.ttl`, `writers/terms.rq`, `writers/terms_str.rq`.
- Implementations (`outputs/w_*_terms.csv`, `w_*_terms_str.*`): Jena writes the lexical form
  (`01`, `1.50`, `1e0`, `+5`). RDF4J keeps the lexical form in its store (`STR` gives `"01"`) but its
  CSV and TSV writers write the canonical form (`1`, `1.5`, `1.0E0`, `5`). rdflib and Oxigraph
  already normalise literals when loading Turtle (`STR` gives `"1"` for `"01"`), so their CSV equals
  their STR.
- Impact: DIVERGENT-CONSTRUCTED: Jena and RDF4J write different CSV for the same stored term.

### NSPF-43: zero variables and single-column rows in CSV/TSV

- Source observation: `sparql-results.md`, Observation 18.
- Review: a zero-column result (`SELECT * {}`) and a one-column row with an unbound value both
  serialise as empty lines, which RFC 4180 and the IANA TSV grammar do not describe. KNOWN for TSV:
  sparql-results-csv-tsv #9 "TSV: Document the case of zero columns" (open), raised from
  oxigraph#406.
- Implementations, writers: Jena, RDF4J, Oxigraph write `\n\n` (TSV) / `\r\n\r\n` (CSV) for
  `SELECT * {}` and `?x\n\n` / `x\r\n\r\n` for `SELECT ?x {}`; rdflib CSV writes `""` for the unbound
  field. Readers (`results2/`, `outputs/res2_read_all.txt`): TSV zero columns: Jena 0 rows, RDF4J 1,
  Oxigraph 1, rdflib parse error. TSV `?x` + empty line: Jena, RDF4J, Oxigraph 1 row, rdflib 0 rows.
  CSV `x` + empty line: Jena 1 row with `""`, RDF4J 1 row unbound, rdflib 0 rows (Oxigraph does not
  read CSV).
- Impact: DIVERGENT-CONSTRUCTED; rdflib silently drops the row of an all-unbound one-column result.

### NSPF-46, NSPF-48: TSV escapes and number abbreviation

- NSPF-46 (Obs 21): section 4 already requires "the single quoted literal forms, together with any
  necessary escapes such as \t, \n and \r", and Turtle's single-quoted forms need `\"` and `\\`.
  KNOWN: sparql-results-csv-tsv #10 asks for it to be stated (open). Jena, RDF4J, Oxigraph write
  `"back\\slash quote\" tab\t end"`; Jena, RDF4J, rdflib, Oxigraph read `results2/t21_escapes.tsv`
  back correctly. NO-EFFECT.
- NSPF-48 (Obs 23): "The abbreviated forms for numbers ... should be used" without saying that
  `"1"^^xsd:double` must not become `1`. CONFIRMED-NARROW. Jena writes `"1"^^xsd:double` and
  `"1.0"^^xsd:double` in full and abbreviates only matching forms (`01`, `1.50`, `1e0`); Oxigraph
  writes doubles in full; RDF4J writes canonical `1.0E0`. No writer produces a datatype change:
  NO-EFFECT. Side note: RDF4J's TSV writes `"01"^^xsd:integer` as `1`, a different RDF term (see
  NSPF-41).

### Refuted CSV/TSV observations

- NSPF-42 (Obs 17): VARNAME cannot contain `"`, `,`, CR or LF, so a header name never needs quoting.
- NSPF-44 (Obs 19): section 2 already advises readers "to cope with both CRLF and LF ... and not rely
  on conformance", and RFC 4180 makes the last line break optional; no conflict.
- NSPF-45 (Obs 20): "single quoted literal forms" stands against "triple quoted forms" in the same
  paragraph; 4.2 lists both `"..."` and `'...'`.
- NSPF-47 (Obs 22): the characters Turtle's IRIREF excludes are not allowed in IRIs (RFC 3987), and
  RDF terms are IRIs; the 1.2 draft adds "They MUST conform to the IRI rule".
- NSPF-50 (Obs 25): 4.1 says variables are written with `?`; a `$` header is simply not the format.

### Typos and example slips (one line each)

- NSPF-1: 2.2 `foaf:box` in the printed subsets; fixed in the 1.2 draft (now `foaf:mbox`).
- NSPF-2: 8.3.3 `PREFIX : <http://example/>`; still in the 1.2 draft; printed result unaffected.
- NSPF-3: 9.4 trailing `.` after a PREFIX declaration; still in the 1.2 draft. All five engines
  reject the printed query (`outputs/q03_all.txt`).
- NSPF-5: 13.1 Example 2 `<mailto:alice@work.example>`; still in the 1.2 draft.
- NSPF-32: XML 3.1 `data.n3` vs `output.srx` (`<em>Alice</em>` vs `<b>alice</b>`, `age` only for Bob);
  informative files.
- NSPF-35: JSON 3.1 missing colon; fixed (sparql-results-json #53).
- NSPF-36: JSON 5 example lacks Bob's `age` from `output.srx`; still so in the 1.2 draft.
- NSPF-49: CSV/TSV example tables inconsistent (quoted literal column, `b0` vs `blank0`); related
  sparql-results-csv-tsv #45 (open).
- NSPF-51: CSV/TSV references give RFC 4180 as "Internet RFC 3987"; absent from the 1.2 draft.
- NSPF-8, NSPF-9, NSPF-13: already audited (NSQ-49; NSQ-10; SPARQLQUERY-4, -6, -8, -9). NSPF-14: the
  translator found no defect; agreed, REFUTED.

## Tools and versions

| Tool | Version | Used for |
|---|---|---|
| Apache Jena (ARQ, RIOT) | 6.3.0, OpenJDK 21.0.11 | queries, result readers and writers, `sparql`, `qparse` |
| Eclipse RDF4J | 5.3.2 (MemoryStore) | queries, result readers and writers |
| rdflib | 7.6.0, Python 3.12 | queries, result readers, CSV writer (no TSV writer) |
| pyoxigraph | 0.5.14 | queries, result readers (no CSV reader, by design) and writers |
| Comunica | @comunica/query-sparql-rdfjs-lite 5.5.1, Node 22.24.0 | queries |
| sparqljson-parse, sparqlxml-parse | 3.3.0 each | JSON/XML result readers of the Comunica family |
| JDK XML Schema validator | OpenJDK 21.0.11 | validation against the live result.xsd |
| DBpedia endpoint | Virtuoso/08.03.3334 | one read-only field query |

## Not done

- Virtuoso, Blazegraph and QLever are not installed; only DBpedia's public Virtuoso was queried once
  (NSPF-37). No other endpoint output was checked for NSPF-29 (`1` in XML booleans) or NSPF-31.
- SERVICE evaluation against a live remote endpoint (NSPF-15, NSPF-24 with a bound IRI) was not run;
  only translation and unbound/non-IRI cases.
- Comunica's own CSV/TSV/XML/JSON serialisers were not tested (the installed build is the
  rdfjs-lite bundle); its JSON/XML parsers were tested through sparqljson-parse/sparqlxml-parse.
- The RELAX NG schemas (`result.rnc`, `result.rng`) were not validated with a RELAX NG engine; only
  the XSD with the JDK validator.
- No search of mailing-list archives beyond what the errata page and the GitHub trackers cite.
