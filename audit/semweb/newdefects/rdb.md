# R2RML and Direct Mapping (RDB2RDF): audit of translation observations

Auditor: Claude Sonnet 5.5, 10 Dec 2026. Group `rdb`, id prefix NRDB. Sources: coverage files
`audit/semweb/coverage/r2rml.md` (O1-O13) and `direct-mapping.md` (observations 1-17); saved texts
under `semweb-audit-scratch/full/{r2rml,direct-mapping}/src/`. Experiments: `semweb_ext/newdefects/rdb/`.

## Summary

30 observations (13 R2RML: NRDB-O1..O13; 17 Direct Mapping: NRDB-DM1..DM17).

Verdicts: CONFIRMED-NORMATIVE 2 (O2, O11); CONFIRMED-NARROW 22; ALREADY AUDITED 4 (DM3, DM4, DM14, DM16);
REFUTED 2 (O8, O10); KNOWN 0 (the errata page lists nothing for either document; the W3C
RDB2RDF working group is closed).

Impact classes (only for the 8 items where a behavioural difference is conceivable, all others are pure typos
or informative-text slips): DIVERGENT-CONSTRUCTED 2 (O9, O11); UNIFORM-REPAIR 2 (O1, O2); FOLLOWS-TEXT 2 (O8, DM15);
NOT-TESTED 1 (O13). WRONG-OR-DIVERGENT-REAL: none found.

What matters most:
1. **O11 (all graph maps give NULL)**: the final R2RML text silently drops the triple (section 11.1 target set is empty), although section 9 says
   every triple "is placed into one or more graphs", and the 2010 and 2011 working drafts said it goes to the default graph.
   Tools disagree on a 2-row table: RMLMapper puts the row into the default graph, morph-kgc and Ontop drop it.
2. **O2 (referencing object map without join condition)**: the literal parent-row rule gives an empty row; every tool
   tested repairs it the same way (parent row = child row). Ontop 5.5.0 additionally fails with an internal error
   when child and parent subject maps use the same column.
3. **DM15** is stronger than the translator thought: the informative prose in section 2.1 of the Direct Mapping says the reference predicate is built from
   "the foreign key column names, the referenced table, and the referenced column names", but the normative definition in section 3 (and every example) uses
   only the table and the foreign key columns. r2rml-kit follows section 3, so two foreign keys on the same columns to different tables share one predicate.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NRDB-O1 | R2RML 11.1 | Class-triple step says `rr:defaultgraph` (lower case g), elsewhere `rr:defaultGraph` | CONFIRMED-NARROW | none found (errata empty) | UNIFORM-REPAIR |
| NRDB-O2 | R2RML 8, 11.1 | No join condition: joint query has n columns, parent_row = "all but first n columns" is empty | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR (Ontop crash in one variant) |
| NRDB-O3 | R2RML 8 | Child query is of "the term map containing" the referencing object map (it is not a term map) | CONFIRMED-NARROW (wording) | none | none conceivable |
| NRDB-O4 | R2RML 8 example | `ex:column "LOC"` instead of `rr:column` | CONFIRMED-NARROW (informative example typo) | none | none |
| NRDB-O5 | R2RML 6.2 example | Template `.../employee/{EMPNO}` but output `.../emp/7369` | CONFIRMED-NARROW (example typo) | none | none |
| NRDB-O6 | R2RML App. B.1 | Disjointness lists `rr:SQLQuery`, which is not in the vocabulary (`rr:R2RMLView`) | CONFIRMED-NARROW (Appendix B is informative) | rr:SQLQuery was in the 2011-03-24 draft | none conceivable |
| NRDB-O7 | R2RML 7.4 | "column-based term map" for the defined "column-valued term map" | CONFIRMED-NARROW (wording) | none | none |
| NRDB-O8 | R2RML 11.2 | Blank node "unique to the natural lexical form" is shared across tables with equal values | REFUTED | W3C test R2RMLTC0012a; WG wiki example | FOLLOWS-TEXT (4 of 4 tools) |
| NRDB-O9 | R2RML 4.3, 10.2, 11.2 | INTERVAL, collection types: "undefined" cast to string, but outcomes are only empty / term / data error | CONFIRMED-NARROW (deliberate gap; binary part of the claim wrong) | none | DIVERGENT-CONSTRUCTED |
| NRDB-O10 | R2RML 11.1 | "Add triples" has no case for a data error | REFUTED (4.3 covers it) | n/a | n/a |
| NRDB-O11 | R2RML 9 vs 11.1 | All graph maps NULL: triple goes nowhere, but 9 says every triple is in one or more graphs | CONFIRMED-NORMATIVE | 2010 and 2011 drafts said default graph | DIVERGENT-CONSTRUCTED |
| NRDB-O12 | R2RML App. B.2 | rr:predicate/rr:object "1..inf" without "!", empty cells for four properties | CONFIRMED-NARROW (Appendix B informative; table says extra constraints may apply) | none | none conceivable |
| NRDB-O13 | R2RML 11.2, 10.2 | No natural datatype for character strings, so any `rr:datatype` (even xsd:string) is an "override" | CONFIRMED-NARROW | none | NOT-TESTED (identical in RDF 1.1) |
| NRDB-DM1 | DM App. A [6] | ForeignKey embeds a whole Table (cyclic in the 2.2 example) | CONFIRMED-NARROW (informative) | none | none |
| NRDB-DM2 | DM App. A [18] | `unary` applied to a column name | CONFIRMED-NARROW (informative) | none | none |
| NRDB-DM3 | DM App. A [21] | `table` is not a function for equal rows in two tables | ALREADY AUDITED (RDFMODEL-1) | rdf-model.md | n/a |
| NRDB-DM4 | DM App. A [44] | A.4 drops literal and reference triples | ALREADY AUDITED (RDFMODEL-2) | rdf-model.md | n/a |
| NRDB-DM5 | DM App. A [40] | Ref-column IRI string differs from section 3 (`ref-` vs `#ref-`), stray quote | CONFIRMED-NARROW (informative, stale) | covered by RDFMODEL-2 family | none |
| NRDB-DM6 | DM App. B.2.2 | Variable V is both occurrence number and literal | CONFIRMED-NARROW (informative, typo; lines 1852-1853 checked) | none | none |
| NRDB-DM7 | DM App. B.1.1 | PK columns forced into column order (`p1 < ... < pn`) | CONFIRMED-NARROW (informative) | none | none |
| NRDB-DM8 | DM App. B | Built-ins ignore the column datatype | CONFIRMED-NARROW (editorial) | none | none |
| NRDB-DM9 | DM App. A [23] | `=` in dereference vs "SQL =" in prose | CONFIRMED-NARROW (editorial) | none | none |
| NRDB-DM10 | DM App. A.4 | Numbering and leaked markup | CONFIRMED-NARROW (editorial) | none | none |
| NRDB-DM11 | DM 2.2 | `<People#ID=8>` printed for `<People/ID=8>` (line 395 checked) | CONFIRMED-NARROW (example typo) | errata empty | none |
| NRDB-DM12 | DM 2.4 | `"7"` plain literal for INT column (line 452 checked) | CONFIRMED-NARROW (example typo) | errata empty | none |
| NRDB-DM13 | DM 2.5 | `_:c <Projects#lead> <People/ID=8>` and no `ref-lead` (line 560 checked) | CONFIRMED-NARROW (example typo) | errata empty | none |
| NRDB-DM14 | DM 2.5 | `.` instead of `;` in row IRI (lines 573-580 checked) | ALREADY AUDITED (listed editorial) | rdf-model.md | n/a |
| NRDB-DM15 | DM 3 vs 2.1 prose | Reference predicate ignores referenced table; prose says it includes it | CONFIRMED-NARROW (see details) | none | FOLLOWS-TEXT (r2rml-kit only) |
| NRDB-DM16 | DM 3 | Table named `..` gives dot-segment row IRI | ALREADY AUDITED (dot segments) | rdf-model.md | n/a |
| NRDB-DM17 | DM 3 | Two phrases for one R2RML function | CONFIRMED-NARROW (editorial) | none | none |

## Details

### NRDB-O2: referencing object map without join condition
- Source observation: coverage `r2rml.md`, O2.
- Spec text: "If the referencing object map has no join condition: SELECT * FROM ({child-query}) AS tmp" (section 8, https://www.w3.org/TR/r2rml/#dfn-joint-sql-query) and
  "Let parent_row be the logical table row derived by taking all but the first n columns of row" and "Let object be the generated RDF term that results from applying psm to parent_row" (section 11.1).
  Also section 8: "If the child query and parent query of a referencing object map are not identical, then the referencing object map MUST have at least one join condition."
- Review: no other sentence resolves it. The MUST sentence shows that the no-join case means child query = parent query, so the intended parent row is the child row; the section 8 example ("four triples") needs that reading.
  Literally the row has n columns, parent_row has zero columns, and psm (for example a template over EMPNO) refers to a column that is not in the row. A careful reader would repair it, so the practical risk is small, but the algorithm as written is not executable for this case. I kept CONFIRMED-NORMATIVE because the normative algorithm contradicts the normative joint-query definition and the spec's own example.
  Against: the intended reading is obvious (weaker verdict CONFIRMED-NARROW would also be defensible).
- Lean: `example_8_no_join_literal` and `Reading.intended` express it faithfully (a modelling switch for the parent row), and the literal reading is the one the text gives.
- Prior knowledge: errata page empty (https://www.w3.org/2001/sw/rdb2rdf/errata.html). The RML community notes the same-source, no-join case is unclear
  (https://github.com/kg-construct/rml-core/issues/259, issue about the referencing object map definition; the KGC workshop challenges page, https://kg-construct.github.io/workshop/2021/challenges.html). I did not find an R2RML-specific report.
- Minimal input: `o2.ttl` (both maps on EMP, different subject templates, no join condition), control `o2_withjoin.ttl`, variant `o2_namesubj.ttl` (parent subject uses ENAME), data `data.sql`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| morph-kgc | 2.10.0 (SQLite) | child row used: `emp/1 ex:desc empdesc/1`, same for 2 |
| RMLMapper | 8.1.0 (H2) | same |
| r2rml-kit | 0.1-SNAPSHOT (HSQLDB) | same |
| Ontop | 5.5.0 (H2) | `o2_namesubj.ttl`: same triples (4 total). `o2.ttl` (both subject templates use EMPNO): fails with `IllegalArgumentException: Multiple entries with same key: EMPNO=TMP_EMPNO and EMPNO=TMP_EMPNO` (`out_ontop_o2.log`). With an explicit join condition (`o2_withjoin.ttl`) it works. |

- Field evidence: none found about this case. The Ontop failure is an implementation bug in the self-reference-without-join case; I did not search the Ontop issue tracker successfully (one web search returned only unrelated Guava errors) and posted nothing.
- Impact class: UNIFORM-REPAIR. Affects mapping authors who reference a map on the same table without a join condition.

### NRDB-O11: all graph maps yield NULL
- Source observation: coverage `r2rml.md`, O11.
- Spec text: "Each triple generated from an R2RML mapping is placed into one or more graphs of the output dataset." (section 9) versus section 11.1: "Target graphs: If sgm is empty: rr:defaultgraph; otherwise: subject_graphs", where subject_graphs is "the set of generated RDF terms that result from applying each term map in sgm to row", and a term map yields empty for NULL.
- Review: when sgm is non-empty and every graph map returns empty, the target set is empty, and "Add triples" adds the triple nowhere. That contradicts the section 9 sentence. Both are normative text. No sentence says which wins. The draft history shows the earlier intent: the 2010-10-28 working draft says "If for a row, value in the specified column is NULL, then the triples generated from that row go to an unnamed graph" (https://www.w3.org/TR/2010/WD-r2rml-20101028/) and the 2011-03-24 draft says "will be stored in the default graph" (https://www.w3.org/TR/2011/WD-r2rml-20110324/). The sentence was removed by the REC without a replacement. The test suite has no graph-NULL case that I found (R2RMLTC0013a is about NULL in referenced columns for subjects).
- Lean: `example_null_graph_drops_triple` shows the literal 11.1 reading drops the triple; faithful to the literal algorithm.
- Minimal input: `o11.ttl`: EMP row 2 has NULL GRAPHCOL; subject map has `rr:graphMap [ rr:column "GRAPHCOL" ]`.
- Implementations:

| Tool | Version | Result for row EMPNO=2 |
|---|---|---|
| morph-kgc | 2.10.0 | no triples at all (type and name triple dropped) |
| Ontop | 5.5.0 | no triples (2 triples materialised, only emp/1) |
| RMLMapper | 8.1.0 | triples in the default graph (4 quads) |
| r2rml-kit | 0.1-SNAPSHOT | not applicable (it ignores graph maps, README says no named-graph support); all rows flat |

- Field evidence: no user report found; the three tools disagree on the same input. Related graph-map handling issues exist in another implementation (https://github.com/fluree/db/pull/1581) but concern different constructs.
- Impact class: DIVERGENT-CONSTRUCTED. Affects users who put a nullable column into a graph map (rows with NULL either vanish or land in the default graph depending on the tool).

### NRDB-O1: `rr:defaultgraph` in the class-triple step
- Spec text: "Target graphs: If sgm is empty: rr:defaultgraph; otherwise: subject_graphs" (section 11.1) against "If the set of target graphs includes rr:defaultGraph" (same section) and the vocabulary term `rr:defaultGraph` (App. B.3).
- Review: a case typo in normative text. Read literally, class triples of a map without graph maps go into a named graph `http://www.w3.org/ns/r2rml#defaultgraph`. The intended reading is unambiguous. CONFIRMED-NARROW. Lean: `example_2_literal_reading_differs`, faithful.
- Implementations (inputs `o2.ttl`, `o11.ttl`): class triples without graph maps appear in the default graph in morph-kgc, Ontop, RMLMapper and r2rml-kit (`out_*_o2*`). Nobody follows the literal text. UNIFORM-REPAIR. The earlier drafts and the errata page: nothing found.

### NRDB-O8: blank nodes shared across tables
- Spec text: "Return a blank node that is unique to the natural RDF lexical form corresponding to value." (section 11.2).
- Review: the literal reading (equal lexical form gives the same blank node, whichever term map made it) is the one the working group tested for rows of one table ("R2RMLTC0012a/b - Duplicate tuples generate same blank node", https://www.w3.org/TR/rdb2rdf-test-cases/) and the WG wiki uses `{lname}|{amount}` templates as an example of merging (https://www.w3.org/2001/sw/rdb2rdf/wiki/Non-unique_Tables.html). The WG also discussed and dropped a per-row blank node proposal (https://lists.w3.org/Archives/Public/public-rdb2rdf-wg/2012May/0088.html). Sharing across term maps follows from the same definition, is surprising but not self-contradictory. REFUTED as a defect.
- Minimal input: `o8.ttl` (tables A and B, both ID 10, `rr:termType rr:BlankNode`). Result in all four tools: one blank node with both values, as the text says (morph-kgc `_:10`, Ontop `_:10`, RMLMapper `_:genid3110`, r2rml-kit `_:A10`). Impact FOLLOWS-TEXT.

### NRDB-O9: undefined cast to string and INTERVAL
- Spec text: "The translation of INTERVAL is left undefined due to the complexity of the translation."; "Cast to string ... is undefined for the following kinds of SQL datatypes: collection types, row types, user-defined types without a user-defined string CAST, reference types ..., binary types." (section 10.2); section 4.3 lists two data-error conditions; section 11.2 outcomes: empty, RDF term, data error.
- Review: the gap is deliberate and stated. Correction to the translator: binary types are not undefined in practice, because the 10.2 table maps BINARY to xsd:hexBinary, so the cast fallback is never reached for them. The remaining real gap is INTERVAL and collection/row types: the outcome is neither term nor data error. CONFIRMED-NARROW.
- Minimal input: `o9.ttl` (BINARY(4) value DEADBEEF), `o9b.ttl`, `o9c.ttl` (H2 INTERVAL YEAR TO MONTH and INTEGER ARRAY), data `data.sql`, `data_h2_extra.sql`.
- Implementations:

| Tool | BINARY (spec: xsd:hexBinary "DEADBEEF") | INTERVAL | ARRAY |
|---|---|---|---|
| RMLMapper 8.1.0 | `"DEADBEEF"^^xsd:hexBinary` (correct) | plain literal `"INTERVAL '2-3' YEAR TO MONTH"` | plain literal `"[1, 2, 3]"` |
| Ontop 5.5.0 | `xsd:hexBinary` literal with an invalid lexical form (raw bytes decoded as text, U+FFFD characters; `out_ontop_o9.ttl`) | aborts: `Conversion from INTERVAL to DURATION is not yet supported` | aborts: `type INTEGER ARRAY ... is not mapped to an RDF datatype` |
| morph-kgc 2.10.0 (SQLite BLOB) | plain literal `"b'\\xde\\xad\\xbe\\xef'"` (Python bytes repr; violates the 10.2 table) | not tested (SQLite has no INTERVAL) | not tested |
| r2rml-kit (HSQLDB) | `"DEADBEEF"^^xsd:hexBinary` | not tested | not tested |

- Impact class: DIVERGENT-CONSTRUCTED for INTERVAL/ARRAY (plain literal vs abort), and two tool bugs on the well-defined BINARY case (Ontop with H2, morph-kgc with SQLite), which are not spec defects. No field report searched beyond the constructed input.

### NRDB-DM15: reference predicate ignores the referenced table
- Source observation: coverage `direct-mapping.md`, observation 15.
- Spec text: normative section 3: "Definition reference property IRI: the concatenation of: the percent-encoded form of the table name, the string '#ref-', for each column in the foreign key, in order: the percent-encoded form of the column name, ... ';'" (https://www.w3.org/TR/rdb-direct-mapping/). Informative section 2.1: "Each foreign key produces a triple with a predicate composed from the foreign key column names, the referenced table, and the referenced column names."
- Review: the prose and the definition disagree, and the examples (`People#ref-addr`, `People#ref-deptName;deptCity`) follow the definition. Two foreign keys of one table on the same columns pointing to different tables (legal in SQL) produce one predicate with two objects, so a consumer cannot tell which constraint a triple came from. No stated requirement is violated by the definition itself (the Direct Mapping claims no information preservation). Verdict CONFIRMED-NARROW: the contradiction is in informative text, the normative text is clear.
- Lean: no theorem written; `property_iri_clash` (RDFMODEL-3) is the related clash for a column named `ref-X`.
- Prior knowledge: the errata page for the Direct Mapping is empty; I found no case with two foreign keys on the same columns among the Direct Mapping test-case titles (D000-D025; read in https://www.w3.org/TR/rdb2rdf-test-cases/). The implementation report (https://www.w3.org/TR/rdb2rdf-implementations/) lists no failure on this.
- Minimal input: `dm15.sql` (C(K, A) with `FOREIGN KEY (A) REFERENCES T1(ID)` and `FOREIGN KEY (A) REFERENCES T2(ID)`).
- Implementations: r2rml-kit 0.1-SNAPSHOT `dump-rdf --w3c`: `C/K=7 C#ref-A T1/ID=1` and `C/K=7 C#ref-A T2/ID=1` (`out_r2rmlkit_dm15.nt`). Follows the normative text. Other Direct Mapping processors (D2RQ, db2triples, RDF::RDB2RDF, SWObjects) were not run: they need MySQL/PostgreSQL or an unavailable old Perl stack.
- Impact class: FOLLOWS-TEXT. Affects schemas with several foreign keys on the same columns (rare).

### NRDB-O10: data error in "Add triples"
- Review: section 4.3 says a processor "MUST abort any operation that requires inspecting or returning an RDF term whose generation would give rise to a data error". That covers the case the translator found missing. REFUTED.

### NRDB-O6, O12, O13 (informative or editorial, short)
- O6: Appendix B is "(Informative)" in the table of contents. `rr:SQLQuery` appears in the 2011-03-24 working draft and in the REC text I saved; my text search of the 2012-02-23 candidate recommendation found no occurrence (cause not investigated). Stale name, no consequence.
- O12: Appendix B is informative, and the table itself says "additional constraints not stated in this table might apply". The rows for rr:graphMap, rr:objectMap, rr:predicateMap, rr:subjectMap have empty context and cardinality cells in the published HTML (checked in the original HTML, not an artifact of text conversion).
- O13: in RDF 1.1 `"x"` and `"x"^^xsd:string` are the same literal, so the "override" for character columns has no effect; under RDF 1.0 (the model of 2012) it would. Not tested.

### One-line items
- O3: wording slip ("term map containing"), CONFIRMED-NARROW, not reported anywhere.
- O4: `ex:column` for `rr:column` in section 8 example, CONFIRMED-NARROW, not reported.
- O5: `employee` vs `emp` in section 6.2 example output, CONFIRMED-NARROW, not reported.
- O7: "column-based" for "column-valued", CONFIRMED-NARROW, not reported.
- DM1, DM2, DM8, DM9, DM10, DM17: informative or editorial, CONFIRMED-NARROW, not reported (errata empty).
- DM5, DM6, DM7: informative Appendix A/B slips (`ref-` string, V used twice at lines 1852-1853, PK column order in B.1.1 line 1794), CONFIRMED-NARROW, not reported.
- DM11, DM12, DM13: example typos in section 2 (informative), checked against saved text at lines 395, 452, 560; CONFIRMED-NARROW, not reported.
- DM3, DM4, DM14, DM16: ALREADY AUDITED (`audit/semweb/rdf-model.md`: RDFMODEL-1, RDFMODEL-2, the editorial list, and dot segments).

## Tools and versions

- morph-kgc 2.10.0, pip into a venv (Python 3.12.12), SQLAlchemy 2.1.10, SQLite; `number_of_processes=1` (memory).
- Ontop CLI 5.5.0 (`ontop materialize`), H2 2.2.224 (file database).
- RMLMapper 8.1.0 (`rmlmapper-8.1.0-r380-all.jar`), R2RML read directly, H2 2.2.224.
- r2rml-kit 0.1-SNAPSHOT (built from the d2rq/r2rml-kit master tarball with Maven 3.9.9; HSQLDB 2.2.9 in memory with `-l`; `dump-rdf` and `dump-rdf --w3c`).
- OpenJDK 21.0.11. Commands: `semweb_ext/newdefects/rdb/run_all.sh` and `run_morph.sh`; versions in `VERSIONS.txt`. Raw outputs: `out_*` files in the same directory (local paths replaced by `$DATA`).
- Installs under `$DATA/semweb-audit-scratch/newdefects/rdb/` (`venv`, `tools`, `m2`, `work`).
- Sources read: R2RML REC and drafts (https://www.w3.org/TR/r2rml/, https://www.w3.org/TR/2010/WD-r2rml-20101028/, https://www.w3.org/TR/2011/WD-r2rml-20110324/), Direct Mapping REC, test cases and implementation report (URLs above), RDB2RDF errata (https://www.w3.org/2001/sw/rdb2rdf/errata.html).

## Not done

- No other Direct Mapping processor was run (D2RQ, db2triples, RDF::RDB2RDF, SWObjects, XSPARQL, ultrawrap need MySQL/PostgreSQL, a Perl stack, or are unavailable); DM15 has one implementation only. The implementation report records how they behaved on the 2012 test cases, but those cases do not cover DM15.
- The Appendix A/B discrepancies (DM5-DM10) were not run on any processor: informative text, no tool reads it.
- The R2RML test suite was not run through the tools; the W3C implementation report was read for the test names only.
- Ontop GitHub issues and the public-rdb2rdf-comments archive were not searched systematically (web search only); no issue was posted.
- INTERVAL and ARRAY were not tried in morph-kgc (SQLite has no such types) or r2rml-kit (not meaningful in HSQLDB for this input).
