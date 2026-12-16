# A Direct Mapping of Relational Data to RDF: Lean translation coverage

## Documents

- A Direct Mapping of Relational Data to RDF, W3C Recommendation, 27 September 2012, https://www.w3.org/TR/rdb-direct-mapping/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/direct-mapping/src/dm.html`, text extract `dm.txt`). The whole document: Sections 1-4, Appendix A, Appendix B.
- Errata for the Direct Mapping: https://www.w3.org/2001/sw/rdb2rdf/errata (saved as `src/errata.html`). The list for the Direct Mapping is empty.
- Delegated to other documents: R2RML section 7.3 (IRI-safe percent-encoding; transcribed in the completion pass), R2RML 10.2 (natural mapping and canonical lexical form of SQL values; parameters), RFC 3987 section 6.5 / RFC 3986 section 5.2 (resolution against a base IRI; transcribed in the completion pass), RFC 3987 section 2.2 (`iunreserved`, `ucschar`) and RFC 3629 section 3 (UTF-8; both transcribed), SQL `=` (parameter). Saved under `$DATA/semweb-audit-scratch/full/direct-mapping/complete/src/` (`r2rml.txt`, `rfc3986.txt`, `rfc3987.txt` copied from the R2RML scratch directory; `rfc3629.txt` fetched from https://www.rfc-editor.org/rfc/rfc3629.txt on 11 Dec 2026).
- W3C RDB2RDF test cases (https://www.w3.org/TR/rdb2rdf-test-cases/, files from https://dvcs.w3.org/hg/rdb2rdf-tests/): `create.sql` and `directGraph.ttl` of D001, D005, D009, D011, D013, D017, D021, D022, D024 fetched 11 Dec 2026 to `complete/tc/`; six of them transcribed (see Validation).
- Lean: `Owl2Verify/SemWeb/Full/DirectMapping.lean` (imports only), `Owl2Verify/SemWeb/Full/DirectMapping/Core.lean` (the first translation), `Owl2Verify/SemWeb/Full/DirectMapping/Completion.lean` (completion pass); namespace `Owl2Verify.SemWeb.Full.DirectMapping` throughout. Earlier fragment: `Owl2Verify/SemWeb/RdfModel.lean` (Part 2), report `audit/semweb/rdf-model.md`; not imported, not edited.

## Summary

- 92 rows in the table: 76 full, 12 simplified, 3 parameter, 0 omitted, 1 informative.
- 2,095 lines of Lean (Core 1,446, Completion 630, top file 19); 75 theorems and 8 `example`s (most theorems check a worked example, a test case or a rule on a concrete database by `decide`); no `sorry`, `axiom`, `native_decide`; `#print axioms` on all 73 theorems gives only `propext`, `Classical.choice`, `Quot.sound` (or fewer).
- Limits in plain words:
  1. The conversion of SQL values to RDF literals (natural literal and canonical lexical form, R2RML 10.2, which needs the XSD canonical mappings) and SQL `=` remain parameters; the checks run on sample instances (lexical forms kept as given, or integer-valued numbers canonicalised), so nothing is said about other datatypes. Percent-encoding and IRI resolution are now transcribed in full.
  2. Appendix B is a derivability relation plus an evaluator; their agreement with Section 3 and with Appendix A (as published) is checked on nine concrete databases and, for Appendix A with its restrictions removed, proved in general; the general equality of B and Section 3 is not proved.
  3. A blank node is identified with the row it belongs to; a multiset body is a list; a foreign key names its table; well-formedness of databases is a Boolean check, not part of the types.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction (no formal content) | - | informative | Informative prose only; nothing to translate. |
| 2 | Direct graph is built from relative IRIs resolved against a base IRI | `resolveIri`, `resolveGraph`, `Params.resolve`, `resolve3986`, `parseUriRef`, `transformRef`, `mergePaths`, `removeDotSegments`, `recompose`, `pFull` | full | Completion pass: RFC 3986 5.2 (Appendix B parse, 5.2.2 strict, 5.2.3, 5.2.4, 5.3) transcribed, as RFC 3987 6.5 directs; all 42 examples of RFC 3986 5.4 checked. `Params.resolve` stays a field; `pFull` uses `resolve3986`. |
| 2 | "Foreign keys ... establish a reference from any row in a table to exactly one row"; 2.1 prose: subject, predicate "composed from the foreign key column names, the referenced table, and the referenced column names", "reference row identifiers must coincide with the subject", no triples for NULL | `reference_object_is_row_subject`, `fk_same_columns_same_predicate`, `literalTriple_null` | full | Added in the completion pass. Coincidence proved for every database; the predicate prose contradicts Section 3 (Observation 15); "exactly one row" is not proved (Stated claims). |
| 2.1 | Example: Addresses/People, direct graph (11 triples) | `addresses`, `people21`, `db21`, `exp21`, `ex21_direct_graph` | full | Checked by `decide`. |
| 2.1 | Example resolved against base `http://foo.example/DB/` | `ex21_resolved` | full | All IRIs absolute; one triple checked verbatim. |
| 2.2 | Example: foreign key to a candidate key (19 triples) | `db22`, `exp22`, `ex22_direct_graph` | full | One printed triple has a typo (Observation 11). |
| 2.3 | Example: multi-column primary key | `db23`, `exp23`, `ex23_direct_graph` | full | Only five triples are printed; the rest of `exp23` is derived by replacing the Department identifier. |
| 2.4 | Example: no primary key, blank nodes | `tweets`, `db24`, `expTweets`, `ex24_tweets_graph`, `ex24_direct_graph` | full | Printed graph differs on `tweeter` (Observation 12); `ex24_printed_plain`. |
| 2.5 | Example: reference to a table with no primary key | `projects`, `taskAssignments`, `db25`, `ex25_projects_graph`, `ex25_tasks_graph` | full | Printed graph differs in three places (Observations 13, 14). |
| 3 | "rows of each table and view in a database schema" | `viewTable`, `view_rows_are_blank` | full | Added in the completion pass. A view is a `Table` without keys, so its rows get blank nodes. |
| 3 | "all IRIs are generated by appending to a base" | `appendBase`, `ex21_resolved_rfc`, `base_readings_differ` | full | Added in the completion pass; differs from the Section 2 RFC 3987 reading (Observation 18). |
| 3 | SQL table: uniquely-named columns and a set of foreign keys | `Table`, `ForeignKey`, `tableWf` | full | Uniqueness is a Boolean check, not enforced by the type. |
| 3 | Identifiers "separated by the punctuation characters '#', ';', '/' and '='. All SQL identifiers are escaped following R2RML's escaping rules" | `ueIriSafe_escapes_separators` | full | Added in the completion pass: proved for every string. |
| 3 | Definition percent-encode | `Params.ue`, `ueIriSafe`, `iriSafeChar`, `iunreserved`, `ucschar`, `utf8Octets`, `pctOctet`, `pFull_assumptions`; ASCII sample `ueR2RML` | full | Completion pass: R2RML 7.3 transcribed with RFC 3987 2.2 `iunreserved`/`ucschar` and RFC 3629 UTF-8; all five R2RML 7.3 examples checked (`r2rml_7_3_examples`); `ueR2RML` agrees on the strings of Section 2. |
| 3 | Natural RDF literal of a SQL value (R2RML 10.2), used by the literal triple | `Params.natural`, `naturalDefault`, `naturalTC` (samples) | parameter | Needs the XSD canonical/lexical mappings for every SQL datatype (floating point, dates). Samples: lexical forms as given; `naturalTC` also canonicalises integer-valued INT and FLOAT. |
| 3 | Canonical RDF lexical form (R2RML 10.2, "canonical lexical representation ... MUST be chosen"), used by the row node | `Params.canonical`, `canon`, `canonCell` | parameter | Separate parameter since the completion pass (Observation 17); same reason as the natural literal. |
| 3 | Definition row node, table with a primary key | `rowNode` | full | 'in order' read as the declared order of the primary key list. |
| 3 | Definition row node, table without a primary key (fresh blank node unique to this row) | `rowNode`, `BNode.pos` | simplified | A blank node is identified with (table, position of the row in the body). Stays: graph equality up to blank-node renaming is not formalised (the test-suite checks fix the renaming by hand). |
| 3 | Definition table IRI | `tableIRI` | full |  |
| 3 | Definition literal property IRI | `literalPropertyIRI` | full |  |
| 3 | Definition reference property IRI | `referencePropertyIRI` | full |  |
| 3 | Definition direct graph | `directGraph` | full |  |
| 3 | Definition table graph | `tableGraph` | full |  |
| 3 | Definition row graph | `rowGraph` | full | Three clauses in the order of the document. |
| 3 | Definition row type triple | `rowTypeTriple`, `rowTypeTriple_mem_rowGraph` | full |  |
| 3 | Definition literal triple | `literalTriple`, `literalTriple_null` | full | None for NULL, as stated. |
| 3 | Definition reference triple | `referenceTriples` | full | Object is the row node of each referenced row (one for a well-formed database). |
| 3 | Section 3 definitions on the examples | `section3_definitions`, `percent_encoding_examples` | full |  |
| A.1 | Notations: Set, List, MultiSet, size, dependent types | `List`, `Body` | simplified | Sets and multisets are lists read up to order (and duplicates); dependent-type restrictions are Boolean checks. |
| A.2.1 [1] | Database ::= Set(Table) | `Database` | simplified | List read as a set. |
| A.2.1 [2] | Table ::= (TableName, header, candidate keys, PrimaryKey?, foreign keys, Body) | `Table` | full | Header is an ordered list (column order is needed by Appendix B). |
| A.2.1 [3] | Body ::= MultiSet(Row) | `Body` | simplified | List; the position of a row identifies the occurrence. |
| A.2.1 [4] | Row ::= { ColumnName -> CellValue } | `Row`, `rowWf` | full |  |
| A.2.1 [5] | CellValue ::= Value \| NULL | `CellValue`, `Value` | full |  |
| A.2.1 [6] | ForeignKey ::= ([ColumnName], Table, CandidateKey) | `ForeignKey`, `foreignKeyWf` | simplified | Referenced table given by name (Observation 1). |
| A.2.1 [7] | PrimaryKey ::= CandidateKey, columns never NULL | `PrimaryKey`, `primaryKeyWf` | full |  |
| A.2.1 [8] | CandidateKey ::= [ColumnName], no two rows equivalent by SQL = | `CandidateKey`, `keyUnique` | full | SQL = is `Params.sqlEq`. |
| A.2.1 [9] | Datatype ::= INT \| FLOAT \| DATE \| TIME \| TIMESTAMP \| CHAR \| VARCHAR \| STRING | `Datatype` | full | The first syntax's 'Int \| Float \| Date \| ...' is the same list. |
| A.2.1 [10] | TableName ::= String | `TableName` | full |  |
| A.2.1 [11] | ColumnName ::= String | `ColumnName` | full |  |
| A.2.1 | Database well-formedness stated in prose (unique table names, etc.) | `databaseWf`, `wf_db21` ... `wf_db25`, `wf_dbBadFk` | full | Boolean check; the mapping is total and does not require it. |
| A.2.2 [12] | tablename | `tablename` | full |  |
| A.2.2 [13] | header | `header` | full |  |
| A.2.2 [14] | candidateKeys | `candidateKeys` | full |  |
| A.2.2 [15] | primaryKey (set of size at most 1) | `primaryKey` | full |  |
| A.2.2 [16] | foreignKeys | `foreignKeys` | full |  |
| A.2.2 [17] | unary | `unary` | full |  |
| A.2.2 [18] | lexicals | `lexicals` | simplified | As printed it is ill-typed; reading chosen (Observation 2). |
| A.2.2 [19] | body | `body` | full |  |
| A.2.2 [20] | datatype | `datatype` | full | Partial function as an `Option`. |
| A.2.2 [21] | table : Row -> Table | `tableOf` | simplified | Not a function when two tables share a row (Observation 3); never used by the mapping. |
| A.2.2 [22] | value | `value` | full | A missing column reads as NULL. |
| A.2.2 [23] | dereference | `dereference`, `derefMatch`, `IsDereference`, `dereference_example` | simplified | Returns the list of all matching rows (zero or one for a well-formed database), with their positions. |
| A.3 [24] | Graph ::= Set(Triple) | `Graph`, `GraphEq`, `sameGraph`, `sameGraph_iff` | simplified | List read as a set. |
| A.3 [25] | Triple ::= (Subject, Predicate, Object) | `Triple` | full |  |
| A.3 [26] | Subject ::= IRI \| BlankNode | `Subject` | full |  |
| A.3 [27] | Predicate ::= IRI | `Triple.p : Iri` | full |  |
| A.3 [28] | Object ::= IRI \| BlankNode \| Literal | `Object` | full |  |
| A.3 [29] | BlankNode | `BNode` | simplified | Carries the row identity it was generated for (Section 3, Appendix A, Appendix B). |
| A.3 [30] | Literal ::= PlainLiteral \| TypedLiteral | `Literal` | full |  |
| A.3 [31] | PlainLiteral (with optional language tag) | `Literal.plain` | full |  |
| A.3 [32] | TypedLiteral ::= (lexicalForm, IRI) | `Literal.typed` | full |  |
| A.3 [33] | IRI ::= RDF URI-reference as restricted by SPARQL | `Iri`, `Iri.text`, `TripleIrisOk`, `GraphIrisOk` | parameter | The IRI syntax (RFC 3987 with the SPARQL restrictions, delegated) is the explicit argument `isIri` of `GraphIrisOk`: every IRI of every triple satisfies it. `Iri` itself is a relative or absolute string. |
| A.3 [34] | lexicalForm ::= a Unicode String | `String` | full |  |
| A.4 [35] | ue : String -> String (percent-encoding) | `Params.ue`, `ueIriSafe` | full | See Section 3 row 'percent-encode'. |
| A.4 [36] | canon(r, c) (lexical form of the canonical literal) | `canon`, `canonCell` | full | On top of the parameter `Params.canonical`. |
| A.4 [37] | phi : row node (primary key IRI, else a blank node unique to r) | `phi`, `BNodeReading` | full | Both readings of 'unique to r' (occurrence, value). |
| A.4 [38] | table_IRI | `tableIRIA` | full |  |
| A.4 [39] | literal_property_IRI | `litcol` | full |  |
| A.4 [40] | refcol / reference_property_IRI (two syntaxes) | `refcol`, `ASyntax.refFirst`, `refcol_first_syntax` | full | Garbled first syntax read as stated (Observation 5). |
| A.4 [41] | database semantics | `databaseA` | full |  |
| A.4 [42] | table semantics | `tableA` | full |  |
| A.4 [43] | noNULLs | `noNULLs` | full |  |
| A.4 [44] | row semantics (two syntaxes: lexicals filter, primary-key guard) | `rowA`, `ASyntax.first`, `ASyntax.second`, `lexicals_drops_literal`, `pkguard_drops_reference` | full | Both syntaxes modelled; they disagree with Section 3. |
| A.4 [45] | type triple | `typeA` | full |  |
| A.4 [46] | literal triple | `lexA` | full |  |
| A.4 [47] | reference triple | `refA` | full | One triple per dereferenced row. |
| A.4 | Agreement of A.4 (plain reading) with Section 3 | `databaseA_plain_eq_directGraph`, `rowA_plain` | full | Proved for every database; a consequence of the document's claim that A.4 is the direct mapping, only after removing its restrictions. |
| B | Built-in card | `card` | full |  |
| B | Built-in n <= m | `Nat.le` (inline) | full |  |
| B | Built-in nonNull | `nonNull` | full |  |
| B | Built-in generateTableIRI | `generateTableIRI` | full |  |
| B | Built-in generateLiteralPropertyIRI | `generateLiteralPropertyIRI` | full |  |
| B | Built-in generateReferencePropertyIRI | `generateReferencePropertyIRI` | full |  |
| B | Built-in generateRowIRI | `generateRowIRI` | simplified | Needs the schema to find column datatypes (Observation 8). |
| B | Built-in generateRowBlankNode | `generateRowBlankNode`, `BNode.occ` | full |  |
| B | Built-in generateTypedLiteral | `generateTypedLiteral` | full | On top of the parameter `Params.natural`. |
| B | Preconditions on the rules (key columns in increasing position, n >= 1) | `BAssumptions` | full | Checked on db21 by an `example`. |
| B.1.1 | Row type triples, table with a primary key | `BDerives.rowTypePK` | full | Example rule instance checked. |
| B.1.2 | Row type triples, table without a primary key | `BDerives.rowTypeNoPK` | full | Example rule instance checked. |
| B.2.1 | Literal triples, table with a primary key | `BDerives.literalPK` | full | Example rule instance checked. |
| B.2.2 | Literal triples, table without a primary key | `BDerives.literalNoPK` | simplified | Repaired: the printed rule reuses `V` (Observation 6). |
| B.3.1 | Reference triples, r1 and r2 with a primary key | `BDerives.refPKPK` | full | Example rule instance checked. |
| B.3.2 | Reference triples, r1 with, r2 without a primary key | `BDerives.refPKNoPK` | full | Example rule instance checked. |
| B.3.3 | Reference triples, r1 without, r2 with a primary key | `BDerives.refNoPKPK` | full | Example rule instance checked. |
| B.3.4 | Reference triples, neither with a primary key | `BDerives.refNoPKNoPK` | full | Example rule instance checked. |
| B | Evaluator of the rules and agreement with Section 3 on the examples | `directGraphB`, `bnodeToPos`, `rules_agree_*` | full | Evaluator is an addition (not in the document); agreement on 9 databases, not a general theorem. |

## Validation

Every check is a theorem proved by `decide` (kernel evaluation) unless said otherwise.

| Document item | Theorem(s) |
|---|---|
| Section 2.1 graph (11 triples) | `ex21_direct_graph`, `ex21_resolved` (with a base IRI) |
| Section 2.2 graph (19 triples) | `ex22_direct_graph`; printed typo: `ex22_printed_typo` |
| Section 2.3 (primary key `(name, city)`) | `ex23_direct_graph` |
| Section 2.4 (blank nodes) | `ex24_tweets_graph`, `ex24_direct_graph`; printed plain literal differs: `ex24_printed_plain` |
| Section 2.5 (reference to a table without primary key) | `ex25_projects_graph`, `ex25_tasks_graph`; `ex25_printed_lead`, `ex25_printed_separator` |
| Section 3 definitions (row node, IRIs) | `section3_definitions`, `percent_encoding_examples` |
| A.2 data model | `wf_db21` ... `wf_db25`, `wf_dbBadFk` (a violated foreign key is detected), `accessors_people21`, `dereference_example`, `isDereference_example` |
| A.4 against Section 3 | `databaseA_plain_eq_directGraph` (general, proved), `refcol_first_syntax` |
| Appendix B rule instances printed in the document | seven `example`s: B.1.1 (Addresses), B.1.2 (Tweets), B.2.1 (Addresses city), B.3.1 (People to Addresses), B.3.2, B.3.3 (Tweets to People), B.3.4 (Tweets to People without keys) |
| Appendix B against Section 3 | `rules_agree_db21` ... `rules_agree_db34`, `rules_agree_dup`, `rules_agree_two` (nine databases, blank nodes renamed by `bnodeToPos`) |
| Parameter assumptions | `p0_assumptions` (sample instance is IRI-safe and its `=` is reflexive and symmetric, proved for all strings) |
| Earlier audit, RDFMODEL-1 (blank node unique to a row VALUE merges rows) | `blank_node_readings` (value reading gives 1 blank node for 2 rows; occurrence reading and Section 3 give 2) |
| Earlier audit, RDFMODEL-2 (A.4 drops literal and reference triples) | `lexicals_drops_literal`, `pkguard_drops_reference` |
| Earlier audit, RDFMODEL-3 (literal and reference property IRI coincide) | `property_iri_clash` |
| Section 2.1: no triples for NULL | `literalTriple_null` (proved for all rows) |
| Section 2.1 note: reference objects coincide with row subjects | `reference_object_is_row_subject` (proved for every database) |
| Section 3 base IRI, both readings | `ex21_resolved_rfc` (2.1 example, readings agree), `base_readings_differ` (base without '/', tables `.` and `..`) |
| Section 3 views; separators escaped | `view_rows_are_blank`; `ueIriSafe_escapes_separators` (all strings) |
| R2RML 7.3 table of IRI-safe versions (5 rows) and two non-ASCII cases | `r2rml_7_3_examples`, `ueR2RML_agrees_on_examples` |
| RFC 3986 Appendix B example, 5.2.4 traces, 5.4.1 (23) and 5.4.2 (19) resolution examples | `rfc3986_appendixB_example`, `rfc3986_5_2_4_examples`, `rfc3986_5_4_1_normal`, `rfc3986_5_4_2_abnormal` |
| Review NRDB-DM15 input `dm15.sql` (two foreign keys on column A) | `fk_same_columns_same_predicate` (same output as r2rml-kit in the review) |
| W3C test suite D001 (no key, one row), D005 (duplicate rows, FLOAT canonical `3.0E1`), D009 (foreign key, NULL), D017 (Japanese identifiers, composite key, reference from a keyless table), D022 (reference to a UNIQUE key of a keyless table, columns reordered), D024 (NULL in referenced and referencing keys) | `tc_D001`, `tc_D005`, `tc_D009`, `tc_D017`, `tc_D022`, `tc_D024` (expected graph transcribed from `directGraph.ttl`, relative IRIs, blank-node bijection fixed by hand; parameters `pFull`); `rules_agree_tc` (Appendix B on D005 and D022) |

Six of the 26 Direct Mapping test cases of the official RDB2RDF test suite are checked (above); the SQL input is transcribed by hand, not run through an SQL engine. Cases needing datatypes beyond the sample natural mapping (D016: dates, booleans, binaries, decimals) were not transcribed.

## Stated claims not proved

- Section 2.5: "Relational database theory tells us that these rows must be unique as foreign keys reference candidate keys": not proved; `dereference` returns a list and is a single row only for well-formed databases (no theorem relating `databaseWf` to uniqueness of the dereferenced row).
- Section 2.1 note "these reference row identifiers must coincide with the subject used for the triples generated from the referenced row": proved in the completion pass (`reference_object_is_row_subject`).
- A.4 "This denotational semantics is what we call the Direct Mapping": false as published (see `lexicals_drops_literal`); true for the `plain` reading (`databaseA_plain_eq_directGraph`).
- Appendix B computes the same graph as Section 3: checked on nine databases only; `BDerives` and `directGraphB` are not proved equivalent in general.
- A.2 "Table name uniquely defining this table in the database" and other well-formedness conditions: only a Boolean check (`databaseWf`); no theorem uses it.
- Injectivity of the generated IRIs is not claimed by the document and not proved.

## Observations

1. A [6] "ForeignKey ::= { [ColumnName] -> ( Table, [ColumnName] ) }" embeds a whole `Table`, but the document's own example of Section 2.2 has People referring to Department and Department referring to People, which is a cyclic structure. Choice: the referenced table is given by name. New (editorial, informative).
2. A [18] "lexicals : Table -> Set({ c:ColumnName | ! unary(c) })" applies `unary` (typed on foreign keys, [17]) to a column name. Choice: "no unary foreign key consists of exactly the column c". New (editorial).
3. A [21] "table : { r:Row } -> { t:Table | r in t }" is not a function when two tables contain the same row. Choice: the mapping carries the table along. Same as RDFMODEL-1.
4. A [44] "c in lexicals(r)" (first syntax) and "A != Null and [A] not in R.ForeignKeys(T)" (second), and the second syntax's "As != R.PrimaryKey": drop triples that Section 3 and Section 2.1 produce. Choice: both syntaxes modelled as `ASyntax.first`, `ASyntax.second`. Same as RDFMODEL-2 (`lexicals_drops_literal`, `pkguard_drops_reference` restate it).
5. A [40] first syntax "ue(tablename(table(r))) + '/ref-' + ue(from0) + ';' + ... + ue(fromn-1);' + ue(reftable) + ';' + ue(to0) ..." gives `People/ref-addr;Addresses;ID`, different from Section 3 (`People#ref-addr`) and from the second syntax; it has a stray quote. Choice: read as written (`refcol_first_syntax`). The staleness is covered by RDFMODEL-2; this specific string was not listed. New (informative).
6. B.2.2 "Triple(S, P, V) <- r(X1, ..., Xm), nonNull(Xj), card("r", [X1, ..., Xm], U), V <= U, generateRowBlankNode("r", [X1, ..., Xm], V, S), generateLiteralPropertyIRI("r", "aj", P), generateTypedLiteral(Xj, "aj", "r", V)": the variable `V` is both a positive integer (occurrence number) and the generated literal. As printed the rule cannot produce a literal triple. Choice: two variables. New (informative).
7. B.1.1 "[ap1, ..., apn] is the primary key of r, where 1 <= n <= m and 1 <= p1 < ... < pn <= m" forces the primary key columns to be listed in column order, while Section 3 and Section 2.2 say the order is that of the key declaration. A key declared as (b, a) on columns (a, b) is outside Appendix B. Choice: `BAssumptions` states the printed precondition; the evaluator does not need it. New (informative, minor). The earlier audit only discusses the order question for Section 3.
8. B "generateRowIRI(r, l1, l2, i): Given a table name r, a non-empty list l1 of columns and a non-empty list l2 of values" and "generateTypedLiteral(u, a, r, v)": the canonical form of a value depends on the datatype of its column, not given to `generateRowIRI`. Choice: the built-ins see the database schema. New (editorial).
9. A [23] `dereference` uses "vkr = vltarget" and an unbound `i = j`, while the prose says "equivalent (by the SQL = operator)"; under plain equality two NULLs would be equal. Choice: SQL `=`, non-NULL only (`derefMatch`). New (editorial).
10. A.4 numbering and typing: [39] is used twice ([38]/[39] tableIRI, litcol), [36] and [46] show leaked markup ("StringPredicate, Object)) | size(s) <= 1 }"), [46] applies `litcol` to `(table(r), c)` although it is typed on `(Row, Column)`, and [47] is typed `Triple` but built as a single triple. Choice: ignored. New (editorial).
11. Section 2.2 prints `<Department/ID=23> <Department#ref-manager> <People#ID=8>`; Section 3 gives `<People/ID=8>` (`ex22_printed_typo`). New (informative example).
12. Section 2.4 prints `_:a <Tweets#tweeter> "7"` (plain literal) for an INT column, but Section 2.1 prints `<People#ID> 7` for INT; Section 3 gives the natural literal, so `"7"^^xsd:integer` (`ex24_printed_plain`). New (informative example).
13. Section 2.5 prints `_:c <Projects#lead> <People/ID=8>` and no `ref-lead` triple; Section 3 gives `<Projects#lead> 8` and `<Projects#ref-lead> <People/ID=8>` (`ex25_printed_lead`). New (informative example).
14. Section 2.5 prints the row IRI `<TaskAssignments/worker=7.project=pencil%20survey>`; Section 3 prescribes ';' (`ex25_printed_separator`). Already in the earlier audit (listed as editorial). The DDL also declares `FOREIGN KEY ("worker")` twice and the header of TaskAssignments says `Departments(name, city)`; ignored (a database holds a set of foreign keys).
15. Section 3 builds the reference property IRI from the table and the foreign key's columns only, not the referenced table: two foreign keys of one table on the same columns to different tables get the same predicate (objects differ); and a column `ref-X` next to a foreign key on `X` clashes (RDFMODEL-3, `property_iri_clash`). The first part, two foreign keys on the same columns, is not in the earlier audit; no theorem written. No stated requirement is violated. Rated: underspecification, low impact. Review (NRDB-DM15): confirmed, and stronger: the informative prose of Section 2.1 says the predicate is "composed from the foreign key column names, the referenced table, and the referenced column names", which the Section 3 definition and every example contradict; r2rml-kit follows Section 3. Completion pass: `fk_same_columns_same_predicate` checks the review's input (`C#ref-A` with objects `T1/ID=1` and `T2/ID=1`).
16. Section 3 "row node ... the percent-encoded form of the table name ... '/'": with R2RML 7.3 '.' is unreserved, so a table named `..` gives the relative IRI `../ID=1`, which RFC 3986 resolution rewrites. Already in the earlier audit (dot segments). Completion pass: now modelled with the transcribed RFC 3986 resolution (`base_readings_differ`: the row IRI of table `..` resolves to `http://foo.example/ID=1`, outside the base `http://foo.example/DB/`; the table IRI of `.` is the base itself).
17. Section 3 "the percent-encoded lexical form of the canonical RDF literal representation of the column value" (row node) and "the R2RML natural RDF literal representation of the column value" (literal triple) are two phrases for one R2RML function. Choice: `canon` is the lexical form of `natural`. New (editorial). Review: confirmed (editorial). Completion pass, correction: R2RML 10.2 defines the two separately: the natural RDF literal's lexical form is canonical only by "SHOULD", the "canonical RDF lexical form" by "MUST" ("It is used in the Direct Mapping when IRIs are generated"). So the phrases name two functions that may differ (for example a FLOAT stored as 30: literal `"30"^^xsd:double` allowed, row IRI must use `3.0E1`). The model now has two parameters, `Params.natural` and `Params.canonical`; the earlier choice forced them to agree. Review (2nd round): CONFIRMED-NARROW, XMAP-2 (the two-function reading is right; what remains is that DM's phrase "canonical RDF literal representation" is not a term R2RML defines, the intended one being R2RML's "canonical RDF lexical form").
18. Section 2 (informative): "The algorithms in this document compose a graph of relative IRIs which must be resolved against a base IRI [RFC3987] to form an RDF graph"; Section 3 (normative): "A base IRI defines a web space for the IRIs in this graph; for the purposes of this specification, all IRIs are generated by appending to a base." Resolution (RFC 3986 5.2 via RFC 3987 6.5) and appending agree only when the base ends in '/' and has no query or fragment and the generated relative IRI has no dot segment. For the base `http://foo.example/DB` (no final '/') resolution gives `http://foo.example/People/ID=7` and appending `http://foo.example/DBPeople/ID=7`; for a table named `..` they differ as in Observation 16. Choice: both readings are executable (`resolve3986`, `appendBase`); `base_readings_differ` shows the difference, `ex21_resolved_rfc` that the document's examples (base with final '/') do not distinguish them. The dot-segment part is in the earlier audit; the base-form part is new. Rated: underspecification, low impact (every example and test case uses a base ending in '/'). Review (2nd round): CONFIRMED-NARROW, XMAP-3 (Section 2 is informative and Section 3 normative, so a careful reader appends; tools differ: r2rml-kit appends, Ontop inserts a '/').

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/rdb.md`, NRDB-DM1..DM17):
- No Direct Mapping observation was refuted; no Lean change was needed for a refutation.
- Observation 15 (NRDB-DM15): review result added; new theorem `fk_same_columns_same_predicate` on the review's input.
- Observation 17: corrected after reading R2RML 10.2: natural literal and canonical lexical form are two functions; new field `Params.canonical`, used by `canonCell` (row node, A [36], `generateRowIRI`); the sample `p0` sets it to the lexical form of `naturalDefault`, so every earlier check is unchanged.

Rows moved to full:
- Section 2 resolution against a base IRI (was parameter): RFC 3986 5.2 transcribed (`resolve3986` and its parts); 42 RFC examples checked.
- Section 3 percent-encode and A.4 [35] `ue` (were parameter): R2RML 7.3 transcribed with RFC 3987 `iunreserved`/`ucschar` and RFC 3629 UTF-8 (`ueIriSafe`); R2RML 7.3 examples checked.

Rows added (5): Section 2 / 2.1 prose (reference coincidence proved for every database; predicate prose against Section 3), Section 3 views, Section 3 "appending to a base", Section 3 separators escaped (proved for every string), and the canonical lexical form as a separate parameter.

Other changes: the module is split into `DirectMapping/Core.lean` (the first translation, declarations unchanged except the new field `Params.canonical`) and `DirectMapping/Completion.lean`; `DirectMapping.lean` imports both. New parameter instance `pFull` (full percent-encoding, RFC 3986 resolution, sample `naturalTC`) with `pFull_assumptions`. Six W3C test cases checked (`tc_D001` ... `tc_D024`), and Appendix B checked against Section 3 on two of them (`rules_agree_tc`). Observation 16 is now modelled; Observation 18 added.

Still simplified or parameter, with reasons:
- Row node blank node (`BNode.pos`), A.3 [29] BlankNode: blank nodes carry the row they belong to; graph equality up to blank-node renaming is not formalised.
- A.1 notations, A.2.1 [1] Database, [3] Body, A.3 [24] Graph: sets and multisets are lists read up to order (and duplicates); invariance of the mapping under reordering is not proved (blank-node labels depend on row positions, so it would need equality up to renaming).
- A.2.1 [6] ForeignKey: referenced table by name, because the printed type is cyclic (Observation 1); a defect of the text, not of the translation.
- A.2.2 [18] lexicals: as printed it is ill-typed; one reading chosen (Observation 2).
- A.2.2 [21] table: not a function as printed (Observation 3).
- A.2.2 [23] dereference: returns a list of matching rows; uniqueness for well-formed databases not proved.
- A.3 [33] IRI: the syntax is the argument `isIri` of `GraphIrisOk`; `Iri` itself is a string.
- B generateRowIRI: needs the schema for column datatypes (Observation 8), a gap in the text.
- B.2.2: repaired variable clash (Observation 6), a defect in the text.
- Parameters: the natural RDF literal and the canonical lexical form (R2RML 10.2 needs the XSD canonical mappings of every SQL datatype, including floating point), and SQL `=`.
- Section 1 (introduction): omitted, no formal content.

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-map.md` (ids XMAP-*).
- XMAP-2 (Observation 17) and XMAP-3 (Observation 18): CONFIRMED-NARROW, annotations added. The reviewer found the Lean faithful (`Params.canonical` separate from `Params.natural`; `appendBase`, `resolve3986`, `base_readings_differ`), so no Lean file was changed or recompiled.
- XMAP-1, 4, 10 (Observations 15, 16): ALREADY AUDITED; no change.
- No reviewer claim was rejected. Rows moved to full: none; counts unchanged (81 full, 13 simplified, 2 parameter, 1 omitted). The simplified rows stay for the reasons listed in the completion pass (graph equality up to blank-node renaming, multisets as lists, printed types that are ill-typed or cyclic, the SQL/XSD conversions).

