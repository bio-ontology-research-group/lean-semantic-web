# A Direct Mapping of Relational Data to RDF: Lean translation coverage

## Documents

- A Direct Mapping of Relational Data to RDF, W3C Recommendation, 27 September 2012, https://www.w3.org/TR/rdb-direct-mapping/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/direct-mapping/src/dm.html`, text extract `dm.txt`). The whole document: Sections 1-4, Appendix A, Appendix B.
- Errata for the Direct Mapping: https://www.w3.org/2001/sw/rdb2rdf/errata (saved as `src/errata.html`). The list for the Direct Mapping is empty.
- Delegated to other documents (parameters): R2RML section 7.3 (IRI-safe percent-encoding) and 10.2 (natural mapping of SQL values), RFC 3987 (resolution against a base IRI), SQL `=`.
- Lean: `Owl2Verify/SemWeb/Full/DirectMapping.lean` (namespace `Owl2Verify.SemWeb.Full.DirectMapping`). Earlier fragment: `Owl2Verify/SemWeb/RdfModel.lean` (Part 2), report `audit/semweb/rdf-model.md`; not imported, not edited.

## Summary

- 92 items in the inventory: 74 full, 13 simplified, 4 parameter, 1 omitted.
- 1,435 lines of Lean; 48 theorems and 8 `example`s (most theorems check a worked example or a rule on a concrete database by `decide`); no `sorry`, `axiom`, `native_decide`; `#print axioms` on all 48 theorems gives only `propext`, `Classical.choice`, `Quot.sound` (or fewer).
- Limits in plain words:
  1. Percent-encoding, the SQL-datatype-to-XSD conversion, SQL `=` and IRI resolution are parameters; the examples run on a sample instance (ASCII-only encoding, lexical forms kept as given, resolution by concatenation), so nothing is said about other datatypes or non-ASCII names.
  2. Appendix B is a derivability relation plus an evaluator; their agreement with Section 3 and with Appendix A (as published) is checked on nine concrete databases and, for Appendix A with its restrictions removed, proved in general; the general equality of B and Section 3 is not proved.
  3. A blank node is identified with the row it belongs to; a multiset body is a list; a foreign key names its table; well-formedness of databases is a Boolean check, not part of the types.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction (no formal content) | - | omitted | Informative prose only; nothing to translate. |
| 2 | Direct graph is built from relative IRIs resolved against a base IRI | `resolveIri`, `resolveGraph`, `Params.resolve` | parameter | RFC 3987 resolution is a parameter; sample instance is concatenation. |
| 2.1 | Example: Addresses/People, direct graph (11 triples) | `addresses`, `people21`, `db21`, `exp21`, `ex21_direct_graph` | full | Checked by `decide`. |
| 2.1 | Example resolved against base `http://foo.example/DB/` | `ex21_resolved` | full | All IRIs absolute; one triple checked verbatim. |
| 2.2 | Example: foreign key to a candidate key (19 triples) | `db22`, `exp22`, `ex22_direct_graph` | full | One printed triple has a typo (Observation 11). |
| 2.3 | Example: multi-column primary key | `db23`, `exp23`, `ex23_direct_graph` | full | Only five triples are printed; the rest of `exp23` is derived by replacing the Department identifier. |
| 2.4 | Example: no primary key, blank nodes | `tweets`, `db24`, `expTweets`, `ex24_tweets_graph`, `ex24_direct_graph` | full | Printed graph differs on `tweeter` (Observation 12); `ex24_printed_plain`. |
| 2.5 | Example: reference to a table with no primary key | `projects`, `taskAssignments`, `db25`, `ex25_projects_graph`, `ex25_tasks_graph` | full | Printed graph differs in three places (Observations 13, 14). |
| 3 | SQL table: uniquely-named columns and a set of foreign keys | `Table`, `ForeignKey`, `tableWf` | full | Uniqueness is a Boolean check, not enforced by the type. |
| 3 | Definition percent-encode | `Params.ue`, `ueR2RML` (sample), `p0_assumptions` | parameter | R2RML 7.3 is delegated. Sample instance is ASCII-only and proved IRI-safe. |
| 3 | Canonical RDF literal / natural mapping of SQL values (R2RML 10.2) | `Params.natural`, `naturalDefault` (sample), `canon` | parameter | R2RML 10.2 is delegated. Sample instance keeps lexical forms as given. |
| 3 | Definition row node, table with a primary key | `rowNode` | full | 'in order' read as the declared order of the primary key list. |
| 3 | Definition row node, table without a primary key (fresh blank node unique to this row) | `rowNode`, `BNode.pos` | simplified | A blank node is identified with (table, position of the row in the body). |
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
| A.3 [33] | IRI ::= RDF URI-reference as restricted by SPARQL | `Iri` | simplified | A relative or absolute string; no syntax check. |
| A.3 [34] | lexicalForm ::= a Unicode String | `String` | full |  |
| A.4 [35] | ue : String -> String (percent-encoding) | `Params.ue` | parameter | See Section 3 row 'percent-encode'. |
| A.4 [36] | canon(r, c) (lexical form of the canonical literal) | `canon`, `canonCell` | full | On top of the parameter `Params.natural`. |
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

The official RDB2RDF Direct Mapping test suite was not used (it needs SQL engines and full R2RML datatype conversion).

## Stated claims not proved

- Section 2.5: "Relational database theory tells us that these rows must be unique as foreign keys reference candidate keys": not proved; `dereference` returns a list and is a single row only for well-formed databases (no theorem relating `databaseWf` to uniqueness of the dereferenced row).
- Section 2.2 note: "Note that these reference row identifiers must coincide with the subject used for the triples generated from the referenced row": true by construction (both use `rowNode`); no separate theorem.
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
15. Section 3 builds the reference property IRI from the table and the foreign key's columns only, not the referenced table: two foreign keys of one table on the same columns to different tables get the same predicate (objects differ); and a column `ref-X` next to a foreign key on `X` clashes (RDFMODEL-3, `property_iri_clash`). The first part, two foreign keys on the same columns, is not in the earlier audit; no theorem written. No stated requirement is violated. Rated: underspecification, low impact.
16. Section 3 "row node ... the percent-encoded form of the table name ... '/'": with R2RML 7.3 '.' is unreserved, so a table named `..` gives the relative IRI `../ID=1`, which RFC 3986 resolution rewrites. Already in the earlier audit (dot segments); not modelled (resolution is a parameter).
17. Section 3 "the percent-encoded lexical form of the canonical RDF literal representation of the column value" (row node) and "the R2RML natural RDF literal representation of the column value" (literal triple) are two phrases for one R2RML function. Choice: `canon` is the lexical form of `natural`. New (editorial).
