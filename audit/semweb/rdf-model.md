# RdfModel: specification audit

Lean module: `Owl2Verify/SemWeb/RdfModel.lean` (namespace `Owl2Verify.SemWeb.RdfModel`),
compiles with zero errors and zero warnings; every headline theorem depends only on
`propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Revised after
independent review (audit/semweb/review/rdf-model.md): no finding refuted; RDFMODEL-1/-2
narrowed to informative Appendix A, RDFMODEL-3 relabelled as a vocabulary ambiguity,
RDFMODEL-4 marked as a Lean gap.
Repairs and Lean coverage: `audit/semweb/repairs/rdf-model.md` (RDFC-1.0 now transcribed
in full; see `rdfc10_two_canonical_forms`).

## Documents audited

- **A Direct Mapping of Relational Data to RDF**, W3C Recommendation 27 September 2012,
  https://www.w3.org/TR/rdb-direct-mapping/ . Read in full: §1-§3 (§3 is the only normative
  definition), Appendix A "Direct Mapping Algebra (Informative)" [1]-[47], Appendix B
  "Direct Mapping as Rules (Informative)". Errata page (https://www.w3.org/2001/sw/rdb2rdf/errata.html,
  empty for Direct Mapping), RDB2RDF tracker ISSUE-65, the subjects of every
  public-rdb2rdf-comments thread from June 2012 to February 2018, and the messages on the
  Direct Mapping PR/REC (2012Aug/0002, 0003, 0013; 2012Sep/0004).
- **R2RML**, W3C Recommendation 27 September 2012, https://www.w3.org/TR/r2rml/ : §7.3
  (IRI-safe version) and §10.2 (natural mapping), only as used by the Direct Mapping.
- **RDF 1.1 Concepts and Abstract Syntax**, W3C Recommendation 25 February 2014,
  https://www.w3.org/TR/rdf11-concepts/ : §3.3 literals, §3.4-3.5 blank nodes and
  skolemization, §3.6 graph comparison, §4 datasets, §4.1 dataset comparison. The RDF 1.1
  errata page (https://www.w3.org/2001/sw/wiki/RDF1.1_Errata) and RDF 1.2 Concepts
  (https://www.w3.org/TR/rdf12-concepts/, its §3.3, §4.1 and change log).
- **RDF 1.1: On Semantics of RDF Datasets** (W3C Note), https://www.w3.org/TR/rdf11-datasets/ :
  fetched and skimmed; it is a Note listing options and makes no normative claim.
- **RDF Dataset Canonicalization (RDFC-1.0)**, W3C Recommendation 21 May 2024,
  https://www.w3.org/TR/rdf-canon/ : §3.1, §4.4.3, §4.6.3, §4.7.3, §4.8.3 (first steps),
  §7.1. Errata page (https://w3c.github.io/rdf-canon/errata) and all w3c/rdf-canon GitHub
  issues (titles of 1-237; full text of #217, #232, #233).
- Turtle and N-Triples (RDF 1.1): only checked against the RDF 1.1 errata list (see "Not covered").

Saved sources: `/mnt/data2/leechuck/semweb-audit-scratch/rdf-model/src/`.

## Findings

Status of texts: in the Direct Mapping, §3 "Direct Graph Definition" is the only normative
definition; §2, Appendix A and Appendix B are marked "(Informative)". RDFMODEL-1 and -2 are
therefore defects of informative text only; normative §3 is not affected.

### RDFMODEL-1: Informative Appendix A of the Direct Mapping is ill-typed for equal rows in two tables and, under one reading, merges duplicate rows

- Kind: 3, informative-text defect (not a defect of the normative definition)
- Normative or informative: informative (Appendix A); the normative §3 is not affected.
- Spec text:
  - §3 (normative): "If the table has no primary key, the row node is a fresh blank node that is unique to this row."
  - Appendix A.4 (informative): "This denotational semantics is what we call the Direct Mapping."; A [3]: "Body ::= MultiSet(Row)" / "A body is a set of potentially duplicate rows."; A [4]: "Row ::= Set((ColumnName, CellValue))"; A [21]: "table : { r:Row } → { t:Table | r ∈ t } Given a row, table returns the table to which this row belongs."; A [37]: "if primaryKey(table(r)) ≠ ∅ then ... else a BlankNode unique to r"; A [42]: "⟦t⟧φtable = { triple | triple ∈ ⟦r⟧φrow | r ∈ body(t) }". A.4 also repeats the §3 sentence "If the table has no primary key, the row node is a fresh blank node that is unique to this row."
  - Appendix B.1.2 (informative): "card(r, l, k): ... it returns in k the multiplicity of l in r" and the rule with "card("r", [X1, ..., Xm], U), V ≤ U, generateRowBlankNode("r", [X1, ..., Xm], V, S)".
  (https://www.w3.org/TR/rdb-direct-mapping/)
- Defect (corrected claim, from the review): Appendix A (informative) is ill-typed for equal
  rows in two tables (`table(r)` is not a function), and under a value reading of `r` it would
  merge duplicate rows of a keyless table, unlike Appendix B; Appendix A's own wording
  ("unique to r", multiset body) does not settle the reading. Under the occurrence reading,
  Appendix A agrees with §3 on these witnesses.
- Witness: (a) `CREATE TABLE "T" ("a" INT)` with row `(1)` inserted twice: §3/B give 2 blank
  nodes (4 triples); A under the value reading gives 1 (2 triples); A under the occurrence
  reading gives the §3 graph. (b) Tables `T1("a" INT)` and `T2("a" INT)`, each with row
  `(1)`: `table(r)` is undefined; under the value reading A gives one blank node typed with
  both tables.
- Lean (repair): `repair_dm_appendixA_eq_S3`.
- Lean: `dm_dup_value_reading_not_iso`, `dm_twin_value_reading_not_iso` (value reading of A
  vs §3: not isomorphic); `dm_dup_occ_reading_agrees` (occurrence reading of A equals the §3
  graph on both witnesses, so the two readings of A diverge); helpers `dup_S3_two_rows`,
  `dup_A_one_row`, `twin_A_shared_node`, `twin_S3_no_shared_node`.
- Modelling gaps: integer cells; relative IRIs; for (b) the table is taken from the traversal,
  since A's `table(r)` is undefined there.
- Prior knowledge: NOT FOUND. Closest: D. Barclay, public-rdb2rdf-comments 2012Sep/0004, on
  §3 "unique to this row": "That doesn't (locally) specify the scope of that uniqueness."
  Looked at: RDB2RDF errata page, comments-list subjects 2012-2018, web search.
- Confidence: medium. The `table(r)` ill-typing is certain; the duplicate-row half depends on
  an unstated reading of informative text.
- Practical impact: curiosity; implementations follow §3/B and the test suite.
- Review: CONFIRMED-NARROWER, only a defect of informative Appendix A; the duplicate-row half depends on the value reading of "unique to r".

### RDFMODEL-2: Informative Appendix A of the Direct Mapping is stale after ISSUE-65 and drops triples that normative §3 produces

- Kind: 3, informative-text defect (contradiction between informative Appendix A and normative §3)
- Normative or informative: Appendix A and the §2.1 example are informative; §3 is normative.
- Spec text:
  - §3 (normative): "a literal triple for each column in a table where the column value is non-NULL." and "a reference triple for each <column name list> in a table's foreign keys where none of the column values is NULL."
  - §2.1 (informative) example output: "<People/ID=7> <People#addr> 18 ." next to "<People/ID=7> <People#ref-addr> <Addresses/ID=18> ."
  - A [18]: "Given a table, lexicals returns the set of columns that do not constitute a unary foreign key."
  - A [44], first syntax: "⋃ { ⟦r, c⟧φlex | value(r, c) ≠ NULL | c ∈ lexicals(r) }"; second syntax: "∪ { literal_triple(R, A) ∣ A ≠ Null ∧ [A] ∉ R.ForeignKeys(T) } ∪ { reference_triple(As, T) ∣ noNULLs(T, As) ∧ As ≠ R.PrimaryKey ∣ As ∈ R.ForeignKeys(T)".
- Defect (corrected claim, from the review): Informative Appendix A [18]/[44] (both syntaxes)
  omits the literal triple for unary foreign-key columns, and the second syntax also omits the
  reference triple when the foreign key equals the primary key, contradicting normative §3,
  the informative §2.1 example and Appendix B; the cause is ISSUE-65 (2011), after which A was
  not updated. Not a defect in normative text.
- Witness: (a) the §2.1 database: `<People/ID=7> <People#addr> 18` is in the §3 graph and in
  neither A syntax. (b) People(ID PK) row 7; Student(ID PK, FOREIGN KEY(ID) REFERENCES
  People(ID)) row 7: `<Student/ID=7> <Student#ref-ID> <People/ID=7>` is in the §3 graph and
  not in A's second syntax (the first syntax keeps it).
- Lean: `people_S3_has_addr`, `people_A_lacks_addr`, `dm_people_not_iso`,
  `student_S3_has_ref`, `student_Aset_lacks_ref`, `dm_student_not_iso`; `dm2_occ_reading_too`
  (the same omissions under the occurrence reading of A, so this finding does not depend on
  the reading in RDFMODEL-1); sanity check `dm_agree_simple`.
- Modelling gaps: integer cells; relative IRIs.
- Prior knowledge: PARTLY KNOWN. Cause: RDB2RDF ISSUE-65 ("For uniformity and performance,
  'literal' triples must be always generated for each child table column in a foreign key",
  https://www.w3.org/2001/sw/rdb2rdf/track/issues/65, closed 2011). That Appendix A still has
  the old behaviour was not found in errata, the comments list or the literature.
- Confidence: high (direct reading of both syntaxes of [44]).
- Practical impact: low; matters only to someone who uses Appendix A as the formal semantics.
- Review: CONFIRMED-NARROWER, a contradiction between informative Appendix A and normative §3, not a defect of the normative text.

### RDFMODEL-3: Direct Mapping literal-property and reference-property IRIs can coincide

- Kind: 2 underspecified (vocabulary ambiguity; no stated property is violated)
- Normative or informative: normative (§3, and R2RML §7.3 to which it refers).
- Spec text: §3: "These identifiers are separated by the punctuation characters '#', ';', '/' and '='. All SQL identifiers are escaped following R2RML's escaping rules."; "Definition literal property IRI: the concatenation of: the percent-encoded form of the table name, the hash character '#', the percent-encoded form of the column name."; "Definition reference property IRI: the concatenation of: the percent-encoded form of the table name, the string '#ref-', for each column in the foreign key ..."; R2RML §7.3: "The IRI-safe version of a string is obtained by applying the following transformation to any character that is not in the iunreserved production in [RFC3987]" (example: "~A_17.1-2" stays "~A_17.1-2").
- Defect (corrected claim, from the review): In the Direct Mapping, a column named `ref-X`
  and a foreign key on column `X` in the same table get the same predicate IRI; §3 states no
  injectivity requirement for the generated IRIs, so this is a vocabulary ambiguity, not a
  violation of a stated property. No information is lost: the objects are a literal and an
  IRI.
- Witness: `CREATE TABLE "U" ("ID" INT PRIMARY KEY); CREATE TABLE "T" ("ID" INT PRIMARY KEY, "addr" INT REFERENCES "U"("ID"), "ref-addr" INT)`, rows U(5), T(1, 5, 9): the direct graph contains `<T/ID=1> <T#ref-addr> 9` and `<T/ID=1> <T#ref-addr> <U/ID=5>`.
- Lean (repair): `repair_dm_property_iri`.
- Lean: `dm_property_iri_clash` (the two IRIs are equal strings, and both triples are in the §3 graph).
- Modelling gaps: percent-encoding implemented for ASCII only (the witness is ASCII).
- Prior knowledge: NOT FOUND (RDB2RDF tracker and errata, comments-list subjects, web search; ISSUE-71 is a different, R2RML join-column collision).
- Confidence: high that the IRIs coincide; low that it was meant to be prevented.
- Practical impact: low; needs a column whose name starts with `ref-` next to a foreign key on the rest of that name.
- Review: CONFIRMED-NARROWER, real coincidence but no injectivity requirement is stated.

### RDFMODEL-4: RDFC-1.0 gives different canonical forms to some isomorphic datasets

- Kind: 3 false claim
- Normative or informative: normative (§3.1 definition and the algorithm in §4).
- Spec text: RDFC-1.0 §3.1: "A canonicalization function maps RDF datasets into isomorphic datasets [RDF11-CONCEPTS]. Two datasets produce the same canonical result if and only if they are isomorphic. The RDFC-1.0 algorithm implements a canonicalization function." §4.6.3 (Hash First Degree Quads): "If the blank node's existing blank node identifier matches the reference blank node identifier then use the blank node identifier a, otherwise, use the blank node identifier z." §4.7.3: "Initialize a string input to the value of position. If position is not g, append <, the value of the predicate in quad, and > to input." §4.4.3 step 5.4: "For each result in the hash path list, code point ordered by the hash in result:" (https://www.w3.org/TR/rdf-canon/)
- Defect (corrected claim, from the review): RDFC-1.0 gives different canonical forms to some
  isomorphic datasets (w3c/rdf-canon#233, open, label ErratumRaised; confirmed as a spec bug by
  P.-A. Champin on 1 Nov 2026; reproduced by Sophia, YoucTagh, Varve, pyoxigraph). The related
  hash records the related node's position and the predicate but not the reference node's
  position (and, per a follow-up in the issue, not the quad's graph name), so two blank nodes
  that are not automorphic can tie, and step 5.4 has nothing to order the tie by.
- Witness (Champin's minimal form in #233): `_:n0 <x:p> _:n1 _:n2 . _:n1 <x:p> _:n0 _:n3 . _:n2 <x:p> _:n3 .`
- Lean (added in the repair round): full transcription of RDFC-1.0 with an idealised hash
  and a stable tie order; `rdfc10_step4`, `rdfc10_ndegree_tie`, `rdfc10_issuers_differ`,
  `rdfc10_two_canonical_forms` (one dataset, two quad orders, two canonical forms),
  `rdfc10_two_forms_iri_graph`; repairs `repair_rdfc_witness`, `repair_rdfc_iri_graph`.
- Lean (witness structure only; see the gap): `canon_first_degree` (n0, n1 have equal
  first-degree hash inputs; n2, n3 have distinct ones, so they get canonical ids in step 4),
  `canon_sigma_hash_invariant` (the swap σ = (n0 n1) is compatible with the §4.7.3 related
  records of n0 and n1), `canon_sigma_not_global`, `canon_not_automorphic` (only the identity
  maps the dataset onto itself), `canon_tie_two_outputs` (the two labellings of the tie are
  different datasets).
- Modelling gaps (updated in the repair round): §4.8.3 and steps 5.3/5.4 of §4.4.3 are now
  transcribed (Part 4). Remaining: kernel theorems use an idealised collision-free hash
  (`id`); SHA-256 runs were evaluated, not proved (the transcription reproduces all 37
  applicable W3C tests, and gives the same two forms on the witness); ties are broken by a
  stable sort, one conformant choice for an order the spec leaves open.
- Prior knowledge: KNOWN. w3c/rdf-canon#233 (Hafeok, 9 Oct 2026; still open, label
  ErratumRaised, not yet an accepted erratum; P.-A. Champin, W3C staff contact and not an
  editor of the REC, wrote "I concur that this is a bug in our spec."). Related: #217.
- Confidence: high for the claim (several independent implementations); the Lean part is partial.
- Practical impact: moderate for Data Integrity signatures over unusual datasets (symmetric blank-node structures, blank graph names).
- Review: LEAN-GAP, the claim is real and known, but the Lean file does not cover Hash N-Degree Quads; issue still open, not an editor decision.

### RDFMODEL-5: RDF 1.1 language-tag case makes the triple count and isomorphism class implementation-dependent

- Kind: 2 underspecified
- Normative or informative: normative (RDF 1.1 Concepts §3.3).
- Spec text: RDF 1.1 Concepts §3.3: "Lexical representations of language tags MAY be converted to lower case. The value space of language tags is always in lower case." and "Literal term equality: Two literals are term-equal (the same RDF literal) if and only if the two lexical forms, the two datatype IRIs, and the two language tags (if any) compare equal, character by character."
- Defect: `"chat"@fr` and `"chat"@FR` are different terms character by character, but a
  conformant system may lower-case one into the other, so the document
  `<s> <p> "chat"@fr . <s> <p> "chat"@FR .` gives a graph of two triples in one conformant
  system and one triple in another, and the two graphs are not isomorphic. Caveat (review):
  "converted to lower case" arguably applies to the lexical representation, not the term;
  the RDF 1.2 WG nevertheless treated it as an ambiguity.
- Witness: the two-line document above.
- Lean: `lang_term_equality_split`, `lang_lowercasing_not_iso`, `lang_rdf12_repair`, `repair_lang_lowercasing`.
- Modelling gaps: ASCII lower-casing only (BCP 47 tags are ASCII).
- Prior knowledge: KNOWN. RDF 1.2 Concepts change log: "Implementations were previously allowed to normalize language tags to lower case, which made it ambiguous whether two literals with language tags that differed only by case represented the same literal, or distinct literals."
- Confidence: high.
- Practical impact: minor; triple counts, SPARQL `COUNT` and canonical hashes of RDF 1.1 data can differ between stores.
- Review: CONFIRMED (KNOWN), fixed in RDF 1.2.

## Checked and found sound

- RDF 1.1 graph isomorphism (§3.6), transcribed literally (bijection on nodes, identity on
  IRIs and literals, blank to blank, triple condition) is reflexive and transitive:
  `iso_refl`, `iso_trans`. Symmetry was not proved (needs an explicit inverse); it is not in
  doubt. Isomorphism preserves ground triples (`iso_ground_mem`), double typing
  (`iso_double_typed`) and the number of distinct typed subjects (`not_iso_two_typed`).
- Direct Mapping row IRIs are injective within and across tables for the characters we
  checked: ';', '=', '/', '#', '%' are all outside `iunreserved` and are escaped. Relative
  IRI resolution with dot segments (a table named "." or "..") moves IRIs but we found no
  collision.
- Direct Mapping Appendix B, read rule by rule (not separately formalised: our §3 model uses
  B's occurrence-indexed blank nodes), agrees with §3, including duplicate rows,
  NULLs in foreign keys (both skip the reference triple), multi-column and candidate-key
  foreign keys (both take the referenced row's node), and FK-on-PK tables.
- The Direct Mapping Recommendation does not claim information preservation, query
  preservation, monotonicity or semantics preservation (no such words in the text); those
  are results of the companion paper about the paper's own mapping, so the paper's
  impossibility result (no monotone mapping is semantics preserving) is not contradicted by
  the Recommendation.
- RDFC-1.0 poison datasets: aborting is explicitly allowed and the spec calls the algorithm
  "a partial canonicalization function", so differing abort limits do not contradict a claim.
- RDF 1.1 skolemization (§3.5) is stated informally ("does not appreciably change the
  meaning"), so it makes no precise claim to check; the precise lemma is in RDF Semantics
  (other auditor).

## Candidates rejected

- RDF 1.1 dataset isomorphism (§4.1): item 6 is malformed and the "nodes" of a dataset are
  undefined (on a literal reading a blank graph name of an empty named graph is not a node,
  so a dataset would not be isomorphic to itself). KNOWN as RDF 1.1 erratum 27
  (public-rdf-comments 2019Aug/0000), fixed in RDF 1.2 §4.1; not formalised.
- N-Triples canonical form not unique (line terminators): KNOWN, RDF 1.1 errata 32, 33,
  fixed in RDF 1.2.
- N-Triples grammar error and blank-node-label misalignment with Turtle: KNOWN, errata 24, 30.
- RDFC-1.0 code point vs UTF-16 order: spec is precise ("Unicode code point order"); only the
  test suite lacks a case (w3c/rdf-canon #232, #234). Not a spec defect.
- Direct Mapping "for each column in the primary key, in order": order is the declared PK
  order (asked in public-rdb2rdf-comments 2012Aug/0002 and answered). Not a defect.
- Direct Mapping §2.5 example row IRI uses '.' instead of ';' between PK columns: editorial (informative example).
- Direct Mapping and SQL collations (case-insensitive keys, 'a' vs 'a '): §3 takes the object
  from the referenced row, so FK value 'BOB' referring to key 'bob' still gives the right
  IRI; Appendix B does the same. No disagreement.

## Not covered

- Turtle and N-Triples grammars beyond the errata list (PN_LOCAL edge cases, `1.` vs
  statement terminator, escapes in IRIs) were not examined line by line.
- R2RML beyond §7.3 and §10.2.
- RDF 1.1 datatype lexical-to-value mappings versus XSD: not examined.
- Full transcription of RDFC-1.0 §4.8.3 (Hash N-Degree Quads) and §4.4.3 steps 5.3/5.4 in Lean (RDFMODEL-4 Lean gap).
- No implementation test cases were written or run.
