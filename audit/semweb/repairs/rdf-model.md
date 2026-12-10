# RdfModel: repairs and Lean coverage

Lean module: `Owl2Verify/SemWeb/RdfModel.lean`. All theorems named below are checked by the
kernel and depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| RDFMODEL-1 (App. A, keyless tables) | yes, for the value reading; plus proof that the occurrence reading agrees | yes, in general (all databases) | integer cells only; the value reading is one reading of informative text |
| RDFMODEL-2 (App. A drops triples) | yes, both syntaxes, both readings | yes, in general (same theorem) | integer cells only |
| RDFMODEL-3 (property IRI clash) | yes (witness) | on witness only | no general injectivity proof; percent-encoding is ASCII-only |
| RDFMODEL-4 (RDFC-1.0 two forms) | yes against a full transcription of the algorithm, but with an idealised hash (`id`) and a stable tie order | on the two witnesses only (all quad orders; all relabellings for the first) | SHA-256 not used in any proof (only evaluated); no general proof that the repaired algorithm is canonical |
| RDFMODEL-5 (language-tag case) | yes (witness) | on witness only | no general proof that lower-casing preserves RDF 1.2 term equality |

Gaps closed in this round:
- RDFMODEL-4: the whole of RDFC-1.0 (§4.4.3 steps 1-5, §4.5 Issue Identifier, §4.6.3,
  §4.7.3, §4.8.3 Hash N-Degree Quads with permutations, recursion and issuer copies, §5
  serialization) is now transcribed (Part 4 of the module). The kernel proves that one
  dataset, given in two quad orders, gets two different canonical forms
  (`rdfc10_two_canonical_forms`), and shows each step on the way: `rdfc10_step4`,
  `rdfc10_ndegree_tie` (equal Hash N-Degree Quads results for the non-automorphic n0, n1),
  `rdfc10_issuers_differ`. The second witness from the issue is covered too
  (`rdfc10_two_forms_iri_graph`).
- Check of the transcription (evaluation with `#eval`, not a proof; scripts and logs in
  `/mnt/data2/leechuck/semweb-audit-scratch/rdf-model/lean/`): with the SHA-256 included in the
  module, the transcription reproduces the expected output of all 37 applicable tests of the W3C
  RDFC-1.0 test suite. Applicable means no literals, at most 8 blank nodes, SHA-256, and no
  duplicate quads; test075 (SHA-384) and test077 (duplicate quads) were excluded. It also
  reproduces them with the input quads reversed. With SHA-256 the witness gets the same two forms
  across its 6 quad orders × 24 relabellings. The second witness gets two forms across its 120
  quad orders.
- RDFMODEL-1/2: a general theorem replaces the witness-only agreement: Appendix A, repaired,
  equals §3 on every database (`repair_dm_appendixA_eq_S3`).

Gaps left:
- Kernel proofs with SHA-256 itself run out of memory. A large part of the SHA-256 claim is
  still certified. Ties come from equal hash inputs (`rdfc10_ndegree_tie`), so any hash
  function keeps them. What changes with SHA-256 is only the order among distinct hashes. Even
  so, the SHA-256 statement rests on evaluation, not on a proof.
- Ties are broken by a stable sort, i.e. by input order. The spec does not say how to order
  equal hashes, so this is one conformant implementation. The theorem shows that this
  implementation violates §3.1. It does not show that every implementation does.
- No general correctness proof for the repaired RDFC algorithm, and none for RDFMODEL-3 or -5.

## RDFMODEL-1: Appendix A merges or mistypes keyless rows

- Status: informative text (Appendix A). Repair applies to Appendix A only.
- Amended text:
  - A [37], old: "if primaryKey(table(r)) ≠ ∅ then ... else a BlankNode unique to r". New:
    "if primaryKey(t) ≠ ∅ then ... else a BlankNode unique to this occurrence of r in body(t),
    where t is the table whose body is being traversed (two occurrences of equal rows, in the
    same or in different tables, get different blank nodes)".
  - A [21], old: "Given a row, table returns the table to which this row belongs." New: "Given
    a row occurrence in body(t), table returns t." (and A [42] and [44] pass t explicitly).
- Why this repair: it states the reading Appendix B already makes explicit (`card`, occurrence
  index V) and that §3 and every implementation use. Alternative rejected: deleting Appendix A.
  That is cleaner, but it loses the only set-based formal description.
- Compatibility: none for implementations; Appendix A changes from ambiguous to the §3 meaning.
- Lean: `repair_dm_appendixA_eq_S3` (with RDFMODEL-2's repair, Appendix A becomes §3 on every
  database); `dm_dup_occ_reading_agrees` (on the witnesses); the defect:
  `dm_dup_value_reading_not_iso`, `dm_twin_value_reading_not_iso`.

## RDFMODEL-2: Appendix A drops FK-column literals and FK-on-PK references

- Status: informative text (Appendix A).
- Amended text:
  - A [18], old: "Given a table, lexicals returns the set of columns that do not constitute a
    unary foreign key." New: delete [18].
  - A [44], first syntax, old: "⋃ { ⟦r, c⟧φlex | value(r, c) ≠ NULL | c ∈ lexicals(r) }". New:
    "⋃ { ⟦r, c⟧φlex | value(r, c) ≠ NULL | c ∈ header(table(r)) }".
  - A [44], second syntax, old: "∪ { literal_triple(R, A) ∣ A ≠ Null ∧ [A] ∉ R.ForeignKeys(T) }
    ∪ { reference_triple(As, T) ∣ noNULLs(T, As) ∧ As ≠ R.PrimaryKey ∣ As ∈ R.ForeignKeys(T)".
    New: "∪ { literal_triple(R, A) ∣ A ≠ Null } ∪ { reference_triple(As, T) ∣ noNULLs(T, As) ∣
    As ∈ R.ForeignKeys(T) }".
- Why this repair: it brings Appendix A in line with the WG decision on ISSUE-65 that is already
  in normative §3, in the §2.1 example and in Appendix B. Alternative rejected: changing §3. That
  would contradict the closed issue and all implementations.
- Compatibility: none for implementations (they follow §3).
- Lean: `repair_dm_appendixA_eq_S3` (general); the defect: `dm_people_not_iso`,
  `dm_student_not_iso`, `dm2_occ_reading_too`.

## RDFMODEL-3: literal and reference property IRIs coincide

- Status: normative (§3). No stated property is violated; the repair removes the ambiguity.
- Amended text, §3 "Definition literal property IRI", old: "the concatenation of: the
  percent-encoded form of the table name, the hash character '#', the percent-encoded form of
  the column name." New: "the concatenation of: the percent-encoded form of the table name, the
  hash character '#', the percent-encoded form of the column name, except that if the column
  name begins with the four characters 'ref-', the '-' among these is written as '%2D'."
- Why this repair: it changes only IRIs of columns whose names begin with `ref-`, which cannot be
  distinguished today. Alternative rejected: changing the reference marker to a character that
  is always escaped in column names (for example "#ref;"). That is cleaner, but it changes every
  reference property IRI in every deployed direct graph.
- Compatibility: direct graphs change only for columns named `ref-...`. R2RML's default mapping
  inherits the change.
- Lean: `repair_dm_property_iri` (on the witness the two IRIs now differ, and the other columns
  keep their IRIs). No general proof.

## RDFMODEL-4: RDFC-1.0 gives different canonical forms to isomorphic datasets

- Status: normative (§3.1 claim; §4.7.3 algorithm).
- Existing repair proposals (w3c/rdf-canon#233, open, ErratumRaised): P.-A. Champin, 1 Nov
  2026: (a) "amend step 5.3 ... to detect duplicate hashes ... then do something about it",
  e.g. "reject such graphs as 'poison'"; (b) for RDFC 2.0: "n-degree hash should use a
  serialization of the quad being considered, where the reference node is serialized as
  `_:a`, the related node (in the position being considered) is serialized using the same hash
  as currently, any other bnode is serialized as `_:z`". Hafeok (3 Nov 2026) showed the
  graph name must be included, which (b) does and "position of the reference node" alone does
  not.
- Amended text, §4.7.3, old: "Initialize a string input to the value of position. If position
  is not g, append <, the value of the predicate in quad, and > to input." New: "Initialize a
  string input to the value of position. Append to input the serialization of quad in
  canonical n-quads form, where the component of quad at position is serialized as described
  in the next two steps, every other component that is the blank node identified by the
  reference blank node identifier is serialized as _:a, and every other blank node component
  is serialized as _:z." (the following steps, which append `_:` plus the canonical or issued
  identifier or the first-degree hash, then produce the related node's serialization at that
  position). §4.8.3 passes the reference blank node identifier to §4.7.3.
- Why this repair: it adopts proposal (b), the only one that removes both known witnesses
  without rejecting legitimate symmetric datasets. Proposal (a) "reject as poison" would also
  reject automorphic ties, e.g. the spec's own double-circle example, whose tie is harmless.
- Compatibility: canonical forms change only for datasets whose blank nodes share a
  first-degree hash (only §4.8.3 uses §4.7.3). On the W3C suite (37 applicable tests,
  evaluated with SHA-256): 3 expected outputs change (test023, test038, test039); 34 are
  unchanged. Signatures over affected datasets made with RDFC-1.0 would not verify under the
  repaired algorithm, so it should be a new algorithm identifier (RDFC-1.1 or 2.0), not an
  erratum to RDFC-1.0.
- Lean: `repair_rdfc_witness` (repaired algorithm: one canonical form for all 6 quad orders
  of the witness and for all 144 order × relabelling variants), `repair_rdfc_iri_graph` (one
  form for all 120 quad orders of the second witness); the defect: `rdfc10_two_canonical_forms`,
  `rdfc10_two_forms_iri_graph`. Witness only: no general proof that the repaired algorithm is
  a canonicalization function.

## RDFMODEL-5: language-tag case

- Status: normative (RDF 1.1 Concepts §3.3); already repaired in RDF 1.2.
- Amended text: adopt RDF 1.2 Concepts §3.3 verbatim. Old (RDF 1.1): "Lexical representations
  of language tags MAY be converted to lower case." and "... the two language tags (if any)
  compare equal, character by character." New (RDF 1.2): "The two language tags are either
  both absent, or both present and compare equal, where this comparison is performed using
  ASCII case-insensitive matching" and "Such strings MAY be case normalized ... Alternatively,
  an implementation MAY preserve the case from the original representation, provided that it
  processes it in a case-insensitive manner."
- Why this repair: it is the published successor text and matches stores that normalise.
  It is sufficient for the witness, and no alternative is needed.
- Compatibility: RDF 1.1 graphs holding two literals that differ only in tag case now count
  as one triple.
- Lean: `lang_rdf12_repair`, `repair_lang_lowercasing` (witness only).
