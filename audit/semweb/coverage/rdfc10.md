# RDF Dataset Canonicalization (RDFC-1.0): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RDF Dataset Canonicalization: A Standard RDF Dataset Canonicalization Algorithm | W3C Recommendation 21 May 2024 (REC-rdf-canon-20240521) | https://www.w3.org/TR/rdf-canon/ | `$DATA/semweb-audit-scratch/full/rdfc10/src/rdf-canon.html` (text: `rdf-canon.txt`) |
| Open Errata for RDF-CANON | fetched 10 Dec 2026; the static page lists no errata (the list is filled in by script from the GitHub issue tracker) | https://w3c.github.io/rdf-canon/errata/ | `.../src/errata.html`, `errata.txt` |
| RDFC-1.0 test suite (manifest and all 128 non-empty `.nq` files) | fetched 10 Dec 2026 | https://w3c.github.io/rdf-canon/tests/ | `.../src/tests/` |

Lean module: `Owl2Verify/SemWeb/Full/Rdfc10.lean`, namespace `Owl2Verify.SemWeb.Full.Rdfc10`. Since the
completion pass it only imports its parts under `Owl2Verify/SemWeb/Full/Rdfc10/`: `Core` (the
translation of RDFC-1.0 and the examples), `Validation` (RDFMODEL-4, every-hash results, test
suite sample; the only part importing the earlier fragment module `Owl2Verify.SemWeb.RdfModel`),
`NQuads` (step 1: the N-Quads grammar), `Utf8` (the §3.2 UTF-8 note), `Urgna2012` (Appendix C),
`Checks` (completion-pass checks). Declaration names are unchanged.

Also used: RDF 1.1 N-Quads (W3C Recommendation 25 February 2014, https://www.w3.org/TR/n-quads/)
and RDF 1.1 N-Triples §4 (Canonical N-Triples), saved for the Turtle-family translation under
`$DATA/semweb-audit-scratch/full/turtle-family/src/`; official map-test results
(`testNNN-rdfc10map.json`, fetched 11 Dec 2026) under `.../full/rdfc10/complete/maps/`.

## Summary

- Inventory (after the December 2026 completion pass): 120 items (one table row each). Full: 109.
  Simplified: 5. Parameter: 3. Omitted: 3. (Before: 105 items; 92 / 6 / 3 / 4.)
- Lean: 2,829 lines in 7 files (before: 1,492 in one; about 330 of the new lines are test files
  stored as code points); 76 theorems and 23 examples (before: 40 and 3), all proved (`decide`,
  `decide +kernel`, `rfl`, `omega`, short inductions); no `sorry`, no axioms beyond
  `propext`/`Classical.choice`/`Quot.sound`.
- Step 1 is now included: `canonicalizeDoc` takes an N-Quads document (the grammar of RDF 1.1
  N-Quads transcribed) and returns the canonical N-Quads text; on eight official test files it
  returns the official output text exactly.
- The whole algorithm runs as one total Lean function, `canonicalize : Params → Dataset →
  Except CanonError Str` (steps 1-7 of §4.4.3, with Issue Identifier, Hash First Degree Quads,
  Hash Related Blank Node, Hash N-Degree Quads with the permutation search and both early exits,
  and canonical N-Quads serialization with the Appendix A escaping rules).
- Validation beyond the proofs (evaluation, not proof): with a SHA-256 written in Lean (from the
  earlier module) plus UTF-8 encoding, plugged in as the hash parameter, the translation
  reproduces the official output of all 63 SHA-256 evaluation tests of the test suite, raises the
  poison error on the negative test 074, and reproduces the hashes printed in the specification's
  examples and logs.

Three most important limits, in plain words:
1. The hash function is a parameter. Apart from a few results proved for every hash function
   (Examples 5-7), the proofs use a stand-in (the identity function), so
   proved canonical labels differ from the official ones whenever they depend on the order of
   SHA-256 values. Agreement with the official test vectors was only evaluated, not proved
   (the kernel cannot evaluate SHA-256 in reasonable memory).
2. Nothing general is proved about the algorithm: not that it terminates within its recursion
   bound, not that it labels every blank node, not that the early exits are harmless, and not
   the §3.1 claim that it gives equal output exactly for isomorphic datasets (that claim is
   false: the earlier audit's counterexample, RDFMODEL-4, is reproduced here). These hold only
   on the checked examples.
3. Where the text leaves a choice open, one choice is fixed: the order of results with equal
   N-degree hashes (step 5.3) and of permutations (step 5.4), and the treatment of blank lines in
   N-Quads input. IRI syntax (RFC 3987) is not checked beyond the scheme.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| §2 | conforming processor: "can generate the canonical n-quads form of an input dataset consistent with the algorithms" | `canonicalize` | full | the conformance target is the output of `canonicalize` |
| §2 | "implementations MUST strictly conform to the steps outlined in these algorithms" | whole module | full | steps transcribed in order, numbered in comments |
| §3.1 | canonical n-quads form (graph name like subject, LF terminator) | `quadNQ` | full | |
| §3.1 | canonicalization function: maps datasets into isomorphic datasets; "same canonical result if and only if they are isomorphic" | — | omitted | a stated claim, not a definition; not proved; false in general (`rdfmodel4_reproduced`) |
| §3.1 | partial canonicalization function (may not terminate in reasonable time) | `CanonError`, `Guard` | full | modelled as a run that may end in an error |
| §3.1 | canonicalized dataset (input dataset, input blank node identifier map, issued identifiers map) | `CanonicalizedDataset` | full | |
| §3.1 | "A concrete serialization of a canonicalized dataset MUST label all blank nodes using the canonical blank node identifiers" | `serializedCanonicalForm`, `canonicalLabel`, `allLabelled` | full | fallback to the input identifier if a label were missing; `allLabelled` checked on examples |
| §3.1 | gossip path | `hashNDegreeQuads` (`path`) | full | the text defines it informally; its encoding as a string is the `path` variable |
| §3.1 | hash: lowercase hexadecimal representation of a digest | `HashAlgorithm.digest`, `HashAlgorithm.LowerHex` | parameter | property stated as a `Prop`; stand-in `idHash` does not satisfy it |
| §3.1 | hash algorithm: SHA-256 default; MUST support SHA-256 and SHA-384, parameterised | `HashAlgorithm`, `Params.hash` | parameter | SHA-256/384 not implemented in the module |
| §3.1 | identifier issuer | `IdentifierIssuer` | full | |
| §3.1 | input blank node identifier map | `Term.blank`, `inputBlankNodeIdentifierMap` | simplified | blank nodes are represented by their identifiers, so the map is the identity. Exact for N-Quads input (step 1 keeps the document's labels); the other case, "identifiers are assigned arbitrarily for each blank node … not previously identified", cannot arise because Lean values have no blank nodes without an identifier |
| §3.1 | input dataset | `Dataset` | full | |
| §3.1 | mention (subject, predicate, object or graph name) | `Quad.components`, `mentions` | full | |
| §3.1 | mention set Q[n] | `mentionSet`, `CanonicalizationState.quadsFor` | full | |
| §3.1 | quad | `Quad` | full | |
| §3.2 | blank node | `Term.blank` | full | |
| §3.2 | blank node identifier (string; `_:` prefix in concrete syntax) | `Term.blank`, `termNQ` | full | stored without `_:`; `_:` added on serialization |
| §3.2 | default graph | `Quad.graphName = none` | full | |
| §3.2 | graph name | `Quad.graphName` | full | |
| §3.2 | IRI (conforms to RFC 3987) | `Term.iri` | simplified | IRI syntax not checked (any string) in the algorithm; the N-Quads parser checks the IRIREF characters and the scheme only. Full RFC 3987 syntax is another specification |
| §3.2 | object, predicate, subject | `Quad` fields, `Quad.wf` | full | RDF 1.1 position restrictions in `Quad.wf` |
| §3.2 | RDF dataset "considered to be a set of quads" | `Dataset`, `Dataset.toSet` | full | list read as a set; duplicates removed before step 2 |
| §3.2 | RDF graph, RDF triple | `Quad` with `graphName` | full | a graph is the quads with one graph name |
| §3.2 | literal (via [RDF11-CONCEPTS]; used by Appendix A) | `Term.literal`, `Term.wf` | full | |
| §3.2 | string: sequence of Unicode characters | `Str` (list of code points), `isUnicodeScalar` | full | |
| §3.2 | true and false | `Bool` | full | |
| §3.2 | Unicode code point order (total order comparing code points) | `Params.lt`, `cpLt`, `IsStrictTotalOrder`, `cpLt_isStrictTotalOrder` | parameter | reference implementation proved to be a strict total order |
| §3.2 | note: UTF-8 byte order equals code point order | `utf8`, `utf8Encode`, `utf8_order_eq_codepoint_order` | full | proved for all strings of code points up to U+10FFFF (UTF-8 from RFC 3629 §3) |
| §4.2 | canonicalization state | `CanonicalizationState` | full | |
| §4.2 | blank node to quads map | `CanonicalizationState.blankNodeToQuads` | full | ordered map, keys in order of first appearance |
| §4.2 | hash to blank nodes map | `CanonicalizationState.hashToBlankNodes` | full | |
| §4.2 | canonical issuer, prefix c14n | `CanonicalizationState.canonicalIssuer`, `initState` | full | |
| §4.3 | identifier prefix | `IdentifierIssuer.identifierPrefix` | full | |
| §4.3 | identifier counter, initialised to 0 | `IdentifierIssuer.identifierCounter`, `IdentifierIssuer.new` | full | |
| §4.3 | issued identifiers map (ordered) | `IdentifierIssuer.issuedIdentifiersMap` | full | |
| §4.4 | "converts an input dataset into a canonicalized dataset or raises an error if the input dataset is determined to be overly complex" | `canonicalizeDataset` | full | |
| §4.4.3 | "Implementations MUST defend against potential denial-of-service attacks by raising suitable exceptions and terminating early" | `Guard`, `Budget`, `tickCall`, `tickPerm`, `CanonError` | full | budget of N-degree calls (per blank node, as the Note suggests) and of permutations; limits are parameters |
| §4.4.3 | Note: limit calls to Hash N-Degree Quads based on number of blank nodes | `initialBudget` | full | |
| §4.4.3 | step 1: create the canonicalization state | `initState` | full | |
| §4.4.3 | step 1: "If the input dataset is an N-Quads document, parse that document … retaining any blank node identifiers used within that document in the input blank node identifier map" | `canonicalizeDatasetDoc`, `canonicalizeDoc`, `NQuads.parseNQuads`, `DocError` | full | the N-Quads grammar is transcribed (rows marked [N-QUADS] below); labels are kept as the blank nodes' identifiers |
| [N-QUADS] §4 | [1] nquadsDoc ::= statement? (EOL statement)* EOL?; [8] EOL ::= [#xD#xA]+ | `NQuads.nquadsDoc`, `NQuads.statementsAfter`, `NQuads.mergeEols` | full | `mergeEol = false` is the literal grammar (rejects comment-only lines, RDF 1.1 erratum 24); `true`, used by step 1, merges EOLs separated by white space/comments (Observation 10) |
| [N-QUADS] §4, §5.2 | [2] statement ::= subject predicate object graphLabel? '.'; triple added to the named graph or the default graph | `NQuads.statement` | full | |
| [N-QUADS] §4 | [3] subject, [4] predicate, [5] object, [6] graphLabel | `NQuads.nodeTerm`, `NQuads.predTerm`, `NQuads.objectTerm` | full | |
| [N-QUADS] §4, §5.1 | [7] literal, [144s] LANGTAG; literal constructor (rdf:langString with LANGTAG, xsd:string by default) | `NQuads.objectTerm`, `NQuads.readLang` | full | |
| [N-QUADS] §4, §5.1 | [10] IRIREF, [11] STRING_LITERAL_QUOTE; "with the escape sequences unescaped" | `NQuads.readIri`, `NQuads.readString`, `NQuads.isIriChar`, `NQuads.isStringChar` | full | |
| [N-QUADS] §4 | [12] UCHAR, [153s] ECHAR, [162s] HEX | `NQuads.readUchar`, `NQuads.echarVal`, `NQuads.readHex`, `NQuads.isHex` | full | the value of a UCHAR must be a Unicode scalar value (the grammar is silent; Observation 10) |
| [N-QUADS] §4, §2.4 | [141s] BLANK_NODE_LABEL, [157s] PN_CHARS_BASE, [158s] PN_CHARS_U, [160s] PN_CHARS | `NQuads.readBnode`, `NQuads.isPnCharsBase`, `NQuads.isPnCharsU`, `NQuads.isPnChars` | full | trailing '.' given back to the statement terminator (longest valid token) |
| [N-QUADS] §4 | white space (tab, space) between terminals; comments '#' to end of line "treated as white space"; code points only U+0-U+10FFFF | `NQuads.tokenize`, `NQuads.skipComment`, `NQuads.parseNQuads` | full | tokenizer fuel = input length + 1 (each step consumes a character) |
| [N-QUADS] §2.2 | "IRIs may be written only as absolute IRIs" | `NQuads.hasScheme` | simplified | only the scheme part of RFC 3987 absolute-IRI syntax is checked (the rest is RFC 3987 in full) |
| §4.4.3 | step 2 / 2.1: blank node to quads map | `initState`, `Quad.blankIds` | full | "each blank node" read as each distinct blank node (Observation 1) |
| §4.4.3 | step 3 / 3.1 / 3.2: first degree hashes into hash to blank nodes map | `step3` | full | |
| §4.4.3 | step 4 (code point ordered by hash) | `step4` | full | |
| §4.4.3 | step 4.1: skip lists with more than one entry | `step4` | full | |
| §4.4.3 | step 4.2: issue canonical identifier | `step4` | full | |
| §4.4.3 | step 4.3: remove the map entry | `step4`, `OMap.erase` | full | |
| §4.4.3 | step 5 (code point ordered by hash) | `step5` | full | |
| §4.4.3 | step 5.1: hash path list | `step5` | full | |
| §4.4.3 | step 5.2.1: skip nodes with a canonical identifier | `step5` | full | |
| §4.4.3 | step 5.2.2: temporary issuer with prefix b | `step5` | full | |
| §4.4.3 | step 5.2.3: issue b[n] | `step5` | full | |
| §4.4.3 | step 5.2.4: run Hash N-Degree Quads, append result | `step5` | full | recursion bound: number of blank nodes + 1 (modelling fuel) |
| §4.4.3 | step 5.3: results "code point ordered by the hash in result" | `step5`, `sortBy` | simplified | ties (equal hashes) keep list order: one conformant choice, the text gives none (Observation 2) |
| §4.4.3 | step 5.3.1: issue canonical identifiers in issuance order | `step5` | full | |
| §4.4.3 | step 6: add issued identifiers map to the canonicalized dataset | `canonicalizeDataset` | full | |
| §4.4.3 | step 7: return serialized canonical form (or the canonicalized dataset) | `canonicalize`, `canonicalizeDataset` | full | |
| §4.5.2 | Issue Identifier steps 1-5 | `issueIdentifier` | full | returns the updated issuer instead of mutating it |
| §4.6.3 | input: canonicalization state and reference blank node identifier | `hashFirstDegreeQuads` | full | |
| §4.6.3 | step 1: nquads list | `firstDegreeNQuads` | full | |
| §4.6.3 | step 2: quads from the map entry | `firstDegreeNQuads`, `quadsFor` | full | |
| §4.6.3 | step 3 / 3.1 / 3.1.1 / 3.1.1.1: serialize with a / z | `firstDegreeLabel`, `quadNQ` | full | |
| §4.6.3 | step 4: sort nquads in code point order | `hashFirstDegreeQuadsInput` | full | |
| §4.6.3 | step 5: hash of sorted concatenation | `hashFirstDegreeQuads` | full | |
| §4.7.3 | inputs (state, related, quad, issuer, position) | `hashRelatedBlankNodeInput` | full | |
| §4.7.3 | step 1: input := position | `Position.toStr`, `hashRelatedBlankNodeInput` | full | |
| §4.7.3 | step 2: if position is not g, append `<` predicate `>` | `hashRelatedBlankNodeInput`, `predicateValue` | full | |
| §4.7.3 | step 3: canonical identifier, else issuer's identifier, with `_:` | `hashRelatedBlankNodeInput` | full | |
| §4.7.3 | step 4: otherwise the first degree hash of related | `hashRelatedBlankNodeInput` | full | recomputed (the text allows reuse) |
| §4.7.3 | step 5: hash of input | `hashRelatedBlankNode` | full | |
| §4.8.1 | (informative) "shortest" gossip path: length first, then code point order | `Checks.shorterLt`, `Checks.shorterLt_eq_cpLt_of_length` | full | agrees with the step 5.4.6 order on equal lengths (Observation 4) |
| §4.8.3 | inputs and outputs (hash and issuer) | `hashNDegreeQuads` | full | |
| §4.8.3 | step 1: map H[n] | `relatedHashMap` | full | |
| §4.8.3 | step 2: quads of identifier | `relatedHashMap` | full | |
| §4.8.3 | step 3 / 3.1: components s, o, g that are blank and not identifier | `relatedHashMap` | full | |
| §4.8.3 | step 3.1.1: Hash Related Blank Node with position | `relatedHashMap` | full | |
| §4.8.3 | step 3.1.2: add hash ↦ related to H[n] | `relatedHashMap`, `OMap.append` | full | |
| §4.8.3 | step 4: data to hash | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5: H[n] code point ordered by related hash | `hashNDegreeQuads`, `sortBy` | full | keys are distinct, so no ties |
| §4.8.3 | step 5.1: append related hash | `hashNDegreeQuads` | full | |
| §4.8.3 | steps 5.2, 5.3: chosen path, unset chosen issuer | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4: for each permutation p | `hashNDegreeQuads`, `permutations` | simplified | the enumeration order is not given by the text; a fixed one is used (Observation 3) |
| §4.8.3 | steps 5.4.1-5.4.3: issuer copy, path, recursion list | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4.4.1: canonical identifier into path | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4.4.2.1: recursion list | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4.4.2.2: issue temporary identifier into path | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4.4.3: early exit | `shouldSkip`, `hashNDegreeQuads` | full | can be switched off (`Params.earlyExit`) only to compare |
| §4.8.3 | step 5.4.5.1: recursive call with issuer copy | `hashNDegreeQuads` | full | depth fuel; exhaustion raises `depthExceeded` (never on checked inputs) |
| §4.8.3 | steps 5.4.5.2-5.4.5.4: identifier, `<hash>`, issuer copy := result issuer | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4.5.5: early exit | `shouldSkip`, `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.4.6: choose path if empty or smaller | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.5: append chosen path | `hashNDegreeQuads` | full | |
| §4.8.3 | step 5.6: replace issuer by chosen issuer | `hashNDegreeQuads` | full | the chosen issuer is always set (first permutation cannot be skipped); `none` case keeps issuer |
| §4.8.3 | step 6: return issuer and hash of data to hash | `hashNDegreeQuads` | full | |
| §5 | serialized canonical form: canonical n-quads lines, sorted in code point order, concatenated | `serializedCanonicalForm` | full | |
| §5 | blank nodes MUST use the canonical labels of the issued identifiers map | `canonicalLabel` | full | |
| §5 | media type application/n-quads | — | omitted | no formal content beyond naming the format |
| App. A | "White space MUST NOT be used except after subject, predicate, object, and graphLabel, each … a single space" | `quadNQ` | full | |
| App. A | xsd:string literals without datatype IRI | `termNQ` | full | |
| App. A | HEX only digits and uppercase A-F | `hexUpper`, `uchar4` | full | |
| App. A | ECHAR for BS, HT, LF, FF, CR, `"`, `\` | `escapeChar` | full | |
| App. A | UCHAR (lowercase `\u`, 4 HEX) for U+0000-0007, VT, U+000E-001F, DEL, non-[XML11] Char | `escapeChar`, `isXml11Char`, `uchar4` | full | |
| App. A | all other characters native | `escapeChar` | full | |
| App. A | EOL is a single LF; final EOL provided | `quadNQ` | full | |
| App. A | "Each code point can be represented by only one of UCHAR, ECHAR, or unencoded character" (IRIREF) | `termNQ` | full | native characters: Appendix A "updates and extends Canonical N-Triples", whose rule "Characters MUST NOT be represented by UCHAR" covers IRIREF (Observation 5, review NSYN-16); test 060 confirms |
| App. A (via [N-TRIPLES] §4) | inherited Canonical N-Triples layout: "There MUST be no comments" | `quadNQ` | full | the serializer writes no comments |
| App. B | URDNA2015: "some control characters were previously represented without escaping" (informative) | — | omitted | the text does not say which characters, so the older form cannot be transcribed from it (review XRDF-24, confirmed narrow: the set is recoverable only from the Working Group record, w3c/rdf-canon PR 167, which is not the specification text) |
| App. C | URGNA2012 bullet 1: graph-name blank nodes serialized as `g` instead of `z` in Hash First Degree Quads (informative) | `Urgna2012.quadNQFirstDegree`, `Urgna2012.hashFirstDegreeQuads` | full | the reference node keeps `a` (literal reading of "instead of z") |
| App. C | bullet 2: predicate not delimited by `<` and `>` in Hash Related Blank Node | `Urgna2012.hashRelatedBlankNodeInput` | full | |
| App. C | bullet 3: direction `p` (related node is subject) / `r` (object) instead of position | `Urgna2012.Direction` | full | |
| App. C | bullet 4: building H[n]: subject if a blank node other than identifier, otherwise object, otherwise next quad | `Urgna2012.relatedHashMap`, `Urgna2012.hashNDegreeQuads`, `Urgna2012.canonicalize` | full | the rest of the algorithm copied unchanged from `Core` |

Counts (after the completion pass): 120 rows; full 109, simplified 5 (input identifier map,
IRI syntax, step 5.3 ties, permutation order, absolute IRIs in N-Quads), parameter 3 (hash, hash
algorithm, code point order; the guard limits are parameters too but the DoS requirement itself
is fully modelled), omitted 3 (the §3.1 "if and only if" claim, the media type, Appendix B).
Before the pass: 105 rows; full 92, simplified 6, parameter 3, omitted 4.

## Validation

Proved in Lean (stand-in hash `idHash` = identity unless stated):

- Spec examples, hash inputs exactly (hash-independent): Example 4 first degree inputs
  (`example4_first_degree_input`); Table 4 blank node to quads map
  (`table4_blank_node_to_quads`); Example 5 nquads for e0-e3 (`example5_first_degree_nquads`);
  Example 6 related input `o<http://example.com/#p>_:c14n0` and the first-degree variant
  (`example6_related_input`, `example6_related_input_unlabelled`); Example 9 first degree nquads
  (`example9_first_degree`); Example 10 first degree nquads (`example10_first_degree`).
- For every hash algorithm, every order and every guard (symbolic evaluation by `rfl`):
  Example 5 shared hash (`example5_shared_for_every_hash`); Example 6
  (`example6_every_params`); Example 7 results for e0 and e1, i.e.
  `H(H("o<…#p>_:c14n0") ++ "_:c14n0")` with issuer {e0: b0}, and the e1 analogue
  (`example7_e0_every_hash`, `example7_e1_every_hash`).
- Algorithm runs: Table 6/10 after step 4 (`table6_step4`); Example 7 with the stand-in
  (`example7_ndegree_e0`, `example7_ndegree_e1`); Example 2 final output exactly
  (`example2_canonical_form`); Example 3 canonical issuer (`example3_canonical_issuer`: e0 and e1
  swapped relative to the spec, as the stand-in orders the N-degree hashes the other way);
  Example 9 issuer and labels (`example9_ndegree_issuer`, `example9_canonical_issuer`); Example 10
  labels (`example10_canonical_issuer`); double circle issuer {e0: b0, e1: b1}
  (`double_circle_ndegree`, `double_circle_ok`).
- Official test suite sample: exact output for tests 002, 003, 005, 017, 021, 022, 043, 062
  (`testsuite_exact_small`) and the escaping test 060 (`testsuite_060_escaping`, 43 quads,
  hash-independent); output equal up to renaming of canonical labels for 020, 024, 063
  (`testsuite_up_to_labels`); negative poison test 074 raises an error (`testsuite_074_poison`).
- Guard: `guard_fires` (call and permutation budgets raise errors; no effect when step 5 is not
  needed). Early exits change nothing on all examples (`early_exit_irrelevant`).
- Structural facts: `cpLt_isStrictTotalOrder`; `issue_idempotent`; `issue_inv` (counter = number
  of issued identifiers); `sortBy_length`; `idHash_injective`; `example` for permutations of 3
  and the §4.3 "c14n1" example.

Added in the completion pass (December 2026), all proved:

- Step 1 and the N-Quads grammar: N-Quads Examples 1-3 and literal, escape, blank node label and
  error cases (examples in `NQuads.lean`, `NQuads.example1_comment`); parsing the verbatim test
  files 002, 003, 005, 017, 020, 043, 060, 062, 063 gives exactly the datasets transcribed by
  script in wave 1 (`parse_matches_transcribed_inputs`, one theorem per file). The verbatim
  files are stored as lists of code points (`raw002In`, …), not `String` literals: in Lean 4.36
  the kernel decodes a `String` literal's UTF-8 bytes, which for a few hundred characters costs
  gigabytes.
- The whole algorithm on documents, text in and text out (`canonicalizeDoc`): tests 002, 003, 005,
  017, 018 (self link, newly checked), 043, 062 (`testsuite_text_exact`) and 060
  (`testsuite_text_060`) give exactly the official output files; official outputs are fixed
  points (`testsuite_output_fixed_point`); a syntax error is reported as such.
- Official map tests 003m, 005m, 017m, 018m (`{"e0": "c14n0"}`, `maptests_single_node`);
  020m and 063m: the map relates exactly the official keys to exactly c14n0-c14n2
  (`maptests_diamond`; which key gets which label depends on the SHA-256 order of three unique
  first degree hashes).
- §3.2 UTF-8 note for all strings (`utf8_order_eq_codepoint_order`, with
  `cpLt_utf8_append`), UTF-8 of "aé€😀" (example).
- Example 9 corrected Table 27 (`example9_tie`).
- §4.8.1 "shortest" examples ("abc is shorter than bbc, whereas abcd is longer than bcd") and
  agreement with code point order on equal lengths (`shorterLt_eq_cpLt_of_length`).
- Appendix C (URGNA2012), hand-derived from the four bullets (no official URGNA2012 vectors):
  `urgna_first_degree_graph` (Example 10 with `_:g`), `urgna_related_input` (Example 6 without
  delimiters), `urgna_related_map_subject_only`, `urgna_runs` (all examples labelled).

Evaluated, not proved (scratch file
`$DATA/semweb-audit-scratch/full/rdfc10/scratch/sha3.lean`, compiled `#eval`): with
SHA-256 (the earlier module's `sha256`, applied to the UTF-8 encoding) as the hash parameter,
all 63 SHA-256 evaluation tests of the manifest give exactly the official output; test 074 is
rejected (`tooManyCalls`, 50 calls per blank node); the hashes printed in Examples 2-10 and in the
double-circle logs (60dc8fc7…, e332b4b5…, issuer {e0: b0, e1: b1}) are reproduced. Not run:
test 075 (SHA-384) and the map tests (`RDFC10MapTest`, JSON output).

## Stated claims not proved

- §3.1: "Two datasets produce the same canonical result if and only if they are isomorphic" and
  "The RDFC-1.0 algorithm implements a canonicalization function" — false in general;
  counterexample reproduced (`rdfmodel4_reproduced`).
- §4.4.3 step 7 Note: different implementations differ only "when there are isomorphisms in the
  dataset" — contradicted by the same counterexample.
- §4.4.1 step 5: "If more than one node produces the same N-degree hash, the order in which these
  nodes receive a canonical identifier does not matter" — contradicted by the same
  counterexample.
- §4.8.3 explanations of 5.4.4.3 / 5.4.5.5: the early exits only skip paths that would not be
  chosen (checked on examples only, `early_exit_irrelevant`; a short argument is in the
  Observations).
- Termination: the recursion depth of §4.8.3 is at most the number of blank nodes (used to size
  the fuel; not proved, exhaustion is reported as an error).
- Every blank node receives a canonical identifier after step 5 (checked on examples,
  `allLabelled`).
- §4.4.3 Note: "more than a couple of iterations on 4.8 Hash N-Degree Quads per blank node would
  be unusual" for typical datasets (a complexity remark; not formalised).
- §7.2 Note: the algorithm "is designed to cope with first-degree hash collisions" (no
  statement about collisions is formalised).

## Observations

1. **§4.4.3 step 2.1, one quad mentioning a blank node twice.** "For each blank node that is a
   component of Q, add a reference to Q from the map entry…". Read per component, a quad such as
   `_:e0 :p _:e0` would be added twice to e0's list and its line hashed twice in §4.6.3. Choice:
   each distinct blank node once (`Quad.blankIds`). The official test 018 ("self link") agrees
   with this reading (evaluated with SHA-256). Minor wording ambiguity; not in the earlier audit.
   Review: refuted, step 2 itself says "relating each blank node with the set of quads of which it
   is a component", so the quad is stored once (NSYN-12); the Lean reading (`Quad.blankIds`) is
   that one, and its doc comment now cites the sentence.
2. **§4.4.3 step 5.3, equal hashes.** "For each result in the hash path list, code point ordered
   by the hash in result" gives no order for equal hashes, and §4.4.1 says the order "does not
   matter". Choice: stable (hash path list order, which follows the input identifiers). It does
   matter: `rdfmodel4_reproduced` reproduces the earlier audit's RDFMODEL-4 (one dataset in two
   quad orders, two canonical forms) with this full translation, and `rdfmodel4_ndegree_tie`
   shows the tie. Already in the earlier audit (RDFMODEL-4, w3c/rdf-canon#233). Note: the earlier
   report calls this "step 5.4"; in the Recommendation it is step 5.3.
3. **§4.8.3 step 5.4, order of permutations.** "For each permutation p of blank node list" does
   not fix an enumeration order, and step 5.4.6 replaces the chosen issuer only when path is
   strictly smaller. Two permutations of unlabelled nodes can give the same path string (both
   start `_:b1_:b2…`) with different issuer copies; the issuer kept then depends on the
   enumeration order. For automorphic nodes this is harmless; otherwise it is another way the
   tie of Observation 2 can surface. Choice: the fixed order of `permutations`. Related to
   RDFMODEL-4; not separately in the earlier audit; no separate witness was sought.
4. **§4.8.1 (informative) "shortest" vs §4.8.3 step 5.4.6.** The overview defines the chosen
   path as shortest by length first, then code point order ("abcd is longer than bcd"), but the
   algorithm chooses "if … path is less than chosen path when considering code point order",
   under which "abcd" < "bcd". The normative algorithm was transcribed. The early exits
   (length ≥ and greater) are sound under the algorithm's order: a path that is greater and not a
   prefix of the chosen path stays greater under extension. New (informative text only).
5. **Appendix A, IRIREF.** "Each code point can be represented by only one of UCHAR, ECHAR, or
   unencoded character, where the relevant production allows for a choice", but the rules that
   follow cover only STRING_LITERAL_QUOTE; IRIREF also allows UCHAR and no rule is given. Choice:
   native characters (the test suite's test 060 expects this). New as far as checked here; not
   checked against the issue tracker. Review (NSYN-16, confirmed narrow, no effect for valid IRIs):
   Appendix A "updates and extends Canonical N-Triples in [N-TRIPLES]", and Canonical N-Triples
   says "Characters MUST NOT be represented by UCHAR"; read together, IRIREF uses native
   characters, so the row is now `full`. Only characters that are not valid in IRIs (DEL, C1
   controls, non-characters) leave room for doubt.
6. **§3.1 hash of a string.** The hash is applied to strings ("passing the sorted and concatenated
   nquads through the hash algorithm"), but the text never says how a string becomes bytes for
   SHA-256 (UTF-8 is mentioned only for comparison, §3.2). Choice: the hash is a function on
   strings; the SHA-256 evaluation used UTF-8, which matches the test suite (test 060 has
   non-ASCII characters). New, minor.
7. **Language tags are serialized as given.** RDF 1.1 allows tags to be lower-cased, so two
   conformant parsers can give canonical forms differing in tag case. In the earlier audit as
   RDFMODEL-5 (RDF 1.1 Concepts), not an RDFC-1.0 issue as such.
8. **Editorial errors in the examples** (checked by evaluation with SHA-256):
   - Example 7: the paragraph "af54b9512b…_:c14n1, which hashes to 767a5e66f5…" is spurious;
     the following paragraph's related hash b7956ea1d6… is right, but it says the data
     "hashes to fbc300de5a…" (e0's hash, Table 14); the correct value is 2c0b377baf… (Table 18).
   - Example 9: Table 22 gives the related hash a994e40b57… (the first degree hash of e1); the
     related hash is 3d96946f27…, as the following "data to hash" says. Table 27 "Result for e0"
     gives {e0: b0} and fbc300de5a… (copied from Example 7); the result is 39d609fcd8… with
     {e0: b0, e1: b1}. Captions of Tables 21 and 25 ("Hash for e2 related to e0") do not match the
     rows (related e3 / e1).
   - Example 8 writes `<http://example.com/p>` where Example 2 under the §1.3 directives
     (`BASE <http://example.com/>`, `PREFIX : <#>`) means `<http://example.com/#p>`.
   New (editorial); not in the earlier audit. Review (NSYN-19): confirmed by recomputing SHA-256;
   the Example 7 error was fixed in the editor's draft (w3c/rdf-canon PR 230, merged 20 Jan 2026);
   the Example 8 and 9 errors are still in the editor's draft of 10 Dec 2026. Added in the
   completion pass: in Example 9 the narration also swaps the nodes: the first call is announced
   for e0 but Tables 21-24 show e2/e3 ("Result for e2", issuer {e2: b0, e3: b1}), and the second
   call is announced for e2 but its result is captioned "Result for e0". Both readings give the
   same hash, 39d609fcd8…, because e0/e1 and e2/e3 are symmetric; `example9_tie` proves the
   corrected Table 27 shape (issuer {e0: b0, e1: b1}, same N-degree hash as e2) with the stand-in.
   Review (2nd round): CONFIRMED-NARROW (editorial), XRDF-18, for the narration swap (extends NSYN-19; still in
   the editor's draft of 11 Dec 2026).
9. **Generalized quads.** §3.1 "mention" includes the predicate, and §4.6.3 replaces "any
   component" that is a blank node, but §4.8.3 step 3.1 looks only at subject, object and graph
   name. For RDF 1.1 datasets (no blank predicates) the two agree; for generalized quads a blank
   predicate is hashed in first degree but never related. Choice: transcribed as written. New,
   outside RDF 1.1. Review: refuted, RDFC-1.0 is defined on RDF 1.1 datasets, where a blank
   predicate cannot occur (NSYN-20); no Lean theorem states it as a defect.
10. **N-Quads step 1: line structure and escape values** (completion pass). The N-Quads grammar
    "statement? (EOL statement)* EOL?" with "EOL ::= [#xD#xA]+" rejects a line holding only a
    comment or white space, including N-Quads' own Example 1 read with a second comment line
    (`NQuads.example1_comment`); and "UCHAR ::= '\u' HEX HEX HEX HEX | …" places no limit on the
    escaped value (a surrogate such as `\uD800`). Choice: step 1 merges EOLs separated only by
    white space and comments (as RDF 1.2 and every parser tested by the review do), and requires
    UCHAR values to be Unicode scalar values. Both are known for the Turtle family (RDF 1.1
    erratum 24, review NSYN-1; review NSYN-7); not RDFC-1.0 defects. Review (2nd round): KNOWN, XRDF-20
    (erratum 24 / NSYN-1 and NSYN-7; the review found canonicalisers diverging on comments and `"\uD800"`).
11. **Appendix C bullet 1, the reference node in graph-name position** (completion pass,
    informative text). "if any blank node was used in the graph name position in the quad, then
    the value was serialized using the special blank node identifier, g, instead of z" leaves
    open whether the reference blank node itself, when it is the graph name, keeps `a` or becomes
    `g`. Choice: keeps `a` ("instead of z" only replaces `z`). New, minor, informative only. Review (2nd
    round): CONFIRMED-NARROW, XRDF-21. The review adds that the bullet is read three ways (PyLD: every
    graph-name blank node is `g`; Ruby rdf-normalize: no `g` at all; this translation: `g` except the reference
    node) and that the appendix also says "Since URGNA2012 only canonicalized graphs, not datasets, there was
    no use of the graph name position", which sits badly with a graph-name rule. The Lean
    (`Urgna2012.quadNQFirstDegree`, `urgna_first_degree_graph`) was judged faithful as one choice; unchanged.
12. **Appendix A against Canonical N-Triples** (completion pass). Appendix A "updates and extends
    Canonical N-Triples", which says "Characters MUST NOT be represented by UCHAR" and "Within
    STRING_LITERAL_QUOTE, only the characters U+0022, U+005C, U+000A, U+000D are encoded using
    ECHAR", while Appendix A requires ECHAR also for BS, HT, FF and UCHAR for control characters.
    Choice: Appendix A wins wherever the two conflict ("updates"); the Canonical N-Triples rules
    are kept where Appendix A says nothing (IRIREF, no comments). Test 060 agrees. New, minor
    (a reading of "updates and extends", not a contradiction). Review (2nd round): refuted, XRDF-22: "updates
    and extends" settles the precedence (the ECHAR/UCHAR rules were made deliberately, w3c/rdf-canon PR 167),
    so Appendix A simply applies; four implementations follow it. No Lean text calls this a defect
    (`escapeChar` transcribes Appendix A).

## Completion pass (December 2026)

Corrections from the review (`audit/semweb/newdefects/rdf-syntax.md`, NSYN-12 to NSYN-20):
- Observation 1 (NSYN-12) refuted: noted in the observation; the doc comment of `Quad.blankIds`
  now cites step 2's "the set of quads of which it is a component" instead of calling the step
  ambiguous. The Lean behaviour was already the right one.
- Observation 9 (NSYN-20) refuted: noted; no Lean theorem claimed it as a defect.
- Observation 5 (NSYN-16): the review's reading via Canonical N-Triples ("Characters MUST NOT be
  represented by UCHAR") is adopted; the IRIREF row moves to `full`, the `termNQ` doc comment
  says so.
- Observation 8 (NSYN-19): review status added (Example 7 fixed in the editor's draft, PR 230);
  the Example 9 narration swap of e0/e2 is described, and the dangling reference to
  `example9_tie` in `example9_canonical_issuer`'s comment is now a real theorem (in `Checks`).
- Observation 4 (NSYN-15): unchanged; the review's argument that all paths of one permutation
  search have equal length is not machine-checked; `shorterLt_eq_cpLt_of_length` proves the
  two orders agree on equal lengths.

Rows moved:
- §4.4.3 step 1 (parse an N-Quads document): omitted → full (new part `NQuads`, with eight new
  [N-QUADS] rows full and one simplified, absolute IRIs checked by scheme only).
- §3.2 note on UTF-8 byte order: simplified → full (`utf8_order_eq_codepoint_order`, all strings).
- Appendix A IRIREF form: simplified → full (review NSYN-16).
- Appendices A/B/C row split: Appendix C (URGNA2012), four bullets, now full (new part
  `Urgna2012`); Appendix B stays omitted.

Rows added (re-inventory): the [N-QUADS] grammar rows (9), Appendix C bullets (4), Appendix B (1),
the inherited Canonical N-Triples "no comments" rule (1), §4.8.1 "shortest" (1). 105 → 120 rows.

Structure: the module was split (it had reached 1,492 lines): `Rdfc10.lean` now only imports
`Rdfc10/Core.lean` (the former lines 1-1044 unchanged apart from doc comments) and
`Rdfc10/Validation.lean` (the former rest), plus the new parts. No declaration was renamed or
removed. `testsuite_exact_small` and `testsuite_up_to_labels` are now assembled from one
theorem per test (`testsuite_exact_002`, …, `testsuite_up_to_labels_020`, …) with the same
statements, to keep each kernel check small enough for the machine's memory. For the same reason the
test-suite data definitions in `Validation` (`test002in`, …, `test074in`) now write their
strings with `cp! "…"`, a macro that turns a string literal into its list of code points when
the file is elaborated (same value as `str "…"`, checked on an example); in Lean 4.36 the
kernel otherwise decodes each `String` literal's UTF-8 bytes, at a cost of gigabytes.

What remains simplified or omitted, and why:
- input blank node identifier map (simplified): Lean values have no blank nodes without an
  identifier, so the "assigned arbitrarily" case cannot arise; for N-Quads input it is exact.
- IRI syntax per RFC 3987 and absolute IRIs in N-Quads (simplified): RFC 3987 is another
  specification in full; only IRIREF characters and the scheme are checked.
- step 5.3 ties and the order of permutations in step 5.4 (simplified): the text gives no
  order (Observations 2 and 3; w3c/rdf-canon#233); one conformant choice is fixed.
- the §3.1 "if and only if" claim (omitted): a stated claim, false (`rdfmodel4_reproduced`).
- the media type (omitted): no formal content.
- Appendix B, URDNA2015 (omitted): the text does not say which characters were escaped
  differently.
- parameters unchanged: hash algorithm (SHA-256/384 are FIPS 180-4, not transcribed; SHA-256 was
  used only in scratch evaluation), code point order, guard limits.

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-rdf.md` (XRDF-n); XRDF-18, 20, 21, 22 and 24 concern this module.

Corrections:
- XRDF-22 (Observation 12, refuted): "Review (2nd round): refuted" added. The Lean (`escapeChar`, `termNQ` in
  the Core part) transcribes Appendix A and cites "updates and extends" as the rule of precedence; no doc
  comment calls the relation to Canonical N-Triples a defect, so no Lean change.
- XRDF-21 (Observation 11, CONFIRMED-NARROW): the two other readings found in implementations and the
  appendix's own sentence about graph names are added to the observation; the Lean choice is kept.
- XRDF-24 (Appendix B row, CONFIRMED-NARROW): the note now says that the characters are recoverable only from
  the Working Group record, not from the text; the row stays omitted.
- Review status added to Observations 8 (CONFIRMED-NARROW, XRDF-18) and 10 (KNOWN, XRDF-20).

Reviewer claims not followed: none. No Lean file of this module needed a change, so none was edited or
recompiled.

Rows moved to full: none. Remaining, with reasons: simplified (5) input blank node identifier map (Lean values
have no unnamed blank nodes), IRI syntax per RFC 3987 and absolute IRIs in N-Quads (another specification),
step 5.3 ties and step 5.4 permutation order (the text gives no order; Observations 2 and 3); omitted (3) the
§3.1 "if and only if" claim (false, `rdfmodel4_reproduced`), the media type (no formal content), Appendix B
(the text does not name the characters); parameter (3) hash algorithm, code point order, guard limits.

Counts unchanged: 120 items; 109 full, 5 simplified, 3 parameter, 3 omitted.
