# RDF Dataset Canonicalization (RDFC-1.0): Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RDF Dataset Canonicalization: A Standard RDF Dataset Canonicalization Algorithm | W3C Recommendation 21 May 2024 (REC-rdf-canon-20240521) | https://www.w3.org/TR/rdf-canon/ | `$DATA/semweb-audit-scratch/full/rdfc10/src/rdf-canon.html` (text: `rdf-canon.txt`) |
| Open Errata for RDF-CANON | fetched 10 Dec 2026; the static page lists no errata (the list is filled in by script from the GitHub issue tracker) | https://w3c.github.io/rdf-canon/errata/ | `.../src/errata.html`, `errata.txt` |
| RDFC-1.0 test suite (manifest and all 128 non-empty `.nq` files) | fetched 10 Dec 2026 | https://w3c.github.io/rdf-canon/tests/ | `.../src/tests/` |

Lean module: `Owl2Verify/SemWeb/Full/Rdfc10.lean`, namespace `Owl2Verify.SemWeb.Full.Rdfc10`
(imports the earlier fragment module `Owl2Verify.SemWeb.RdfModel`, only to restate its finding).

## Summary

- Inventory: 105 items (one table row each). Full: 92. Simplified: 6. Parameter: 3. Omitted: 4
  (one of which is the three informative appendices together).
- Lean: 1,492 lines; 40 theorems and 3 examples, all proved (`decide`, `decide +kernel`,
  `rfl`, short inductions); no `sorry`, no axioms beyond `propext`/`Classical.choice`/`Quot.sound`.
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
3. Parsing N-Quads input (step 1, "If the input dataset is an N-Quads document, parse that
   document") is left out: inputs are Lean values; the test files were converted by a script.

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
| §3.1 | input blank node identifier map | `Term.blank`, `inputBlankNodeIdentifierMap` | simplified | blank nodes are represented by their identifiers, so the map is the identity |
| §3.1 | input dataset | `Dataset` | full | |
| §3.1 | mention (subject, predicate, object or graph name) | `Quad.components`, `mentions` | full | |
| §3.1 | mention set Q[n] | `mentionSet`, `CanonicalizationState.quadsFor` | full | |
| §3.1 | quad | `Quad` | full | |
| §3.2 | blank node | `Term.blank` | full | |
| §3.2 | blank node identifier (string; `_:` prefix in concrete syntax) | `Term.blank`, `termNQ` | full | stored without `_:`; `_:` added on serialization |
| §3.2 | default graph | `Quad.graphName = none` | full | |
| §3.2 | graph name | `Quad.graphName` | full | |
| §3.2 | IRI (conforms to RFC 3987) | `Term.iri` | simplified | IRI syntax not checked (any string) |
| §3.2 | object, predicate, subject | `Quad` fields, `Quad.wf` | full | RDF 1.1 position restrictions in `Quad.wf` |
| §3.2 | RDF dataset "considered to be a set of quads" | `Dataset`, `Dataset.toSet` | full | list read as a set; duplicates removed before step 2 |
| §3.2 | RDF graph, RDF triple | `Quad` with `graphName` | full | a graph is the quads with one graph name |
| §3.2 | literal (via [RDF11-CONCEPTS]; used by Appendix A) | `Term.literal`, `Term.wf` | full | |
| §3.2 | string: sequence of Unicode characters | `Str` (list of code points), `isUnicodeScalar` | full | |
| §3.2 | true and false | `Bool` | full | |
| §3.2 | Unicode code point order (total order comparing code points) | `Params.lt`, `cpLt`, `IsStrictTotalOrder`, `cpLt_isStrictTotalOrder` | parameter | reference implementation proved to be a strict total order |
| §3.2 | note: UTF-8 byte order equals code point order | example after `cpLt_isStrictTotalOrder` | simplified | one pair checked (BMP vs astral, where UTF-16 differs) |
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
| §4.4.3 | step 1: "If the input dataset is an N-Quads document, parse that document" | — | omitted | N-Quads parsing is another specification; inputs are Lean values |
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
| App. A | "Each code point can be represented by only one of UCHAR, ECHAR, or unencoded character" (IRIREF) | `termNQ` | simplified | no rule is given for IRIREF; IRIs are written with native characters (Observation 5), which the test suite confirms |
| App. A, App. B, App. C | URDNA2015 relation, URGNA2012 differences (non-normative) | — | omitted | informative; URGNA2012's variant is not modelled |

Counts: full 92, simplified 6 (input identifier map, IRI syntax, the UTF-8 note, step 5.3
ties, permutation order, IRIREF form), parameter 3 (hash, hash algorithm, code point order; the
guard limits are parameters too but the DoS requirement itself is fully modelled), omitted 4
(the §3.1 "if and only if" claim, N-Quads parsing, the media type, the informative appendices).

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
   checked against the issue tracker.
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
   New (editorial); not in the earlier audit.
9. **Generalized quads.** §3.1 "mention" includes the predicate, and §4.6.3 replaces "any
   component" that is a blank node, but §4.8.3 step 3.1 looks only at subject, object and graph
   name. For RDF 1.1 datasets (no blank predicates) the two agree; for generalized quads a blank
   predicate is hashed in first degree but never related. Choice: transcribed as written. New,
   outside RDF 1.1.
