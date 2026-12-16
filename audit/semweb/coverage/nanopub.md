# Nanopublication Guidelines and Trusty URI Specification v1: Lean translation coverage

## Documents

- **Nanopublication Guidelines**, community working draft (main document),
  https://nanopub.net/guidelines/working_draft/, fetched 2026-12-12. The document carries no date
  of its own (its ReSpec configuration has `publishDate` commented out, so the rendered page shows
  the day it is viewed); the server reports it last modified on 10 December 2026, and the newest
  commit of its source repository is dated 13 April 2026. This saved version is the one
  translated. Section numbers follow the page as ReSpec renders it: 1 Introduction,
  2 Conformance (standard ReSpec text, empty in the source), 3 Basic Elements, 4 Nanopublication
  Ontology, 5 Well-formed Nanopublications, 6 Query Template, 7 Integrity Key, 8 Further
  Information, 9 References. (The document's own "the exemplary nanopublication from Section 5"
  confirms this numbering.)
- **Trusty URIs** home page, https://trustyuri.net/, fetched 2026-12-12 (only used for the
  pointer to the specification and its summary of the modules).
- **Trusty URI Specification, Version 1**, Tobias Kuhn, 23 February 2015,
  http://trustyuri.net/spec/v1.FADQoZWcYugekAb4jW-Zm3_5Cd9tmkkYEV0bxK2fLSKao.md (the Markdown file
  that is the permanent trusty URI; its SHA-256 matches its own artifact code), plus the rendered
  HTML version for comparison. Translated as far as nanopublications use it, which is all of it
  except the version-history remarks.
- **trustyuri-testsuite** (GitHub `trustyuri/trustyuri-testsuite`, branch master, fetched
  2026-12-12): file tree, and the files used for the test sample (FA `file1`, `file2`; RA
  `sorting1`, `nanopub1`, `literals1`, `language-de1`, `datatype-int1`, `datatype-string1`,
  `whitespace`).

Saved copies and scripts: `semweb-audit-scratch/full/nanopub/` (outside the repository): `src/`
(documents and test files), `scripts/gen_testdata.py` (turns the test files into Lean data),
`scripts/check_sha.py` and `evalcases.lean` (the SHA-256 check described under Validation).

## Summary

- 87 items in the inventory: 69 full, 2 simplified, 6 parameter, 0 omitted, 10 informative.
- Lean: 1,821 lines in 6 files (`Owl2Verify/SemWeb/Full/Nanopub.lean` and
  `Owl2Verify/SemWeb/Full/Nanopub/{Rdf,Guidelines,Trusty,Examples,TrustyExamples}.lean`);
  73 theorems and 15 examples, all kernel-checked (`decide +kernel` or short proofs). No `sorry`,
  `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`.
  `#print axioms` on 30 main theorems: only `propext`, `Classical.choice`, `Quot.sound` (one uses
  none).
- No other `Full/` module is imported. The `npcs%` string macro is a renamed, scoped copy of the
  `cs%` macro of `Full/Rdfa/Syntax.lean`; the small RDF model is written afresh.
- Three most important limits, in plain words:
  1. SHA-256 is a parameter. The Lean proofs say "if SHA-256 maps this string to that value, the
     URI is verified"; that real SHA-256 does so for the eight strings Lean computes (seven RA
     test-suite cases and the guidelines' trusty example) was checked with Python's `hashlib`,
     outside the kernel, and the SHA-256 values used for the FA cases come from `sha256sum`.
  2. The ontology's meaning is a fragment: only the forms the ontology uses (class declaration,
     sub-class, functional property, domain, range), interpreted over RDF terms, so distinct URIs
     denote distinct things. It is not OWL 2 semantics in general.
  3. The query template is transcribed by hand into a relation on quads and a filter with set
     semantics; there is no SPARQL parser or evaluator, and SPARQL's duplicate solutions are not
     kept. TriG syntax (recommended for writing nanopublications) is not modelled: all examples
     are entered as quads.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| G 1 | "A nanopublication consists of an assertion, the provenance of the assertion ... and the provenance of the whole nanopublication (called "publication info")" | `Nanopublication` | full | structure with the five URIs and three graphs |
| G 1 | informative remarks (purpose, trust, citation, related code) | — | informative | no formal content |
| G 2 | Conformance (ReSpec boilerplate; RFC 2119 keywords) | — | informative | ReSpec boilerplate, empty in the source; MUST/SHOULD are kept apart in the Lean names (`BasicElementsMust`, `BasicElementsShould`). |
| G 3 | "Each of the three parts ... is represented as an RDF graph" | `Graph`, `graphOf`, `inGraph` | full | |
| G 3 | "An RDF graph is a collection of RDF triples, which comprise of subject-predicate-object tuples" | `Triple`, `Triple.WF`, `Term`, `Literal` | full | RDF 1.1 position restrictions added as `Triple.WF` |
| G 3 | "We recommend using TriG syntax for writing nanopublications" | — | informative | Advice to authors on the serialisation syntax; no requirement on a nanopublication as a set of graphs. The examples are entered as quads. |
| G 3 | assertion graph "contains such statements that form the main claim"; two examples | `assertion1`, `assertion2` | informative | The sentence states no checkable constraint on the content of the assertion graph; the two examples are data (`assertion1`, `assertion2`). |
| G 3 | provenance graph "contains one or more RDF triples" | `ProvenanceNonEmpty` | full | |
| G 3 | "The provenance graph of a nanopublication MUST contain a link to the assertion graph identifier" | `ProvenanceLinksAssertion` | full | "link" read as the assertion URI in any position (Observation 4) |
| G 3 | meaning of provenance ("how this came to be", who, when, where) | — | informative | informative, no formal content |
| G 3 | publication information graph "contains one or more RDF triples" | `PubinfoNonEmpty` | full | |
| G 3 | "the subject of the triples in the publicationInfo graph MUST be the nanopublication URI" | `PubinfoSubjects` | full | conflicts with criterion 10 (Observation 5) |
| G 3 | publication information "SHOULD contain attribution and timestamp" | `PubinfoAttributionTimestamp`, `PubinfoVocab`, `defaultVocab` | parameter | which predicates count is not said; default: `dct:creator`, `prov:wasAttributedTo`, `pav:createdBy`, `pav:authoredBy` / `dct:created`, `prov:generatedAtTime` |
| G 3 | "linked to its parts via triples in an additional head graph" (four head triples) | `Nanopublication.head`, `Nanopublication.toQuads`, `Nanopublication.ofQuads` | full | |
| G 3 | the MUST and plain statements together; the SHOULD | `BasicElementsMust`, `BasicElementsShould`, `basic_implies_crit9_crit10` | full | |
| G 4 | namespace `http://www.nanopub.org/nschema` | `npNS` | full | with `#` as in the prefix (Observation 2) |
| G 4 | `np:Nanopublication rdf:type owl:Class` | `npOntology` row 1 | full | |
| G 4 | `np:Assertion rdfs:subClassOf rdfg:Graph` | `npOntology` row 2 | full | |
| G 4 | `np:Provenance rdfs:subClassOf rdfg:Graph` | `npOntology` row 3 | full | |
| G 4 | `np:PublicationInfo rdfs:subClassOf rdfg:Graph` | `npOntology` row 4 | full | |
| G 4 | `np:hasAssertion a owl:FunctionalProperty` | `npOntology` row 5 | full | |
| G 4 | `np:hasAssertion rdfs:domain np:Nanopublication` | `npOntology` row 6 | full | |
| G 4 | `np:hasAssertion rdfs:range np:Assertion` | `npOntology` row 7 | full | |
| G 4 | `np:hasProvenance a owl:FunctionalProperty` | `npOntology` row 8 | full | |
| G 4 | `np:hasProvenance rdfs:domain np:Nanopublication` | `npOntology` row 9 | full | |
| G 4 | `np:hasProvenance rdfs:range np:Provenance` | `npOntology` row 10 | full | |
| G 4 | `np:hasPublicationInfo a owl:FunctionalProperty` | `npOntology` row 11 | full | |
| G 4 | `np:hasPublicationInfo rdfs:domain np:Nanopublication` | `npOntology` row 12 | full | |
| G 4 | `np:hasPublicationInfo rdfs:range np:PublicationInfo` | `npOntology` row 13 | full | `npOntology_length` |
| G 4 | "defined by the following ontology using the Web Ontology Language (OWL)": meaning of the axioms | `Interp`, `Interp.satAxiom`, `Interp.satOntology`, `Interp.satGraph`, `EntailsType`, `wf_head_entails`, `wf_head_functional` | simplified | fragment semantics over RDF terms (limit 2) |
| G 5 | criterion 1, "consists of a set of RDF quads" | `QuadSet`, `Quad`, `Crit1` | full | |
| G 5 | criterion 2, context "specified as a valid URI (i.e. no null values)" | `Crit2`, `graphValid` | parameter | URI validity is the argument `validURI` (Observation 7); null context = `none` |
| G 5 | criterion 3, exactly one '[N] rdf:type np:Nanopublication [H]' | `Crit3`, `formType`, `Unique` | full | any subject and graph (Observation 8) |
| G 5 | criterion 4, exactly one '[N] np:hasAssertion [A] [H]' | `Crit4`, `formLink` | full | |
| G 5 | criterion 5, exactly one '[N] np:hasProvenance [P] [H]' | `Crit5` | full | |
| G 5 | criterion 6, exactly one '[N] np:hasPublicationInfo [I] [H]' | `Crit6` | full | |
| G 5 | criterion 7, "[N], [H], [A], [P], [I] must all be different" | `Crit7` | full | |
| G 5 | criterion 8, "All triples must be placed in one of [H] or [A] or [P] or [I]" | `Crit8` | full | |
| G 5 | criterion 9, "Triples in [P] have at least one reference to [A]" | `Crit9` (also `Crit9Each`) | full | collective reading; per-triple variant kept (Observation 4) |
| G 5 | criterion 10, "Triples in [I] have at least one reference to [N]" | `Crit10` (also `Crit10Each`) | full | as criterion 9 |
| G 5 | "MUST comply with all of the following criteria to be considered well-formed" | `WellFormedWith`, `WellFormed`, `candidateIds`, `wellFormedB`, `wellFormedB_iff`, `wellFormedWith_candidate` | full | decision procedure proved equivalent to the ten criteria |
| G 5 | the well-formed example in TriG | `Examples.Q1`, `Examples.np1` | full | |
| G 6 | the SPARQL query template | `branch1`, `branch2`, `QueryResult`, `queryTemplate`, `queryTemplate_spec`, `branch2B_iff` | simplified | transcribed by hand; set semantics (limit 3) |
| G 6 | "To extract an entire nanopublication from a triple store, the following ... can be used" | `query_extracts_all`, `queryTemplate_sub` | full | proved for every well-formed quad set (Observation 9 on shared stores) |
| G 7 | "an identifier that can be used to check if a nanopublication has changed, thus enforcing the immutability" | `integrity_same_string`, `integrity_detects_change`, `CollisionFree` | parameter | Equal `s` strings give the same key (no assumption); different `s` strings give different data parts under `CollisionFree sha`, the collision resistance of the hash as an explicit hypothesis. |
| G 7 | "Trusty URIs are the recommended way of assigning integrity keys to nanopublications" | `HasTrustyIntegrityKey` | full | [N] is a verified RA trusty URI of the quad set |
| G 7 | the example "after generating and attaching a trusty URI" | `Examples.Q6`, `Examples.Q6_wellFormed`, `Examples.this6_potential`, `TrustyExamples.ra_guidelines6` | full | its artifact code checked against SHA-256 outside Lean |
| G 8, 9 | Further Information, References | — | informative | no formal content |
| T Basics | Definition 1, Base64 characters and their values 0-63 | `base64Value`, `isBase64`, `base64Char`, `base64Value_char` | full | |
| T Basics | Definition 2, "ends with at least 25 Base64 characters" | `HasTrustyShape` | full | |
| T Basics | Definition 2, artifact code = characters after the last non-Base64 character | `artifactCode` | full | |
| T Basics | Definition 2, module identifier = first two characters | `moduleId` | full | |
| T Basics | Definition 2, data part; "identical to or contains a hash part" | `dataPart`, `hashPart` | full | for v1 modules hash part = data part |
| T Basics | "current modules only generate URIs with exactly 45 trailing Base64 characters" | `Module.dataLength`, `hashToData_length` | full | |
| T Basics | first character = type of content, second = version; data part may hold parameters | `Module`, `Module.id` | informative | Explanation of the module identifier; "other information such as parameters and sub-types" is permitted, not required, and the three modules of version 1 have only the hash (`Module`, `Module.id`). |
| T Basics | Definition 3, potential trusty URI | `PotentialTrusty`, `potentialB`, `potentialB_iff` | full | URI syntax is the argument `validURI` |
| T Basics | Definition 4, verified trusty URI and verified content | `VerifiedTrusty`, `verifiedB`, `verifiedB_iff`, `Artifact`, `moduleData` | full | |
| T Basics | appending a file extension; "easy to strip the extension" | `stripExtension` | informative | Convenience ("we can append"); the document gives no rule for extensions. `stripExtension` is one reading. |
| T Basics | trusty files | `IsTrustyFileName` | informative | Terminology for files named after a trusty URI; no requirement. `IsTrustyFileName` is one reading. |
| T Modules | "three modules available: FA, RA, and RB" | `Module`, `moduleOf` | full | |
| T FA | SHA-256 of the file bytes; name and metadata not considered | `dataFA`, `Sha256` | parameter | SHA-256 (FIPS 180-4) is a structure field |
| T FA | "Two zero-bits are appended ... transformed to Base64 ... The resulting 43 characters" | `hashToData`, `base64Digits`, `base64Decode` | full | |
| T FA | example suffix for empty files | `TrustyExamples.empty_file_suffix` | full | Observation 10 |
| T FA | suffix "has to be ... preceded by a non-Base64 character ... This applies to all modules" | `SuffixPrecondition`, `appendCode`, `artifactCode_append` | full | |
| T RA | RA works on RDF 1.1 content covering multiple named graphs | `Quad`, `Literal` | full | |
| T RA | self-references and URIs made of the trusty URI plus a suffix | `preprocess`, `TrustyExamples.r2_part` | full | |
| T RA | "Blank nodes are not supported and have to be skolemized" | `raSupported`, `skolemTerm`, `skolemQuad`, `dataRASkolem`, `skolem_supported` | parameter | Blank nodes are not hashed directly (`raSupported`); skolemisation is the argument `sk`, applied identically by producer and verifier (`dataRASkolem`), and no blank node remains in a supported position afterwards. |
| T RA | data is a set of named graphs; triples without graph in the graph named by the empty string | `dedup`, `graphStr` | full | |
| T RA | preprocessing: artifact code in URIs replaced by a blank character | `preprocess`, `replaceAll` | full | blank = U+0020 (Observation 12) |
| T RA | ordering rule 1, graph URIs | `cmpQuad` | full | |
| T RA | ordering rule 2, subject URIs | `cmpQuad` | full | |
| T RA | ordering rule 3, predicate URIs | `cmpQuad` | full | |
| T RA | ordering rule 4, non-literal object first | `cmpQuad` | full | |
| T RA | ordering rule 5, both URI objects | `cmpQuad` | full | |
| T RA | ordering rule 6, literal labels | `cmpQuad` | full | |
| T RA | ordering rule 7, literal without datatype identifier first | `cmpQuad` | full | language-tagged literals have no datatype identifier (Observation 13) |
| T RA | ordering rule 8, literal without language identifier first | `rule8`, `rule7`, `rule8_never_decides`, `cmpQuad` | full | Rule 8 is coded and proved to apply exactly when rule 7 does, with the opposite order; as rule 7 comes first it never decides (Observation 13). |
| T RA | ordering rule 9, datatype or language identifier | `cmpQuad` | full | language tags compared after canonicalisation (Observation 15) |
| T RA | lexicographic order on Unicode strings | `cmpStr`, `cmpStr_refl`, `cmpStr_swap`, `cmpStr_eq_iff` | full | |
| T RA | "the triples and graphs have to be sorted first" | `sortBy`, `insertBy`, `sortBy_length`, `mem_sortBy` | full | insertion sort |
| T RA | the string s: graph, subject, predicate, object, each followed by a newline | `quadStr`, `raString`, `termStr` | full | |
| T RA | literal without language tag: `^` datatype URI, blank, escaped string | `objStr` | full | datatype URI also preprocessed (Observation 14) |
| T RA | escaping: `\` to `\\`, newline to `\n` | `escapeLit` | full | |
| T RA | literal with language tag: `@`, canonicalised language string, blank, escaped string | `objStr`, `asciiLower` | parameter | canonicalisation is the argument `canonLang`; instance: ASCII lower case |
| T RA | SHA-256 of s in UTF-8, two zero bits, Base64 | `dataRA`, `utf8`, `utf8Char` | full | SHA-256 is the parameter of row "T FA" |
| T RB | one graph: "all triples have the trusty URI of the given resource as their graph URI" | `moduleData` (case `.RB`) | full | |
| T intro | version history; v1 not backward compatible with v0 for RA; future versions compatible | — | informative | no formal content |

Counts: 87 rows; full 68, simplified 9, parameter 4, omitted 6.

## Validation

Guidelines (all in `Nanopub/Examples.lean`, kernel-checked):

- §5 example: `Q1_ids` (the five identifiers), `Q1_wellFormed`, `Q1_each` (also the per-triple
  readings of criteria 9 and 10), `Q1_length`, `Q1_roundtrip` (`ofQuads` recovers it).
- §3 example graphs: `Q1_basic` (MUST and SHOULD statements); `np2_wellFormed` (the BRCA1
  assertion example in place of the first).
- §6: `Q1_query` (the query returns exactly the nine quads); general theorem `query_extracts_all`.
- §4: `Q1_entails` (instance of `wf_head_entails`: `:assertion` is an `np:Assertion` and an
  `rdfg:Graph` in every model); general theorems `wf_head_entails`, `wf_head_functional`.
- §7 example: `Q6_wellFormed`, `this6_potential`.
- Negative cases (expected values from the criteria): `no_provenance_link` (criterion 5),
  `default_graph_triple` (criterion 2), `second_type_quad` (criterion 3), `fifth_graph`
  (criterion 8), `shared_uri` (criterion 7); `wellFormed_but_not_basic` (Observation 5),
  `wellFormed_without_timestamp`, `empty_assertion_wellFormed` (Observation 6).

Trusty URI specification (in `Nanopub/TrustyExamples.lean`, kernel-checked):

- Definition 1: the boundary characters `A`, `Z`, `a`, `z`, `0`, `9`, `-`, `_` and five non-Base64 characters;
  `base64Value_char` for all 64 values.
- Definitions 2 and 3 on the document's URIs: `r1_parts`, `r1_potential`, `r2_part` (the
  `#Part1` suffix URI), `extension` (`.nq` extension and trusty file name), `undefined_module`,
  `short_data`.
- FA: `empty_file_suffix` (the document's suffix for empty files, from the FIPS 180-4 hash of
  the empty input); `fa_file1`, `fa_file2` (test suite `FA/valid` verified and `FA/invalid` not,
  given SHA-256 values computed with `sha256sum`); `spec_url` (the specification's own permanent
  URL encodes the SHA-256 of the saved file).
- RA ordering and serialisation, expected values worked out from the rules: rule 1 (empty graph
  name first), rule 4, rule 6, rule 7, rule 9; escaping; literal serialisation with `xsd:string`
  and a canonicalised tag; preprocessing of a self-reference; blank nodes rejected; the four
  lines for one quad.
- RA test-suite sample: `ra_sorting1`, `ra_nanopub1`, `ra_literals1`, `ra_languageDe1`,
  `ra_datatypeInt1`, `ra_datatypeString1`, `ra_whitespace`, and the guidelines' trusty example
  `ra_guidelines6`; plus `nanopub1_wellFormed`. Each RA theorem states: for every SHA-256
  function that hashes the UTF-8 bytes of the computed string to the value encoded in the URI,
  the URI is a verified trusty URI. **Outside Lean**, the strings were printed by
  `evalcases.lean` and hashed with Python `hashlib.sha256` (`scripts/check_sha.py`): all eight
  give exactly the artifact code of the test file (or of the guidelines' example). This is the
  real test of the ordering rules, the preprocessing (the blank character), the treatment of
  literals (including rule 7 on `literals1`, which has `"42"@en` next to `"42"^^xsd:int`), the
  escaping (`whitespace` has form feed, carriage return, tab, backspace and newline) and the
  removal of repeated quads (`sorting1`, `literals1`).

## Stated claims not proved

- Trusty URIs make artifacts "verifiable, immutable, and permanent"; "Changed content has a
  different hash and therefore a different URI"; Guidelines §7 "enforcing the immutability of
  nanopublications". All need collision resistance of SHA-256, which is not modelled; only
  `integrity_same_string` (same string, same verdict) is proved.
- RA is "hashed over sorted statements, so the serialization does not matter": that the sorted
  string does not depend on the order of the input list is not proved (it needs `cmpQuad` to be
  a total order on supported quads); `mem_sortBy` and `sortBy_length` only show that sorting
  keeps the elements.
- "Future versions are meant to stay fully backward compatible": not a formal claim.
- Guidelines §1, "The different levels of provenance enable users to assess the trustworthiness
  of data": informal.

## Observations

1. **Draft without a date.** "// publishDate: "2012-04-07"," (commented out in the ReSpec
   configuration), front matter. Choice: translated the copy fetched 2026-12-12, dated by the
   server's last-modified time. Narrow (document status). New.
2. **Namespace with and without `#`.** "The namespace http://www.nanopub.org/nschema." against
   "@prefix np: <http://www.nanopub.org/nschema#>.", §4. Choice: the prefix form with `#`, which
   is the one every example uses. Narrow (ontology file). New.
3. **Graph classes not declared.** "np:Assertion rdfs:subClassOf rdfg:Graph." (and the other two),
   §4: only `np:Nanopublication` is typed `owl:Class`; `np:Assertion`, `np:Provenance`,
   `np:PublicationInfo` and `rdfg:Graph` have no declaration, which OWL 2 DL requires. Choice:
   the RDFS reading, declarations impose nothing. Narrow (ontology file). New.
4. **"reference to" / "link to".** "Triples in [P] have at least one reference to [A]", §5 (and
   criterion 10); "MUST contain a link to the assertion graph identifier", §3. It is not said
   whether each triple or the graph as a whole must refer, nor in which position. Choice: the
   graph as a whole, any position (`Crit9`); the per-triple reading is kept as `Crit9Each`, and
   the document's examples satisfy both. Narrow (ambiguity). New.
5. **§3 and §5 disagree on publication information.** "In this case, the subject of the triples
   in the publicationInfo graph MUST be the nanopublication URI", §3, against criterion 10 "Triples
   in [I] have at least one reference to [N]", §5. A quad set with one triple about [N] and one
   about another subject in [I] is well-formed by §5 but breaks the §3 MUST
   (`Examples.wellFormed_but_not_basic`). Choice: both translated, separately
   (`PubinfoSubjects`, `Crit10`). Possible defect in normative text. New.
6. **Empty assertion graph.** §3 says the provenance and publication information graphs contain
   "one or more RDF triples" but says nothing like it for the assertion, and no criterion of §5
   asks for assertion triples; a nanopublication with no assertion triples is well-formed
   (`Examples.empty_assertion_wellFormed`). Choice: as written. Narrow (ambiguity). New.
7. **"valid URI".** "The context (i.e. graph) of each triple has to be specified as a valid URI",
   §5: no reference says which syntax (RFC 3986 URI or RFC 3987 IRI). Choice: parameter
   `validURI`. Narrow (ambiguity). New.
8. **Criterion 3 forbids other nanopublication typings anywhere.** "There is exactly one quad of
   the form '[N] rdf:type np:Nanopublication [H]'", §5. Since [N] and [H] are what the quad
   identifies, the form ranges over all subjects and graphs; an assertion that states that some
   other resource is a nanopublication then makes the set not well-formed
   (`Examples.second_type_quad`). Choice: as written. Narrow (ambiguity). New.
9. **Query template in a shared store.** "{graph ?G {: a np:Nanopublication}} union ...", §6. The
   first branch returns every graph that contains `: a np:Nanopublication`, also a graph of
   another nanopublication that mentions this one, so in a shared store the result can contain
   more than the nanopublication; `prefix : <...>` is a placeholder. Choice: transcribed as
   written; completeness proved for a well-formed set (`query_extracts_all`), soundness only in
   the trivial sense (`queryTemplate_sub`). Narrow (example). New.
10. **Stray backslash in the FA example.** "FA47DEQpj8HBSa-\_TImW-5JCeuQeRkm5NMpJWZG3hSuFU",
    Module FA. In a Markdown indented code block the backslash is not an escape, so the rendered
    document shows a `\`, which is not a Base64 character. The test suite's file name has no
    backslash. Choice: the suffix without `\` (`empty_file_suffix`). Narrow (example). New.
11. **"identifier part".** "if the identifier part refers to an module", Definition 4: the term is
    not defined; Definition 2 defines "module identifier". Choice: module identifier. Narrow
    (ambiguity). New.
12. **"blank character".** "all occurrences of the given artifact code in the URIs have to be
    replaced by a blank character", Module RA. Choice: the space U+0020; the test-suite cases with
    self-references (`nanopub1`, `whitespace`) and the guidelines' example hash correctly only
    with it. Narrow (ambiguity). New.
13. **Rules 7 and 8 under RDF 1.1.** "If one of the object literals has a datatype identifier and
    the other does not, the triple without a datatype identifier is first." Module RA. In RDF 1.1
    (which the module says it relies on) every literal has a datatype, `rdf:langString` for
    language-tagged ones; read that way, rule 7 never applies and rule 8 puts the typed literal
    first, the opposite order. Choice: a language-tagged literal has no datatype identifier, as
    in the serialisation paragraph; the test-suite case `literals1` hashes correctly only with
    this choice. Narrow (ambiguity). New.
14. **Datatype URIs and preprocessing.** "all occurrences of the given artifact code in the URIs
    have to be replaced" against "a circumflex character (`^`) followed by the datatype URI",
    Module RA: the serialisation says "preprocessed" for graph, subject, predicate and URI
    objects, but not for datatype URIs. Choice: preprocess datatype URIs too. No test case
    distinguishes the two. Narrow (ambiguity). New.
15. **Language tags: canonical form undefined.** "the canonicalized language string", Module RA,
    and rule 9 "the lexicographically smaller datatype or language identifier": neither says
    what canonical form is meant, nor whether rule 9 compares raw or canonical tags. Choice:
    parameter `canonLang` (instance: ASCII lower case), used in both places. Narrow (ambiguity).
    New.
16. **How the trusty example is generated is not specified.** Guidelines §7 shows the §5 example
    "after generating and attaching a trusty URI", in which `:experiment`
    (`http://example.org/pub1/experiment`) has become `sub:experiment` (under the new trusty
    URI); the Trusty URI specification describes only checking a code, not generating one or
    renaming URIs. Choice: not modelled; the example is checked as given. Narrow (example). New.

No earlier fragment module or audit report exists for this area, so no earlier finding is
re-stated.
