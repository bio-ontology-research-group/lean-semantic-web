# YAML-LD 1.0, Streaming JSON-LD, CBOR-LD 1.0: Lean translation coverage

## Documents

- **YAML-LD 1.0**, W3C Working Draft 29 November 2026 (a draft on the Recommendation track), https://www.w3.org/TR/2026/WD-yaml-ld-10-20261129/ (latest: https://www.w3.org/TR/yaml-ld-10/). Saved: `<scratch>/full/jsonld-extras/src/yaml-ld-10.html` (text `yaml-ld-10.txt`). No errata page (a Working Draft).
- **YAML-LD Extended Profile**, W3C Draft Group Note (editor's copy, undated, informative; "Everything in this note ... is informative exploration only"), https://w3c.github.io/yaml-ld/extended-profile/, referenced by YAML-LD §4.3.1 and §A.1. Saved: `.../src/yaml-ld-extended-profile.html` (text `.txt`). Translated because the task asks for the extended profile and the conversion algorithms in both directions, which only this note spells out.
- YAML-LD test suite manifest and a sample of cases: `.../src/yaml-ld-manifest.jsonld`, `.../src/yamltests/`.
- **Streaming JSON-LD**, W3C Working Group Note 7 May 2020 ("This is an unofficial proposal"; a First Public Working Group Note), https://www.w3.org/TR/2020/NOTE-json-ld11-streaming-20200507/ (latest: https://www.w3.org/TR/json-ld11-streaming/). Saved: `.../src/json-ld11-streaming.html` (text `.txt`). No errata. Test suite manifest `.../src/stream-toRdf-manifest.jsonld`, tests `se01`-`se09` in `.../src/streamtests/`.
- **CBOR-LD 1.0**, W3C Working Draft 1 December 2026 ("This document is experimental"), https://www.w3.org/TR/2026/WD-cbor-ld-10-20261201/ (latest: https://www.w3.org/TR/cbor-ld-10/). Saved: `.../src/cbor-ld-10.html` (text `.txt`). No errata.
- Lean files: `LeanSemanticWeb/Specs/JsonLdExtras.lean` (umbrella) and `LeanSemanticWeb/Specs/JsonLdExtras/{Base, YamlLd, YamlLdRoundTrip, YamlLdExt, YamlLdChecks, Streaming, StreamingChecks, CborData, CborCodecs, CborAlgo, CborChecks}.lean`, namespace `LeanSemanticWeb.Specs.JsonLdExtras`. No other `LeanSemanticWeb` module is imported. The JSON value type (`Base.Json`, ordered maps, exact decimal numbers) is defined locally; the idea of the exact decimal number type is copied from `JsonLdExpand.JNum` (re-defined, not imported). There is no earlier fragment module or audit report for these three documents, so every observation below is new.

## Summary

- Inventory: 157 rows (YAML-LD with the extended-profile note, Streaming JSON-LD, CBOR-LD): 110 full, 14 simplified, 14 parameter, 2 omitted, 17 informative. The two omitted rows are the JSON-LD API output-as-YAML updates of the note and the Streaming conformance clause (both need the JSON-LD algorithms). All three documents were reached and covered.
- Lean: 4,883 lines in 12 files; 101 theorems, no `example`s. 67 are `decide +kernel` / `decide` / `rfl` checks of examples and test cases in the three check files (YAML-LD 29, Streaming 18, CBOR-LD 20; many bundle several cases), the other 34 are general proofs and small lemmas (`roundTrip`, `roundTripStream` and their 19 lemmas, `readNat_showNat`, `defaultGraph_streamingForm`, `tagPrefix_head`, `comment_whitespace`, ...). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`; the main theorems depend at most on `propext`, `Classical.choice`, `Quot.sound`.
- How it is organised. YAML-LD follows the YAML processing stages: bytes (UTF-8 decoded here) → presentation (character-level grammar a parameter; comments in the presentation tree and stripped) → serialization tree `SNode` (anchors, aliases, explicit tags, plain/quoted scalars) → representation graph `RGraph` (indices, so sharing and cycles are representable; `compose`) → internal representation (`constructG`, plus an equivalent one-pass loader `loadDoc` on the tree; both are checked to agree on every example). Dump goes back to the serialization tree. Streaming JSON-LD is a set of decidable checks on JSON objects that keep entry order, a streaming deserializer as an entry-by-entry machine with a buffer, the five quad-ordering recommendations as checks, and two serializers. CBOR-LD has a CBOR data-item type with byte encoding/decoding, the extended internal representation, exact binary-float decoding, and every algorithm of §7 as a total function in the `Except` monad, run end to end on a sample document (`roundTrip_semantic`).
- The three most important limits, in plain words: (1) Parsing YAML text itself is not modelled: the examples are given as the trees a YAML 1.2 parser would produce, written by hand; likewise JSON-LD processing proper (expansion, contexts for streaming, toRdf) is outside the module, so the test suites' expected expanded outputs are compared at the level of the value that expansion starts from, and streaming IRI expansion is a parameter. (2) Floating point is not modelled as IEEE doubles: numbers are exact decimals; CBOR floats are decoded exactly and encoded exactly when possible, with rounding a parameter; the ECMAScript date parser is implemented only for the standard Date Time String Format. (3) Where the text cannot be run as written, a stated reading is used (CBOR-LD Revert Term Map loop, missing guards for absent scoped contexts, the xsd:dateTime decoder), each recorded under Observations; the general claim that the streaming deserializer raises the key-order error for every bad document, and that the graph-based and one-pass YAML loaders always agree, are checked on examples, not proved.

## Coverage table

### YAML-LD 1.0 (and the Extended Profile note)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Status, 1.1, 1.3 | Introductory text, namespace prefixes | - | informative | Non-normative. |
| 1 | Example 1 (introductory document) and its JSON-LD form (Example 2) | `ex1`, `ex2`, `example1_2`, `example2_roundTrip` | full | Folded scalar written already folded (presentation is the parser's job). |
| 1.2 | "YAML-LD stream": zero or more documents, one per file/body | `streamProcess`, `loadBytes` | full | |
| 1.2 | "YAML-LD document": converts to a valid JSON-LD document | `BasicProfileDoc` | parameter | "valid JSON-LD document" is the parameter `isJsonLd`. |
| 1.2 | Imported YAML terms (representation graph, node, scalar, sequence, mapping, anchor, tag, alias) | `SNode`, `PNode`, `RNode`, `RGraph` | full | |
| 2 | Basic profile: transformable to JSON-LD and back without loss | `BasicProfileDoc`, `roundTrip` | full | "semantic information" read as the internal representation (Observation 4). |
| 2 | `profile-error` "does not satisfy Conformance" | `profileCheck`, `LoadErr.profileError` | parameter | Conformance is "valid JSON-LD document", the parameter `isJsonLd` (JSON-LD 1.1); the check itself is translated. |
| 2.1 | "YAML-LD supports JSON-LD 1.1 and later" | - | informative | States no requirement (a statement of the base versions). |
| 2.1 | MUST use a YAML 1.2 implementation | `YamlSyntax` (parameter), `norway`, `coreTable` | parameter | The grammar is a parameter; the 1.2-vs-1.1 difference that matters (tag resolution) is translated. |
| 2.1 | MAY use `%YAML` directive | `PDoc.directives` | informative | A permission; directives are carried in `PDoc.directives`. |
| 2.2 | MUST pass the YAML-LD, JSON-LD API, Framing suites except `json-ld-1.0` cases | `SuiteConformant`, `TestCase` | parameter | Suites and the pass relation are parameters. |
| 3, 3.1 | JSON vs YAML comparison table | - | informative | Non-normative; its YAML-LD column is enforced by §4. |
| 3.2 | Goal: JSON-LD → YAML → JSON-LD without loss | `roundTrip`, `roundTripStream` | full | Proved for every value with map/array/null top level. |
| 4 | Load direction through the YAML stages | `loadBytes`, `loadDoc`, `loadDocG` | full | |
| 4 | Dump "producing a conforming YAML-LD stream from a JSON-compatible internal representation" | `dumpNode`, `dumpStream` | full | Numbers carry `!!int` / `!!float` Core Schema tags. |
| 4.1.1 | "MUST be encoded in UTF-8; otherwise, an invalid-encoding error" | `decodeUtf8`, `IsUtf8`, `loadBytes` | full | RFC 3629 well-formed sequences. |
| 4.1.2 | "Comments ... are treated as white space" | `PNode.comment`, `PNode.strip`, `comment_whitespace` | full | Comment syntax inside the text is the parser's. |
| 4.1.3 | Streams MAY contain zero or more documents (Example 3) | `streamProcess`, `example3` | full | |
| 4.1.3 | Not well-formed → `loading-document-failed` | `loadBytes` (`parse = none`) | parameter | Well-formedness decided by the parser parameter. |
| 4.2.1 | Anchor names MUST NOT convey information; MAY be altered or dropped | `loadNode` (names only for lookup), `example4_renamed`, `dumpNode` (no anchors) | full | |
| 4.2.1 | Example 4 → Example 5 | `ex4`, `ex5`, `example4_5`, `example4_shared` | full | |
| 4.3 | MAY contain anchors/aliases; graph MUST NOT contain cycles, else `loading-document-failed` | `compose`, `constructAt` (fuel), `loadNode` (alias to an unfinished node), `RGraph.Acyclic`, `test_aa_cycles_2`, `test_aa_cycles_2_graph` | full | That fuel exhaustion coincides with `¬ Acyclic` is not proved. |
| 4.3 | Each alias MUST resolve to its target anchor | `compose` (`lookupLast`), `test_undefined_alias` | full | Undefined alias: `loading document failed` (test `cr-well-formed-3`). |
| 4.3 | Each reference MUST be a copy; anchor structure not retained | `constructAt`, `loadNode`, `test_aa_cycles_1`, `test_aa_cycles_3` | full | |
| 4.3.1 | Core Schema resolution (table: null, empty, bool, int 10/8/16, float, inf, nan, str) | `isNullPat`, `boolPat`, `parseInt10`, `parseIntOH`, `parseFloat`, `isInfPat`, `isNanPat`, `resolvePlain`, `coreTable` | full | Exact decimal values. |
| 4.3.1 | Infinity / NaN MUST raise `loading-document-failed` | `coreScalar`, `test_inf_nan` | full | |
| 4.3.1 | Timestamps MUST stay strings | `resolvePlain`, `timestamp_is_str` | full | |
| 4.3.1 | No extra JSON-LD meaning to tags | `basicScalar` | full | |
| 4.3.1 | Scalar tag outside the Core Schema MUST raise `loading-document-failed` | `basicScalar`, `test_other1_basic` | full | Collection tags: Observation 1; test suite: Observation 2. |
| 4.4 | Top-level node: mapping, sequence or null scalar | `topLevelOk`, `topLevelTree`, `test_content` | full | |
| 4.4.1 | >1 document → error; 1 → its value; 0 → null | `streamProcess`, `test_streams` | full | |
| 4.4.2 | Mapping keys MUST be `str` scalars, else `mapping-key-error` (Example 6) | `constructAt`, `loadEntries`, `keyNodeTag`, `example6`, `test_mapping_keys`, `test_quoted_key` | full | Duplicate keys: Observation 22. |
| 4.4.3 | JSON literals (non-normative; Examples 7-8) | `example7_8` | full | |
| 5 | `YamlLdErrorCode` | `LoadErr`, `LoadErr.code` | full | Plus JSON-LD's `loading document failed`. |
| 6, 7 | Security, privacy | - | informative | Non-normative. |
| 8 | YAML 1.1 "Norway problem" | `norway` | full | |
| 9 | Script content MUST be preserved as-is | `loadHtml` (content passed unchanged), `example9` | full | |
| 9 | `extractAllScripts`; each selected script MUST follow Stream Processing | `loadHtmlWith`, `loadHtml`, `selectScripts`, `html_tests` | parameter | The script selection "as defined by [JSON-LD11-API]" (with fragment identifiers) is the argument `select`; the loading of each selected script is translated. |
| A.1 | Media type `application/ld+yaml`, extensions `.yaml`, `.yamlld` | `mediaType`, `fileExtensions` | full | |
| A.1 | `profile`: list of space-separated URIs | `profileUris` | full | |
| A.1 | Profile value MUST be quoted if it contains special characters such as whitespace | `profileParamOk`, `test_profile_param` | simplified | Whitespace only; the full special-character set is RFC 9110's. |
| A.1 | Server SHOULD honour recognised profiles, MUST ignore unrecognised ones | `ServerProfileChoice.Must`, `.Should` | full | |
| A.1 | `http://www.w3.org/ns/json-ld#extended` | `extendedProfileIri` | full | |
| A.1 | URIs vs IRIs (RFC 3987 §3) | - | informative | "It might therefore be necessary to convert": no requirement. |
| A.1 | Remaining registration template | - | informative | Template fields (encoding, security, contact) state no requirement beyond those already listed. |
| B, C, D | Comments rationale, acknowledgements, references | - | informative | Non-normative. |
| Note | Extended internal representation (literals, language-tagged strings) | `XJson` | full | |
| Note | Converting a stream / document / sequence / mapping | `loadNode`, `loadDoc` with `extBuilder` | full | Same steps as the basic profile. |
| Note | Converting a scalar: `tag:yaml.org,2002:` → Core Schema; `i18n#` without `_` → language string; else RDF literal | `extScalar`, `test_i18n`, `test_other1_extended` | full | Non-core `yaml.org` tags: error (choice). |
| Note | "specific type of number value SHOULD be retained" | `Num` | simplified | Integer/float distinction not kept. |
| Note | Converting an alias node; cycles fail | `loadNode` | full | |
| Note | Converting From the Internal Representation (7 steps) | `dumpX`, `test_ext_roundTrip` | full | |
| Note | Extended → internal representation (boolean, numeric types, other literals) | `XJson.toBasic`, `numericXsd` | full | Choices for unparsable lexical forms. |
| Note | `processingMode` `yaml-ld-extended` | `Profile`, `loadDocProfile` | full | |
| Note | `fromRdf` / `toRdf` updates | `fromRdfExtended`, `toRdfExtended`, `test_fromRdf` | simplified | Only the changed step; the JSON-LD algorithms around it are not here. |
| Note | `%YAML` / `%TAG` directives on output (SHOULD / MAY) | `DirectivesRecommended`, `DirectivesRecommendedB`, `yamlDirectiveVersion?`, `directives_recommended` | full | The SHOULD (extended mode: a `%YAML` directive of version at least 1.2) is a predicate on a presentation document; the MAY on `%TAG` and directives restricts nothing. |
| Note | API: compact/expand/flatten/frame/fromRdf output as YAML | - | omitted | JSON-LD API algorithms are not in this module. |

### Streaming JSON-LD

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1 | Introduction | - | informative | No formal content. |
| 2 | Conforming Streaming RDF Deserializer / Serializer (JSON-LD conformance minus exceptions) | - | omitted | Needs full JSON-LD toRdf / fromRdf. |
| 2 | Implementations may differ if results are indistinguishable | - | informative | No formal content beyond the algorithms. |
| 3.1 | Key order conveys no meaning (Examples 1-2) | `examples1_2_stream` | full | Same triples; buffer 0 vs 3. |
| 3.2 | Keys of each JSON node MUST be ordered @context, @type, other | `KeyClass`, `classify`, `keysOrdered`, `requiredOk`, `RequiredOrder` | full | "JSON node" reading: Observation 3. |
| 3.2 | Each key optional; present ones in order | `keysOrdered` | full | |
| 3.2 | @context and @type MUST be processed before other entries | `streamNode` (phase check) | full | |
| 3.2 note | Parsers MUST preserve entry order | `Json` (ordered maps) | full | |
| 3.2 note | @type aliases follow the same order | `contextAliases`, `nodeAliases`, `alias_order` | simplified | Aliases from embedded contexts and a remote-context parameter; scoped contexts ignored. |
| 3.3 | @id SHOULD be first of the other properties | `idFirst`, `recommendedOk`, `RecommendedOrder` | full | Node objects only. |
| 3.3 | Explicit blank node `@id` recommended | `idFirst` (absent `@id` fails) | full | |
| 3.3 | @id may come later; deserializer buffers | `streamNode` | full | |
| 3.3 note | Processors MUST NOT assume the recommendation; MAY warn | `streamNode`, `warnings` | full | |
| 3.4 | Examples 3-11 | `valid_examples`, `nonrecommended_examples`, `invalid_examples` | full | |
| 3.5 | Profile IRI and its use in `Accept` | `streamingProfile`, `requestsStreaming`, `profile_request` | full | |
| 4.1 | Triple order conveys no meaning; Examples 12-15 | `examples12_13`, `example14`, `example15` | full | Example 15 differs: Observation 7. |
| 4.2 | Rec. 1 group by named graph | `rec1` | full | |
| 4.2 | Rec. 2 group by subject | `rec2` | full | Per graph (Observation 6). |
| 4.2 | Rec. 3 group by predicate | `rec3` | full | Per graph and subject. |
| 4.2 | Rec. 4 graph name with same-term subject | `rec4` | full | |
| 4.2 | Rec. 5 object with same-term subject | `rec5` | full | |
| 4.2 note | Sorting by graph, subject, predicate, object gives 1-3 | `sortQuads`, `examples12_13` | simplified | Checked on an example, not proved. |
| 4.2 | "streaming RDF dataset form" = at least one recommendation | `StreamingRdfForm`, `defaultGraph_rec1`, `defaultGraph_streamingForm` | full | Observation 5. |
| 4.3 | Examples 16-25 | `examples16_17`, `examples20_21`, `example22`, `example24` | informative | Examples; checks are given for 16-17, 20-22 and 24; 18/19 repeat 12/14 and 23/25 are inconsistent (Observation 8). |
| 5 | Processors MAY stream such documents | - | informative | No formal content. |
| 5.1 | Character-by-character reading MAY | `streamNode` | informative | A permission; the machine reads entry by entry. |
| 5.1 | MUST assume required order; error "invalid streaming key order" | `ThrowsOnBadOrder`, `StreamErr`, `streamNode`, `examples_stream_errors`, `test_se_deserializer` | full | The clause is a `Prop` over any deserializer; the reference one is checked on all nine tests, not proved in general. |
| 5.1 | @context first; inherits from parents | `Expander` | parameter | Context processing delegated. |
| 5.1 | @type: type-scoped contexts; rdf:type triples buffered until the subject is known | `streamNode` (`emit`, buffer) | simplified | Type-scoped contexts inside the expander parameter. |
| 5.1 note | Multiple type-scoped contexts in lexicographical order | - | parameter | Part of context processing. |
| 5.1 | @id sets the subject; earlier entries buffered until @id or node close (fresh blank node) | `streamNode` (`walk`, `flush`) | full | |
| 5.1 | Other properties follow the default JSON-LD algorithms | `Expander`, `scalarLit` | simplified | Literals and nested nodes only. |
| 5.2 | Serializer reads triples one by one; output MAY be in streaming form | `serializeBase`, `serializeGrouped`, `base_serializer` | full | `rdf:type` written as `@type` before `@id`. |
| 5.2 | SHOULD NOT assume the dataset follows the form in full | total serializers | full | |
| 5.2 | Base case: one node/graph object per quad | `serializeBase` | full | |
| 5.2 | Optimisations depending on neighbouring triples | `serializeGrouped`, `runs` | simplified | Graph, subject, predicate grouping; not rec 4/5 merges. |
| 5.2 | Compaction with a context MAY | - | informative | A permission. |
| 5.2 | Alternative @list emission MAY; duplicates MAY | serializers (no de-duplication) | informative | Permissions only. |

### CBOR-LD 1.0

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1, 1.1-1.3, 2 | Introduction, design goals, basic concept | - | informative | Non-normative. |
| 3 | Semantic compression steps 1-4 (non-normative summary) | `compressed_form`, `roundTrip_semantic` | full | Realised by §7. |
| 4 | A processing model: semantic compression + codecs bound to types | `ProcessingModel`, `effectiveModel` | full | §4 is marked non-normative (Observation 20). |
| 4 | Registry dictionaries are not part of the processing model | `RegistryEntry.typeTables` separate | full | |
| 4.1 | Default model: compression on, all four codecs | `effectiveModel none`, `defaultCodecs` | full | |
| 4.1 | Uncovered values and terms carried through unchanged | `encodeValue` (step 11), `inputEntriesCompression` (string key) | full | |
| 4.2 | `semanticCompression` (absent = true), `codecs` (absent = none for custom) | `effectiveModel`, `processing_models` | full | |
| 4.2.1 | Codec identifier table | `defaultCodecs`, `codecEncode`, `codecDecode` | full | |
| 4.2.2-4.2.3 | Examples 1-2 | `example1_default`, `processing_models` | full | |
| 4.2.4 | User-specified codecs MAY; spec codecs MUST be identified with an IRI | `Env.userEncode`, `Env.userDecode` | parameter | Observation 19. |
| 5 | Tag 0xCB1D = 51997; tagged item a 2-element array, first a major type 0 integer | `cborLdTag`, `getRegistryEntryId` | full | |
| 5.1 | Registry entry: id, use case, typeTables, processingModel, provisional | `RegistryEntry`, `TypeTables`, `RegistryEntry.WF`, `RegistryWF`, `findEntry` | full | |
| 5.1 | "callerProvidedTable" | `TypeTables.callerProvidedTable`, `Env.callerTable` | parameter | |
| 5.1.1 | Ranges 0-255 / 256-65535 / 65536+ | `regRange`, `ranges` | full | Observation 9. |
| 5.1.1 | Registration procedure: pull request with ID, use case and `.yml` file named by the ID; SDO document for 256-65,535; expert review there, none from 65,536 | `RegistrationRequest`, `RegistrationRequest.Ok`, `RegistrationRequest.NeedsExpertReview`, `registration_requests` | simplified | The form of a request is a predicate with the SDO acceptance judgement as an argument; "reasonable and conformant" and the review itself are not defined by the text and are not modelled. |
| 6 | Extended internal representation (byte sequences, any keys) | `IR`, `IR.ofJson`, `IR.toJson` | full | |
| 6.1 | Parse rules for major types 0-5, 7 and the error | `parseItem`, `floatOf`, `parse_items`, `rfc8949_floats` | full | Integers 0 and 1 are parsed to the exact equivalent number; the loss of precision for |n| ≥ 2^53 is a "may" remark of the text. |
| 6.1 note | Tags not parsed into the representation | `parseItem` (`tag` → error) | full | |
| 6.2 | Serialize rules (null/bool, safe integers shortest, strings, bytes, arrays, maps) | `serializeIR`, `head`, `serialize_numbers` | full | |
| 6.2 | Non-safe numbers as floats, shortest exact preferred | `exactFloat`, `floatBits`, `RoundDouble` | parameter | Exact encodings computed; rounding of non-dyadic numbers is a parameter. |
| — | CBOR data items and byte encoding (RFC 8949) | `Cbor`, `Cbor.encode`, `Cbor.decode`, `rfc8949_ints` | simplified | Definite lengths only. |
| 7.1.1 | JSON-LD → CBOR-LD encoding | `encodeCborLd` | full | Observation 21. |
| 7.1.2 | CBOR-LD → JSON-LD decoding | `decodeCborLd`, `roundTrip_semantic`, `roundTrip_plain` | full | |
| 7.2.1 | Initialize Conversion | `initConversion` | full | |
| 7.2.2 | Convert Document | `convertDocument` | full | |
| 7.2.3 | General Conversion | `generalConversion` | full | Fuel = nesting depth 64; Observation 17. |
| 7.2.4 | Convert Value | `convertValue` | full | |
| 7.2.5.1 | Convert Contexts for Compression | `convertContextsCompression` | full | Observation 17 (early return). |
| 7.2.5.2 | Convert Value for Compression | `convertValue` (compression branch) | full | |
| 7.2.5.3 | Get Input Entries for Compression | `inputEntriesCompression` | full | |
| 7.2.5.4 | Get Object Types for Compression | `objectTypesCompression` | full | |
| 7.2.6.1 | Convert Contexts for Decompression | `convertContextsDecompression` | full | |
| 7.2.6.2 | Convert Value for Decompression | `convertValue` (decompression branch) | full | |
| 7.2.6.3 | Get Input Entries for Decompression | `inputEntriesDecompression`, `sortEntries` | full | |
| 7.2.6.4 | Get Object Types for Decompression | `objectTypesDecompression` | full | |
| 7.3.1 | Initialize Active Context | `initActiveContext`, `ACtx` | full | |
| 7.3.2 | Apply Embedded Contexts | `applyEmbedded` | simplified | No `@context`: unchanged (Observation 18). |
| 7.3.3 | Apply Property Scoped Contexts | `applyPropertyScoped` | simplified | Same guard. |
| 7.3.4 | Apply Type-Scoped Contexts (lexicographic order) | `applyTypeScoped` | simplified | Same guard. |
| 7.3.5 | Update Term Map (propagate, protected terms) | `updateTermMap`, `protected_terms` | full | Literal; Observation 14; `null` contexts clear (choice). |
| 7.3.6 | Revert Term Map | `revertTermMap` | simplified | Loop advances through previous contexts (Observation 13). |
| 7.4.1 | Initialize Context Loader (keywords map, next id 100) | `initContextLoader`, `keywordsMap`, `keywords` | full | |
| 7.4.2 | Load Context | `loadContext`, `fetchContext` | full | Fetching via `Env.fetch` (document loader parameter). |
| 7.4.3 | Add Context (`@import`, sorted terms, protected flag, id assignment by 2) | `addContext`, `sortStrings` | full | Observations 15, 16. |
| — | Document loader, URL parsing, local time zone | `Env.fetch`, `Env.isUrl`, `Env.tz` | parameter | |
| 7.5.1.1-3 | Context codec | `encodeContext`, `decodeContext` | full | |
| 7.5.2.1 | Encode Value | `encodeValue`, `tableTypeOf`, `intBytes` | full | Byte form of integers unspecified (Observation 11). |
| 7.5.2.2-3 | Create Value Decoder, Decode Value | `decodeValue`, `bytesSigned` | full | |
| 7.5.3 | URL codec overview | `encodeUrl`, `decodeUrl` | full | |
| 7.5.3.1 | URL Prefix Table (MUST) and reverse | `urlPrefixTable`, `urlPrefixReverse` | full | |
| 7.5.3.2 | Encode URL | `encodeUrl`, `url_codec`, `url_codec_edges` | full | |
| 7.5.3.3-4 | Create URL Decoder, Decode URL | `decodeUrl` | full | Unknown term id: error (choice). |
| 7.5.3.5 | HTTP URL codec | `encodeHttp`, `decodeHttp` | full | |
| 7.5.3.6 | UUID URN codec (RFC 4122) | `encodeUuid`, `decodeUuid`, `parseUuid`, `formatUuid` | full | Observation 12. |
| 7.5.3.7 | Data URL codec (greedy regex, base64 round-trip check) | `encodeDataUrl`, `decodeDataUrl`, `splitLastBase64`, `b64encode`, `b64decode` | full | |
| 7.5.3.8 | Base58 DID URL codec | `encodeDid`, `b58Token`, `decodeDid`, `b58encode`, `b58decode` | full | |
| 7.5.4 | XSD Date codec | `encodeXsdDateWith`, `encodeXsdDate`, `decodeXsdDate`, `parseEcmaDate`, `toISOString`, `xsd_date`, `date_parse_parameter` | parameter | ECMAScript `Date.parse` is the argument `parse` (implementation-defined beyond the standard format, ECMA-262); `parseEcmaDate` instantiates it for the Date Time String Format. |
| 7.5.5 | XSD DateTime codec | `encodeXsdDateTimeWith`, `encodeXsdDateTime`, `decodeXsdDateTime`, `decodeXsdDateTimeIntended`, `xsd_datetime` | parameter | As 7.5.4; decoder literal (Observation 10). |
| 7.5.6 | Multibase codec (z, u, M) | `encodeMultibase`, `decodeMultibase`, `multibase` | full | Undecodable payload: no compression (choice). |
| 7.6.1 | Get CBOR Tag Structure | `tagPrefix`, `tagPrefix_head`, `tag_structure` | full | |
| 7.6.2 | Get Registry Entry ID | `getRegistryEntryId`, `tag_structure` | full | |
| 8, 9, 10 | Security, privacy, IANA | `cborLdTag` | informative | Non-normative; the tag value is used. |

## Validation

- YAML-LD Examples: 1→2 (`example1_2`, both loaders), 2 round trip (`example2_roundTrip`), 3 (`example3`), 4→5 (`example4_5`, `example4_renamed`, `example4_shared`: one shared node for the three term definitions), 6 (`example6`), 7→8 (`example7_8`), 9 (`example9`).
- YAML-LD test suite (expected value = the test input's internal representation, or the error code of the manifest): `multiple-documents-default`, `single-document-mapping` (`test_streams`); `html-unselected-stream`, `html-selected-stream` (`html_tests`); `cir-document-content-1-negative` (`test_content`); `cir-mapping-key-1..6-negative` (`test_mapping_keys`); `cir-scalar-core-1-positive` (`test_core_tags`, values from the expected output); `aa-cycles-1-positive`, `aa-cycles-2-negative`, `aa-cycles-3-positive` (`test_aa_cycles_*`); `cr-well-formed-3-negative` (`test_undefined_alias`); `cr-utf8-2-negative` (`test_utf8`); `cr-comments-1-positive` in part (`test_comments`); `cir-scalar-other-1-positive` (`test_other1_basic`, `test_other1_extended`: values of the expected output after the note's transformation); `cir-scalar-i18n-1-positive` (`test_i18n`).
- YAML-LD general: `roundTrip` (every internal representation with map/array/null top level), `roundTripStream`; Core Schema table rows (`coreTable`), `timestamp_is_str`, `norway`; extended-profile round trip on literals (`test_ext_roundTrip`); `fromRdf` update (`test_fromRdf`); profile parameter (`test_profile_param`).
- Streaming JSON-LD: Examples 1-2 (`examples1_2_stream`), 3-7 (`valid_examples`), 8-9 and 2 (`nonrecommended_examples`), 10-11 (`invalid_examples`, `examples_stream_errors`), 5 (`example5_stream`), 7 (`examples_stream_errors`), 12-13 (`examples12_13`), 14 (`example14`), 15 (`example15`), 16-17 (`examples16_17`), 20-21 (`examples20_21`), 22 (`example22`), 24 (`example24`); test suite `se01`-`se09` with the order check (`test_se`) and with the deserializer (`test_se_deserializer`); alias ordering (`alias_order`); `defaultGraph_streamingForm` (general).
- CBOR-LD: RFC 8949 Appendix A integers, strings, arrays, maps, floats (`rfc8949_ints`, `rfc8949_floats`); §6.1-6.2 (`parse_items`, `serialize_numbers`); §7.6 (`tag_structure`, `tagPrefix_head` general); §5.1.1 (`ranges`); §4.2.2-4.2.3 Examples 1-2 (`example1_default`, `processing_models`); codecs (`base_encodings`, `url_codec`, `url_codec_edges`, `xsd_date`, `xsd_datetime`, `multibase`); §7.4.1 (`keywords`); end to end with a fetched context, a registry dictionary, the URL, xsd:date codecs and term-id compression of `@type` (`compressed_form` gives the compressed map, `roundTrip_semantic` encode then decode, `roundTrip_plain` without semantic compression); protected terms (`protected_terms`); integer collision (`integer_collision`).

## Stated claims not proved

- YAML-LD §3.2 "This is always possible because a YAML representation graph can always represent a tree ...": proved for the one-pass loader (`roundTrip`); that the graph loader (`compose` + `constructG`) agrees with it is checked on every example, not proved.
- YAML-LD §4.3: equivalence of the fuel-based cycle detection in `constructAt` with `RGraph.Acyclic` (a path longer than the number of nodes repeats a node) is not proved.
- Streaming §3.1 / §5.1: that the streaming deserializer emits the same triples whatever the position of `@id` is checked on Examples 1-2, not proved; that it throws for every document violating §3.2 (`ThrowsOnBadOrder`) is checked on 11 documents, not proved (it does not descend into values of keys the expander drops).
- Streaming §4.2 note: sorting by graph, subject, predicate, object satisfies recommendations 1-3: checked on Example 13, not proved.
- CBOR-LD §2 / §4.1 "mappings are created in an invertible way", "any conforming JSON-LD document can be round-tripped without loss": checked on one document (`roundTrip_semantic`); false in general as written (Observations 10, 11).
- CBOR-LD Abstract "compression ratios in excess of 60%": not addressed.
- RFC 8949 decode ∘ encode = id: checked on examples only.

## Observations

1. YAML-LD §4.3.1: "A YAML scalar whose resolved node tag is outside the YAML Core Schema MUST cause a loading-document-failed error". The rule covers scalars only; a non-Core tag on a sequence or mapping (e.g. `!!set`, `!!omap`, a local tag) is not addressed. Choice: collection tags are ignored. Rating: narrow (ambiguity).
2. YAML-LD test suite vs §4.3.1: tests `cir-scalar-other-1-positive` ("Scalars with other node tags (ignored without extendedYAML)") and `cir-scalar-i18n-1-positive` are positive tests whose expected output keeps the values with the tags dropped, while §4.3.1 makes such scalars an error in the basic profile. The tests carry `"extendedYAML": true, "normative": false`, but their names say the tags are "ignored without extendedYAML". Choice: §4.3.1 (`test_other1_basic` gives the error); with the extended profile and the note's transformation the expected values are reproduced (`test_other1_extended`). Rating: narrow (test suite).
3. Streaming §3.2: "the keys in each JSON node MUST be ordered". "JSON node" is not defined: all JSON objects, or node objects only. Value objects (`{"@value": ..., "@type": ...}` with `@type` second) and context definitions would be invalid under the first reading. Choice: every object except context definitions (values of `@context`) and JSON literals (values of `@value`); value objects are included. Rating: narrow (ambiguity).
4. YAML-LD §2: "without loss of semantic information" is not defined. Choice: the internal representation is preserved, numbers up to numeric equality (`roundTrip`). Rating: narrow (ambiguity).
5. Streaming §4.2: "An RDF dataset that adheres to at least one of these recommendations is considered to have a streaming RDF dataset form." Recommendation 1 ("Group triples with the same named graph") holds for every dataset whose triples are all in the default graph, and recommendation 4 holds vacuously when no graph name is also a subject; so every RDF graph, in any order, is in streaming RDF dataset form (`defaultGraph_streamingForm`; Example 13, the document's example of a bad order, qualifies). The definition does not constrain anything. Choice: translated as written. Rating: possible defect in normative text.
6. Streaming §4.2 recommendations 2 and 3 ("Group triples with the same subject / predicate") do not say whether grouping is per graph or over the whole dataset; Example 22 needs per graph. Choice: per graph (and per subject for predicates). Rating: narrow (ambiguity).
7. Streaming Example 15, "Less compact JSON-LD serialization of the second order", pairs `"Gregg Kellogg"` with the subject `https://www.rubensworks.net/#me` and the URL `https://www.rubensworks.net/` with `https://greggkellogg.net/foaf#me`, which matches neither Example 13 nor Example 12. Choice: the serializer's output for Example 13 is checked instead (`example15`). Rating: narrow (example).
8. Streaming Examples 23-25: Example 23 uses the key `"name"` with no context although the dataset (Example 22) uses `schema:name`; Example 24 has `<https://greggkellogg.net/foaf#me> schema:knows "Gregg Kellogg"` while Example 25 renders that triple as `"http://schema.org/name": "Gregg Kellogg"`. Choice: Examples 22 and 24 checked against the recommendations only. Rating: narrow (example).
9. CBOR-LD §5.1 "Registry Entry ID: A positive integer" vs §5.1.1 "0–255: Reserved": 0 is in the reserved range but not a positive integer. Choice: `RegistryEntry.WF` requires id > 0. Rating: narrow.
10. CBOR-LD §7.5.5.3 step 2: "Otherwise (value is a two-element array): 1. Set instantMs to value[0] * 1000 + value[1]. 2. Return instantMs." — the decoder returns a number, not the date-time string, so every `xsd:dateTime` with milliseconds that the encoder compressed to `[seconds, milliseconds]` decodes to a number (`xsd_datetime`: `2022-08-08T12:00:00.123Z` → 1659960000123), contradicting the codec's "only compressed if the compression is lossless". Choice: literal decoder in the pipeline; the evident intent is `decodeXsdDateTimeIntended`. Rating: possible defect in normative text.
11. CBOR-LD §7.5.2.1 step 8: integers are converted "to a byte sequence, using the value of includeSign to determine whether the binary representation ... should be signed or unsigned" — byte order and length are not specified. Further, for a byte-encoded table type (in `typesEncodedAsBytes`), an integer value not in the dictionary is encoded as signed bytes (step 8.3), but the decoder (7.5.2.2 step 8.3) reads any byte string of such a type as an unsigned dictionary index: with an `xsd:date` dictionary mapping "2000-01-02" to 5, the integer 5 decodes to "2000-01-02" (`integer_collision`). Choice: big-endian, minimal length, two's complement when signed. Rating: possible defect in normative text.
12. CBOR-LD §7.5.3.6.1 step 4: a lower-case `urn:uuid:` value that is not a valid UUID makes encoding fail ("an error is thrown and encoding fails") instead of being carried uncompressed, although upper-case values are carried as text; and 7.5.3.2 step 5 leaves any URL whose remainder after the prefix contains ":" (e.g. a port) uncompressed. Choice: literal (`url_codec_edges`). Rating: narrow.
13. CBOR-LD §7.3.6 step 4.3.1: "While def is defined and def.propagate is set to false: Set currentContext to activeContext.previousActiveContext" — the loop re-reads the same context and never advances, so it does not terminate when that context's definition is also non-propagating; step 3 also iterates "[term, def] in activeContext" rather than its term map. Choice: walk `currentContext.previousActiveContext` (bounded by fuel 64). Rating: possible defect in normative text.
14. CBOR-LD §7.3.5 steps 4.4-4.6: `newTermMap` starts from the terms of the newly loaded context only, and an active term is kept only if it is protected or "appears in context" with no definition in the new term map (i.e. defined as null there). So an embedded context drops every inherited term it does not mention, and a term set to `null` keeps its old definition — the reverse of JSON-LD context processing. Choice: translated literally (the checks use single top-level contexts, where it does not matter). Rating: possible defect in normative text.
15. CBOR-LD §7.4.3 step 5: "Set isProtected to true if "@protected" has an entry in context" — `"@protected": false` also protects all terms, and step 6.5 overrides any term-level `@protected` (`protected_terms`). JSON-LD 1.1 has the opposite behaviour (test `pr04` "Do not protect term with @protected: false"). Choice: literal. Rating: possible defect in normative text.
16. CBOR-LD §7.4.3: `@import` is handled in step 1 but is not in `keywordsMap` (§7.4.1), so step 6 treats `"@import"` as a term, assigns it a term id and the definition `{"@id": <import URL>}`. Also 7.4.2 step 2 tests "If context is a string" where `contextIdentifier` is meant. Choice: literal for `@import`; the identifier for 7.4.2. Rating: narrow.
17. CBOR-LD §7.2.3 step 8.2 calls Apply Property Scoped Contexts with `activeContext` and `term` only and uses the result as an active context, while 7.3.3 takes `state` too and returns a map with `state` and `activeContext`; §7.2.5.1 step 3 returns without `output`, after which 7.2.3 step 1.2 sets `output` from it. Choice: state threaded; `output` kept. Rating: narrow.
18. CBOR-LD §7.3.2-7.3.4 call Update Term Map with "the value of '@context'" of the input, term definition or type definition with no guard for its absence, and Update Term Map would then load an undefined context. Choice: absent → term map unchanged (7.3.3 still reverts non-propagating terms). Rating: narrow.
19. CBOR-LD §4.2.4: "Codecs that are defined in this specification MUST be identified with an IRI", but §4.2.1 identifies them as `url`, `xsd-date`, `xsd-date-time`, `multibase`, which are not IRIs (and Examples 1-3 use them). Choice: the identifiers of §4.2.1. Rating: possible defect in normative text.
20. CBOR-LD §4 "Processing Models" is marked "This section is non-normative", yet it alone defines the `processingModel` member, its defaults and the codec identifiers on which the normative §5.1 and §7.5.2 depend. Choice: translated as normative. Rating: narrow.
21. CBOR-LD §7.1.1 takes `typeTable` as an input while §7.1.2 takes the type tables from the registry entry; nothing requires the encoder's table to be the registry's. Choice: as written (the checks pass the registry's table). Also §7.6.2 says it returns "a byte sequence suffix" but step 4 sets it to the second array element (a data item) which 7.1.2 then "pars[es] ... from CBOR bytes". Choice: a data item. Rating: narrow.
22. YAML-LD: duplicate mapping keys are not addressed (YAML requires unique keys; a JSON-LD map cannot hold two entries with one key). Choice: left to the YAML parser parameter; the loaders keep entries in order. Rating: narrow (ambiguity).
23. CBOR-LD §7.5.4.1 / §7.5.5.1 parse "as an ISO 8601 date string, expressed as the number of milliseconds since the Unix epoch", i.e. ECMAScript `Date.parse`, whose accepted formats beyond the Date Time String Format are implementation-defined, and which reads date-times without an offset as local time. Compression of `xsd:dateTime` values without offset therefore depends on the host's time zone (it stays lossless because of the round-trip check). Choice: the standard format only, time zone a parameter. Rating: narrow.
