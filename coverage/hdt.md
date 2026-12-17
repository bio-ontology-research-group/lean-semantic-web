# Binary RDF Representation for Publication and Exchange (HDT): Lean translation coverage

## Documents

| Document | Version | URL | Saved file |
|---|---|---|---|
| Binary RDF Representation for Publication and Exchange (HDT) | W3C Member Submission, 30 March 2011 (not a W3C Recommendation; published with a Team Comment) | https://www.w3.org/submissions/2011/SUBM-HDT-20110330/ (latest version https://www.w3.org/submissions/HDT/ is byte-identical) | `$DATA/semweb-audit-scratch/full/hdt/src/hdt.html` (text: `hdt.txt`) |
| Figures and Examples 1, 2, 4, 5, 6 (PNG images inside the document) | same | `.../SUBM-HDT-20110330/images/*.png` | `.../src/ex1.png`, `ex2.png`, `ex4.png`, `ex5.png`, `ex6.png`, `HDTExplanation.png`, `HDTProcess.png` |

No errata page exists (`.../SUBM-HDT-20110330/errata.html` returns 404). The task names only the main document of the five-document HDT submission; the other four (VoID extension, RDF Schema for the Header, relationship to other technologies, implementation) are not translated. Examples 1, 2, 4, 5 and 6 are images: their values were read off the saved images.

Lean files: `LeanSemanticWeb/Specs/Hdt.lean` (umbrella) and `LeanSemanticWeb/Specs/Hdt/{Control,Dictionary,Triples,Operations,Examples}.lean`, namespace `LeanSemanticWeb.Specs.Hdt`. No other `LeanSemanticWeb` module is imported; the small RDF term model is local (`Hdt.Dictionary`). There is no earlier fragment module or audit report for HDT, so every observation below is new.

## Summary

- Inventory: 108 items (one row each in the table). Status: 86 full, 2 simplified, 12 parameter, 1 omitted, 6 informative.
- Lean: 2,360 lines in 6 files (`Hdt.lean` 32, `Control.lean` 637, `Dictionary.lean` 561, `Triples.lean` 467, `Operations.lean` 252, `Examples.lean` 407); 83 theorems (45 of them checks on the document's examples in `Examples.lean`, 38 in the definition files, of which 23 are general proofs and 15 small `decide`/`rfl` checks) and no `example`s. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`. `#print axioms` on the main theorems: at most `propext`, `Classical.choice`, `Quot.sound`.
- General proofs: `bitsToNat_natToBits` (fixed-width fields read back modulo 2^w), `versionNibbles_value` / `versionNibbles_wf` (the version encoder is decoded correctly and well formed), `unescape_escape` (string escapes round trip), `decodePlain_encodePlain` (Plain Triples round trip for IDs that fit their fields), `fromBitmap_toBitmap` (Bitmap Triples lose nothing against Compact Triples), `decodeBitmap_eq`, `encodeCompact_adjacency` (compact streams are the adjacency lists without subjects), `binarySearch_sound`, `unperm_perm`, `Component.ofBits_bits`, precedence lemmas of 3.2.4.
- The three most important limits, in plain words:
  1. Algorithm 1 (Section 6) cannot be run as printed: its index arithmetic is off by two, and the printed version finds none of the seven triples of the document's own example. The translation keeps the printed version (`checkFindLiteral`) and adds the version that the prose explanation describes (`checkFind`); Section 7 is built on the latter.
  2. Byte-level details the document leaves open are fixed by choice: bit order (most significant first), no padding between control-information fields, one octet per option character, the `\2` separator read as the character with code 2, `log(n)` read as the least width that holds n. The Header (an RDF graph, VoID, RDF/XML), IRI resolution, the character encoding of the dictionary and the meaning of a `$dictionaryOrder` value are parameters.
  3. Correctness of the whole encoder/decoder and of Algorithm 1 is checked on the document's example graph (all 72 ID triples in range, all six stream orders, all three SPARQL patterns), not proved for every graph.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1 | Aims of the format; component overview | - | informative | Non-normative prose; the components are translated in 3.x. |
| 1 | RFC 2119 keywords | - | informative | Editorial; each keyword is translated where it occurs. |
| 2 | HDT processor: software or hardware that encodes and/or decodes | `Processor`, `Processor.WF` | full | Parametric in the RDF data and core data types. |
| 2 | HDT encoder, HDT decoder (the two roles) | `ProcessorRole`, `Processor.roles` | full | |
| 2 | HDT core data: Dictionary and Triples, in one or several files or streams | `CoreData`, `HdtStream` | full | |
| 2 | Core data MUST be self-contained | `CoreData.SelfContained` | simplified | presence of a Dictionary and a Triples part is checked; "enough information" is a parameter predicate Status simplified: "enough information" is undefined in the text, not another standard. |
| 2 | Each file/stream headed by control information and followed by the body (full or part of Dictionary, Triples, or both) | `HdtStream`, `BodyPart`, `HdtStream.WF` | full | |
| 2 | The optional Header is outside the core data | `HdtDocument` | full | |
| 2 (Fig. 2) | Decoder SHOULD provide full document, querying, management operations | `AccessPossibility`, `hdtDecode`, `askHdt`, `constructHdt` | simplified | full document and the Section 7 queries are executable; "management operations" are not specified by the text and stay a name Status simplified: "management operations" are unspecified, not delegated. |
| 3 | Syntax of HDT = dictionary codification + triples encoding | `Encoded`, `hdtEncode`, `hdtDecode` | full | |
| 3 | Header SHOULD follow a standard vocabulary; VoID extension strongly RECOMMENDED | `Header` | parameter | VoID and its HDT extension are other documents. |
| 3 | Examples 1 and 2 (images) | `Examples.ex1`, `Examples.ex2Layout`, `Examples.ex6` | full | Values read off the images. |
| 3.1 | Header optional; SHOULD be an RDF graph | `Header`, `Header.IsRdf` | parameter | The RDF graph type is abstract. |
| 3.1 | VoID as main vocabulary of the Header strongly RECOMMENDED | `Header` | parameter | Not modelled beyond the abstract graph. |
| 3.2 | Every Dictionary/Triples component and subpart headed by control information | `HdtStream`, `HdtStream.WF` | full | |
| 3.2 | Control information fields: cookie, version, distinguishing bits, presence bit, [options] | `ControlInfo`, `ControlInfo.toBits`, `ControlInfo.parse`, `ControlInfo.WF` | full | Bit order and absence of padding are choices (Observation 9). |
| 3.2 | Presence bit indicates the options | `ControlInfo.toBits`, `ControlInfo.parse` | full | |
| 3.2 | Options present: final reserved word `$END` MUST be added | `endMarker`, `optionsText`, `readOptions` | full | |
| 3.2.1 | Cookie: four ASCII octets `$`, `H`, `D`, `T` | `cookieChars`, `cookieBits`, `cookie_codes`, `cookieBits_length` | full | |
| 3.2.1 | Cookie distinguishes HDT from other data | `isHdtStream`, `Examples.not_hdt` | full | |
| 3.2.2 | Format version of this document is 1 | `thisVersion` | full | |
| 3.2.2 | Version: one or more 4-bit unsigned integers, first bit 1 means read on, sum plus 1 | `readVersionNibbles`, `readVersion`, `versionOfNibbles`, `nibblesWF` | full | Flag bit counted in the sum, as the table requires (Observation 5). |
| 3.2.2 | Table: 0000 = 1, 0111 = 8, 1000 0000 = 9, 1000 0001 = 10 | `version_table` | full | All four rows. |
| 3.2.2 | Writing a version (implied) | `versionNibbles`, `versionBits`, `versionNibbles_value`, `versionNibbles_wf`, `versionBits_table` | full | Encoder chosen to agree with the four rows. |
| 3.2.3 | Three distinguishing bits; first two: 01 Dictionary, 10 Triples, 11 both, 00 Reserved | `Component`, `Component.bits`, `Component.ofBits`, `Component.ofBits_bits` | full | All four rows. |
| 3.2.3 | Third bit 1: subpart of the component | `ControlInfo.subpart` | full | |
| 3.2.3 | Both = HDT core data follows | `Component.hasDictionary`, `Component.hasTriples` | full | |
| 3.2.4 | Options give the options of the encoded components; MUST include all required information | `Options.SelfContained` | parameter | What is "required" depends on the codification. |
| 3.2.4 | Text with `<property>:<value>;` scheme | `Options`, `optionText`, `readOptions`, `Options.TextWF` | full | No escaping defined (Observation 12). |
| 3.2.4 | Options MUST be observed; otherwise defaults; Header overrides defaults; options override Header | `effectiveValue`, `options_override_header`, `header_overrides_default`, `default_when_absent` | full | Place of out-of-band information chosen (Observation 11). |
| 3.2.4 | Option table: codification, format, user defined meta-data | `OptionProperty`, `OptionProperty.ofName` | full | |
| 3.2.4 | codification MUST be a URI | `Options.WF` | parameter | URI syntax is the parameter `isURI`. |
| 3.2.4 | codification absent/undefined/empty: SHOULD assume default unless out of band | `Options.get`, `effectiveCodification` | full | |
| 3.2.4 | Default codification table (3 rows) | `defaultCodification`, `dictionaryPlain`, `triplesBitmap`, `globalBitmap` | full | `globalBitmap` is not defined anywhere (Observation 3). |
| 3.2.4 | format: MIME type of body; defaults table (3 rows) | `defaultFormat`, `effectiveFormat` | full | |
| 3.2.4 | User defined meta-data interpreted in the codification context | `DictConfig.ofOptions`, `PlainConfig.ofOptions`, `StreamsOrder.ofOptions` | full | For the four codifications the document defines. |
| 3.2.4 | Naming rules: `$`, `$$`, `$$$` followed by alphanumerics (3 rows) | `Component.dollars`, `validUserName`, `Component.involves`, `Options.WF` | full | Which names a "both" stream may carry is a choice (Observation 13). |
| 3.3 | Goal: a unique ID per element | `Layout.subjectId`, `Layout.objectId`, `Layout.predicateId` | full | |
| 3.3 | No restriction on the mapping; default MUST be assumed when none is specified | `effectiveCodification`, `Examples.defaults` | full | |
| 3.3.1 | URIs in angle brackets; whitespace inside ignored | `renderIri`, `parseIriRef`, `isWs` | full | |
| 3.3.1 | URIs absolute or relative to the base URI | `resolveIri`, `IriOps` | parameter | Reference resolution (RFC 3986) is `IriOps.resolve`. |
| 3.3.1 | URIs may use prefixes defined in user meta-data or Header | `parsePrefixed`, `prefixesOf`, `Examples.prefix_example` | full | |
| 3.3.1 | Blank nodes with `_:` | `render`, `parseEntry` | full | |
| 3.3.1 | Literals in double quotes; `"""` form for line breaks | `renderLex`, `splitQuoted`, `parseLiteral`, `Examples.long_literal` | full | Language tags and `^^` added (Observation 8). |
| 3.3.1 | Numbers and booleans written directly as xsd:integer, double, decimal, boolean | `bareDatatype`, `isIntegerLex`, `isDecimalLex`, `isDoubleLex`, `isBooleanLex` | parameter | the lexical forms of numbers and booleans are those of N3/Turtle (delegated); the check functions are the instance used |
| 3.3.1 | Comments not allowed | `parseEntry` | full | No comment syntax is accepted. |
| 3.3.1 | Predefined prefixes `a`, `=`, `=>`, `<=` (inverse direction) | `predefinedPrefix`, `parseEntry`, `ofIdTriples`, `Examples.entry_examples` | full | All four rows; `<=` turns the triple round on decoding. |
| 3.3.1 | String escapes (9 rows) | `unescape`, `escape`, `escapeChar`, `unescape_escape`, `Examples.escape_examples` | full | All nine rows; planes 1-16 enforced for `\U`. |
| 3.3.2 | `hdt#dictionaryPlain` MUST be assumed when nothing else is specified | `dictionaryPlain`, `defaultCodification` | full | |
| 3.3.2 | Subsets SO in [1,\|SOG\|], S-SO in [\|SOG\|+1,\|SG\|], O-SO in [\|SOG\|+1,\|OG\|], P in [1,\|PG\|] | `Layout`, `Layout.WF`, `Layout.check`, `Layout.subjectId`, `objectId`, `predicateId`, `subjectTerm`, `objectTerm`, `predicateTerm`, `Layout.firstAppearance` | full | Order inside a subset is a parameter of the layout. |
| 3.3.2 | Subject-object ratio of [HDT-ISWC2010]; JOIN locality | - | informative | Informative. |
| 3.3.2 | Physical dictionary: strings of (1)..(4) in order, `\2` after each string and each vocabulary | `Layout.serialise`, `splitSep`, `groupVocabularies`, `parseDictionaryRaw`, `parseDictionaryFlags`, `parseDictionary`, `Layout.SepFree` | full | `\2` read as code 2 (Observation 10). |
| 3.3.2 | Example 3 | `Examples.ex3_serialise`, `ex3_as_printed_differs`, `ex3_parse`, `ex3_printed_parse` | full | Example omits "Label3"@en (Observation 2). |
| 3.3.2 | `$dictionaryEncoding` (default utf8) | `DictConfig.encoding`, `default_encoding` | parameter | The model is at character level; byte encoding not modelled. |
| 3.3.2 | `$dictionarySeparator` (default `\2`) | `separatorOf`, `DictConfig.separator`, `default_separator` | full | |
| 3.3.2 | `$dictionaryOrder` (default: no implicit order) | `Layout.RespectsOrder` | parameter | Meaning of an order name is the parameter `orderOf`. |
| 3.3.2 | `$dictionaryPrefixBaseURI` | `DictConfig.base`, `resolveIri` | full | |
| 3.3.2 | `$dictionaryPrefixLabel_i`, `$dictionaryPrefixURI_i` | `prefixesOf`, `dictionaryProperties_naming` | full | Names break the 3.2.4 rule (Observation 4). |
| 3.3.2 | `$dictionarySequence`; chunks MUST be read as a continuous order | `reassembleChunks`, `sortBySeq`, `Examples.chunks_example` | full | |
| 3.4 | Triples = structure after ID replacement | `IdTriple`, `toIdTriples`, `ofIdTriples` | full | |
| 3.4 | No restriction; three codifications; further MAY; default MUST be Bitmap Triples | `TriplesCodification`, `TriplesCodification.ofOption`, `triples_default_bitmap` | full | |
| 3.4 | Example 4 (image) | `Examples.ex4Plain`, `ex4_ids`, `ex5_streams`, `ex6_bitmap` | full | |
| 3.4 | Dictionary and Triples in the same stream: secondary control information MUST be in between | `HdtStream.WF` | full | |
| 2, 3.4 (Fig. 2) | Encoder and decoder of a whole graph | `hdtEncode`, `hdtDecode`, `encodeTriples`, `decodeTriples`, `Examples.ex1_roundtrip_bitmap`, `ex1_roundtrip_compact` | full | |
| 3.4.1 | `hdt#triplesPlain`: only ID substitution | `triplesPlain`, `encodePlain` | full | |
| 3.4.1 | Three IDs per triple, 32 bits each by default | `encodePlain`, `decodePlain`, `readField`, `decodePlain_encodePlain`, `plain_default_32` | full | Bit order chosen. |
| 3.4.1 | `$$IDCodificationBits`, value `logBits` | `Width`, `Width.ofString`, `bitsFor`, `Width.resolve`, `floor_log2_too_short` | simplified | `log(n)` read as the least sufficient width (Observation 6). |
| 3.4.1 | `$$subject/predicate/objectCodificationBits` supersede `$$IDCodificationBits` | `PlainConfig`, `PlainConfig.widths`, `plain_role_supersedes` | full | |
| 3.4.1 | `$$triplesSequence`; chunks MUST be read as a continuous order | `reassembleTriples` | full | |
| 3.4.2 | `hdt#triplesCompact`: sorting by subject, predicate and object adjacency lists | `triplesCompact`, `encodeCompact` | full | |
| 3.4.2 | S-P-O adjacency list | `adjacencyLists`, `encodeCompact_adjacency`, `Examples.ex5_adjacency` | full | |
| 3.4.2 | Turtle/N3 abbreviation remark | - | informative | Informative. |
| 3.4.2 | Construction: subject grouping, subject omitted, predicate and object streams with 0 separators | `encodeCompact`, `decodeCompact`, `splitZero`, `compactWF` | full | Lists sorted (Observation 14). |
| 3.4.2 | Example 5 (image) | `Examples.ex5_streams`, `ex5_wf`, `ex5_decode` | full | |
| 3.4.2 | `$$streamsOrder` table (6 rows); SPO MUST be default | `StreamsOrder`, `StreamsOrder.ofString`, `ofOptions`, `perm`, `unperm`, `unperm_perm`, `nFirst` | full | |
| 3.4.2 | First stream implicit, second the key stream | `encodeCompact` | full | Generic in the order. |
| 3.4.2 | Key and secondary stream in the same or different files | `TriplesPart`, `TriplesBody.WF` | full | |
| 3.4.2 | One stream only: `$$streamFunction` MUST be defined | `PartFunction`, `TriplesBody.WF` | full | Every part's options must name its function. |
| 3.4.2 | `$$IDCodificationBits` for the streams (default 32) | `encodeIdStream`, `decodeIdStream`, `idStream_example` | full | |
| 3.4.2 | `$$triplesSequence` for streams | `reassembleTriples` | full | |
| 3.4.2 | Both streams in one file: secondary control information MUST identify `$$streamFunction` | `TriplesBody.WF` | full | |
| 3.4.3 | `hdt#triplesBitmap`: Sp/So with bitsequences Bp/Bo (0 = ID, 1 = end of list) | `triplesBitmap`, `toBitmap`, `fromBitmap`, `fromBitmap_toBitmap`, `BitmapTriples`, `encodeBitmap`, `decodeBitmap`, `decodeBitmap_eq` | full | |
| 3.4.3 | Text example: Predicates/Sp/Bp, Objects/So/Bo | `Examples.ex6`, `ex6_bitmap`, `ex6_from_streams` | full | |
| 3.4.3 | i-th 1-bit in Bp ends the i-th subject's list; j-th 1-bit in Bo ends the j-th predicate's list | `bitmapList` | full | |
| 3.4.3 | Example 6 sentences: P2 = {1,2,4}; fourth list = objects of (2,2,o) | `Examples.ex6_P2`, `ex6_O4`, `ex6_decode` | full | |
| 3.4.3 | `$$streamsOrder` table repeated | `StreamsOrder` | full | |
| 3.4.3 | `$$streamFunction`, `$$bitmapFunction` MUST when one stream/bitmap | `TriplesBody.WF` | full | |
| 3.4.3 | `$$IDCodificationBits`, `$$triplesSequence` for streams and bitmaps | `encodeIdStream`, `reassembleTriples` | full | |
| 3.4.3 | Additional control information MUST be between each stream or bitmap | `TriplesBody.WF` | full | |
| 4 | URI `hdt#hdt`, namespace, local name | `hdtURI`, `hdtNS`, `hdtLocalName` | full | |
| 5 | Media type of HDT = media types of the parts | `Part`, `mediaTypeOf` | full | |
| 5 | Header SHOULD be in an RDF syntax; normative format RDF/XML | `headerMediaType` | parameter | RDF/XML is another specification. |
| 5 | Dictionary encoding and media type MAY be specified; utf8 and plain/text by default | `section5DictionaryDefaults`, `section5_vs_3_2_4` | full | Disagrees with 3.2.4 (Observation 7). |
| 5 | Triples media type MAY be specified | `effectiveFormat` | full | |
| 6 | On-demand loading through rank/select | - | informative | Informative. |
| 6 | rank_a(S,i) over S[1,i] | `rank` | full | |
| 6 | select_a(S,i): i-th occurrence | `select` | full | `select a S 0 = 0` chosen (Observation 1). |
| 6 | n + o(n) bits, constant time [Compact-PAT] | - | omitted | Stated claim, not proved. |
| 6 | Algorithm 1, lines 1-14 as printed | `checkFindLiteral`, `algorithm1_literal_size`, `algorithm1_literal_misses_all` | full | Literal transcription; fails on the example (Observation 1). |
| 6 | Explanation of lines 1-14 | `locateList`, `checkFind`, `predicateList`, `algorithm1_fixed_example`, `algorithm1_fixed_complete` | full | Arithmetic as the prose describes. |
| 6 | `retrieve`, `binary_search` (used, not defined) | `retrieve`, `binarySearch`, `binarySearch_sound` | full | |
| 6 | Also finds the triples (s,p,z) | `CheckFindResult.osp` | full | |
| 6 | SPO MUST be assumed; MUST be modified for the other five orders | `checkFindOrd`, `Examples.algorithm1_orders`, `orders_roundtrip` | full | By permuting the query triple. |
| 7 | Subject-object JOINs profit from common naming | - | informative | Informative. |
| 7 | ASK for (s,p,o), (s,?p,?o), (s,p,?o) by Algorithm 1 | `Pattern`, `askSpec`, `askHdt`, `Examples.ask_agrees` | full | SPARQL meaning only for these three patterns. |
| 7 | CONSTRUCT for the same patterns; result is an HDT graph | `constructSpec`, `constructHdt`, `Examples.construct_agrees` | full | Result as ID triples, re-encodable with `encodeBitmap`. |
| 7 | SPO MUST be assumed; patterns vary for other orders | `askHdtOrd`, `TPattern`, `TPattern.perm`, `askHdtGen`, `constructHdtGen`, `patterns_all_orders` | full | for each of the six orders the answered patterns are the permuted (s,p,o), (s,p,?o), (s,?p,?o); checked against the meaning of the patterns on Example 1 in all six orders |
| 3.2.4, 3.3.2, 3.4 | Options of one stream and of chunks read together (precedence and sequence) | `effectiveValue`, `reassembleChunks`, `reassembleTriples` | simplified | Splitting is modelled at the level of whole chunks; how chunk boundaries fall is not specified. |

## Validation

- Example 1 (image): `Examples.ex1`; 3.3.2 admissibility of the Example 2 layout `ex2_layout_wf`; ID ranges `ex2_ranges`; inverse mappings `ex2_inverse`.
- Example 3: `ex3_serialise` (serialiser output equals Example 3 with "Label3"@en restored), `ex3_as_printed_differs`, `ex3_parse`, `ex3_printed_parse`.
- Example 4 (image): `ex4_ids` (ID replacement gives the plain triples), `ex4_plain_roundtrip_32`, `ex4_plain_logbits`.
- Example 5 (image): `ex5_adjacency`, `ex5_streams`, `ex5_wf`, `ex5_decode`.
- Example 6 and the 3.4.3 text: `ex6_bitmap`, `ex6_from_streams`, `ex6_P2`, `ex6_O4`, `ex6_decode`.
- Whole encoder/decoder: `ex1_roundtrip_bitmap`, `ex1_roundtrip_compact`, `ex1_encoded_bitmap`.
- Section 6: `ex6_rank_select`; Algorithm 1 as printed `algorithm1_literal_size`, `algorithm1_literal_misses_all`; repaired `algorithm1_fixed_example`, `algorithm1_fixed_complete` (all 72 ID triples in range); six orders `algorithm1_orders`, `orders_roundtrip`.
- Section 7: `ask_agrees` (all patterns with IDs 0..3, 0..4, 0..6), `construct_agrees`.
- 3.2: `version_table` (all four rows), `versionBits_table`, `version_not_unique`, `cookie_codes`, `ciDict_roundtrip`, `ciPlain_bits`, `ci_version10`, `not_hdt`, `ciDict_wf`, `naming_examples`, `triples_property_names`, `dictionaryProperties_naming`, `defaults`, `section5_vs_3_2_4`.
- 3.3.1: `entry_examples`, `prefix_example`, `escape_examples`, `long_literal`, `chunks_example`.
- There is no official test suite.

## Stated claims not proved

- 6: rank/select "has been solved using n + o(n) bits of space while answering the queries in constant time ([Compact-PAT])" (complexity, cited).
- 6: Algorithm 1 finds (s,p,o) and all (s,p,z) ∈ G: checked on the example graph for the repaired version only; false for the printed version.
- 7: Algorithm 1 answers ASK and CONSTRUCT for the three patterns: checked on the example graph only.
- 1, 3.3.2: compactness and compression claims ("large spatial savings", "high levels of compression", common subject-objects "well and fast localized"): informative, not formalised.
- Implied throughout: decoding an encoding gives the graph back. Proved in general for the Plain Triples layer (`decodePlain_encodePlain`) and the Bitmap-over-Compact layer (`fromBitmap_toBitmap`, `decodeBitmap_eq`), and for escapes and version numbers; for the dictionary and the compact streams it is checked on Example 1 and all six orders, not proved for every graph.

## Observations

1. 6, Algorithm 1: "1: begin ← select1(Bp, s-1) + 2; 2: end ← select1(Bp, s) - 1; 3: sizePs ← end - begin; 4: Ps ← retrieve(Sp, 1 + rank0(Bp, begin), sizePs )". With rank and select counted from 1 as Section 6 defines ("S[1,i]"), the list of subject s occupies positions select1(Bp,s-1)+1 to select1(Bp,s)-1, so the size is two more than line 3 computes, and line 4 starts one ID late; lines 9-12 repeat the pattern for Bo. On Example 6 (s = 2) lines 1-3 give begin 5, end 6, size 1, though the text says P2 = {1,2,4}; the printed algorithm finds none of the seven triples (`algorithm1_literal_misses_all`). Also `select1(Bp, 0)` (s = 1) is undefined; 0 is used. Choice: transcribe as printed and add the version the prose describes (`checkFind`), used for Section 7. Rating: possible defect in normative text. New.
2. 3.3.2, Example 3: "... \2 "Label1"@en \2 "Label2"@en \2\2 <http://dbpedia.org/property/reference> ...". The dictionary text lists five objects, but Example 2 lists "Label3"@en as object 6 and the triple (1,2,6) of Example 4 needs it. Choice: check the serialiser against Example 3 with "Label3"@en restored and record that the printed text differs (`ex3_as_printed_differs`, `ex3_printed_parse`). Rating: narrow (example). New.
3. 3.2.4, default codification table: "both Dictionary and Triples Component | http://purl.org/HDT/hdt#globalBitmap | Section 3.4". Section 3.4 defines no `globalBitmap` codification; it defines only the three triples codifications and says a stream with both components carries a secondary control information between them. Choice: the URI is kept as the default value; a combined stream is decoded through its two sections (`HdtStream.WF`). Rating: possible defect in normative text (a MUST-level default with no definition). New.
4. 3.2.4 / 3.3.2: the rule "Property names MUST start with one unique dollar sign('$') character followed by alphanumeric characters" is broken by the document's own properties `$dictionaryPrefixLabel_1` and `$dictionaryPrefixURI_1` (underscore). Choice: the rule is implemented as written; `dictionaryProperties_naming` shows the two failures. Rating: possible defect in normative text. New.
5. 3.2.2: "The first bit set to 1 indicates that the next 4-bits must be read. The version number is determined by summing each sequence of 4-bit unsigned integers and adding 1". The table (1000 0000 = 9) shows that the flag bit is part of the summed value; then the encoding is not unique (1001 0000 and 1000 0001 both read as 10, `version_not_unique`), and no rule for writing is given. Choice: reader as written; writer `8 :: ...` matching all four rows. Rating: narrow (ambiguity). New.
6. 3.4.1: "The value logBits must be interpreted as follows: each ID is encoded with log(n) bits, n being the number of total subjects, predicates or objects". IDs run from 1 to n, so ⌊log₂ n⌋ bits do not hold n when n is a power of two (`floor_log2_too_short`); the base and rounding are not stated, nor which n applies to `$$IDCodificationBits`. Choice: least w with n < 2^w, n per role. Rating: narrow (ambiguity). New.
7. 5: "(utf8 and plain/text by default respectively)" against the 3.2.4 table "Dictionary Component | text/plain"; the Triples default "application/octetstream" is also not the registered `application/octet-stream`. Choice: the 3.2.4 table is used for defaults; `section5_vs_3_2_4` records the difference. Rating: possible defect in normative text (two normative statements disagree; minor). New.
8. 3.3.1: "Literals are written using double-quotes (e.g. "literal")". Language tags and datatypes are not described, though Example 3 writes `"Label1"@en`. Choice: N3's `@lang` and `^^datatype` suffixes are accepted and written. Rating: narrow (ambiguity). New.
9. 3.2: the field table gives no bit order, alignment or padding, and 3.2.4 says only that options are "text". Choice: most significant bit first, no padding (version 1 makes the fixed part exactly 40 bits), one octet per option character. Rating: narrow (ambiguity). New.
10. 3.3.2: "A reserved '\2' character is appended". Read as the character with code 2 (not a backslash followed by `2`). Choice: `Char.ofNat 2`; `$dictionarySeparator` values of the form `\n` are read as decimal codes. Rating: narrow (ambiguity). New.
11. 3.2.4: "an HDT Processor SHOULD assume the codification by default ..., unless other information is communicated out of band" and "If the Header component is present ... their values override the default ones". The rank of out-of-band information against the Header is not stated. Choice: options, then Header, then out of band, then default. Rating: narrow (ambiguity). New.
12. 3.2.4: "represented as text with a <property>:<value>; scheme" with no escape for `:` or `;`, and the terminator "$END" begins like a Dictionary user property name (`$END:...` would be a valid name `$END`). Choice: names exclude `:` and may not begin with `$END`, values exclude `;` (`Options.TextWF`). Rating: narrow (ambiguity). New.
13. 3.2.4 naming table, header "HDT Component involved": it is not said whether a stream carrying both components may use `$`- and `$$`-names (the 3.3.2 and 3.4 properties) as well as `$$$`-names. Choice: allowed (`Component.involves`). Rating: narrow (ambiguity). New.
14. 3.4.2: "triples are reorganized in an adjacency list, in sequential order of subject IDs". The order inside a predicate or object list is not stated, but Algorithm 1 uses `binary_search` on these lists, which needs them sorted. Choice: the encoder writes each list in increasing order without duplicates. Rating: narrow (ambiguity). New.
15. 3.4.3: "Objects= {6,0,2,0,3,0,4,5,0,1,0,2.0}" (the final separator printed as `2.0`). Choice: read as `..., 2, 0`, as Example 5 shows. Rating: narrow (example). New.
