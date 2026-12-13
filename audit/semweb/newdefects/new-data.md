# JSON-LD extras (CBOR-LD), WoT Thing Description, FHIR RDF, Nanopublications, RO-Crate, Shape Trees: audit of translation observations

## Summary

23 observations (the ones rated "possible defect in normative text"), identifiers NDX-1 to NDX-23.

Verdicts: CONFIRMED-NORMATIVE 7, CONFIRMED-NARROW 15, KNOWN 1, REFUTED 0. No observation was refuted; the translator's ratings were mostly too strong (15 of 23 are drafting slips with a clear intended reading).

Impact classes: WRONG-OR-DIVERGENT-REAL 2, DIVERGENT-CONSTRUCTED 4, UNIFORM-REPAIR 5, FOLLOWS-TEXT 2, NO-EFFECT 2, NOT-TESTED 8.

The results that matter most:

1. **WoT TD 1.1 ComboSecurityScheme (NDX-8).** The prose says exactly one of `oneOf` and `allOf`; Table 17 says both are mandatory. The Appendix B JSON Schema (ajv, python-jsonschema) follows the prose; the SHACL shapes that the working group publishes (`td-validation.ttl`, REC1.1 tag and main, run with pyshacl) follow the table: they reject the specification's own Example 16 shape (allOf only) and accept a definition with both terms.
2. **Nanopublication Guidelines (NDX-15).** Section 3 says every publication-information triple has the nanopublication URI as subject; section 5 only requires one reference. nanopub-py 2.3.0 signs nanopublications with five triples about the `/sig` node, which breaks the literal section 3 MUST, and rejects a section-5-well-formed nanopublication that mentions the URI only as object.
3. **FHIR RDF (NDX-12, NDX-13).** The datatype list of the RDF page and the form shown on the Datatypes page disagree with the normative ShEx schema; ShEx.js and PyShEx agree with each other and reject graphs that follow the prose (xsd:integer, xsd:positiveInteger, untyped URIs, `fhir:value` holding the literal).
4. **CBOR-LD (NDX-3, NDX-4).** The reference implementation (cborld 8.1.0) reproduces an integer/dictionary collision for byte-encoded types (integer 5 decodes to a date string); the Revert Term Map loop of the draft cannot terminate as written, and the reference implementation advances instead (the instrumented run reaches the situation in which the literal loop would spin). NDX-6 is already reported (w3c/cbor-ld#109, open).
5. **Shape Trees (NDX-19 to NDX-23)** could not be run: no implementation of the current algorithms was found (the 2021/2023 JavaScript repositories appear to implement an earlier design). NDX-22 (every assignment its own root) is rated normative because it contradicts the vocabulary definition; the other four are slips with an obvious intended reading.

Several documents are drafts or community reports; the passages were re-checked in the current versions (CBOR-LD editor draft, TD 2.0 editor draft, FHIR R6 build, RO-Crate 1.3.0, Nanopub Guidelines master, Shape Trees main). One part is fixed: RO-Crate 1.3.0 repaired the descriptor-id half of NDX-17.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NDX-1 | `jsonld-extras` Obs 5; Streaming JSON-LD 1.1, section 4.2 (Recommended Triple Ordering) | "Streaming RDF dataset form" is defined as adhering to at least one of five ordering recommendations, which every dataset satisfies | CONFIRMED-NARROW | not reported (w3c/json-ld-streaming issues read, 74 items); passage unchanged in current editor draft | NOT-TESTED |
| NDX-2 | `jsonld-extras` Obs 10; CBOR-LD 1.0, section 7.5.5.3 (Decode XSD DateTime) | Decoding a two-element xsd:dateTime array returns the number instantMs instead of a date-time string | CONFIRMED-NARROW | not reported (w3c/cbor-ld issues read); still present in current editor draft | UNIFORM-REPAIR |
| NDX-3 | `jsonld-extras` Obs 11; CBOR-LD 1.0, sections 7.5.2.1 (Encode Value) and 7.5.2.2 (Create Value Decoder) | A native JSON integer under a byte-encoded table type (xsd:date, xsd:dateTime, url) is encoded as signed bytes but decoded as an unsigned dictionary index, so it can decode to a different value | CONFIRMED-NORMATIVE | not reported (w3c/cbor-ld issues read); still present in current editor draft | FOLLOWS-TEXT |
| NDX-4 | `jsonld-extras` Obs 13; CBOR-LD 1.0, section 7.3.6 (Revert Term Map) | The loop "While def is defined and def.propagate is set to false" never advances, so it does not terminate when the previous context also holds a non-propagating definition | CONFIRMED-NORMATIVE | not reported (w3c/cbor-ld issues read); still present in current editor draft | UNIFORM-REPAIR |
| NDX-5 | `jsonld-extras` Obs 14; CBOR-LD 1.0, section 7.3.5 (Update Term Map) | An embedded context drops every inherited term it does not mention and keeps the old definition of a term that it sets to null | CONFIRMED-NARROW | not reported (w3c/cbor-ld issues read); still present in current editor draft | UNIFORM-REPAIR |
| NDX-6 | `jsonld-extras` Obs 15; CBOR-LD 1.0, section 7.4.3 (Add Context), step 5 and following | The presence of an "@protected" entry, even with value false, protects all terms of a context, and a term-level @protected is ignored | KNOWN | w3c/cbor-ld issue #109 (open), reports both effects; unchanged in the current editor draft | UNIFORM-REPAIR |
| NDX-7 | `jsonld-extras` Obs 19; CBOR-LD 1.0, section 4.2.4 (User-Specified Codecs) | Codecs defined by the specification "MUST be identified with an IRI", but section 4.2.1 identifies them as url, xsd-date, xsd-date-time, multibase | CONFIRMED-NARROW | not reported (w3c/cbor-ld issues read; #118 renamed "url" but did not touch this sentence); still present in current editor draft | NOT-TESTED |
| NDX-8 | `wot-td` Obs 1; Web of Things Thing Description 1.1, section 5.3.3.4 (ComboSecurityScheme), Table 17 | Prose says exactly one of oneOf and allOf must be present, while Table 17 marks both "mandatory" | CONFIRMED-NORMATIVE | partly known: SHACL shapes file carries "FIXME should be exactly one of oneOf or allOf"; issues #1179, #1438, #1595 (closed) touch the rule and the type column, none the mandatory column; unchanged in the TD 2.0 editor draft | WRONG-OR-DIVERGENT-REAL |
| NDX-9 | `wot-td` Obs 2; Web of Things Thing Description 1.1, section 5.4, Table 31 (Form op default) | The default op for a property whose readOnly and writeOnly are both true is described by two rows at once | CONFIRMED-NARROW | related issues #845, #1003, #1346 closed, #1665 open; none about both flags true; unchanged in the TD 2.0 editor draft | DIVERGENT-CONSTRUCTED |
| NDX-10 | `wot-td` Obs 4; Web of Things Thing Description 1.1, section 5.3.2.1 (DataSchema), Table 10, and section 5.4 Table 31 | Table 10 marks DataSchema readOnly and writeOnly "with default" while Table 31 limits their defaults to PropertyAffordance | CONFIRMED-NARROW | related issue #1417 (closed 4 May 2022) led to the comment in Table 31; the "with default" label in Table 10 was left; unchanged in the TD 2.0 editor draft | FOLLOWS-TEXT |
| NDX-11 | `wot-td` Obs 23; Web of Things Thing Description 1.1, section 12.3 (CoAP Content-Format Registration) | Section 12.3 says the Thing Model Content-Format ID is "- (tbd)" while 12.3.2 gives 433 | CONFIRMED-NARROW | unchanged in the TD 2.0 editor draft; no issue found by title or body search | NO-EFFECT |
| NDX-12 | `fhir-rdf` Obs 5; FHIR R5 RDF page, section 2.1.6.6.3.6 (Representing Primitive Elements) | The list of schema types for fhir:v literals conflicts with the page's own example, with fhir.shex, and with the Datatypes table | CONFIRMED-NORMATIVE | not found in the sources searched; unchanged in the R6 snapshot (build.fhir.org) | DIVERGENT-CONSTRUCTED |
| NDX-13 | `fhir-rdf` Obs 7; FHIR R5 Datatypes page, section 2.1.28.0.1.1 (Representations in XML, JSON, and Turtle), RDF | The Datatypes page describes the pre-R5 RDF form (fhir:value holding the literal, fhir:Type.count) which contradicts the RDF page (fhir:v) | CONFIRMED-NORMATIVE | not found; the same text is in the R6 snapshot (build.fhir.org/datatypes.html) | DIVERGENT-CONSTRUCTED |
| NDX-14 | `fhir-rdf` Obs 10; FHIR R5 RDF page, section 2.1.6.6.8 (Concept IRIs and IRI stems) | The IRI stem rule demands "scheme:" followed by an authority, but two of the page's own valid examples (doi:10.1111/, urn:loinc.org:) have none | CONFIRMED-NARROW | not found; the R6 snapshot rewrote the section and I did not find the sentence in it | NOT-TESTED |
| NDX-15 | `nanopub` Obs 5; Nanopublication Guidelines, section 3 (Basic Elements, publication information) and section 5 (Well-formed Nanopublications), criterion 10 | Section 3 requires every publicationInfo triple to have the nanopublication URI as subject; section 5 only requires one reference to it | CONFIRMED-NORMATIVE | not reported (issues #5, #10, #14 of the Guidelines repository ask for proof-reading of section 5 and informative markup, not this); text unchanged in the repository | WRONG-OR-DIVERGENT-REAL |
| NDX-16 | `ro-crate` Obs 1; RO-Crate Metadata Specification 1.2, section "RO-Crate Metadata Document" (structure) against the appendix "RO-Crate JSON-LD" | The Metadata Document MUST use the RO-Crate context by reference, while the appendix says it may be set by reference or by value | CONFIRMED-NARROW | not reported; both sentences are unchanged in RO-Crate 1.3.0 (tag 1.3.0, docs/_specification/1.3) | DIVERGENT-CONSTRUCTED |
| NDX-17 | `ro-crate` Obs 2; RO-Crate Metadata Specification 1.2, section on Detached RO-Crate Packages (structure) and appendix on relative URIs | Detached packages require all data entities to be web-based, yet the root (a Dataset) may be "./"; and converting to detached makes the descriptor id absolute, which the root-finding algorithm cannot match | CONFIRMED-NARROW | second half KNOWN and fixed in RO-Crate 1.3.0 (issue #524, PR #538, "Converting to detached: metadata descriptor must be ro-crate-metadata.json"); first half still present in 1.3.0 | UNIFORM-REPAIR |
| NDX-18 | `ro-crate` Obs 3; RO-Crate Metadata Specification 1.2, section "RO-Crate Website" (structure) and the Detached RO-Crate Package paragraph | The Website rules apply to a package "(or otherwise served in a Detached RO-Crate Package)" but the concept is "undefined for a Detached RO-Crate Package" | CONFIRMED-NARROW | not reported; unchanged in 1.3.0 | NO-EFFECT |
| NDX-19 | `shape-trees` Obs 1; Shape Trees Specification, section 6.4 step 1 (Validate Resource) | "ST st:expectedType" names a property that does not exist; the vocabulary has st:expectsType | CONFIRMED-NARROW | not reported (shapetrees/specification issues read); identical to the saved copy on the main branch | NOT-TESTED |
| NDX-20 | `shape-trees` Obs 2; Shape Trees Specification, section 6.3 step 1 (Validate Contained Resource) | "If TST st:contains is empty, return a true validation result" tests the optional target tree TST, not the parent tree ST | CONFIRMED-NARROW | not reported; same on main | NOT-TESTED |
| NDX-21 | `shape-trees` Obs 4; Shape Trees Specification, section 6.1 (Assign Shape Tree to Resource), recursion over contained resources | The loop over contained resources CR passes R, not CR, to the recursive call | CONFIRMED-NARROW | not reported; same on main | NOT-TESTED |
| NDX-22 | `shape-trees` Obs 5; Shape Trees Specification, section 6.1 (Assign Shape Tree to Resource), properties of the new assignment | "Let st:hasRootAssignment be RASN" makes every assignment its own root, contradicting the vocabulary, section 3.2, the examples and the Unplant algorithm | CONFIRMED-NORMATIVE | not reported; same on main | NOT-TESTED |
| NDX-23 | `shape-trees` Obs 6; Shape Trees Specification, section 6.1 (Assign Shape Tree to Resource), non-root branch | RST and RFN are passed to Validate Contained Resource before they have been set | CONFIRMED-NARROW | not reported; same on main | NOT-TESTED |

## Details

### NDX-1: Streaming RDF dataset form is vacuous

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 5
- Status of the document: W3C Community Group draft report (JSON-LD CG), "Streaming JSON-LD", repository documentation at https://github.com/w3c/json-ld-streaming. Section 4.2 is not marked non-normative (only 4.3 Examples is), so it is normative by the document's own conformance section ("Everything else in this specification is normative").
- Spec text (saved copy):
  - "An RDF dataset that adheres to at least one of these recommendations is considered to have a streaming RDF" (`jsonld-extras/src/json-ld11-streaming.txt`; Streaming JSON-LD 1.1, section 4.2 (Recommended Triple Ordering))
  - "Group triples with the same named graph." (`jsonld-extras/src/json-ld11-streaming.txt`; Streaming JSON-LD 1.1, section 4.2 (Recommended Triple Ordering))
- Review: Recommendation 1 ("Group triples with the same named graph") is satisfied by every dataset whose quads are all in the default graph, and recommendation 4 is satisfied vacuously when no graph name is also a subject, so the "at least one" definition does not constrain anything; Example 13, which the text itself presents as the less compact order, is in streaming form. Against this: the five items are called "recommendations", the note says one cannot always comply with all of them, and the intended meaning (a dataset that follows the ordering that helps a streaming serializer) is clear; the only normative use of the term is in the conformance clause for streaming RDF serializers ("can serialize RDF to JSON-LD for RDF datasets adhering to the streaming RDF dataset form"), which therefore says nothing. Nothing observable changes, so the verdict is CONFIRMED-NARROW (a definition with an obvious intended reading). **Verdict: CONFIRMED-NARROW.**
- Lean: `defaultGraph_streamingForm` states that any list of quads all in the default graph satisfies `StreamingRdfForm`, which is defined as the disjunction of the five checks. This is a faithful statement of the literal definition; the proof is a one-line `Or.inl`. I read the statements, not the proofs in detail.
- Prior knowledge: Fetched the current editor draft (https://w3c.github.io/json-ld-streaming/): the sentence is still there (saved as `cur/streaming-live.txt` in the scratch area). Read all 74 issue and pull-request titles of https://github.com/w3c/json-ld-streaming/issues (open: #29 profiles, #54 buffering, #69 non-propagating scoped contexts); none concerns the definition.
- Minimal input: none (definition only)
- Implementations: none run (see impact).
- Field evidence: none sought beyond the tracker; no streaming serializer checks membership of this form.
- Impact class: **NOT-TESTED**. NOT-TESTED: the definition has no behavioural content, so no input exists on which two implementations could differ. It affects only a reader who tries to turn the conformance clause into a test.

### NDX-2: XSD DateTime decoder returns a number

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 10
- Status of the document: W3C Working Draft (CBOR-LD 1.0, 1 December 2026; the document says "This document is experimental"), editor's draft at https://w3c.github.io/cbor-ld/. The algorithms of section 7 are normative.
- Spec text (saved copy):
  - "Set instantMs to value[0] * 1000 + value[1]." (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.5.5.3 (Decode XSD DateTime))
  - "Return instantMs." (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.5.5.3 (Decode XSD DateTime))
- Review: The algorithm's own heading says it "returns a string"; the integer branch builds `dateString` and returns it; the array branch returns the number `instantMs` and never builds a string. The encoder (7.5.5.2) only produces the array form for values that round-trip exactly, so the decoder as written cannot restore any millisecond-precision date-time. No careful reader would read the literal text as intended (the branch above it and the algorithm's own signature contradict it), hence CONFIRMED-NARROW, although the passage is normative. **Verdict: CONFIRMED-NARROW.**
- Lean: `xsd_datetime` checks the encoder output `[1659960000, 123]` and that the literal decoder gives a number; `decodeXsdDateTimeIntended` gives the string. The statement matches the quoted algorithm; it holds by construction of the literal transcription.
- Prior knowledge: Current editor draft (https://w3c.github.io/cbor-ld/) has the same two steps. Issues of https://github.com/w3c/cbor-ld (132 items, bodies read for "instantMs", "dateTime", "milliseconds") contain only #131 (ISO 8601 or XSD for date and dateTime, about year ranges), not this slip.
- Minimal input: `cases/cborld-test.mjs 10` (a context typing `when` as xsd:dateTime; value `2022-08-08T12:00:00.123Z`) (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | @digitalbazaar/cborld (reference implementation named by the draft) | 8.1.0 | round trip is lossless: `decoded: {"@context":"https://example.org/ctx/a","when":"2022-08-08T12:00:00.123Z"}` (outputs/NDX-2.cborld.txt). Its decoder source is `new Date(value[0] * 1000 + value[1]).toISOString()`, i.e. it returns the string |

- Field evidence: none found beyond the reference implementation's source.
- Impact class: **UNIFORM-REPAIR**. UNIFORM-REPAIR (one implementation only exists, so "uniform" means that the sole reference implementation returns the string, not the number): an implementer who transcribes step 2 literally would produce non-conforming output; anyone following the reference implementation is unaffected.

### NDX-3: Integer values collide with dictionary indices for byte-encoded types

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 11
- Status of the document: W3C Working Draft, same as NDX-2; section 7 is normative.
- Spec text (saved copy):
  - "Set convertToBytes and includeSign to true." (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, sections 7.5.2.1 (Encode Value) and 7.5.2.2 (Create Value Decoder))
  - "Set intValue to the unsigned integer conversion of the valueToDecode bytes." (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, sections 7.5.2.1 (Encode Value) and 7.5.2.2 (Create Value Decoder))
- Review: Step 7.5.2.1.8.3 exists to keep native integers apart from dictionary indices, by writing them as bytes. For types in `typesEncodedAsBytes` (initially "none", xsd:date, xsd:dateTime, "url") dictionary values are ALSO written as bytes (8.2.2), so the two are no longer distinguishable, and the decoder (7.5.2.2 step 8.3) treats every byte string as an unsigned dictionary index. An integer equal to a dictionary index therefore decodes to the dictionary string, and a negative integer produces an unknown-value error. This is a defect in the normative algorithm, not just in wording: the mechanism the text builds for the case does not work for exactly the three default byte-encoded types. Limits: it needs a registry entry with a dictionary for such a type and an ill-typed native integer under that type, which is unusual data; the byte order and length of the "byte sequence" are also left open (not tested). The reference implementation reproduces the collision, so it is observed, not only read. **Verdict: CONFIRMED-NORMATIVE.**
- Lean: `integer_collision` encodes the integer 5 under xsd:date with the dictionary {"2000-01-02": 5} to `bytes [5]` and decodes it to "2000-01-02". It expresses the defect faithfully (with the translator's choice of big-endian minimal bytes).
- Prior knowledge: Current editor draft still has both algorithms unchanged. No issue in https://github.com/w3c/cbor-ld (bodies searched for "signed", "unsigned", "collision", "typesEncodedAsBytes"). The cborld source carries a code comment calling the case "unusual" (lib/codecs/ValueEncoder.js).
- Minimal input: `cases/cborld-test.mjs 11` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | @digitalbazaar/cborld | 8.1.0 | integer 5 under an xsd:date term with the dictionary {"2000-01-02": 5} round-trips to a string: `decoded: {"@context":"https://example.org/ctx/a","day":"2000-01-02"}` followed by `lossless: false`; integer -1: `ERROR  : CborldError Compressed value "255" not found` (outputs/NDX-3.cborld.txt) |

- Field evidence: none found (no user report).
- Impact class: **FOLLOWS-TEXT**. FOLLOWS-TEXT: the only implementation follows the algorithm and shows the collision on a constructed input. Affects registry entries that define dictionaries for xsd:date or xsd:dateTime and data that carries integers there.

### NDX-4: Revert Term Map loop does not advance

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 13
- Status of the document: W3C Working Draft, same as NDX-2; section 7 is normative.
- Spec text (saved copy):
  - "While def is defined and def.propagate is set to false:" (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.3.6 (Revert Term Map))
  - "Set currentContext to activeContext.previousActiveContext" (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.3.6 (Revert Term Map))
- Review: Both the step before the loop and the step inside it set currentContext to `activeContext.previousActiveContext`; activeContext does not change, so once the first lookup finds a non-propagating definition the loop condition stays true forever. Any document with nested non-propagating (type-scoped or `@propagate: false`) definitions of the same term reaches it. No reading of the text terminates; the obvious repair is to walk `currentContext.previousActiveContext`. Step 3 also iterates "[term, def] in activeContext" rather than its term map (a smaller slip). Normative algorithm that does not terminate: CONFIRMED-NORMATIVE. **Verdict: CONFIRMED-NORMATIVE.**
- Lean: `protected_terms` and the other checks of the translation use a fuel bound and the repaired walk; the translator's statement of the non-termination is by reading, not a Lean theorem. I did not find a theorem that proves the divergence.
- Prior knowledge: Current editor draft has the same two steps (lines "Set `currentContext` to `activeContext.previousActiveContext`" twice). No matching issue in https://github.com/w3c/cbor-ld (bodies searched for "previousActiveContext", "Revert Term Map").
- Minimal input: `cases/cborld-test.mjs 13`: context with a type-scoped term `t` and a property-scoped context with `@propagate: false` redefining `t`; document `{"@type":"T","p":{"p":{"x":"y"}}}` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | @digitalbazaar/cborld | 8.1.0 | terminates and round-trips (`lossless: true`). Its `_revertTermMap` walks `currentCtx = currentCtx.previous`. With a print statement added to a private copy, the loop reached a definition with `def.propagate=false` repeatedly (26 REVERT-STEP lines, 18 of them `def.propagate=false`), the exact situation in which the literal text would loop forever (outputs/NDX-4.cborld.txt) |

- Field evidence: none found. The literal algorithm was not run on any implementation (none exists).
- Impact class: **UNIFORM-REPAIR**. UNIFORM-REPAIR (sole reference implementation advances through the previous contexts): affects anyone implementing the draft from the text.

### NDX-5: Update Term Map reverses the inheritance of terms

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 14
- Status of the document: W3C Working Draft, same as NDX-2; section 7 is normative.
- Spec text (saved copy):
  - "Set newTermMap to be an empty map. For [key, value] in entry.termMap:" (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.3.5 (Update Term Map))
  - "Otherwise, if term appears in context, set the value of term in newTermMap to" (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.3.5 (Update Term Map))
- Review: `newTermMap` is built from the newly loaded context only; an inherited term survives only through the last branch, i.e. when it "appears in context" without a definition in the new term map, which is exactly the case where the new context sets it to null (null definitions are skipped when the context is added). Read literally, inherited terms not mentioned in the embedded context are forgotten and nulled terms stay defined, the opposite of JSON-LD context processing, which the draft claims to follow. The reading is natural but the intent is not in doubt and I could not run any implementation of the literal text, so I choose CONFIRMED-NARROW. If a literal implementation exists, it would also be unable to read documents produced by the reference implementation (see below), which would make this a normative interoperability defect. **Verdict: CONFIRMED-NARROW.**
- Lean: The checks use single top-level contexts, as the observation says, so no theorem exercises the difference; the literal translation is faithful to the text.
- Prior knowledge: Current editor draft unchanged. Related but different: https://github.com/w3c/cbor-ld/issues/109 (@protected enforcement), #111 (relative context URLs in other contexts). No issue about inheritance in embedded contexts found in the issue bodies searched.
- Minimal input: `cases/cborld-test.mjs 14` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | @digitalbazaar/cborld | 8.1.0 | keeps inherited terms: for `{"@context":"https://example.org/ctx/base","a":"1","c":{"@context":{"d":"http://ex/d"},"d":"2","b":"3"}}` the inner key `b`, defined only in the outer context, is written as its integer term id (hex `1866 6133`), which the literal text would not allow; and a term set to null in an embedded context is written as the plain string key `a` (`lossless: true`, outputs/NDX-5.cborld.txt). The first run prints `lossless: false` only because the decoder returns the inner keys in the order b, d instead of d, b |

- Field evidence: none found.
- Impact class: **UNIFORM-REPAIR**. UNIFORM-REPAIR (one implementation): the reference implementation follows JSON-LD, not the text, so a decoder built from the text would not read its output.

### NDX-6: "@protected": false protects the context

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 15
- Status of the document: W3C Working Draft, same as NDX-2; section 7 is normative.
- Spec text (saved copy):
  - "Set isProtected to true if "@protected" has an entry in context" (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 7.4.3 (Add Context), step 5 and following)
- Review: The step tests for the presence of the key, not its value, so `{"@protected": false, ...}` protects every term, and step 6.5 stores that single flag on all terms (term-level `@protected` is not read). JSON-LD 1.1 (test pr04, "Do not protect term with @protected: false") says the opposite. The literal reading is the one the authors of the issue below also took. KNOWN because the same two points are reported in https://github.com/w3c/cbor-ld/issues/109 ("`@protected` enforcement is buggy, and possibly out-of-scope"); the working group answer in that issue is that CBOR-LD should not need to check these things, so the text may be removed rather than corrected. **Verdict: KNOWN.**
- Lean: `protected_terms` expresses the literal rule (false still protects; term-level flag overridden). Faithful to the quoted step.
- Prior knowledge: https://github.com/w3c/cbor-ld/issues/109, open; the text of the current editor draft still contains the step (line "Set `isProtected` to `true` if "@protected" has an entry in `context`").
- Minimal input: `cases/cborld-test.mjs 15`: contexts p0 `{"@protected": false, "p": ...}` followed by p1 redefining `p` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | @digitalbazaar/cborld | 8.1.0 | no error for the redefinition: `decoded: {"@context":["https://example.org/ctx/p0","https://example.org/ctx/p1"],"p":"x"}` and `lossless: true` (outputs/NDX-6.cborld.txt). Its source reads `const isProtected = !!context['@protected']`, so false means unprotected. The literal text would raise ERR_PROTECTED_TERM_REDEFINITION here, as issue #109 states |

- Field evidence: https://github.com/w3c/cbor-ld/issues/109 states that the reference implementation does not contain the false-protects bug.
- Impact class: **UNIFORM-REPAIR**. UNIFORM-REPAIR (one implementation): the reference implementation follows JSON-LD. Affects implementers who transcribe the text.

### NDX-7: Codec identifiers are not IRIs

- Source observation: `audit/semweb/coverage/jsonld-extras.md`, observation 19
- Status of the document: W3C Working Draft, same as NDX-2. Section 4 is marked non-normative in the draft, but it contains the MUST and defines the processingModel member used by normative sections.
- Spec text (saved copy):
  - "specification MUST be identified with an IRI." (`jsonld-extras/src/cbor-ld-10.txt`; CBOR-LD 1.0, section 4.2.4 (User-Specified Codecs))
- Review: The sentence sits in the subsection on USER-specified codecs and follows "does not constrain how user-specified codecs behave"; the obvious intent is "Codecs that are NOT defined in this specification". Read literally it contradicts section 4.2.1 and Examples 1 to 3. The intended reading is clear, no processor behaviour depends on it, and the section is marked non-normative: CONFIRMED-NARROW (editorial). **Verdict: CONFIRMED-NARROW.**
- Lean: No theorem; the translation uses the identifiers of section 4.2.1.
- Prior knowledge: https://github.com/w3c/cbor-ld/issues/118 (closed, suggestion to rename special type "url" to "@id") shows that identifier naming was discussed; the MUST sentence is unchanged in the editor draft.
- Minimal input: none
- Implementations: none run (see impact).
- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: the reference implementation hard-codes the four codecs by type (`PROCESSING_MODE_TYPE_ENCODERS` in lib/codecs/ValueEncoder.js) and has no processingModel codec identifiers, so there is nothing to compare.

### NDX-8: ComboSecurityScheme: Table 17 against the "exactly one" rule

- Source observation: `audit/semweb/coverage/wot-td.md`, observation 1
- Status of the document: W3C Recommendation, 5 December 2023 (TD 1.1); tables and the MUST sentence are normative, and section 6.5.1 says Minimal Validation "includes all assertions implied by normative tables".
- Spec text (saved copy):
  - "Exactly one of either oneOf or allOf vocabulary terms MUST be" (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 5.3.3.4 (ComboSecurityScheme), Table 17)
  - "allOf Array of two or more strings identifying other named security scheme definitions, all of which must be satisfied for access. mandatory Array of string" (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 5.3.3.4 (ComboSecurityScheme), Table 17)
  - "This level of validation includes all assertions implied by normative tables in this document" (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 5.3.3.4 (ComboSecurityScheme), Table 17)
- Review: No combo definition satisfies both: the table requires both terms, the sentence forbids having both. Minimal Validation is defined to include "all assertions implied by normative tables", so the table reading is not just decoration. The Appendix B JSON Schema follows the prose (oneOf of two branches, each requiring one term; a definition with both terms matches both branches and is rejected). Examples 16, 18 and 21 use one term only, so under the table reading they are invalid. The intended reading is the prose, but two normative statements disagree and, as the tests show, the working group's own SHACL shapes implement the table reading. **Verdict: CONFIRMED-NORMATIVE.**
- Lean: `combo_table_vs_prose` shows that no combo meets both (Example 16 fails the tables, the variant with both terms passes the tables and fails `comboOk`). Faithful.
- Prior knowledge: https://github.com/w3c/wot-thing-description/issues/1179 (closed: "Missing assertion in ComboSecurityScheme", the rule had no extracted assertion); #1438 and #1595 (closed, `oneOf`/`allOf` type column "string or Array of string"), fixed by PR #1645; none mentions "mandatory". TD 2.0 editor draft (https://w3c.github.io/wot-thing-description/) still lists both as "mandatory". `validation/td-validation.ttl` (tag REC1.1 and main) has `# FIXME should be exactly one of oneOf or allOf` above two properties with `sh:minCount 2`.
- Minimal input: `cases/ndx8-combo-allof.td.json`, `ndx8-combo-oneof.td.json`, `ndx8-combo-both.td.json` (Example 16 shape with allOf, with oneOf, with both) (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | ajv with the Appendix B JSON Schema | 8.20.0 | allOf-only VALID, oneOf-only VALID, both INVALID (`ndx8-combo-both.td.json ajv 8.20.0 INVALID`) |
  | python-jsonschema, same schema | 4.26.0 | same as ajv: allOf-only VALID, oneOf-only VALID, both INVALID |
  | pyshacl with `td-validation.ttl` (REC1.1 tag and main) | 0.40.2 | allOf-only: `conforms=False violations=1 ['https://www.w3.org/2019/wot/security#oneOf']`; oneOf-only: `conforms=False violations=1 ['https://www.w3.org/2019/wot/security#allOf']`; both: `conforms=True violations=0 []` (outputs/NDX-8.pyshacl-jsonschema.txt) |

- Field evidence: Example 16 of the Recommendation (allOf only) is rejected by the shapes that the TD working group publishes for validation, and a definition with both terms (forbidden by the sentence) is accepted by them. I did not search for third-party reports.
- Impact class: **WRONG-OR-DIVERGENT-REAL**. WRONG-OR-DIVERGENT-REAL: the JSON Schema (prose) and the SHACL shapes (table) give opposite answers on the specification's own example. Affects anyone validating Thing Descriptions with combo security schemes using the SHACL file.

### NDX-9: Default op when readOnly and writeOnly are both true

- Source observation: `audit/semweb/coverage/wot-td.md`, observation 2
- Status of the document: W3C Recommendation, 5 December 2023; Table 31 is normative ("a TD Processor MUST follow the Default Value assignments").
- Spec text (saved copy):
  - "Form op Array of string with the elements readproperty and writeproperty when readOnly and writeOnly are set to false or Array of string with the element readproperty when readOnly is set to" (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 5.4, Table 31 (Form op default))
- Review: With readOnly=true and writeOnly=true the second row ("readproperty when readOnly is set to true") and the third row ("writeproperty when writeOnly is set to true") both apply, giving two different defaults (or their union). The input is self-contradictory (a property that can be neither read nor written), so the case is marginal, but the text is a MUST for processors and does not say what happens. Hence CONFIRMED-NARROW: an underspecified corner, no document needs it. **Verdict: CONFIRMED-NARROW.**
- Lean: `propertyOpDefault_both` shows that the rows overlap exactly in the both-true case (length 2 against length 1 elsewhere). Faithful.
- Prior knowledge: https://github.com/w3c/wot-thing-description/issues/845, #1003, #1346 (closed; op defaults and read/write-only), #1665 (open; mapping of op values to data schemas). I read the first lines of #845 and #1665 only; neither raises the both-true case in the text I read. The TD 2.0 editor draft repeats the rows unchanged.
- Minimal input: `cases/ndx9-both-readonly-writeonly.td.json` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | node-wot (@node-wot/td-tools 0.9.0, @node-wot/core 0.9.2) | 0.9.0 / 0.9.2 | `parseTD` keeps readOnly=true and writeOnly=true; `ProtocolHelpers.getPropertyOpValues` returns the empty list: `getPropertyOpValues -> []` (outputs/NDX-9.node-wot.txt). The library source logs "Property was declared both as readOnly and writeOnly." A third behaviour, different from either row |

- Field evidence: only the one implementation above.
- Impact class: **DIVERGENT-CONSTRUCTED**. DIVERGENT-CONSTRUCTED: the implementation gives neither of the two defaults the text allows; affects only TDs that set both flags.

### NDX-10: "with default" for DataSchema readOnly and writeOnly

- Source observation: `audit/semweb/coverage/wot-td.md`, observation 4
- Status of the document: W3C Recommendation, 5 December 2023; both tables are normative.
- Spec text (saved copy):
  - "readOnly Boolean value that is a hint to indicate whether a property interaction / value is read only (=true) or not (=false). with default boolean" (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 5.3.2.1 (DataSchema), Table 10, and section 5.4 Table 31)
  - "The default value for this vocabulary term applies only to the PropertyAffordance level definition. In other contexts, such as DataSchema definitions, the" (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 5.3.2.1 (DataSchema), Table 10, and section 5.4 Table 31)
- Review: Table 31 explicitly resolves the question ("In other contexts, such as DataSchema definitions, the vocabulary term is optional"), and a processor that follows Table 31 does the sensible thing. What is left is a label in Table 10 that promises a default Table 31 does not give. A careful reader takes Table 31; no conflicting behaviour follows, so CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: `withDefault_rows_vs_table31` lists exactly the two Table 10 rows (DataSchema readOnly, writeOnly) with no Table 31 entry. Faithful, it is a statement about the printed tables.
- Prior knowledge: https://github.com/w3c/wot-thing-description/issues/1417 ("Default values of readOnly and writeOnly for non-property affordances", closed; the Table 31 comment is the outcome, the DataSchema label was not changed). The TD 2.0 editor draft still has "with default" in the DataSchema table.
- Minimal input: `cases/ndx10-event-data-readonly.td.json` (an event whose data schema has readOnly true; a property without the flags) (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | node-wot td-tools | 0.9.0 | defaults are filled for properties only: `property status readOnly= false writeOnly= false` and the event data stays `event ev data= {"type":"string","readOnly":true}` with no writeOnly added (outputs/NDX-10.node-wot.txt) |

- Field evidence: none.
- Impact class: **FOLLOWS-TEXT**. FOLLOWS-TEXT in the sense that the processor applies Table 31; nobody is hurt, only a reader of Table 10 is misled.

### NDX-11: Content-Format ID for Thing Model: tbd against 433

- Source observation: `audit/semweb/coverage/wot-td.md`, observation 23
- Status of the document: W3C Recommendation, 5 December 2023; IANA considerations section (registration text).
- Spec text (saved copy):
  - "Content-Format ID for WoT Thing Description is 432 and for the WoT Thing Model is - (tbd)." (`wot-td/src/td11.txt`; Web of Things Thing Description 1.1, section 12.3 (CoAP Content-Format Registration))
- Review: The introductory sentence is a left-over from before registration; 12.3.2 gives ID 433 and the IANA registry lists application/tm+json as 433 (registered 2022-10-06). Editorial slip with a clear correct value. **Verdict: CONFIRMED-NARROW.**
- Lean: no theorem; the translation uses 433.
- Prior knowledge: IANA CoRE Parameters registry, fetched 12 Dec 2026 (https://www.iana.org/assignments/core-parameters/core-parameters.xml): 432 application/td+json, 433 application/tm+json (outputs/NDX-11.iana.txt). No TD issue found (#880 "provide CoAP content-format id 432 in the TD spec" is the earlier registration request).
- Minimal input: none
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | IANA registry (reference, not an implementation) | 2026-12-12 | `<id>433</id>` for `application/tm+json` |

- Field evidence: none needed.
- Impact class: **NO-EFFECT**. NO-EFFECT: the registry and 12.3.2 agree; only the lead sentence is stale.

### NDX-12: Datatypes of fhir:v literals: list against fhir.shex

- Source observation: `audit/semweb/coverage/fhir-rdf.md`, observation 5
- Status of the document: HL7 FHIR R5 (STU), the RDF page has "Standards Status: Normative" (in the current build); the ShEx schema fhir.shex is normative "in the sense that if purported FHIR RDF data is inconsistent with the ShEx schema ... that data is known to be invalid".
- Spec text (saved copy):
  - "The value has two parts: a literal string that contains" (`fhir-rdf/src/rdf-current.txt`; FHIR R5 RDF page, section 2.1.6.6.3.6 (Representing Primitive Elements))
- Review: The page lists nine schema types (boolean, integer, decimal, base64Binary, dateTime, date, gYear, gYearMonth, time) and says nothing about uri, url, canonical, oid, uuid, code, id, string, positiveInt, unsignedInt. Its own example writes `"http://loinc.org"^^xsd:anyURI` (anyURI is not in the list), and the R6 snapshot of the page adds an example `[ fhir:v "2"^^xsd:positiveInteger ]`, also not in the list. fhir.shex requires `xsd:int` for integer, positiveInt and unsignedInt, and `xsd:anyURI` for uri, url, canonical, oid, uuid, and the Datatypes page gives xs:positiveInteger and xs:nonNegativeInteger. So a serializer that follows the list (xsd:integer), or the R6 example (xsd:positiveInteger), or leaves URIs untyped produces graphs that the normative ShEx rejects. Normative prose against a normative schema, with concrete failing inputs: CONFIRMED-NORMATIVE. **Verdict: CONFIRMED-NORMATIVE.**
- Lean: `integer_typing_conflict` and `obs123_listPolicy_differs` express the three-way conflict and the policy difference; faithful to the printed lists.
- Prior knowledge: The R6 snapshot (https://build.fhir.org/rdf.html) keeps the list (with an added rdf:XMLLiteral sentence) and still shows `[ fhir:v "2"^^xsd:positiveInteger ]`; its fhir.shex still has `fhir:v xsd:int` for integer. I did not search the HL7 JIRA tracker (not reachable by script) or mailing lists. Incidental findings on the published R5 fhir.shex while testing: it IMPORTs Base.shex, which is not available at hl7.org/fhir/R5/Base.shex (HTTP 300/404), and it declares `<Resource>` twice (lines 4965 and 16692), which shex.js rejects as "already defined".
- Minimal input: `cases/ndx12-mini.shex` (the primitive-type shapes copied verbatim from fhir.shex, Element reduced, Base empty, plus three holder shapes), `ndx12-flat.shex` (same without EXTENDS for pyshex), data `cases/ndx12-*.ttl` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | ShEx.js (@shexjs/cli) | 1.0.0-alpha.33 | xsd:int PASS (`ShapeTest`), xsd:integer FAIL (`Failure`), xsd:positiveInteger FAIL, positiveInt as xsd:int PASS, uri as xsd:anyURI PASS, uri as plain string FAIL (outputs/NDX-12.shex-js.txt) |
  | PyShEx | 0.9.0 | same six results, e.g. `pyshex 0.9.0 ndx12-int-xsdinteger.ttl IntHolder conforms=False` and `pyshex 0.9.0 ndx12-pos-xsdpositiveInteger.ttl PosHolder conforms=False` (outputs/NDX-12.pyshex.txt) |
  | rudof | 0.3.45 | NOT used: it failed even the conforming xsd:int case on the EXTENDS schema, so its result is not informative |

- Field evidence: none found; the full fhir.shex could not be run (see above), the verbatim shape lines were used instead.
- Impact class: **DIVERGENT-CONSTRUCTED**. DIVERGENT-CONSTRUCTED: two independent ShEx engines agree with each other and with the schema, against the page's list and example. Affects authors of FHIR RDF serializers who follow the prose.

### NDX-13: Datatypes page uses the old fhir:value form for primitives

- Source observation: `audit/semweb/coverage/fhir-rdf.md`, observation 7
- Status of the document: HL7 FHIR R5; the Datatypes page header gives "Maturity Level: Normative | Standards Status: Partially Normative" and the section on primitive types is within the normative part (the following complex-type sections are labelled "Normative").
- Spec text (saved copy):
  - "The value is represented in RDF as a relationship with the URI "http://hl7.org/fhir/value". Using the normal prefix, this becomes:" (`fhir-rdf/src/datatypes-r5.txt`; FHIR R5 Datatypes page, section 2.1.28.0.1.1 (Representations in XML, JSON, and Turtle), RDF)
  - "fhir:Type.count [ fhir:value "2"^^xsd:integer ]" (`fhir-rdf/src/datatypes-r5.txt`; FHIR R5 Datatypes page, section 2.1.28.0.1.1 (Representations in XML, JSON, and Turtle), RDF)
- Review: The sentence is a statement of fact about the representation and it is false for R5: the literal is held by `fhir:v`, `fhir:value` is the name of the element called value, element predicates are `fhir:count` (no class prefix), and the datatype for FHIR integer is xsd:int in the ShEx. The page also says decimals need no explicit type while the RDF page says they must be typed by inspection. Because a normative page makes a false claim and a graph built from it is invalid for the normative ShEx, CONFIRMED-NORMATIVE; the weak point is that the passage is an illustration ("take an element of name count") and a careful reader would follow the RDF page, which the Datatypes page points to ("see the XML, JSON and Turtle format definitions"). **Verdict: CONFIRMED-NORMATIVE.**
- Lean: no theorem; the translation follows the RDF page (stated under Choice).
- Prior knowledge: R6 snapshot https://build.fhir.org/datatypes.html still contains the sentence (found with grep in the fetched copy). No issue found; HL7 JIRA not searched.
- Minimal input: `cases/ndx13-datatypes-form.ttl` against `cases/ndx13-rdf-page-form.ttl` (same schema as NDX-12, shape `CountHolder`) (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | ShEx.js | 1.0.0-alpha.33 | Datatypes-page form `Failure`, RDF-page form `ShapeTest` (outputs/NDX-13.shex-js.txt) |
  | PyShEx | 0.9.0 | `pyshex 0.9.0 ndx13-datatypes-form.ttl CountHolder conforms=False`; `pyshex 0.9.0 ndx13-rdf-page-form.ttl CountHolder conforms=True` (outputs/NDX-13.pyshex.txt) |

- Field evidence: none found.
- Impact class: **DIVERGENT-CONSTRUCTED**. DIVERGENT-CONSTRUCTED: affects readers who implement RDF output from the Datatypes page alone.

### NDX-14: IRI stem "followed by an authority"

- Source observation: `audit/semweb/coverage/fhir-rdf.md`, observation 10
- Status of the document: HL7 FHIR R5 RDF page ("Standards Status: Normative" in the current build); the sentence is a MUST.
- Spec text (saved copy):
  - "MUST start with a "scheme:" string, such as "http:"," (`fhir-rdf/src/rdf-current.txt`; FHIR R5 RDF page, section 2.1.6.6.8 (Concept IRIs and IRI stems))
  - ""https:", "urn:" or any other valid scheme, followed by an" (`fhir-rdf/src/rdf-current.txt`; FHIR R5 RDF page, section 2.1.6.6.8 (Concept IRIs and IRI stems))
  - "doi:10.1111/" (`fhir-rdf/src/rdf-current.txt`; FHIR R5 RDF page, section 2.1.6.6.8 (Concept IRIs and IRI stems))
- Review: The same paragraph says the stem "MUST be in the form of an IRI as defined by the IRI production in RFC 3987", which does not require an authority, and lists doi:10.1111/ and urn:loinc.org: as valid. The intended reading (an RFC 3987 IRI) is unambiguous, so the extra clause is an editorial overstatement: CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: `appendix2_no_authority` shows that `hasSchemeAndAuthority` is false for the two examples. Faithful; the translator provides both readings.
- Prior knowledge: The current build (https://build.fhir.org/rdf.html, section 2.1.6.6.4.13 "Concept IRIs and IRI Stems") is organised differently; the grep for "authority" in the fetched copy was not exhaustive, so I do not claim it is fixed there.
- Minimal input: `cases/ndx14-stems.py` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | rfc3987 (Python) | 1.3.8 | all six stems in the page are valid IRIs; `doi:10.1111/ RFC3987 IRI: valid   authority=None` and `urn:loinc.org: RFC3987 IRI: valid   authority=None` (outputs/NDX-14.rfc3987.txt) |

- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: I know of no FHIR tool that enforces the authority clause, so there was nothing to compare; the output only shows that the examples are valid IRIs.

### NDX-15: Publication information: subject must be N or merely mention N

- Source observation: `audit/semweb/coverage/nanopub.md`, observation 5
- Status of the document: Community document "Nanopublication Guidelines" (ReSpec page, repository https://github.com/Nanopublication/Guidelines, no formal standard); no part is marked informative (open issue #10 asks for that), so the MUST/SHOULD sentences are normative by the document's own use of the words, and section 5 states "A nanopublication MUST comply with all of the following criteria to be considered well-formed".
- Spec text (saved copy):
  - "publicationInfo graph MUST be the nanopublication URI and SHOULD contain attribution and timestamp. Examples of" (`nanopub/src/guidelines.txt`; Nanopublication Guidelines, section 3 (Basic Elements, publication information) and section 5 (Well-formed Nanopublications), criterion 10)
  - "Triples in [I] have at least one reference to [N]" (`nanopub/src/guidelines.txt`; Nanopublication Guidelines, section 3 (Basic Elements, publication information) and section 5 (Well-formed Nanopublications), criterion 10)
- Review: Read literally, section 3 makes the publication information graph a graph about N only; section 5 allows triples about other things as long as one triple mentions N. A signed nanopublication needs triples about the signature node (`<N>/sig npx:hasAlgorithm ...`), which breaks the section 3 MUST but satisfies section 5. No sentence reconciles the two. Concrete input and a real implementation hit it, so CONFIRMED-NORMATIVE (a careful reader could argue that "in this case" restricts section 3 to simple descriptions of N, but the Guidelines do not say that). **Verdict: CONFIRMED-NORMATIVE.**
- Lean: `wellFormed_but_not_basic` states that the translated example `Q1sig` is well-formed and fails `BasicElementsMust`. It expresses the conflict faithfully (it separates the two rules).
- Prior knowledge: https://github.com/Nanopublication/Guidelines issues (24 read): #5 "Section 5 proof reading" (criteria should be implementation-independent), #10 "Informative Sections", #14 "Improve layout of Section 5 rules". The sentence is unchanged in the master branch (checked 12 Dec 2026).
- Minimal input: `cases/ndx15-A-all-subject-N.trig`, `ndx15-B-one-N-one-other.trig`, `ndx15-C-N-only-as-object.trig`, `ndx15-sign.py`, `ndx15-check.py` (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | nanopub-py | 2.3.0 | signing a nanopublication with a throw-away RSA key (nothing published) gives `pubinfo subject .../sig -> ['signedBy', 'hasSignature', 'hasPublicKey', 'hasAlgorithm', 'hasSignatureTarget']` next to the single triple about the nanopublication, and `is_valid: True`; case B (one triple about N, one about another subject) `is_valid -> True`; case C (N only as object of a pubinfo triple, well-formed by section 5) `MalformedNanopubError: The pubinfo graph should contain at least one triple that has the nanopub URI as subject` (outputs/NDX-15.nanopub-py.txt). Its own rule is a third reading: at least one triple with N as subject |

- Field evidence: nanopub-py, the community Python client, produces nanopublications whose publication information breaks the literal section 3 MUST, and rejects a section-5-well-formed nanopublication. I did not test nanopub-java or the registries.
- Impact class: **WRONG-OR-DIVERGENT-REAL**. WRONG-OR-DIVERGENT-REAL: the reference client's own output violates the literal MUST, and its validity check differs from section 5. Affects implementers of validators and signers.

### NDX-16: JSON-LD context by reference or by value

- Source observation: `audit/semweb/coverage/ro-crate.md`, observation 1
- Status of the document: Community specification (ResearchObject, page status "Recommendation", repository https://github.com/ResearchObject/ro-crate); the structure sentence uses uppercase MUST (BCP 14), the appendix sentence uses lowercase "may", which is not a requirement keyword; the appendices carry no normative/informative marking.
- Spec text (saved copy):
  - "MUST use the <em>RO-Crate JSON-LD Context</em> <a href="https://w3id.org/ro/crate/1.2/context">https://w3id.org/ro/crate/1.2/context</a> by reference." (`ro-crate/src/structure.html`; RO-Crate Metadata Specification 1.2, section "RO-Crate Metadata Document" (structure) against the appendix "RO-Crate JSON-LD")
  - "may either be set by reference to" (`ro-crate/src/appendix_jsonld.html`; RO-Crate Metadata Specification 1.2, section "RO-Crate Metadata Document" (structure) against the appendix "RO-Crate JSON-LD")
- Review: The two sentences cannot both hold if "may" is read as permission. Against a conflict: the requirement is the uppercase MUST in the structure section, and a lowercase "may" in an appendix describing JSON-LD in general is weaker evidence; the specification is still ambiguous about whether a merged context is acceptable. I take the intended reading to be the MUST (the 1.3 text keeps both sentences, but the validator follows the MUST), so CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: `contextByRefOrValue` gives the permissive reading, `contextByReference` the strict one; faithful.
- Prior knowledge: https://github.com/ResearchObject/ro-crate/issues/381 ("Specification: Contradicting statements in 1.2 text", closed) lists other contradictions and does not list this one; 606 issue and PR bodies searched for "by value" and "by reference": only #50 (introduction) matched. Tag 1.3.0 text: structure.md "MUST use the _RO-Crate JSON-LD Context_ <https://w3id.org/ro/crate/1.3/context> by reference", jsonld.md "may either be set by reference ... or by value (merging the two documents)".
- Minimal input: `cases/ndx16-ref/` and `cases/ndx16-val/` (same crate, context by reference and with the 1.2 context merged in by value) (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | roc-validator (rocrate-validator) | 0.14.0 | by reference: passed. By value: `passed: False`, `REQUIRED or ro-crate-1.2_4.2 or RO-Crate file descriptor "ro-crate-metadata.json" does not reference the required context "https://w3id.org/ro/crate/1.2/context"` (outputs/NDX-16.roc-validator.txt) |
  | ro-crate-py | 0.17.0 | loads both crates and writes both back with the context by reference: `ndx16-val loaded; root = ./ ; written @context is str https://w3id.org/ro/crate/1.2/context` (outputs/NDX-16.ro-crate-py.txt) |

- Field evidence: the community validator rejects what the appendix calls allowed; the reader library accepts and normalises. No user report found.
- Impact class: **DIVERGENT-CONSTRUCTED**. DIVERGENT-CONSTRUCTED: affects tools that produce self-contained crates (embedding the context for offline use).

### NDX-17: Detached packages: root entity and descriptor id

- Source observation: `audit/semweb/coverage/ro-crate.md`, observation 2
- Status of the document: Community specification as for NDX-16; sections are normative (uppercase MUST/MAY).
- Spec text (saved copy):
  - "then @id MAY be any valid URI - including" (`ro-crate/src/structure.html`; RO-Crate Metadata Specification 1.2, section on Detached RO-Crate Packages (structure) and appendix on relative URIs)
  - "MUST be Web-based Data Entities." (`ro-crate/src/structure.html`; RO-Crate Metadata Specification 1.2, section on Detached RO-Crate Packages (structure) and appendix on relative URIs)
- Review: Two parts. (a) The root data entity is a Dataset whose id may be a relative URI, so by the definition of "Data Entity" (type File or Dataset, absolute or relative id) it is a data entity, and "Any data entities ... MUST be Web-based" would forbid `./` that the preceding sentence allows. The only sensible reading excepts the root; CONFIRMED-NARROW. (b) The appendix procedure for converting to detached produced absolute descriptor ids, after which the "Finding the Root Data Entity" algorithm, which matches `ro-crate-metadata.json` exactly, finds no root. This was real in 1.2 (our saved appendix lacks the warning) and was fixed in 1.3.0: "the metadata descriptor must be ro-crate-metadata.json and should not be converted to an absolute path" (changelog). **Verdict: CONFIRMED-NARROW.**
- Lean: `rel_absolutize_doc` shows the root lookup failing after absolutizing; faithful for 1.2 and obsolete for 1.3.0.
- Prior knowledge: https://github.com/ResearchObject/ro-crate/issues/524 and PR #538 (closed 15 June 2026) fix part (b); #381 (closed) discusses related root/detached contradictions; the 1.3.0 text (tag 1.3.0, structure.md line "Any data entities in a Detached RO-Crate Package MUST be Web-based Data Entities") still has part (a).
- Minimal input: `cases/ndx17-detached-root-dot/` and `cases/ndx17-detached-root-abs/` (detached crates with root "./" and with an absolute root, one web-based file) (under `semweb_ext/newdefects/new-data/`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | roc-validator, `--packaging-mode detached` | 0.14.0 | both accepted: `### ndx17-detached-root-dot (--packaging-mode detached) passed: True` and `### ndx17-detached-root-abs (--packaging-mode detached) passed: True` (outputs/NDX-17.roc-validator.txt) |

- Field evidence: none found for part (a).
- Impact class: **UNIFORM-REPAIR**. UNIFORM-REPAIR (one validator): it does not apply the literal MUST to the root. Part (b) affected users of the 1.2 conversion appendix until 1.3.0.

### NDX-18: RO-Crate Website in detached packages

- Source observation: `audit/semweb/coverage/ro-crate.md`, observation 3
- Status of the document: Community specification as for NDX-16; uppercase MUST.
- Spec text (saved copy):
  - "is undefined for a <em>Detached RO-Crate Package</em>." (`ro-crate/src/structure.html`; RO-Crate Metadata Specification 1.2, section "RO-Crate Website" (structure) and the Detached RO-Crate Package paragraph)
  - "(or otherwise served in a <em>Detached RO-Crate Package</em>), the RO-Crate Website MUST:" (`ro-crate/src/structure.html`; RO-Crate Metadata Specification 1.2, section "RO-Crate Website" (structure) and the Detached RO-Crate Package paragraph)
- Review: The MUST applies conditionally ("If present ... or otherwise served"), and the later sentence says the concept is undefined for detached packages. Together they say that a detached package has no website requirement unless one is served; the apparent conflict is a drafting inconsistency without a case where a conformance verdict changes. CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: no theorem; the translation applies the website rules to attached packages only.
- Prior knowledge: 1.3.0 text has both sentences (structure.md lines 148 and 231). No issue found.
- Minimal input: none (see implementation source)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | roc-validator | 0.14.0 | the website check is skipped unless the package is attached: `if not context.ro_crate.is_attached(): context.record_skip(...) return CheckResult.SKIPPED` (outputs/NDX-18.roc-validator-source.txt); detached crates in NDX-17 pass without a preview file |

- Field evidence: none.
- Impact class: **NO-EFFECT**. NO-EFFECT: no observable difference between readings.

### NDX-19: st:expectedType against st:expectsType

- Source observation: `audit/semweb/coverage/shape-trees.md`, observation 1
- Status of the document: W3C Solid Community Group draft (Status CG-DRAFT in the Bikeshed source, repository https://github.com/shapetrees/specification); the algorithms are normative operations.
- Spec text (saved copy):
  - "Return a failing validation result if `ST st:expectedType` is set and is not the resource type of `R`" (`shape-trees/src/index.bs`; Shape Trees Specification, section 6.4 step 1 (Validate Resource))
- Review: A one-word slip: section 2 and the vocabulary define `st:expectsType`, and the literal property is undefined. The intended reading is obvious; with the literal reading "is set" would be false everywhere and the check would never fire. CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: No theorem cited; the translation reads `st:expectsType`.
- Prior knowledge: Current main branch of https://github.com/shapetrees/specification (last commit 2 September 2026) is byte-identical to the saved `index.bs`. Issue list (81 items) read by title and searched for "expectedType", "hasRootAssignment", "TST", "RTASN": no hit.
- Minimal input: none
- Implementations: none run (see impact).
- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: the only implementations I found (shapetrees/shapetrees.js, 2021, a port of an earlier Java library; shapetrees/test-suite, 2023) appear to implement an earlier locator-based design; I listed their files but did not install or run them. No implementation of the current algorithms was found.

### NDX-20: TST or ST in Validate Contained Resource

- Source observation: `audit/semweb/coverage/shape-trees.md`, observation 2
- Status of the document: W3C Solid Community Group draft, as NDX-19.
- Spec text (saved copy):
  - "If `TST st:contains` is empty, return a true validation result" (`shape-trees/src/index.bs`; Shape Trees Specification, section 6.3 step 1 (Validate Contained Resource))
- Review: Step 2 ("If TST is provided but does not exist in ST st:contains return false") shows that the first step is meant to say that a parent tree without `st:contains` places no restriction. With `TST` the literal text would accept any request that names a tree with no `st:contains` (for example a non-RDF resource tree) into any managed container without the membership check; that is a different result on a concrete input (`validateContained_literal_differs`), but the evident intent makes the literal reading unlikely. CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: `validateContained_literal_differs` shows the literal version accepts a binary resource that the repaired version rejects. Faithful to the two readings.
- Prior knowledge: as NDX-19.
- Minimal input: none
- Implementations: none run (see impact).
- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: no implementation of the current algorithms found (see NDX-19).

### NDX-21: Assign recurses on R instead of CR

- Source observation: `audit/semweb/coverage/shape-trees.md`, observation 4
- Status of the document: W3C Solid Community Group draft, as NDX-19.
- Spec text (saved copy):
  - "Call [[#assign-resource]] with inputs: `RTMR`, `RTASN`, `RASN`, `R`, `NULL`" (`shape-trees/src/index.bs`; Shape Trees Specification, section 6.1 (Assign Shape Tree to Resource), recursion over contained resources)
- Review: The loop variable CR is declared and never used, and the call repeats the same primary resource R, so the literal algorithm recurses on itself and never reaches the contained resources; the intended call is with CR. The literal reading is not a reasonable one (a variable named for the loop and unused), so CONFIRMED-NARROW although the algorithm as written does not terminate. **Verdict: CONFIRMED-NARROW.**
- Lean: `assign_literal_diverges` (out of fuel at both 12 and 40) and `plant_literal_rejected` express the divergence of the literal reading faithfully.
- Prior knowledge: as NDX-19.
- Minimal input: none
- Implementations: none run (see impact).
- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: no implementation of the current algorithms found (see NDX-19).

### NDX-22: Every assignment becomes its own root assignment

- Source observation: `audit/semweb/coverage/shape-trees.md`, observation 5
- Status of the document: W3C Solid Community Group draft, as NDX-19.
- Spec text (saved copy):
  - "Let `st:hasRootAssignment` be `RASN`" (`shape-trees/src/index.bs`; Shape Trees Specification, section 6.1 (Assign Shape Tree to Resource), properties of the new assignment)
- Review: The new assignment RASN is for the resource R; setting its root assignment to RASN makes each contained assignment a root. The vocabulary row for st:hasRootAssignment, section 3.2 ("any subsequent assignment applied within that managed hierarchy reference it via st:hasRootAssignment"), the examples (child assignments pointing at assignment1), and section 6.2 (which finds assignments through `RTASN`, "equivalent to RASN st:hasRootAssignment") all require the root of the planted hierarchy (RTASN). Several normative statements are contradicted and the Lean run shows the practical effect (nine managers remain after unplant). Slip with clear intent, but consequences of a different kind from NDX-19 to 21, and it contradicts the vocabulary definition: CONFIRMED-NORMATIVE. **Verdict: CONFIRMED-NORMATIVE.**
- Lean: `selfRoot_breaks_unplant` shows that after planting with the self-root variant, unplanting leaves 9 managers. Faithful to the variant.
- Prior knowledge: as NDX-19 (the Plant algorithm at line 923 correctly sets the root assignment of the plant root to itself, which may have been copied).
- Minimal input: none
- Implementations: none run (see impact).
- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: no implementation of the current algorithms found (see NDX-19).

### NDX-23: Unset inputs RST and RFN

- Source observation: `audit/semweb/coverage/shape-trees.md`, observation 6
- Status of the document: W3C Solid Community Group draft, as NDX-19.
- Spec text (saved copy):
  - "Call [[#validate-contained-resource]] with inputs: `PASN st:assigns`, `R`, `RST`, `RFN`" (`shape-trees/src/index.bs`; Shape Trees Specification, section 6.1 (Assign Shape Tree to Resource), non-root branch)
- Review: In this branch RST and RFN are only assigned from the result of the call itself (the next two steps); they are meant as the optional target tree and focus node and should be NULL. Minor drafting error with an obvious intent: CONFIRMED-NARROW. **Verdict: CONFIRMED-NARROW.**
- Lean: no theorem; translated with NULL, NULL.
- Prior knowledge: as NDX-19.
- Minimal input: none
- Implementations: none run (see impact).
- Field evidence: none.
- Impact class: **NOT-TESTED**. NOT-TESTED: no implementation of the current algorithms found (see NDX-19).

## Tools and versions

Python 3.12.12, Node v20.19.2 (no Java needed). Installed under `$DATA` = `<scratch>/newdefects/new-data/` (about 250 MB): @digitalbazaar/cborld 8.1.0; ajv 8.20.0 with ajv-formats; python-jsonschema 4.26.0; pyshacl 0.40.2 with rdflib 7.6.0; @node-wot/td-tools 0.9.0 and @node-wot/core 0.9.2; rfc3987 1.3.8; nanopub (nanopub-py) 2.3.0; roc-validator (rocrate-validator) 0.14.0; rocrate (ro-crate-py) 0.17.0. Reused from `newdefects/shex/`: ShEx.js (@shexjs/cli 1.0.0-alpha.33), PyShEx 0.9.0, rudof 0.3.45 (tried, not used, see NDX-12). Documents fetched (read only): current editor drafts and tags named in the details, the IANA CoRE registry, `td-validation.ttl` (REC1.1 tag and main), GitHub issue lists through the public API.

## Not done

- NDX-19 to NDX-23 (Shape Trees): not run; no implementation of the current algorithms exists as far as I found. The Lean theorems were read by statement only.
- NDX-1, NDX-7, NDX-14: no behaviour to compare (definition, editorial sentence, IRI-stem rule with no known enforcing tool).
- The literal CBOR-LD text (NDX-4, NDX-5, NDX-6) was not run in any implementation, because none exists; conclusions rest on the reference implementation deviating from it and on reading. Byte order and length of integer byte sequences (NDX-3) were not tested.
- FHIR: the full `fhir.shex` could not be run (Base.shex unavailable, duplicate `<Resource>` shape), so the primitive-type shapes were copied verbatim into a small schema. HL7 JIRA and mailing lists were not searched; no web search for Stack Overflow or forum reports was made for any entry.
- GitHub issue searches were done by downloading issue and pull-request bodies and searching them locally; comments of issues were read only where named above. The GitHub search API was rate-limited.
- nanopub-java, other nanopublication registries and the Nanopub validators were not tested; RO-Crate validator profile for 1.3 was not tested (0.14.0 knows 1.2).
