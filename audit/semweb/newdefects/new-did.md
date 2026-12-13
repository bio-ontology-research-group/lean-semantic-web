# Decentralized Identifiers, Controlled Identifiers and VCALM: audit of translation observations

Group `new-did`, id prefix NDID. Work list: 20 observations (controlled-ids 8, did11 6, did-core 2, vcalm 4; the `multibase` coverage file has none on the work list). Inputs and raw outputs: `semweb_ext/newdefects/new-did/` (`cases/`, `outputs/`, `COMMANDS.md`). Saved documents are under `$DATA/semweb-audit-scratch/full/<name>/src/`, with `$DATA=<data>`.

## Summary

20 observations. Verdicts: CONFIRMED-NORMATIVE 6 (NDID-2, 6, 9, 15, 18, 20); CONFIRMED-NARROW 7 (NDID-4, 5, 7, 10, 13, 17, 19); KNOWN 7 (NDID-1, 3, 8, 11, 12, 14, 16); REFUTED 0.

Impact classes: WRONG-OR-DIVERGENT-REAL 2 (NDID-9, NDID-15), DIVERGENT-CONSTRUCTED 2 (NDID-13, NDID-20), UNIFORM-REPAIR 5 (NDID-2, NDID-3, NDID-4, NDID-6, NDID-12), FOLLOWS-TEXT 1 (NDID-14), NO-EFFECT 2 (NDID-7, NDID-8), NOT-TESTED 8 (NDID-1, 5, 10, 11, 16, 17, 18, 19). All 7 KNOWN entries are open or unfixed in the current drafts, so "known" does not mean repaired.

Results that matter most:

1. Relative DID URLs (NDID-9 and NDID-15, DID Core 1.0 and DID 1.1): the text says RFC 3986 reference resolution MUST be used with a "scheme did" and an "authority" `method:id`, but a DID has no `//` authority. Run on the base `did:example:123456789abcdefghi`, jsonld.js and PyLD resolve `#key-1` and `?service=files` correctly but give `did:/path` and `did:key-1` for `/path` and `key-1`; Python `urljoin` and Java `URI.resolve` return the reference unchanged (even `#key-1` is not resolved); the WHATWG `URL` class throws for everything except `#key-1`. A user report in the DID working group tracker (w3c/did issue 880) says libraries differ here; the exact "authority" wording is not reported, a related wording issue is open (w3c/did issue 934).
2. Controlled Identifiers 1.0 (a W3C Recommendation) mandates two multikey and multibase encodings that no implementation uses: the BLS12-381 secret key prefix `0x8030` (the varint of `0x130a` is `0x8a26`, which the Digital Bazaar library emits; and a BLS secret key is 32 bytes, not 96) and the `u` (base64url) multibase algorithm of section 3.1, which gives `Bm` for the byte `0x66` where every real encoder gives `Zg`. The second one is open in the group's tracker (w3c/cid issue 158); the first I could not find reported.
3. The Controlled Identifiers vocabulary rule (section 4.1: every term is `https://w3id.org/security#TERM` or `#TERMmethod`, implementations "MUST use these URLs") contradicts the normative JSON-LD context in 8 terms; jsonld.js and PyLD follow the context. And VCALM (a working draft of 7 December 2026) requires `type` of a query to be a string in prose but an array in the printed schemas: a request that follows the prose (as its Example 2 does) fails the schema in two validators.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NDID-1 | `controlled-ids` Obs 1; Controlled Identifiers 1.0, section 2.1.4 Services | Each service map MUST contain id, but id is OPTIONAL in the same definition | KNOWN | w3c/cid issue 160 (open; group agreed id is optional; editor's draft still has both sentences) | NOT-TESTED |
| NDID-2 | `controlled-ids` Obs 2; Controlled Identifiers 1.0, section 2.2.2 Multikey, secret key table | BLS12-381 secret key prefix 0x8030 is not the varint of 0x130a (0x8a26) | CONFIRMED-NORMATIVE | not found in w3c/cid issues; still in editor's draft of 24 Aug 2026 | UNIFORM-REPAIR |
| NDID-3 | `controlled-ids` Obs 4; Controlled Identifiers 1.0, section 2.4 Multibase and 3.1 Base Encode | The u (base64url) encoding defined by 3.1 differs from RFC 4648 base64url | KNOWN | w3c/cid issue 158 (open; editors agree it is unintended) | UNIFORM-REPAIR |
| NDID-4 | `controlled-ids` Obs 6; Controlled Identifiers 1.0, section 3.1 Base Encode, step 5 | Step 5 says skip digits that are not 0 where it means skip digits that are 0 | CONFIRMED-NARROW | not found; unchanged in editor's draft | UNIFORM-REPAIR |
| NDID-5 | `controlled-ids` Obs 10; Controlled Identifiers 1.0, sections 3.3 step 3 and 3.4 step 3 | Fragment identifier without hash appended to the document id never matches Example 20 | CONFIRMED-NARROW | related w3c/cid issues 133, 137 (closed), 164 (open); this point not found | NOT-TESTED |
| NDID-6 | `controlled-ids` Obs 15; Controlled Identifiers 1.0, section 4.1 Vocabulary | Rule that every term is security#TERM or #TERMmethod contradicts the normative context for 8 terms | CONFIRMED-NORMATIVE | w3c/cid issue 111 (closed) fixed alsoKnownAs in the context only; text not changed | UNIFORM-REPAIR |
| NDID-7 | `controlled-ids` Obs 17; Controlled Identifiers 1.0, section 4.3.1 The multibase datatype | Value space is integers, so z, z1 and uA are all 0 and byte order and leading zeros are lost | CONFIRMED-NARROW | not found; related canonical mapping issue is w3c/cid 167 | NO-EFFECT |
| NDID-8 | `controlled-ids` Obs 18; Controlled Identifiers 1.0, section 4.3.1 The multibase datatype | Canonical mapping is defined as the lexical-to-value mapping | KNOWN | w3c/cid issue 167 (open; group agreed to remove the item) | NO-EFFECT |
| NDID-9 | `did11` Obs 1; Decentralized Identifiers 1.1 (candidate recommendation), section 3.2.1 Relative DID URLs | RFC 3986 resolution with authority method:id does not yield DID URLs for path references | CONFIRMED-NORMATIVE | related w3c/did issues 880 (closed), 934 (open), 201 (closed); authority wording not reported | WRONG-OR-DIVERGENT-REAL |
| NDID-10 | `did11` Obs 2; Decentralized Identifiers 1.1, section 5 Core Properties tables | Reference strings in verification relationships must "conform to" DID Syntax, but real ones are DID URLs | CONFIRMED-NARROW | not found; related w3c/did 880 (closed; titles of 937 read only) | NOT-TESTED |
| NDID-11 | `did11` Obs 4; Decentralized Identifiers 1.1, section 4 Data Model and 6.2.1 JSON | datetime is lossless but JSON production drops time zone and fractions | KNOWN | w3c/did issues 920 (open) and 498 (closed) | NOT-TESTED |
| NDID-12 | `did11` Obs 10; did:key Method v0.9, Signature Method Creation Algorithm | Verification method id uses the multicodecValue, all examples use the multibaseValue | KNOWN | w3c-ccg/did-key-spec issues 67 and 72 (open) | UNIFORM-REPAIR |
| NDID-13 | `did11` Obs 11; did:key Method v0.9, Document Creation and Context Creation Algorithms | Created @context is the v1 context only, the example shows v1.1 | CONFIRMED-NARROW | not found in w3c-ccg/did-key-spec issues | DIVERGENT-CONSTRUCTED |
| NDID-14 | `did11` Obs 12; did:key Method v0.9, syntax and Document Creation Algorithm | ABNF admits u (base64url) values, the algorithm requires z | KNOWN | w3c-ccg/did-key-spec issue 77 (open, 5 Dec 2026) | FOLLOWS-TEXT |
| NDID-15 | `did-core` Obs 3; Decentralized Identifiers 1.0 (Recommendation), section 3.2.2 Relative DID URLs | Same as NDID-9 in the Recommendation text | ALREADY AUDITED (NDID-9): same passage in the earlier version of the specification | same as NDID-9; no erratum in the saved errata list | WRONG-OR-DIVERGENT-REAL |
| NDID-16 | `did-core` Obs 8; Decentralized Identifiers 1.0, sections 1.4 Conformance, 4 Data Model and 6.2.1 JSON | Same as NDID-11 in the Recommendation text | ALREADY AUDITED (NDID-11): same passage in the earlier version of the specification | w3c/did issues 920 and 498 | NOT-TESTED |
| NDID-17 | `vcalm` Obs 1; VCALM 1.0 (working draft), section 1.3 Conformance | Holder service must provide the exchange endpoints that section 3.1 lists under the workflow service | CONFIRMED-NARROW | not found in w3c/vcalm issues | NOT-TESTED |
| NDID-18 | `vcalm` Obs 2; VCALM 1.0 (working draft), section 1.3 Conformance and appendix E | Status service MUST provide Update Status, yet appendix E calls status operations non-normative | CONFIRMED-NARROW (second review, 13 Dec 2026: the conflicting statement is in a note, and the document makes notes non-normative) | not found in w3c/vcalm issues (232 and 438 are related but different) | NOT-TESTED |
| NDID-19 | `vcalm` Obs 3; VCALM 1.0 (working draft), section 2.4 Authorization | read covers operations that do not create or update, which literally includes DELETE | CONFIRMED-NARROW | not found; zcap and scope wording added by w3c/vcalm 644, 643 (closed) | NOT-TESTED |
| NDID-20 | `vcalm` Obs 9; VCALM 1.0 (working draft), section 3.4.1 and the schema tables of 3.6 | Query type MUST be a string in prose and an array of strings in the printed schemas | CONFIRMED-NORMATIVE | not found in w3c/vcalm issues; same in the repository schema file | DIVERGENT-CONSTRUCTED |

Counts from the table: CONFIRMED-NORMATIVE 6 (NDID-2, 6, 9, 15, 18, 20); CONFIRMED-NARROW 7 (NDID-4, 5, 7, 10, 13, 17, 19); KNOWN 7 (NDID-1, 3, 8, 11, 12, 14, 16); REFUTED 0. Impact: WRONG-OR-DIVERGENT-REAL 2, DIVERGENT-CONSTRUCTED 2, UNIFORM-REPAIR 5, FOLLOWS-TEXT 1, NO-EFFECT 2, NOT-TESTED 8.

## Details

General notes. Status of the documents: Controlled Identifiers 1.0 and DID Core 1.0 are W3C Recommendations (15 May 2025 and 19 July 2022). DID 1.1 is a W3C Candidate Recommendation Snapshot of 5 March 2026. VCALM 1.0 is a W3C Working Draft of 7 December 2026. did:key v0.9 is an editor's draft of the W3C Credentials Community Group (repository w3c-ccg/did-key-spec), not a standards-track document. For the Recommendations, text is normative unless marked otherwise by the document's own rules ("sections marked non-normative, examples, notes"). Current versions were fetched on 12 Dec 2026 from the repositories: w3c/cid index.html (commit 8d2398eb, 24 Aug 2026), w3c/did index.html (commit 5546baa4, 14 Nov 2026), w3c-ccg/did-key-spec index.html (commit 2cc490c3, 2 Nov 2025), w3c/vcalm (commit b7ee2852, 7 Dec 2026, same date as the saved draft). Issue lists were read with `gh` (read only); lists are in `$DATA/semweb-audit-scratch/newdefects/new-did/gh/`.

### NDID-1: service id MUST and OPTIONAL

- Source observation: `controlled-ids` Obs 1
- Spec text: "Each service map MUST contain id, type, and serviceEndpoint properties." and "The id property is OPTIONAL. If present, its value MUST be a URL conforming to URL Standard." (Controlled Identifiers 1.0, section 2.1.4 Services; saved file `controlled-ids/src/cid-1.0.txt`; Recommendation, normative)
- Review: Both sentences are in the same normative definition, and Example 6 (informative) has a service without id. The sentence for type says "REQUIRED" and the one for id says "OPTIONAL", so the first sentence is the odd one. The reading "OPTIONAL" is clearly intended (the group says so, below).
- Lean: not checked; the observation's Lean theorem (`ex6_service_id_readings`) models both readings, which is the faithful way to state it.
- Prior knowledge: w3c/cid issue 160 "Is service.id REQUIRED or OPTIONAL?" (https://github.com/w3c/cid/issues/160), open; comments: "The group discussed this today and agreed that `service.id` is optional." The editor's draft of 24 Aug 2026 (raw.githubusercontent.com/w3c/cid/main/index.html) still contains both sentences, so not fixed. No erratum in the saved errata page.
- Minimal input: none needed (Example 6 of the specification).
- Implementations: not run. I found no installed validator that checks the services rule, and the DID libraries I had (`key-did-resolver`, `@digitalbazaar/did-method-key`) never produce services.
- Field evidence: only the issue above.
- Impact class: NOT-TESTED. Affects anyone writing a schema validator for CID or DID documents.

### NDID-2: BLS12-381 secret key prefix

- Source observation: `controlled-ids` Obs 2
- Spec text: "two-byte prefix 0x8030 (the varint expression of 0x130a), followed by the 96-byte compressed public key data." (section 2.2.2 Multikey, secret key table; saved file `controlled-ids/src/cid-1.0.txt`; Recommendation; the table is normative: "MUST start with the two-byte prefix")
- Review: 0x130a = 4874; as unsigned varint this is 0x8a 0x26. The other nine rows of the two tables are consistent with the varint of the code listed, the multicodec table lists `bls12_381-g2-priv` as 0x130a. 0x8030 is the varint of 0x1800, which is not a BLS code. In the same row the text says "96-byte compressed public key data" for a secret key and "98-byte value", while a BLS12-381 secret key is 32 bytes (the Digital Bazaar implementation emits a 34-byte value, below). So the row is wrong in three places (prefix, length, "public"). No other sentence resolves it. Verdict: normative defect with a checkable consequence (a literal implementation writes keys no other implementation reads).
- Lean: `bls_secret_prefix_not_varint` states exactly this arithmetic fact; faithful.
- Prior knowledge: not found. Searched w3c/cid issues for "BLS12-381", "secret key prefix", "multikey header 0x130a" (no match); w3c/cid 180 (Ed448 headers) and 162 (constant-time decoding) are about other rows. The editor's draft still has `0x8030`. Multicodec table: https://github.com/multiformats/multicodec/blob/master/table.csv (row `bls12_381-g2-priv, key, 0x130a`).
- Minimal input: `cases/bls_prefix.mjs`, `cases/bls_export.mjs`, `cases/multicodec_rows.csv`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| varint (npm) computing all ten table rows | 6.0.0 | only the BLS G2 secret row mismatches: `BLS G2 secret   code 0x130a varint 8a26 spec prefix 8030 MISMATCH`; `decode 0x8030 -> 0x1800` |
| @digitalbazaar/bls12-381-multikey, export of a generated key | 2.2.0 | `secretKeyMultibase prefix bytes: 8a26 total length 34 (spec 2.2.2 text: prefix 0x8030, 96 key bytes, 98 total)` |

- Field evidence: the Digital Bazaar source comment reads "Multicodec G2-priv header (0x130a as varint = 0x8a26)" (file `lib/constants.js` of the package above). I found no other implementation to compare.
- Impact class: UNIFORM-REPAIR, with the limit that I only found one implementation of BLS multikeys. Affects implementers who copy the table.

### NDID-3: u (base64url) encoding defined by the base conversion algorithm

- Source observation: `controlled-ids` Obs 4
- Spec text: "The base-64-url-no-pad alphabet is used to encode the bytes." and "To base-encode a binary value into a Multibase string, an implementation MUST apply the algorithm in Section" (section 2.4 Multibase, continuing "3.1 Base Encode"; saved file `controlled-ids/src/cid-1.0.txt`; Recommendation, normative; the escape clause is "Any algorithm with equivalent output MAY be used")
- Review: Section 3.1 treats the byte string as one big number and writes it in base 64 from the most significant digit (the algorithm of base58). RFC 4648 and the Multibase specification group bits from the left. The two agree only when the input length is a multiple of 3 (or in lucky cases). The saved JavaScript of Example 18 and the prose give the same procedure, so the contradiction is with RFC 4648 and with the multibase registry, not within the document. Because "equivalent output" is measured against 3.1, no reading allows an RFC 4648 encoder. The observation is correct; verdict KNOWN because the tracker has it.
- Lean: `base64_u_not_rfc4648` computes "Bm" against "Zg" for byte 0x66; faithful.
- Prior knowledge: w3c/cid issue 158 "base-64-url-no-pad inconsistent with RFC 4648 and previous use" (https://github.com/w3c/cid/issues/158), open; an editor answers "The discrepancy is not intentional, it's supposed to be aligned with RFC4648"; a commenter proposes to cite RFCs for the bases that have one. The editor's draft of 24 Aug 2026 still defines u by the same algorithm.
- Minimal input: `cases/baseenc.mjs`, `cases/multibase_value.py`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| CID Example 18 (spec algorithm, transcribed) vs multiformats (JS) base64url | multiformats 14.0.8 | `f              CID3.1= Bm                       RFC4648= Zg                       DIFFERENT` |
| same, 34-byte multikey of an Ed25519 key (0xed01 + 32 bytes) | multiformats 14.0.8 | `ed01+32 bytes  CID3.1= DtAQcHBw...` against `RFC4648= 7QEHBwcH...`, `DIFFERENT` |
| py-multibase and multiformats (Python) encode `f` with base64url | 2.1.0 and 0.3.1.post4 | `multiformats-python base64url('f') = uZg ; py-multibase = uZg` |
| RFC 4648 decoder on a value made as 3.1 directs | multiformats 14.0.8 | `decode error Unexpected end of data` |

- Field evidence: the issue above (includes a JavaScript demonstration by the reporter). did:key v0.9 also allows `u` values (see NDID-14), so the difference reaches identifiers.
- Impact class: UNIFORM-REPAIR (three independent libraries all encode as RFC 4648, none as the literal text). Affects anyone implementing `u` from the text.

### NDID-4: step 5 of Base Encode skips the wrong digits

- Source observation: `controlled-ids` Obs 6
- Spec text: "the baseValue[baseEncodingPosition] does not equal 0, increment baseEncodingPosition. This step skips the" (section 3.1 Base Encode, step 5; saved file `controlled-ids/src/cid-1.0.txt`; normative text of a Recommendation)
- Review: The step goes on "leading zeros in the base-encoded result". The code of Example 18 (informative) uses `=== 0`, the mirror step in 3.2 Base Decode says "equals 0". Read literally the step skips the non-zero digits. The intended reading is not in doubt, so this is a typo with a clearly intended reading: CONFIRMED-NARROW although the sentence is normative.
- Lean: not separately modelled; the observation's choice "equals 0" is the intended reading.
- Prior knowledge: not found (w3c/cid searches "skips the leading zeros", "step 5 leading zeros"; issue 158 is about base64 only). The editor's draft of 24 Aug 2026 has the same sentence.
- Minimal input: `cases/baseenc.mjs` (flag `literalStep5`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| spec algorithm with the prose step 5 vs multiformats base58btc | multiformats 14.0.8 | `foobar         CID3.1= t1Zv2yaZ                             literalStep5= "1Zv2yaZ"  multiformats= t1Zv2yaZ same` (the literal step gives an empty string for `f`, `fo`, `foo`) |

- Field evidence: none; no implementation follows the prose.
- Impact class: UNIFORM-REPAIR (my transcription of the prose is the only thing that follows it; every real encoder produces the intended output).

### NDID-5: fragment identifier with or without "#"

- Source observation: `controlled-ids` Obs 10
- Spec text: "Let fullyQualifiedFragment be the value of canonicalDocumentUrl with fragmentIdentifier appended to it." (section 3.4 Fragment Resolution, step 3, fed by 3.3 step 3 "extracting the secondary resource identifier (the fragment identifier)."; saved file `controlled-ids/src/cid-1.0.txt`; normative)
- Review: In RFC 3986 the fragment does not contain "#"; in the URL Standard (cited by the document) the `hash` getter does contain it and the `fragment` does not. Section 3.3 says "according to the rules of the URL scheme", so both are possible; the algorithm only works with "#". The step "id equal to fullyQualifiedFragment or fragmentIdentifier" also fails for a bare fragment unless the document uses ids like `key-456`. This is an ambiguity with a clearly intended reading (Example 20 must work), so CONFIRMED-NARROW.
- Lean: `ex20_retrieve_bare`, `FragmentForm`; faithful (both forms modelled).
- Prior knowledge: related but not the same: w3c/cid issues 133 and 137 (fragment parsing and the resolution algorithm, closed) and 164 "Base identifier including a fragment" (open). This point not found.
- Minimal input: `cases/ex20_fragment.mjs` (Example 20, three ways of taking the fragment).
- Implementations: the only thing run is my transcription of 3.4 (not an independent implementation):

| Tool | Version | Result |
|---|---|---|
| transcription of 3.4 on Example 20, Node.js | 20.19.2 | `"key-456"  RFC 3986 fragment, no "#" (3.3 step 3 "the fragment identifier") -> NOT FOUND (3.3 step 8 would raise INVALID_VERIFICATION_METHOD)` and `"#key-456" WHATWG URL .hash, with "#"                                     -> found https://controller.example/123#key-456` |

- Field evidence: none found.
- Impact class: NOT-TESTED (no independent implementation of 3.3/3.4 found; my transcription only shows that the two readings differ).

### NDID-6: vocabulary rule against the normative context

- Source observation: `controlled-ids` Obs 15
- Spec text: "For any TERM, the relevant URL is of the form https://w3id.org/security#TERM or" (continuing "https://w3id.org/security#TERMmethod. Implementations that use RDF processing and rely on this specification MUST use these URLs."; section 4.1 Vocabulary; saved file `controlled-ids/src/cid-1.0.txt`; Recommendation, normative). Section 4.2 adds "The security vocabulary terms that the JSON-LD contexts listed above resolve to are in the https://w3id.org/security# namespace." and requires processors to treat the context URL (with a fixed hash) as already resolved.
- Review: In the saved context (`cid-v1-context.jsonld`) 22 terms carry an IRI, and 9 entries (8 terms) are not of the stated form: `alsoKnownAs` (ActivityStreams namespace), `service` and `serviceEndpoint` (DID namespace, https://www.w3.org/ns/did#), `authentication`, `capabilityDelegation`, `capabilityInvocation`, `keyAgreement` (end in capital-M `Method`, where the text says `method`), and `expires` (security#expiration, in two scopes). Two normative statements, 4.1 (MUST) and 4.2 (the context), cannot both be satisfied. The saved vocabulary file lacks `authenticationMethod` too. The context is the thing implementations use, so the intended reading is the context; but the text as written is false, hence CONFIRMED-NORMATIVE (a normative claim is false).
- Lean: `vocab_form_failures`; faithful (it lists the same terms).
- Prior knowledge: w3c/cid issue 111 (https://github.com/w3c/cid/issues/111, closed) found that `alsoKnownAs` was mapped to security# and fixed the context to the ActivityStreams IRI; the text of 4.1 was not adapted. The rule is unchanged in the editor's draft of 24 Aug 2026.
- Minimal input: `cases/cid-v1-context.jsonld` (saved copy of the context), `cases/cid_doc.json`, `cases/vocab_form.py`, `cases/expand_cid.mjs`, `cases/expand_cid_pyld.py`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| script over the context | Python 3.12.12 | `not of the form #TERM or #TERMmethod: 9` |
| jsonld.js `toRDF` of a CID document (local copy of the context) | 9.0.0 | predicates include `<https://www.w3.org/ns/activitystreams#alsoKnownAs>`, `<https://w3id.org/security#authenticationMethod>`, `<https://www.w3.org/ns/did#service>`, `<https://w3id.org/security#expiration>` |
| PyLD `to_rdf`, same input | 3.3.0 | the same nine predicates (`outputs/NDID-6.pyld.txt`) |

- Field evidence: issue 111 above. The DID v1 context of DID Core (saved `did-core/src/did-v1-context.jsonld`) maps `alsoKnownAs`, `service` and `serviceEndpoint` to the same ActivityStreams and DID IRIs.
- Impact class: UNIFORM-REPAIR (both JSON-LD processors produce the context IRIs, none produces the IRIs the text requires). Affects people who build RDF or SHACL tooling from the sentence rather than from the context.

### NDID-7: the multibase datatype has an integer value space

- Source observation: `controlled-ids` Obs 17
- Spec text: "The standard mathematical concept of all integer numbers." (section 4.3.1 The multibase Datatype, "The value space"; saved file `controlled-ids/src/cid-1.0.txt`; normative)
- Review: The lexical-to-value mapping decodes to bytes. Reading bytes as an integer identifies strings that decode to different byte strings: `z`, `z1`, `z11`, `uA` (and `uAA`) all decode to zero bytes of lengths 0, 1, 2, 0, 1 and give the integer 0; byte order is not stated; negative integers are unreachable. The document's own use (public keys with leading multicodec bytes) needs the bytes. The intended value space is clearly a byte string, hence CONFIRMED-NARROW (a datatype definition that is no longer used for anything the tools check).
- Lean: `multibase_value_collisions`; faithful.
- Prior knowledge: not found as a separate report; the neighbouring canonical mapping point is w3c/cid issue 167 (see NDID-8).
- Minimal input: `cases/multibase_value.py`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| py-multibase decode, then big-endian integer | 2.1.0 | `'z'     bytes=(empty)  as big-endian integer=0`, `'z1'    bytes=00       as big-endian integer=0`, `'uA'    bytes=(empty)  as big-endian integer=0` |
| rdflib literal comparison with the datatype IRI | 7.6.0 | `rdflib Literal('z1',^^multibase) == Literal('uA',^^multibase): False ; ill-typed: None ; value: None` (the datatype is not interpreted at all) |

- Field evidence: none; no tool I know interprets the datatype.
- Impact class: NO-EFFECT. Only a toolkit that implements the datatype from the text would be affected.

### NDID-8: canonical mapping of the multibase datatype

- Source observation: `controlled-ids` Obs 18
- Spec text: "The canonical mapping consists of using the lexical-to-value mapping." (section 4.3.1; saved file `controlled-ids/src/cid-1.0.txt`; normative)
- Review: A canonical mapping goes from values to lexical forms; the same value has many lexical forms (any base), so no default is implied. In XSD terms a canonical mapping is optional, so removing the item is a valid repair. The observation is correct and reported.
- Lean: not modelled (the observation says so).
- Prior knowledge: w3c/cid issue 167 "canonical mapping of the multibase datatype is ill-defined" (https://github.com/w3c/cid/issues/167), open. A comment in the issue: "Proposed action: remove the item on canonical mapping." and "I added it is a class 2 error"; another records that the VCWG call of 12 August 2026 agreed to a PR. The editor's draft of 24 Aug 2026 still has the sentence.
- Minimal input: none.
- Implementations: none run; see NDID-7 (rdflib treats the literal as opaque).
- Field evidence: only the issue.
- Impact class: NO-EFFECT (nothing tested uses the mapping).

### NDID-9: relative DID URLs under RFC 3986 (DID 1.1)

- Source observation: `did11` Obs 1
- Spec text: "MUST be used. The base URI value is the DID that is" and "combination of <method-name>:<method-specific-id>, and the" (section 3.2.1 Relative DID URLs; saved file `did11/src/did-1.1.txt`; W3C Candidate Recommendation Snapshot of 5 March 2026; normative). The same section: "Relative DID URLs MAY contain relative path components, query parameters, and fragment identifiers."
- Review: RFC 3986 parses `did:example:123456789abcdefghi` as scheme `did`, no authority (there is no `//`), path `example:123456789abcdefghi`. Section 5.2 of the RFC applied to the reference `/path` then gives `did:/path`, and `key-1` gives `did:key-1`, neither a DID URL (the ABNF of 3.2 requires `did:method:id`). If the authority is taken "as the text says", recomposition (RFC 3986, 5.3) writes `did://example:...`, which also breaks the document's own Example 6 (the sentence after it says the result is `did:example:123456789abcdefghi#key-1`). Fragment-only and query-only references work in the first reading. The text promises path references but no reading delivers them; two readings give different results on one input. CONFIRMED-NORMATIVE.
- Lean: `relative_path_breaks`, `spec_reading_breaks`; faithful (they state the two outcomes above).
- Prior knowledge: not reported in this form. Related: w3c/did issue 880 "Relative DID URLs" (https://github.com/w3c/did/issues/880, closed): "Each library implement these on different ways there are incompatibilities."; w3c/did issue 934 "Further clarifications around relative DID URL references" (https://github.com/w3c/did/issues/934, open) asks for the term "same-document reference"; w3c/did issue 201 (closed) asked for a resolution procedure. The editor's draft (w3c/did main, 14 Nov 2026) still contains the sentences, so not fixed. DID Core 1.0 has the same text (NDID-15). Unchanged from 1.0.
- Minimal input: `cases/relurl.py`, `cases/relurl.mjs`, `cases/relurl_pyld.py`, `cases/relurl_authority.py`, `cases/Rel.java`.
- Implementations (base `did:example:123456789abcdefghi`):

| Tool | Version | Result |
|---|---|---|
| jsonld.js `expand` with `@type: @id` | 9.0.0 | `jsonld.js  ["did:example:123456789abcdefghi#key-1","did:example:123456789abcdefghi?service=files","did:/path","did:key-1","did:x","did:path/to","did://auth/x"]` |
| PyLD `expand` | 3.3.0 | `['did:example:123456789abcdefghi#key-1', 'did:example:123456789abcdefghi?service=files', 'did:/path', 'did:key-1', 'did:../x', 'did:path/to', 'did://auth/x']` |
| Python `urllib.parse.urljoin` | 3.12.12 | `'#key-1' urllib.urljoin -> #key-1` (not resolved; `did` is not in the list of relative schemes) |
| `java.net.URI.resolve` | OpenJDK 21.0.11 | `"#key-1" java.net.URI.resolve -> #key-1` (opaque URI, reference returned unchanged) |
| WHATWG `URL` (Node.js) | 20.19.2 | `"#key-1" WHATWG URL -> did:example:123456789abcdefghi#key-1`, but `"/path" WHATWG URL throws: ERR_INVALID_URL` |
| PyLD with base `did://example:123456789abcdefghi` (authority reading) | 3.3.0 | `['did://example:123456789abcdefghi#key-1', ...]` (the `//` appears; the double slash it prints for `/path` is PyLD's own result and is not relied on) |

- Field evidence: w3c/did issue 880 (a developer: library incompatibilities for relative DID URLs); issue 934. No bug report about path references specifically found.
- Impact class: WRONG-OR-DIVERGENT-REAL. Tools disagree on the one construct (relative references against a DID) that DID documents contain; fragment references (the common case) work in 3 of 5, path references in none. Affects anyone resolving relative DID URLs with general URL libraries.

### NDID-10: reference strings "conform to" DID Syntax

- Source observation: `did11` Obs 2
- Spec text: "a string which conforms to rules defined in" (section 5 Core Properties, rows authentication, assertionMethod, keyAgreement, capabilityInvocation, capabilityDelegation; saved file `did11/src/did-1.1.txt`) and "The following tables contain informative references for the core properties" (section 5).
- Review: The rows point to "3.1 DID Syntax", which has no fragment, so `did:example:123#keys-1` and `#key-1` do not conform. The tables are called informative, and the property names link to the normative definition in Controlled Identifiers (section 2.3), so the correct reference is DID URL syntax; the observation's remark that the serviceEndpoint row carries a MUST is true but that row quotes the CID text. This is a wrong cross-reference in an informative table: CONFIRMED-NARROW.
- Lean: `relationship_table_literal`; faithful.
- Prior knowledge: not found; related is w3c/did issue 880 (the `id` of verification methods, fixed by PR 893) and 937 (open, clean up ids). The editor's draft (14 Nov 2026) still says "conforms to rules defined in Section [[[#did-syntax]]]".
- Minimal input: none.
- Implementations: not run (no validator implementing these table rows found).
- Field evidence: none.
- Impact class: NOT-TESTED.

### NDID-11: datetime losslessness against JSON production (DID 1.1)

- Source observation: `did11` Obs 4
- Spec text: "A date and time value that is capable of losslessly expressing all values" (section 4 Data Model, datetime; saved file `did11/src/did-1.1.txt`) against "UTC 00:00:00 and without sub-second decimal precision. For example:" (section 6.2.1 JSON, datetime row) and "bi-directional, and lossless, as described in 6. Representations." (section 1.4, conformance of the serialisation format).
- Review: Writing a datetime without fractions loses the fraction (a different XSD value); changing the offset to Z keeps the instant but loses the stored offset. The three statements cannot all hold for every datetime. The whole-seconds limit is deliberate (the working group's reasoning is in issue 920), and the practical reach is narrow: in the DID tables I read, datetime appears in the version time parameter and in metadata, not in a core DID document property (Controlled Identifiers has `expires` and `revoked` as dateTimeStamp strings), so the defect is mainly an inconsistency between definitions. The group is aware of the choice but not of the contradiction with "losslessly" as such; the open issue is the same topic. KNOWN.
- Lean: `datetime_lossy`/round-trip theorem; faithful on normalised values.
- Prior knowledge: w3c/did issue 920 "Reasoning behind whole-seconds precision for datetime?" (https://github.com/w3c/did/issues/920, open, class 4 change if altered), and issue 498 "Datetime data type missing timezone and precision" (closed). Unchanged in the editor's draft of 14 Nov 2026.
- Minimal input: none.
- Implementations: not run; I found no DID implementation that normalises datetimes by this rule.
- Field evidence: issue 920 reports, for did:webvh, "a DID Controller creating DID versions was doing in under a second so `versionTime` was coming out the same for different versions"; that is a consequence of the whole-seconds rule (https://github.com/w3c/did/issues/920).
- Impact class: NOT-TESTED.

### NDID-12: did:key verification method id uses multicodecValue

- Source observation: `did11` Obs 10
- Spec text: "identifier, a hash character (`#`), and the multicodecValue." (did:key Signature Method Creation Algorithm; saved file `did11/src/did-key.txt`; Community Group editor's draft v0.9, not a standard)
- Review: The Encryption Method Creation Algorithm in the same document says "identifier, a hash character (`#`), and the multibaseValue." and every example uses the multibase value. The multicodec value is not even printable text; the sentence is a slip.
- Lean: `tv_document`; faithful.
- Prior knowledge: w3c-ccg/did-key-spec issue 67 "Signature Method Creation Algorithm error?" (https://github.com/w3c-ccg/did-key-spec/issues/67, open) and issue 72 "Test vector vm identifier inconsistency with spec text" (open; the test vectors use `#vm`). The editor's draft (2 Nov 2025 commit) still has the sentence.
- Minimal input: `cases/didkey.mjs`.
- Implementations (did:key of the spec's example key `z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK`):

| Tool | Version | Result |
|---|---|---|
| @digitalbazaar/did-method-key `driver.get` | 5.3.0 | `"verificationMethod":[{"id":"did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK#z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"` |
| key-did-resolver (Ceramic) | 4.0.0 | the same fragment (`"id":"did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK#z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"`) |

- Field evidence: issue 72 (test vectors with `#vm`).
- Impact class: UNIFORM-REPAIR. Both use the multibase value.

### NDID-13: @context created by did:key

- Source observation: `did11` Obs 11
- Spec text: "For every object in every verification relationship listed in document," (Context Creation Algorithm; saved file `did11/src/did-key.txt`; community draft) and the Document Creation text "where the first element is the string value `https://www.w3.org/ns/did/v1`."
- Review: Document Creation puts only id strings into the relationships (except keyAgreement when enabled), so "every object" is empty and the result is `[".../did/v1"]`, whereas the example shows `["https://www.w3.org/ns/did/v1.1"]`. The context table maps all four listed types to v1.1. Neither reading of "object" gives the example; the example, the table and the default disagree. Informative example against an algorithm in a community draft: CONFIRMED-NARROW.
- Lean: `tv_document`, `context_creation_readings`; faithful.
- Prior knowledge: not found in the 52 issues of w3c-ccg/did-key-spec (titles read; issue 71 on keyAgreement is related). No change in the editor's draft.
- Minimal input: `cases/didkey.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @digitalbazaar/did-method-key | 5.3.0 | `{"@context":["https://www.w3.org/ns/did/v1","https://w3id.org/security/multikey/v1"],...` |
| key-did-resolver | 4.0.0 | document without `@context` (`error none doc {"id":"did:key:z6Mkha...`) |

- Field evidence: none beyond the above. Both tools target DID 1.0, not the 1.1 context, so their output is not a test of the 1.1 example.
- Impact class: DIVERGENT-CONSTRUCTED (the two tools disagree with each other and with both readings).

### NDID-14: base64url did:key values

- Source observation: `did11` Obs 12
- Spec text: "mb-value       := (z[a-km-zA-HJ-NP-Z1-9]+|u[A-Za-z0-9_-]+)" (did:key identifier syntax) and "multibaseValue MUST be a string and begin with the letter `z`. If any" (Document Creation Algorithm); saved file `did11/src/did-key.txt`; community draft.
- Review: The ABNF and the format line `did-key-base64-url-format` admit `u`; the algorithm raises `invalidDid` for it. Direct contradiction inside a draft, with both readings possible.
- Lean: `base64url_rejected`; faithful.
- Prior knowledge: w3c-ccg/did-key-spec issue 77 "ABNF admits 'u' (base64url) mb-value, but the Create algorithm (step 3) requires the value to begin with 'z'" (https://github.com/w3c-ccg/did-key-spec/issues/77, open, filed 5 Dec 2026) and issue 75 "Equivalence of base58btc and base64url encodings in did:key" (open). Not fixed in the editor's draft.
- Minimal input: `cases/didkey.mjs` (a `u` form of the example key).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| key-did-resolver | 4.0.0 | `key-did-resolver did:key:u7QEub8zjZwHceRS -> error invalidDid doc null` |
| @digitalbazaar/did-method-key | 5.3.0 | `digitalbazaar get did:key:u7QEub8zjZwHceRS -> ERROR Unsupported "multibaseMultikeyHeader", "u7QE".` (a statement about registered key types, so only weak evidence of rejection) |

- Field evidence: issue 77 (post-quantum test vectors need `u` because base58 keys are too long).
- Impact class: FOLLOWS-TEXT (both tested tools reject `u`, as the algorithm says).

### NDID-15: relative DID URLs under RFC 3986 (DID Core 1.0)

- Source observation: `did-core` Obs 3
- Spec text: "MUST be used. The base URI value is the DID that is" and "combination of <method-name>:<method-specific-id>, and the" (section 3.2.2 Relative DID URLs; saved file `did-core/src/did-core.txt`; W3C Recommendation 19 July 2022; normative).
- Review: Same passage as NDID-9 (one paragraph, unchanged between versions); the arguments and tests are identical. Example 9 (informative) shows the intended result for the fragment case. In the Recommendation, the passage is normative.
- Lean: `relative_path_breaks`, `spec_reading_breaks`; faithful.
- Prior knowledge: as NDID-9 (w3c/did issues 880, 934, 201 are about DID 1.0's text; none is an erratum). The saved errata page for DID Core lists nothing on this.
- Minimal input: as NDID-9 (outputs copied to `outputs/NDID-15.*`).
- Implementations: as NDID-9 (the same runs; the base and references are version independent).
- Field evidence: as NDID-9.
- Impact class: WRONG-OR-DIVERGENT-REAL (same evidence as NDID-9).

### NDID-16: datetime losslessness (DID Core 1.0)

- Source observation: `did-core` Obs 8
- Spec text: "A date and time value that is capable of losslessly expressing all values" (section 4 Data Model; saved file `did-core/src/did-core.txt`) and "bi-directional, and lossless, as described in 6. Representations." (section 1.4) against "normalized to UTC 00:00:00 and without sub-second decimal precision." (the `versionTime` parameter text, section 3.2.1 and the JSON row in 6.2.1).
- Review: As NDID-11. In DID Core 1.0 the normalisation rule is also stated, as a MUST, for the `versionTime` DID parameter (section 3.2.1), so a value with fractions is invalid by the text there, not merely lossy.
- Lean: `datetime_lossy`; faithful.
- Prior knowledge: w3c/did issues 920 and 498 (see NDID-11); the DID Core 1.0 errata page lists nothing on this.
- Minimal input: none.
- Implementations: not run (see NDID-11).
- Field evidence: as NDID-11.
- Impact class: NOT-TESTED.

### NDID-17: holder service conformance clause

- Source observation: `vcalm` Obs 1
- Spec text: "A conforming holder service implementation MUST provide the interface" (section 1.3 Conformance, continuing "described in Section 3.6.4 Get Exchange Protocols and Section 3.6.6 Participate in an Exchange."; saved file `vcalm/src/vcalm-1.0.txt`; W3C Working Draft of 7 December 2026; normative).
- Review: Section 3.1 lists `GET .../protocols` (3.6.4) and `POST .../exchanges/{id}` (3.6.6) under the workflow service, and under the holder service only derive, credentials and presentations. Read literally, the holder service must also expose workflow endpoints, and an implementation of exactly the holder endpoints of 3.1 does not conform. It could be a leftover of an earlier component layout; the intended reading is not clear, and the overview says the endpoints are "expected to be exposed", which is weaker than MUST. Because I cannot tell which text is wrong, CONFIRMED-NARROW (weaker verdict chosen).
- Lean: `holder_conformance_vs_table`, `holder_table_not_conforming`; faithful.
- Prior knowledge: not found in w3c/vcalm issues (searched "holder service", "Get Exchange Protocols"; issues 522 and 558 concern the component overview and workflow service, not this clause). Present in the repository text of 7 Dec 2026.
- Minimal input: none.
- Implementations: not run; no holder service of VCALM is installable here (the Digital Bazaar modules `@bedrock/vc-delivery` 7.22.0 and `@bedrock/vc-issuer` 31.4.0 are modules of the Bedrock framework, not standalone servers, and I did not run them; their names suggest workflow and issuer services, not a holder service).
- Field evidence: none.
- Impact class: NOT-TESTED. Affects anyone claiming conformance for a holder service.

### NDID-18: status service MUST provide a non-normative operation

- Source observation: `vcalm` Obs 2
- Spec text: "A conforming status service implementation MUST provide the interface" (section 1.3 Conformance, continuing "described in Section E.3 Update Status."; saved file `vcalm/src/vcalm-1.0.txt`) and "and set status) are non-normative and represent a recommended" (appendix E, "Note: Non-normative status list operations", start "The status list operations described in this specification (create list, get list,").
- Review: Section 1.3 says everything not marked non-normative is normative, and appendix E is not marked non-normative as a whole, but the note says that these operations (including set status, which is E.3) are non-normative. So a conformance MUST points at a section that declares itself non-normative. An implementation without `POST /credentials/status` conforms under one sentence and not under the other. CONFIRMED-NORMATIVE (a normative statement contradicting another).
- Lean: `status_conformance_nonnormative`; faithful.
- Prior knowledge: not found. w3c/vcalm issue 232 (closed, "Should this API define how to host revocation lists?") and 438 (closed, update of the credential status endpoint) are related; neither addresses the contradiction. The text is the draft of 7 Dec 2026.
- Minimal input: none.
- Implementations: not run; see NDID-17.
- Field evidence: none.
- Impact class: NOT-TESTED.

### NDID-19: read covers DELETE

- Source observation: `vcalm` Obs 3
- Spec text: "The read action enables operations that do not create or update resources in" (section 2.4 Authorization, Authorization Capabilities; saved file `vcalm/src/vcalm-1.0.txt`; the section is normative).
- Review: The sentence goes on "the system to be performed on the provided path ... as permitted by invocationTarget and allowedAction in the ZCAP", and the section gives the mapping "(e.g., GET -> read, POST -> write)", with no entry for DELETE. Literally a delete neither creates nor updates, so `read` would allow it. But the sentence says what read "enables", not that it must enable every such operation, the mapping line shows retrieval is meant, and the "e.g." leaves the rest open. An ambiguity with a clearly intended reading (least privilege is the section's theme): CONFIRMED-NARROW.
- Lean: `delete_needs_only_read`; follows the literal reading by choice.
- Prior knowledge: not found. w3c/vcalm issue 644 "Define zcap actions" (closed: "addressed with #657 which included non normative details for ZCAP based authorization") and 643 (OAuth scopes) added the wording without a DELETE mapping.
- Minimal input: none.
- Implementations: not run. The Digital Bazaar packages I could read (`@bedrock/service-core` 11.9.0, `@bedrock/vc-delivery` 7.22.0, `@bedrock/vc-issuer` 31.4.0) contain no `DELETE /credentials/{id}` route, so there is nothing to test.
- Field evidence: none.
- Impact class: NOT-TESTED.

### NDID-20: type of a query, string or array

- Source observation: `vcalm` Obs 9
- Spec text: "define a type property with an associated string value." (section 3.4.1 Verifiable Presentation Request; saved file `vcalm/src/vcalm-1.0.txt`) against "The type of the query. Each item in the type array MUST be a string." (the schema tables of 3.6.1, 3.6.2, 3.6.5 and 3.6.6; for example the one for 3.6.6; same file). Status: W3C Working Draft of 7 December 2026; the tables are generated from the repository schema.
- Review: Prose: `type` is a string. Table: `type` is an array of strings. Every example uses a string (Example 2: `"type": "QueryByExample"`), so the examples (informative) and the prose agree, and the normative tables disagree. The repository schema file `components/VerifiablePresentationRequest.yml` (commit 8a08826e, 17 Nov 2026) has `type: array, items: string`. No query can be valid under both normative statements.
- Lean: `vprQueryOk` (prose) and `vprApiS` (tables); faithful.
- Prior knowledge: not found in w3c/vcalm issues (searched "type array", "query type"; issue 568 about `credentialQuery` array versus object is a different property).
- Minimal input: `cases/vcalm_VerifiablePresentationRequest.yml` (the repository schema), `cases/vpr_schema.py`, `cases/vpr_ajv.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| openapi-schema-validator (OAS 3.0 validator, Python) on the repository schema, VPR of Example 2 | 0.9.0 | `OAS30Validator: type as string (prose, examples) -> INVALID: 'QueryByExample' is not of type 'array'` |
| ajv on the same constraint | 8.20.0 | `ajv: type as string -> INVALID: data/query/0/type must be array` |
| `@bedrock/vc-delivery` (read the schema source) | 7.22.0 | `verifiablePresentationRequest: {type: 'object'}` (source read, not run): no constraint on `type` |

- Field evidence: none found. The Digital Bazaar module does not enforce either form.
- Impact class: DIVERGENT-CONSTRUCTED. Schema-based validators reject every example VPR; an implementation without a schema check, such as the one source I read, does not constrain it. Affects clients and servers generated from the OpenAPI file.

## Tools and versions

Python 3.12.12; Node.js 20.19.2; OpenJDK 21.0.11; rdflib 7.6.0; PyLD 3.3.0; py-multibase 2.1.0; multiformats (Python) 0.3.1.post4; openapi-schema-validator 0.9.0; jsonschema 4.26.0; PyYAML 6.0.4; jsonld.js 9.0.0; multiformats (npm) 14.0.8; varint 6.0.0; ajv 8.20.0; did-resolver and key-did-resolver 4.0.0; @digitalbazaar/did-method-key 5.3.0; @digitalbazaar/ed25519-multikey and @digitalbazaar/bls12-381-multikey 2.2.0 (the latter); @bedrock/vc-delivery 7.22.0, @bedrock/vc-issuer 31.4.0, @bedrock/service-core 11.9.0 (source read only). Installed under `$DATA/semweb-audit-scratch/newdefects/new-did/` (about 70 MB; caches deleted).

## Not done

- The `multibase` coverage file has no observation on the work list, so nothing was reviewed for it.
- No Lean files were opened or compiled; the Lean theorem names are taken from the work list.
- NDID-1, 5, 10, 11, 16, 17, 18, 19: no independent implementation of the clause was found or installable (validators for CID and DID document tables, holder and status services of VCALM, the CID retrieval algorithm); NDID-5 only has my own transcription of the algorithm.
- NDID-2 compares with only one BLS multikey implementation; NDID-14 with two did:key resolvers, one of which rejects `u` for a reason about registered key types.
- GitHub issue searches use the title and body search of the API; reports that use other words could have been missed. Mailing lists and Stack Overflow were not searched.
