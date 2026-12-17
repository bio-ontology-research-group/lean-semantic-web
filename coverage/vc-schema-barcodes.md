# Verifiable Credentials JSON Schema, Verifiable Credential Barcodes v1.0, Verifiable Credential Forgery Defense v1.0: Lean translation coverage

## Documents

- **Verifiable Credentials JSON Schema Specification** (main document). The task names the 2025 Candidate Recommendation; https://www.w3.org/TR/vc-json-schema/ serves **W3C Candidate Recommendation Draft, 4 February 2025** (https://www.w3.org/TR/2025/CRD-vc-json-schema-20250204/). It is a draft ("work in progress"); its digest value in 2.2 "might change during Candidate Recommendation". Saved: `$DATA/semweb-audit-scratch/full/vc-schema-barcodes/src/vc-json-schema.html` (text dump `.txt`). No errata page.
- **Verifiable Credential Barcodes v1.0**: **W3C Working Draft, 30 November 2026** (https://www.w3.org/TR/2026/WD-vc-barcodes-1.0-20261130/), a draft. Saved: `.../src/vc-barcodes-1.0.html` (`.txt`). For the base algorithms it modifies, the saved **Data Integrity ECDSA Cryptosuites v1.0** (W3C Recommendation, 15 May 2025; `.../src/vc-di-ecdsa.html`) and **Controlled Identifiers v1.0** sections 2.4 / 3.1 / 3.2 (`.../src/cid-1.0.html`) were read; they are not translated beyond the steps the Barcodes document modifies or calls.
- **Verifiable Credential Forgery Defense v1.0**: **W3C Working Draft, 25 August 2026** (https://www.w3.org/TR/2026/WD-vc-forgery-defense-1.0-20260825/), a draft. Saved: `.../src/vc-forgery-defense-1.0.html` (`.txt`).
- Lean files: `LeanSemanticWeb/Specs/VcSchemaBarcodes.lean` (umbrella) and `LeanSemanticWeb/Specs/VcSchemaBarcodes/{Common,Sha256,JsonSchema,JsonSchemaData,JsonSchemaChecks,Barcodes,BarcodesData,BarcodesChecks,Forgery,ForgeryChecks}.lean`, namespaces `LeanSemanticWeb.Specs.VcSchemaBarcodes` (shared) and `.Sha256`, `.JsonSchema`, `.Barcodes`, `.Forgery` (with `.Data` / `.Checks` sub-namespaces). No other `LeanSemanticWeb` module is imported. The JSON type and its lookups follow the design of `VcExtras.Common` but were written afresh (not imported, nothing copied verbatim). There is no earlier fragment module or audit report for these three documents, so every observation is new.
- `$DATA` = `<data>`.

## Summary

- Inventory: **136 rows** (52 JSON Schema, 41 Barcodes, 43 Forgery Defense): **105 full, 10 simplified, 18 parameter, 1 omitted, 2 informative** (per document, full/simplified/parameter/omitted: 35/2/12/1 with 2 informative, 33/3/5/0, 37/5/1/0; the one omitted row is the JSON Schema 3.1 reserved-keyword rule, and the Forgery deployment rules are predicates on a publication record). Non-normative sections (JSON Schema 1, 5-9, 11; Barcodes 4 and Appendix C; Forgery 1) are not counted; their checkable content (examples, test vectors) is used for validation. Barcodes Appendix B is informative but translated and counted, as the document defines a type there.
- Lean: 5,311 lines in 11 files; 146 theorems, all proved (`decide`, `decide +kernel`, `rfl`, `simp`, `omega` and short structured proofs). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`. `#print axioms` on 25 main theorems: only `propext`, `Classical.choice`, `Quot.sound` (one uses none).
- Main results: JSON Schema: `evaluate_unsupported` / `evaluate_supported` / `evaluate_no_schema_not_processed` (4, 4.2), every JSON example parses to its Lean term (16 `exN_parse`), Success / Failure / Indeterminate reproduced for Examples 10, 11, 13, full processing of Examples 3, 8, 10, 11. Barcodes: `b45Decode_b45Encode` and `decode_encode_rfc9285` (QR round trip), `hashingXi_binds_optical`, `aamvaExtract_unprotected_irrelevant` (threat 6 made precise), and on the test vectors `dl_opticalDataBytes` / `mrz_opticalDataBytes` (the displayed SHA-256 values are reproduced from the scanned PDF417 / MRZ), `dl_payload_decodes`, `ead_qr_decodes`, `ead_qr_encodes`. Forgery Defense: `verify_generate` (for every list built by Generate, Verify returns valid for each credential at its index, for any hash with 32-byte output and b ≤ 256), with the base64url round trip `b64uDecode_b64uEncode` proved, `verify_proof_first` (7.5), and a concrete SHA-256 run.
- The three most important limits, in plain words: (1) JSON Schema evaluation itself, the VC Data Model, URL / URI syntax, YAML, CBOR-LD, RDF canonicalization, ECDSA, base58 and the Bitstring Status List conversions are parameters; a small JSON Schema 2020-12 evaluator and a SHA-256 are supplied only as instances to check the examples, and SHA-384 (for `digestSRI`) is not implemented. (2) The ecdsa-xi-2023 algorithms are translated only as far as the Barcodes document states them: the outer Data Integrity Add / Verify Proof is reduced to attaching / reading the proof, and the signature over the test vectors cannot be checked. (3) Several steps are translated in one stated reading because the text is defective or silent (CID base-45 vs RFC 9285, the replaced proof-configuration step, the 5.1 bit offset, the outcome for a schema without `$schema`, the join separator, bit-array padding); each is in a doc comment and in Observations, and where the literal reading breaks the algorithm both readings are given.

## Coverage table

### Verifiable Credentials JSON Schema (CR Draft, 4 February 2025)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2 | BCP 14 key words; non-normative parts | - | informative | No formal content. |
| 2 | Two data models: JsonSchema, JsonSchemaCredential | `SchemaKind`, `SchemaKind.typeName` | full | |
| 2 | Implementers MAY package a schema as a VC | `SchemaKind.jsonSchemaCredential` | full | A permission; both kinds are processed. |
| 2.1 | `credentialSchema` entries (one object or an array) | `credentialSchemas` | full | |
| 2.1 | `id`: VC DM id constraints; "MUST be a URL that identifies the schema" | `entryIdOk`, `Env.isUrl` | simplified | URL syntax is a parameter; "identifies" is semantic and not checked. |
| 2.1 | "The type property MUST be JsonSchema" | `entryKind`, `entryWF` | full | A string, or an array holding only that name. |
| 2.1 | Dereferencing `id` gives a valid JSON Schema per its version | `jsonSchemaDerefOk` | parameter | Dereferencing and meta-schema validity are parameters. |
| 2.1 | Version may be any in section 3 | `Env.isValidSchemaFor` | parameter | |
| 2.1 Note | `jsonSchema` only inside a JsonSchemaCredential's subject | `jsonSchemaUseOk` | full | A note; given as a check. |
| 2.2 | Dereferencing `id` gives a valid VC | `schemaCredentialDerefOk`, `Env.isConformingVc` | parameter | VC DM conformance is a parameter. |
| 2.2 | credentialSubject "MUST contain two properties" `type`, `jsonSchema` | `schemaCredentialWF` | full | Read as "at least these two" (Observation 2). |
| 2.2 | credentialSubject `type` MUST be JsonSchema | `schemaCredentialWF` | full | |
| 2.2 | `jsonSchema` an object containing a valid JSON Schema | `schemaCredentialWF`, `validJsonSchema` | parameter | Object check full; validity delegated. |
| 2.2 | `credentialSchema` "MUST always be set to" the fixed value | `fixedCredentialSchema`, `schemaCredentialWF` | full | Compared regardless of member order; `fixedCS_parses`. |
| 2.2 | Any version of section 3 can be used | `validJsonSchema` | parameter | |
| 2.2 table | `id` MUST be a URL identifying the VC | `entryIdOk` | simplified | As 2.1. |
| 2.2 table | `type` MUST be JsonSchemaCredential | `entryKind` (entry), `schemaCredentialWF` (VC: includes) | full | Observation 10. |
| 2.2 table | `credentialSubject.id` follows VC DM identifier guidance | `Env.vcIdOk` | parameter | |
| 2.2.1 | `jsonSchema` value MUST be a valid [JSON-SCHEMA] | `validJsonSchema` | parameter | A value without `$schema` is not valid (3.1.2, 4). |
| 2.2.1 | Term intended for JsonSchemaCredential only | `jsonSchemaUseOk` | full | |
| 3 | Table: JSON Schema 2020-12, 10 June 2022, `$schema` URI, required | `specTable`, `draft202012` | full | |
| 3 | MUST support versions marked required | `ImplConforms`, `Ref2020.impl_conforms` | full | |
| 3.1 | Reserved keywords SHOULD NOT be used in conflicting ways | `emphasisedKeywords` | omitted | Usage rule; the keyword lists of JSON Schema are not reproduced. |
| 3.1 | Keywords emphasised by this document | `emphasisedKeywords` | full | |
| 3.1.1 | `$id` MUST be present, a valid URI-reference | `idKeywordOk` | full | URI-reference syntax is the parameter `isUriReference`. |
| 3.1.1 | RECOMMENDED: `$id` matches `credentialSchema.id`, dereferenceable | `idRecommended`, `idRecommendedDeref`, `Fetch.deref`, `ex2_id_dereferences` | parameter | Match and URL syntax checked; "dereferenceable" is the explicit argument `Fetch.deref` (HTTP retrieval, delegated). |
| 3.1.2 | `$schema` MUST be present in each schema | `schemaKeywordOk` | full | |
| 3.1.2 | For 2020-12 the value MUST be the 2020-12 URI | `specTable`, `evaluate` | full | |
| 3.1.3 | `title` RECOMMENDED | `titleDescRecommended` | full | |
| 3.1.4 | `description` RECOMMENDED | `titleDescRecommended` | full | |
| 3.1.5 | `lang` SHOULD; value MUST be a canonical Unicode locale id | `langOk` | full | Locale syntax is the parameter `isCanonicalLocale`. |
| 3.1.5 | Absent `lang` MUST be assumed `und` | `effectiveLang` | full | |
| 3.1.6 | `dir` value MUST be a text-direction (ltr, rtl, auto) | `TextDirection`, `dirOk` | full | |
| 3.1.6 | Absent `dir` MUST be assumed `auto` | `effectiveDir` | full | |
| 3.2 | Standard representation: JSON, `.json` | `Representation`, `readSchema` | full | Uses the JSON parser of `Common`. |
| 3.2 | MAY use the OpenAPI 3.1.0 YAML representation, `.yaml` | `readSchema` (`yamlToJson`) | parameter | YAML parsing delegated. |
| 3.2 Note | YAML only with type JsonSchema | `representationAllowed` | full | |
| 4 | Version selected by `$schema` | `evaluate` | full | |
| 4 | No `$schema`: not valid, MUST NOT be processed | `evaluate`, `evaluate_no_schema_not_processed` | full | Outcome not named by the text; Indeterminate chosen (Observation 11). |
| 4 | SHOULD use validators limited to supported versions | `ImplLimitedToTable`, `Ref2020.impl_limited` | full | |
| 4 | MAY support versions not marked required | `Impl.supports` | full | No constraint. |
| 4.1 | Schemas MAY be packaged as VCs and secured (embedded / external proof) | `Fetch.securedOk` | parameter | Securing specifications delegated. |
| 4.1 | Secured schema credentials SHOULD be validated first | `processEntry` | full | |
| 4.1 | JsonSchema MAY carry `digestSRI` (Integrity of Related Resources) | `Fetch.integrityOk`, `sriMatches`, `b64StdDecode`, `process_ex8` | parameter | The check "using the method specified in Integrity of Related Resources" is the explicit argument `Fetch.integrityOk`; `sriMatches` (one SRI hash expression, hash functions as arguments) is an instance used for Example 8. |
| 4.1 | RECOMMENDED: integrity check before evaluation | `processEntry` | full | Failure outcome not stated (Observation 12). |
| 4.2 | Validation according to the associated JSON Schema version | `Impl.validator` | parameter | Reference instance `Ref2020.validate` (subset). |
| 4.2 | Exactly three outcomes Success / Failure / Indeterminate | `Outcome`, `evaluate`, `evaluate_supported` | full | |
| 4.2 | Indeterminate MUST be returned for an unsupported version | `evaluate_unsupported` | full | |
| 10.1.1 | SHOULD `application/schema+json`; MAY accept it or `application/json` | `mediaTypesShould`, `mediaTypesMayAccept` | full | |
| 10.1.1 | YAML: `application/openapi+yaml` or `application/yaml` MAY | `mediaTypesShould` | full | |
| 10.1.2 | SHOULD `application/vc`, `vc+jwt`, `vc+sd-jwt`; MAY accept any | `mediaTypesShould`, `should_sub_accept` | full | |
| 4 / 2 | Processing of a credential's entries (resolve, secure, integrity, evaluate) | `processEntry`, `processCredential` | informative | Not a stated item: the saved text states no algorithm composing the four steps or combining results of several entries; `processEntry` / `processCredential` are the translator's composition. |

### Verifiable Credential Barcodes v1.0 (WD, 30 November 2026)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.3 | Unicode code point order | `cpLe`, `cpSort` | full | |
| 1.3 | Note: UTF-8 byte order gives the same order | `utf8_order`, `cpLe_eq_bytesLe`, `utf8Nat_lt`, `utf8Nat_gt`, `cp_vs_utf8` | full | Proved for all strings: comparing the UTF-8 byte sequences (`bytesLe`) equals code point order (`cpLe`). |
| 1.4 | Conforming document: MUSTs of sections 2 and 3 enforced | `obcConforming` | simplified | Data-model rules of 2.1 / A.1 / B.1 only. |
| 1.4 | Conforming processors MUST produce errors on non-conforming documents | `Option` / `Except` results | simplified | Algorithms return errors; no catalogue of error codes exists in the text. |
| 2.1 | MachineReadableInformation superclass; MRZ, AAMVA, ISO subclasses; others MAY be defined | `SubjectType`, `SubjectType.ofName` | full | |
| 2.1 | Every subject type MUST be a subclass of MachineReadableInformation | `subclassOfMRI`, `subjectTypesOk` | full | Other specifications' declarations are the list `decls`. |
| 2.1 | MachineReadableInformation MAY appear alongside the subclass | `subjectTypesOk`, `specificType` | full | |
| 2.1 | A new type MUST define data, extraction, ordering, PCI rules, encoding | `SubjectTypeDef`, `PciRules` | full | |
| 2.1 | protectedComponentIndex: multibase-base64url bitstring, bit i ↔ component i | `pciBits`, `protectedComponents` | full | |
| 2.1 | Trailing padding bits MUST be 0 | `paddingOk`, `pciWF` | full | |
| 2.1.1 | MachineReadableZone: subclass, secures all lines, no PCI | `mrzType` | full | |
| 2.1.1 | REQUIRED: base45-multibase with `VC1-` prepended | `mrzEncode`, `charEncode` | full | RFC 9285 base45 (Multibase `R`). |
| 2.2 | TerseBitstringStatusListEntry moved to Bitstring Status List v1.1 | `IssueEnv.toTerse`, `VerifyEnv.fromTerse` | parameter | Reference instance consistent with C.2.1.3 in the checks (`terseToEntry`). |
| 2.3 | Per-type character encoding of CBOR-LD bytes | `CharEncoding`, `charEncode`, `charDecode` | full | |
| 3.1.1 | Encode VC to QR Code, steps 1-6 | `encodeQrWith`, `encodeQr`, `encodeQrRfc9285` | full | CBOR-LD is a parameter; step 4 as written uses CID Base Encode (Observation 13). |
| 3.1.1 / 3.1.2 | Strings MUST be UTF-8 encoded | `encodeQrBytes`, `decodeQrBytes`, `utf8DecodeChars`, `decodeQrBytes_encodeQrBytes`, `utf8_decode_samples` | full | The bytes given to the QR Code library are the UTF-8 encoding of the text; decoding reads UTF-8 (RFC 3629); the round trip is proved (the QR text is ASCII). |
| 3.1.2 | Decode QR Code to VC, steps 1-5 | `decodeQrWith`, `decodeQr`, `decodeQrRfc9285`, `decode_encode_rfc9285` | full | Step 3 has no error rule; a decoding failure is an error here. |
| 3.2.1 | Encode OpticalBarcodeCredential, steps 1-6 | `encodeOBC`, `obcSkeleton` | simplified | The credentialSubject is an input and `@context` / `type` come from the examples (Observation 23); placing the payload is the parameter `embed`. |
| 3.2.2 | Decode OpticalBarcodeCredential, steps 1-7 | `decodeOBC`, `VerifyEnv` | full | Payload location, CBOR-LD, proof check and status steps are parameters; step 6.1 singular (Observation 22). |
| 3.2.3 | ecdsa-xi-2023 = ecdsa-rdfc-2019 plus extra information | `addProofXi`, `verifyProofXi` | full | |
| 3.2.3.1 | Add Proof: DI 4.1 with ecdsa-rdfc-2019 transformation, xi hashing, serialization | `addProofXiVia`, `DiAddProof`, `DiAddSuite`, `diAddProofRef`, `addProofXi` | parameter | Data Integrity 4.1 Add Proof is the explicit argument `DiAddProof`, called with the ecdsa-rdfc-2019 transformation, the 3.2.3.3 hashing and the ecdsa-rdfc-2019 serialization; `diAddProofRef` (ECDSA 3.2.1 steps) is an instance. |
| 3.2.3.2 | Verify Proof: DI 4.2 with xi hashing | `verifyProofXiVia`, `DiVerifyProof`, `DiVerifySuite`, `diVerifyProofRef`, `verifyProofXi` | parameter | Data Integrity 4.2 Verify Proof is the explicit argument `DiVerifyProof`, called with the ecdsa-rdfc-2019 transformation, the 3.2.3.3 hashing and the ecdsa-rdfc-2019 verification; the proof configuration is canonicalized before hashing (modelling choice, in the hashing argument). |
| 3.2.3.1-2 | ecdsa-rdfc-2019 Transformation (reused) | `transform` | full | Step 1 with "and" as written; canonicalization is a parameter. |
| 3.2.3.1-2 | ecdsa-rdfc-2019 Proof Serialization / Proof Verification | `Crypto.sign`, `Crypto.verifySig`, `Crypto.mb58Encode/Decode` | parameter | ECDSA and base58-btc delegated. |
| 3.2.3.3 | Hashing: ecdsa-rdfc-2019 hashing with step 3 replaced by two steps | `hashingXi`, `hashingXi_binds_optical` | full | "joining" read as concatenation; hash is a parameter. |
| 3.2.3.4 | Create opticalDataBytes, steps 1-3 | `createOpticalDataBytes`, `canonicalizedData`, `joinStrings` | full | Join separator, hash and string encoding are not stated; empty separator, UTF-8, parameter hash (Observation 16). |
| 3.2.3.4 | Default ordering: Unicode code point order | `cpSort` in `createOpticalDataBytes` | full | |
| 3.2.3.4 | Component extraction for MachineReadableZone, steps 1-3 | `mrzExtract` | full | |
| 3.2.3.4 | MRZ ordering: order of the lines | `mrzType` (`order := some id`) | full | |
| 3.2.3.5 | Proof Configuration: ecdsa-rdfc-2019 with step 4 replaced | `proofConfigXiLiteral`, `proofConfigXi`, `proofConfigXiLiteral_rejects_xi` | full | Literal and intended readings (Observations 14, 15). |
| A | AamvaDriversLicenseScannableInformation, subclass of MRI | `aamvaType`, `SubjectType` | full | |
| A.1 | REQUIRED protectedComponentIndex: 24 bits, 5 characters | `aamvaPciWF`, `aamvaPci` | full | |
| A.1 | 22 mandatory fields; components = IDs in code point order | `aamvaPciWith`, `aamvaExtractWith`, `aamvaTypeWith`, `aamvaMandatory`, `ex7_ids` | parameter | The 22 element IDs of the AAMVA standard are an explicit argument (`ids`), sorted in code point order by the type; `aamvaMandatory` (from Example 7) is the instance. |
| A.1 | Bit i ↔ field i; last two bits padding MUST be 0 | `aamvaExtract`, `aamvaPciWF` | full | |
| A.1 | RECOMMENDED base64url; MAY Multibase header, fixed by the field header specification | `aamvaType` (`multibaseHeader` argument) | full | |
| A.2 | Component extraction, steps 1-5 | `aamvaExtract` | full | The PDF417 file structure is delegated (`AamvaData`); a reference reader for the examples' layout is in the checks. |
| A.2 | Ordering: default code point order | `aamvaType` (`order := none`) | full | |
| B.1 (informative) | IsoDrivingLicenceMachineReadableInformation; DG1-DG11; 16-bit, 4-character index | `isoType`, `isoGroups`, `isoPci`, `isoPciWF` | full | |
| B.1 | VCB expected in DG11; that group's bit set to 0 | `isoVcbGroupUnprotected` | full | |
| B.1 | base64url encoding, optional Multibase header | `isoType` | full | |
| B.2 | Component extraction, steps 1-5 | `isoExtract` | full | Data-group delimiting delegated (`IsoData`). |

### Verifiable Credential Forgery Defense v1.0 (WD, 25 August 2026)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | Conforming document / processor; MUST produce errors | `witnessListCredentialWF`, `witnessListEntryWF`, `verifyStrict` | simplified | Data-model checks plus errors from the algorithms. |
| 3 | witness: SHA-256(seedBytes ‖ credentialHash), most significant b bits | `witness` | full | SHA-256 is the parameter `Env.hash`; b > 256 undefined (Observation 28). |
| 3 | witness list: witnesses packed, multibase encoded | `writeAll`, `encodeData` | full | |
| 3 | witness list credential | `witnessListCredentialWF` | full | |
| 3 | witness list entry | `witnessListEntryWF` | full | |
| 3 / 7.3 | witness seed: at least 122 bits of min-entropy | `MinEntropyAtLeast`, `SeedEntropyOk`, `minEntropy_uniform4` | full | A seed generator is given by the weights of its outputs; min-entropy at least k means no output has weight above total / 2^k. The seed in a document is still an input; the property is stated of the generator. |
| 3 | witness index: positive, 1-based | `verify` step 6 | full | |
| 3 | witness length: default 128 | `defaultWitnessLength` | full | |
| 3 | witness count | `verify`, `encodedLengthOk` | full | |
| 3 | encoded witnesses: Multibase base64url (`u`) of the packed bits | `encodeData`, `padTo8` | full | Bits to bytes with zero padding (Observation 30). |
| 3 | implicit / explicit / standalone mode | `verifyImplicit`, `verifyExplicit`, `verifyStandalone` | full | |
| 4.1 | Type array MUST include WitnessListCredential | `witnessListCredentialWF` | full | |
| 4.1 | SHOULD use a separate key pair, MAY post-quantum | `SeparateKeyPair`, `separateKey_example`, `sameKey_rejected` | full | Predicate on the witness list credential and the credentials it covers: no signing key (proof `verificationMethod`) is shared. The MAY for post-quantum schemes is a permission. |
| 4.1 | RECOMMENDED CBOR-LD for distribution | `Publication`, `CborLdRecommended`, `cborld_constrained_needed` | full | Predicate on a publication record: space-constrained medium implies CBOR-LD encoded. |
| 4.1.1 | Properties directly in the subject (type WitnessList) | `witnessListCredentialWF` | full | |
| 4.1.1 | witnessSeed REQUIRED string; generated per 5.1; MAY UUID v4; MUST be new per issuance | `witnessListCredentialWF`, `FreshSeeds`, `SeedEntropyOk` | full | Required string checked on the document; fresh over a history of issued lists; the generation requirement (122 bits of min-entropy) is `SeedEntropyOk` on the generator. |
| 4.1.1 | witnessLength REQUIRED positive, MUST be ≥ 32, SHOULD ≥ 128, default 128 | `witnessListCredentialWF`, `witnessLengthShould` | full | Observation 29. |
| 4.1.1 | witnessCount REQUIRED, MUST be ≥ 131072, determines the expected encoded length | `witnessListCredentialWF`, `encodedLengthOk` | full | |
| 4.1.1 | encodedWitnesses REQUIRED; witness i at bits (i−1)b … ib−1, MSB first | `witnessListCredentialWF`, `verify`, `extract_block` | full | |
| 4.2 | Entry MAY appear in credentialStatus (array or sole value) | `statusEntries` | full | |
| 4.2 | Entry type MUST be WitnessListEntry | `witnessListEntryWF` | full | |
| 4.2 | witnessListCredential REQUIRED URL | `witnessListEntryWF` | full | URL syntax is a parameter. |
| 4.2 | witnessIndex REQUIRED, > 0, ≤ witnessCount | `witnessListEntryWF`, `entryIndexInRange` | full | |
| 4.2 | id OPTIONAL, not used to locate | (no constraint) | full | |
| 5.1 | Generate Witness List, steps 1-6 | `generateLiteral`, `generate`, `generate_data`, `generateLiteral_fails` | full | Seed is an input; literal offset fails (Observation 24). |
| 5.2 | Generate Witness List Credential, steps 1-4 | `generateWitnessListCredential`, `unsignedWitnessListCredential`, `witnessListSubject` | full | Signing is a parameter; Observation 25. |
| 5.3 | Verify a Credential Witness, steps 1-15 | `verify`, `verify_generate` | full | Errors for unstated cases added (Observation 26). |
| 6.1 | Implicit mode and its two REQUIREMENTS | `verifyImplicit`, `ImplicitRequirements` | full | Discovery is a parameter; Observation 27. |
| 6.2 | Explicit mode; MAY coexist; index need not equal status index | `verifyExplicit` | full | |
| 6.2.1 | Verification in explicit mode, steps 1-4 | `verifyExplicit` | full | |
| 6.3 | Standalone mode | `verifyStandalone` | full | |
| 7.1 | SHOULD sign with a post-quantum scheme | `PostQuantumRecommended` | simplified | Stated with the classification of cryptosuites (`isPq`) and "significant value or long validity" as inputs; the text defines neither, so the row stays simplified. |
| 7.2 | SHOULD limit distribution | `LimitedDistribution` | full | Predicate: if the issuer restricts verification to a set of verifiers, every recipient is in that set. |
| 7.3 | Seeds MUST be generated independently per list and revision | `FreshSeeds`, `SeedEntropyOk` | simplified | Independence is approximated by distinctness of seeds; probabilistic independence of generator runs is not modelled. |
| 7.4 | MUST NOT accept b < 32; 64 RECOMMENDED | `verifyStrict`, `witnessListCredentialWF`, `witnessLengthShould`, `MinimumSixtyFourRecommended` | simplified | The MUST NOT is full (`verifyStrict`); the 64 recommendation is `MinimumSixtyFourRecommended` with "significant value" as an input, which the text leaves undefined. |
| 7.4 | Witnesses MUST be second-preimage resistant | `Env.hash` | parameter | A cryptographic property of the parameter; not stated as a hypothesis. |
| 7.5 | Verifiers MUST verify the proof before trusting contents; SHOULD cache | `verify_proof_first` | full | Caching not modelled. |
| 7.6 | SHOULD fixed witnessCount; MUST regenerate the seed on update | `FixedWitnessTotal`, `FreshSeeds` | full | Fixed total of witnesses over all published lists at every moment; the seed differs in every update of a list. |
| 7.7 | MUST publish over integrity-protected channels; SHOULD short validity | `IntegrityProtectedPublication` | simplified | The MUST is a predicate on a publication record; "short validity periods" has no stated bound, so the SHOULD is not translated and the row stays simplified. |
| 7.8 | Relying parties SHOULD retain lists | `RetainsEvidence` | full | If the relying party requires evidence, every list relied upon is retained whole (with proof and validity members). |
| 8.1 | Issuers MUST use at least 131072 entries | `witnessListCredentialWF`, `run_strict` | full | |
| 8.2 | SHOULD cache, MAY private transports, SHOULD use CDNs | `CachesWithinValidity`, `ServedViaCdn` | full | Cache: within a validity period one fetch; CDN or content-addressed serving as a publication field; private transports are a permission. |
| 9 | JSON-LD context v1rc1: terms, IRIs, value types | `contextTerms`, `contextTypes`, `termIri`, `termType`, `context_terms` | full | |

(The last JSON Schema row, the processing composition, is informative: the text states no such algorithm.)

## Validation

All in the `*Checks` modules; expected values are taken from the documents' text.

- JSON Schema: Examples 1-4, 8-19 and the fixed `credentialSchema` value are pasted verbatim (line by line) and each is proved to parse to its Lean term (`ex1_parse` … `ex19_parse`, `fixedCS_parses`); Examples 5 and 6 are proved not to be JSON (`ex5_ex6_not_json`). Data model: `ex1_entry`, `ex1_deref`, `ex2_schema`, `ex3_entry`, `ex4_schemaCredential`, `ex4_without_digest_rejected`, `jsonSchema_outside_rejected`. Outcomes stated in 4.2.1-4.2.3: `ex10_success`, `ex11_failure`, `ex13_indeterminate`. Processing: `process_ex3_ex10`, `process_ex3_unsecured`, `process_ex8`, `sri_lengths` (both SRI digests decode to 48 bytes, the SHA-384 length). Section 5 examples against the normative rules: `ex14_rejects_datetime`, `ex15_additionalProperties_misplaced`, `ex16_not_processable`, `ex17_properties_unchecked`, `ex17_entry_not_url`, `ex18_ex19_ids_differ`. Small: `dir_checks`, `yaml_rule`.
- Barcodes (Appendix C test vectors, from the saved HTML): `pci_uggAg` ("100000100000000000100000" ↔ "uggAg"), `pci_uggAg_fields` (DAC, DAQ, DCS), `pci_example6`, `pci_bad_padding`, `pci_cbor` (the CBOR value h'75820020'); `pdf21_layout`, `ex7_ids`; `dl_canonicalized`, `dl_canonicalized_ex7`, `dl_opticalDataBytes` (Example 8's 32 bytes from SHA-256 of the extraction of Example 21), `mrz_canonicalized`, `mrz_opticalDataBytes` (Examples 15 / 34); `dl_payload_decodes` (Example 21's ZZA field base64url-decodes to Example 22 = Example 12), `ead_qr_decodes` (Example 29 → Example 30 = Example 19), `ead_qr_encodes` (Example 19 → Example 20); `cbor_header`; `status_examples` (Examples 27 from terseStatusListIndex 3851559041); `examples_obc_conforming` (Examples 2, 4, 6, 9, 16, 25, 33), `ex9_eq_ex25`, `subclass_decl`; `decode_dl` (3.2.2 composed with stand-ins: verified, and not verified after tampering a protected field); `dl_unprotected_change`, `dl_protected_change`; `cp_vs_utf8`. SHA-256 itself: `sha256_abc`, `sha256_empty`, `sha256_two_block` (FIPS 180-4 values).
- Forgery Defense (no test vectors in the document): `ex1_checks`, `ex2_not_json`, `ex2_entry` (Example 2 without its `{ ... }` proof line), `context_terms` (Example 4); a SHA-256 run with Example 1's seed, b = 32 and three hashes: `run_verify` (valid at own index, invalid for other hashes, out of range at 0 and 4), `run_literal`, `run_strict`, `zero_length_accepts`, `modes_run`, `implicit_index_zero`; numbers in 7.3 / 7.4: `false_positive_number`, `min_entropy_number`.

## Stated claims not proved

- Barcodes 1.3 Note: for UTF-8 strings byte order equals code point order — checked on ten sample strings only (`cp_vs_utf8`).
- Barcodes 1.2 design goals (authenticity, integrity, real-time status) — cryptographic; only the binding of the optical data into the hash data (`hashingXi_binds_optical`) and the irrelevance of unprotected fields (`aamvaExtract_unprotected_irrelevant`) are proved.
- Controlled Identifiers 3.1 / 3.2 (used by Barcodes 3.1.1 / 3.1.2): that the array-based loops compute the big-integer conversion used in `cidBaseEncode` / `cidBaseDecode` is a modelling note, not proved.
- Forgery 7.4: "A forged credential at index i passes witness verification with probability 2^−b" — probabilistic, not proved (the numeric approximation for b = 128 is checked).
- Forgery 7.3: the example generator's Shannon entropy "around 128 bits" — not proved (its min-entropy "around 20 bits" is checked numerically).
- JSON Schema 5.6: "Using allOf ... can easily result in a schema for which all JSON documents will fail" — informative, not formalised.

## Observations

1. "`"type": "JsonSchema",` / `"type": "string"` followed by `"enum"`" — JSON Schema Examples 5 and 6 (2.2.1). Example 5 has a trailing comma and a missing comma, Example 6 a trailing comma; neither is JSON (`ex5_ex6_not_json`). Choice: not used further. Narrow (example). New.
2. "The credentialSubject property MUST contain two properties" — JSON Schema 2.2. Example 4 has three (`id`, `type`, `jsonSchema`) and the table constrains `credentialSubject.id`. Choice: at least these two (`ex4_subject_three_members`). Narrow (ambiguity). New.
3. "Validation according to the spec [JSON-SCHEMA-2020-12] yields a Failure result when applying it to the VC below." — JSON Schema 4.2.2. The failure rests on `"format": "email"`, which in 2020-12 is only an annotation unless format assertion is enabled; with the default the result is Success (`ex11_success_without_format_assertion`). Choice: reference evaluator has a switch; both results proved. Narrow (example). New.
4. `"validUntil": { "type": "object" }` — JSON Schema Example 14 (5.1). `validUntil` is a date-time string in the VC Data Model, so real credentials fail this schema (`ex14_rejects_datetime`). Narrow (example). New.
5. `"properties": { ..., "additionalProperties": false }` — JSON Schema Examples 15, 16 (5.2, 5.6). Inside `properties` the keyword names a property, so extra members are not forbidden (`ex15_additionalProperties_misplaced`). Narrow (example). New.
6. "Schemas without a $schema property are not considered valid and MUST NOT be processed." vs Example 16 — JSON Schema 4, 3.1.1, 5.6. Example 16 has no top-level `$schema` or `$id` (`ex16_not_processable`). Narrow (example). New.
7. "The example above is used to validate every property in the following verifiable credential" — JSON Schema 5.6. Example 17's properties are not where Example 16's sub-schemas look, so none is checked, and a bad e-mail passes (`ex17_properties_unchecked`). Narrow (example). New.
8. `"id": "multiple-credential-schema-test"` — JSON Schema Example 17. Not a URL, against the 2.2 table (`ex17_entry_not_url`). Narrow (example). New.
9. `"id": "https://example.org/examples/email.json"` vs `"$id": "https://example.com/schemas/email.json"` — JSON Schema Examples 18 / 19 (5.8). The RECOMMENDED match of 3.1.1 fails in the example illustrating the relation (`ex18_ex19_ids_differ`). Narrow (example). New.
10. "The type property MUST be JsonSchemaCredential." — JSON Schema 2.2 table. For the credential, every example has `["VerifiableCredential", "JsonSchemaCredential"]`. Choice: for the `credentialSchema` entry exactly that name, for the credential "includes". Narrow (ambiguity). New.
11. "Validation MUST result in one of the following three possible outcomes" with "Schemas without a $schema property ... MUST NOT be processed" — JSON Schema 4, 4.2. No outcome is named for an unprocessed schema. Choice: Indeterminate. Narrow (ambiguity). New.
12. "It is RECOMMENDED that validation of the integrity of the schema be done before evaluation." — JSON Schema 4.1. The outcome when the digest or the securing check fails is not stated. Choice: a separate pre-evaluation error (`EntryResult.preEvaluationError`). Narrow (ambiguity). New.
13. "Let base45Value be the result of the Base Encoding algorithm, passing cborldDocument as bytes, the integer 45 as targetBase, and 0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./: as the baseAlphabet." — Barcodes 3.1.1 step 4 (and 3.1.2 step 3, Base Decoding). The link goes to Controlled Identifiers 3.1, a big-integer base conversion; with base 45 it does not give the test vector, which uses the chunked base45 of RFC 9285 (Multibase `R`) (`cid_base45_mismatch` vs `ead_qr_encodes` / `ead_qr_decodes`). Choice: both translated; the round-trip theorem is for RFC 9285. **Possible defect in normative text.** New.
14. "The proof configuration algorithm is what is defined in the Proof Configuration (ecdsa-rdfc-2019) section ... with step 4 replaced with the following step" — Barcodes 3.2.3.5. In the ECDSA Recommendation (15 May 2025), step 4 is "Set proofConfig.@context to unsecuredDocument.@context" and step 2 requires cryptosuite ecdsa-rdfc-2019; replacing step 4 drops the `@context` step and leaves step 2 rejecting every ecdsa-xi-2023 configuration, so Add Proof can never succeed (`proofConfigXiLiteral_rejects_xi`, `addProofXi_literal_fails`). Choice: literal and intended (`proofConfigXi`) readings. **Possible defect in normative text.** New.
15. "If options.type is not set to DataIntegrityProof and proofConfig.cryptosuite is not set to ecdsa-xi-2023, an INVALID_PROOF_CONFIGURATION error MUST be raised." — Barcodes 3.2.3.5. With "and", a wrong type passes as long as the cryptosuite is right (`replaced_step_and_weak`); the base ECDSA text says "and/or". (The reused ecdsa-rdfc-2019 Transformation step 1 also says "and"; only with that "and" does it accept an ecdsa-xi-2023 options object.) Choice: literal "and" in `proofConfigXiLiteral` and `transform`; "or" in `proofConfigXi`. **Possible defect in normative text.** New.
16. "sorting dataToCanonicalize into a deterministic list ... and then applying a join operation" / "Hash canonicalizedData and return the result." — Barcodes 3.2.3.4. Separator, hash function and string encoding are not stated; the test vectors fit the empty separator, UTF-8 and SHA-256 (`dl_opticalDataBytes`). The result is a hash that 3.2.3.3 hashes again. Choice: as the test vectors. Narrow (ambiguity). New.
17. "canonicalizedData = 'DACJOHN\nDAQ987654321\nDCSSMITH\n'" — Barcodes Example 26 (C.2.1.2). The `F` of the licence number is missing; the scanned PDF417 gives Example 8's string, and the displayed hash is that of Example 8's string (`ex26_canon_typo`; outside Lean, SHA-256 of Example 26's string differs). Narrow (example). New.
18. "Encoding the Driver's License CBOR-LD as base64url" — Barcodes C.1.1.3, Example 13. The payload contains `/` and `+` (standard base64); Example 21 shows the base64url form (`ex13_not_base64url`). Narrow (example). New.
19. "ZZ02750202" — Barcodes Examples 13 / 21. The ZZ subfile is declared 202 characters long but has 206 (to its CR); a reader honouring the length cuts the payload (`pdf21_layout`). Choice: lenient reader in the checks. Narrow (example). New.
20. "these payloads will begin with tag 0x0664" — Barcodes C.1.1.3. The payload begins with tag 0xCB1D (51997) followed by 100 (`cbor_header`, `cbor_tag_text`). Narrow (example). New.
21. "i.e., ['DAC', 'DAD' ... 'DDG']" — Barcodes A.1, A.2. Only the ends of the 22-element list are given; it is delegated to the AAMVA standard. Choice: the 22 IDs of Example 7 (`ex7_ids`, `aamvaMandatory_facts`). Narrow (ambiguity). New.
22. "Set statusListEntry to the result of applying the TerseBitstringStatusListEntry to BitstringStatusListEntry algorithm" — Barcodes 3.2.2 step 6.1. The step yields one entry; C.2.1.3 derives two (revocation and suspension) by passing a statusPurpose. Choice: one entry, conversion a parameter. Narrow (ambiguity). New.
23. "Set unsignedCredential to an OpticalBarcodeCredential with unsignedCredential.issuer set to issuerUrl." — Barcodes 3.2.1 step 3. The credentialSubject (type, protectedComponentIndex) is not said to be set anywhere. Choice: an input. Narrow (ambiguity). New.
24. "For each integer i from 0 to N-1, inclusive: ... Write w into data at bit offset (i − 1) × b" — Forgery 5.1 step 4. With i starting at 0 the first offset is −b; 4.1.1 and 5.3 put witness index i at (i − 1) × b with 1-based i, so the generator should use i × b (`generateLiteral_fails`, `run_literal`; `verify_generate` for the corrected reading). **Possible defect in normative text.** New.
25. "Run Generate Witness List with inputs N and b" — Forgery 5.2 step 1. 5.1's inputs are the N hashes, not N. Choice: hashes passed. Narrow (ambiguity). New.
26. "Let b be subject.witnessLength." — Forgery 5.3 steps 4, 10-15. The algorithm never checks b; with witnessLength 0 every hash is valid at every index (`zero_length_accepts`); only the separate conformance rules (4.1.1, 7.4, section 2) exclude this. Choice: `verify` literal, `verifyStrict` with the data-model checks. Narrow (relies on the separate MUST). New.
27. "reuses the status list index as the witness index" — Forgery 6.1 (and 3, implicit mode). Status list indices start at 0, witness indices at 1 ("MUST be greater than 0"); the credential at status index 0 can never be checked in implicit mode, and the last witness slot is unused (`implicit_index_zero`). Choice: literal reuse. **Possible defect in normative text.** New.
28. "taking the most significant witness length bits of the output" — Forgery 3. SHA-256 gives 256 bits but witnessLength has no upper bound. Choice: the output is then shorter (`take`); `verify_generate` assumes b ≤ 256. Narrow (ambiguity). New.
29. "witnessLength REQUIRED ... Default is 128." — Forgery 4.1.1. A default for a required property has no use. Choice: required. Narrow (ambiguity). New.
30. "Let encodedWitnesses be the multibase-base64url encoding of data" — Forgery 5.1 step 5. `data` is a bit array of N × b bits, which need not be whole bytes; padding is not stated. Choice: zero bits to a whole byte (`padTo8`). Narrow (ambiguity). New.
