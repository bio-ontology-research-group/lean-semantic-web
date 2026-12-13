# Verifiable Credential Data Integrity, Controlled Identifiers, Bitstring Status List, DID Resolution, VC-JOSE-COSE, VC Barcodes, VC Forgery Defense: audit of translation observations

## Summary

20 observations (the ones rated "possible defect in normative text") from the coverage files `vc-data-integrity` (8), `vc-extras` (7) and `vc-schema-barcodes` (5).

- Verdicts: CONFIRMED-NORMATIVE 4 (NVCX-2, 7, 9, 16); CONFIRMED-NARROW 6 (NVCX-10, 13, 14, 17, 18, 20); KNOWN 9 (NVCX-1, 3, 4, 5, 6, 8, 11, 12, 19); REFUTED 1 (NVCX-15). ALREADY AUDITED is not used.
- Impact classes: DIVERGENT-CONSTRUCTED 1 (NVCX-1); UNIFORM-REPAIR 12 (NVCX-2, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18); FOLLOWS-TEXT 1 (NVCX-12); NOT-TESTED 6 (NVCX-3, 11, 14, 15, 19, 20). WRONG-OR-DIVERGENT-REAL: none; NO-EFFECT: none.
- Nine of the twenty are KNOWN because the passage was reported on the working group's tracker or has already been rewritten in the successor draft (Data Integrity 1.1 and ECDSA 1.1 editor's drafts of 2026-12-11 and 2026-12-04). Where the successor draft fixed it but I found no issue, the entry says so; the Recommendation text itself was not corrected by an erratum in any of these cases.
- Most useful findings. (1) NVCX-1: the combined result of "Verify Proof Sets and Chains" is a spec bug that is open as w3c/vc-data-integrity#393 (filed 2026-12-10), and the one implementation that verifies proof sets (jsonld-signatures with the Digital Bazaar Data Integrity library) returns `verified = true` when one of two proofs is corrupted. (2) NVCX-16: Barcodes 3.1.1 points at the Controlled Identifiers big-integer base conversion for base 45; on the spec's own Example 20 that algorithm yields 128 bytes where RFC 9285 (two independent libraries) yields 123 bytes of valid CBOR-LD. Not reported before; same root cause as the open CID issue on base64url (#158, NVCX-6). (3) NVCX-7 (BLS12-381 secret key prefix `0x8030`, whose stated varint `0x130a` is really `0x8a26`) and NVCX-9 (a status list at the 16 KB minimum fails Validate for `statusSize` 2 or more) are real normative defects with no earlier report found.
- Document statuses: Data Integrity, ECDSA, Controlled Identifiers and Bitstring Status List are W3C Recommendations of 15 May 2025; VC-JOSE-COSE is a Recommendation of 13 October 2026 (as saved); DID Resolution is a Candidate Recommendation Draft of 30 November 2026; VC Barcodes is a Working Draft of 30 November 2026; VC Forgery Defense is a Working Draft of 25 August 2026. By each document's conformance section, algorithms and normative-keyword text are normative; examples, notes and sections marked non-normative are not.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NVCX-1 | `vc-data-integrity` Obs 1; Data Integrity 1.0, section 4.5 Verify Proof Sets and Chains, steps 5 to 7 | The combined result sets `verified` but tests `status`, which is never set false | KNOWN | w3c/vc-data-integrity#393 (open, 2026-12-10); text still in editor's draft | DIVERGENT-CONSTRUCTED |
| NVCX-2 | `vc-data-integrity` Obs 2; Data Integrity 1.0, section 4.5, steps 3.3 and 3.4 | The proof under verification is not put into `inputDocument` | CONFIRMED-NORMATIVE | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-3 | `vc-data-integrity` Obs 3; ECDSA Cryptosuites 1.0, section 3.1 Instantiate Cryptosuite | `verifyProof` is bound to Proof Verification (3.2.7), not Verify Proof (3.2.2) | KNOWN | no issue found; fixed in ECDSA 1.1 editor's draft (59df72c) | NOT-TESTED |
| NVCX-4 | `vc-data-integrity` Obs 4; ECDSA Cryptosuites 1.0, section 3.2.2 Verify Proof, steps 2 and 5 | The proof configuration is hashed without being canonicalized | KNOWN | no issue found; fixed in Data Integrity 1.1 editor's draft (12b2be0) | UNIFORM-REPAIR |
| NVCX-5 | `vc-data-integrity` Obs 7; ECDSA Cryptosuites 1.0, section 3.5.8 parseDerivedProofValue, step 4 | The proof-scoped public key must have 36 bytes but a P-256 Multikey has 35 | KNOWN | no issue found; fixed in Data Integrity 1.1 editor's draft (ParseDerived-SIC) | UNIFORM-REPAIR |
| NVCX-6 | `vc-data-integrity` Obs 8; Controlled Identifiers 1.0, sections 2.4 and 3.1 Base Encode | base64url-no-pad as defined is a radix conversion that differs from RFC 4648 | ALREADY AUDITED (NDID-3): same passage, reached independently with verdict KNOWN | w3c/cid#158 (open since 2025-07-27, editor: not intentional) | UNIFORM-REPAIR |
| NVCX-7 | `vc-data-integrity` Obs 11; Controlled Identifiers 1.0, section 2.2.2 Multikey, BLS12-381 secret key row | Prefix `0x8030` is said to be the varint of `0x130a`, which is `0x8a26` | ALREADY AUDITED (NDID-2): same passage, reached independently with verdict CONFIRMED-NORMATIVE | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-8 | `vc-data-integrity` Obs 24; ECDSA Cryptosuites 1.0, section 3.6.7 Verify Derived Proof, steps 4 and 7 | The base signature is checked with the proof-scoped key and no verification method is retrieved | KNOWN | no issue found; fixed in Data Integrity 1.1 editor's draft (VerifyDerived-SIC) | UNIFORM-REPAIR |
| NVCX-9 | `vc-extras` Obs 1; Bitstring Status List 1.0, sections 2.2, 3.2 step 9 and 3.3 step 1 | A list at the 16 KB minimum fails Validate when `statusSize` is 2 or more | CONFIRMED-NORMATIVE | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-10 | `vc-extras` Obs 2; Bitstring Status List 1.0, section 3.2 step 10 | Range test on the first bit only lets a partly missing entry pass | CONFIRMED-NARROW | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-11 | `vc-extras` Obs 3; DID Resolution v1, section 4 and 4.4 step 5.2 | The deactivated result breaks the section 4 output contract | KNOWN | w3c/did-resolution#353 (open; WG agreed on 2026-12-03 that the conflict should be fixed) | NOT-TESTED |
| NVCX-12 | `vc-extras` Obs 6; DID Resolution v1, section 5.3 step 2 Default Service Handler | Literal append glues the path extension onto the last segment | KNOWN | w3c/did-resolution#420 (open), fix PR #421 (open) | FOLLOWS-TEXT |
| NVCX-13 | `vc-extras` Obs 9; VC-JOSE-COSE, section 1.1.2.2 SD-JWT Format and Requirements | Disclosures are described as holding digest, name and value; they hold salt, name and value | CONFIRMED-NARROW | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-14 | `vc-extras` Obs 23; VC-JOSE-COSE, section 5.2 Verifying a Credential or Presentation Secured with SD-JWT | Title covers presentations, algorithm accepts only `vc+sd-jwt` | CONFIRMED-NARROW | none found; related #340 (open) and #344 (closed) on vp+sd-jwt | NOT-TESTED |
| NVCX-15 | `vc-extras` Obs 25; Bitstring Status List 1.0, section 3.5 Processing Errors | RANGE_ERROR and MALFORMED_VALUE_ERROR are not listed, so their type URLs are undefined | REFUTED | the document links both to VC Data Model 2.0, which defines them with type URLs | NOT-TESTED |
| NVCX-16 | `vc-schema-barcodes` Obs 13; VC Barcodes 1.0, sections 3.1.1 step 4 and 3.1.2 step 3 | Base 45 through the Controlled Identifiers radix algorithm does not give the spec's own test vector | CONFIRMED-NORMATIVE | none found for base 45; same root cause as w3c/cid#158 | UNIFORM-REPAIR |
| NVCX-17 | `vc-schema-barcodes` Obs 14; VC Barcodes 1.0, section 3.2.3.5 Proof Configuration (ecdsa-xi-2023) | "Step 4 replaced" drops the context step and leaves step 2 rejecting ecdsa-xi-2023 | CONFIRMED-NARROW | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-18 | `vc-schema-barcodes` Obs 15; VC Barcodes 1.0, section 3.2.3.5 | The replacement check uses "and", so a wrong `type` passes | CONFIRMED-NARROW | none found; still in editor's draft | UNIFORM-REPAIR |
| NVCX-19 | `vc-schema-barcodes` Obs 24; VC Forgery Defense 1.0, section 5.1 Generate Witness List, step 4 | Loop from 0 writes the first witness at bit offset minus b | KNOWN | w3c/vc-forgery-defense PR #9 (open, 2026-11-04) | NOT-TESTED |
| NVCX-20 | `vc-schema-barcodes` Obs 27; VC Forgery Defense 1.0, section 6.1 Implicit Mode | Status list indices start at 0, witness indices at 1; index 0 cannot be checked | CONFIRMED-NARROW | none found; PR #9 keeps the one-based formulas | NOT-TESTED |

## Details

### NVCX-1: Verify Proof Sets and Chains tests a field it never sets

- Source observation: `vc-data-integrity` Obs 1.
- Spec text: "If cryptosuiteVerificationResult.verified is false, set combinedVerificationResult.verified to false." and "If combinedVerificationResult.status is false, set combinedVerificationResult.document to null and combinedVerificationResult.mediaType to null." (section 4.5 Verify Proof Sets and Chains, steps 6.1 and 7; file `vc-data-integrity.txt`; https://www.w3.org/TR/2025/REC-vc-data-integrity-20250515/#verify-proof-sets-and-chains). Status: Recommendation 15 May 2025; algorithm steps are normative.
- Review: Step 5 creates `status` (true), step 6.1 writes `verified`, step 7 reads `status`. Nothing sets `status` to false, so after a failed proof `status` stays true, `verified` is false and `document` keeps the value of the last successful proof. The text of step 4 of the same section ("verifying every proof in allProofs") shows the intent (all proofs must verify). The mismatch with the item names of section 4.4 (`verified`, `verifiedDocument`) confirms it is a slip, with an observable result on any multi-proof document. Verdict KNOWN: it is reported and open.
- Lean: `verifyProofSetsChains_status_true` states that the returned `status` is always true, which does express the literal reading (the proof is by induction over the fold of `combineStep`).
- Prior knowledge: https://github.com/w3c/vc-data-integrity/issues/393 (open, filed 2026-12-10, same analysis, no reply yet); the editor's draft at commit 12b2be0 (2026-12-11) still has the text (checked in `index.html` on `main`). Related earlier closed issues: #260 (step numbers), #289 (previousProof wording), unrelated to this slip.
- Minimal input: `cases/nvcx1_proofset.mjs` (a credential with two ecdsa-rdfc-2019 proofs by two issuers, with and without a corrupted proof).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| jsonld-signatures with @digitalbazaar/data-integrity and ecdsa-rdfc-2019 cryptosuite | 11.6.0, 2.5.0, 1.3.0 | `second proof corrupted    -> verified = true \| per-proof: [true,false] \| keys of result: verified,results \| has "status": false \| has "document": false` |

  The library never produces `status` or `document`; it combines the per-proof results with "at least one verified" (`results.some(r => r.verified)`), so a document with one failed proof is reported as verified. DI 4.5 allows other approaches to verifying a subset, so this is not a violation of the text, but it differs from the stated intent of the algorithm. Output: `outputs/NVCX-1.jsigs-data-integrity.txt`.
- Field evidence: none beyond the issue. Search of the library's own tracker was not done.
- Impact class: DIVERGENT-CONSTRUCTED. Affects verifiers that rely on a boolean for credentials secured with several proofs.

### NVCX-2: the proof being verified is not given to the cryptosuite

- Source observation: `vc-data-integrity` Obs 2.
- Spec text: "Let inputDocument be a copy of securedDocument with the proof value removed and then set inputDocument.proof to matchingProofs." and "Run steps 4 through 8 of the algorithm in section 4.4 Verify Proof on inputDocument" (section 4.5, steps 3.3 and 3.4; file `vc-data-integrity.txt`). Recommendation; normative.
- Review: `matchingProofs` holds only the proofs named by `previousProof`, so for a proof without `previousProof` it is empty. Step 8 of 4.4 then calls `cryptosuite.verifyProof` with a document whose `proof` is a list of other proofs (or empty), while the cryptosuite algorithms (for example ECDSA 3.2.2 steps 1 and 2) take the proof to verify from `securedDocument.proof` and remove it from the hashed document. Two things cannot both hold: the previous proofs are part of the signed data (4.3 step 6) and the cryptosuite needs the current proof as `securedDocument.proof`. Read literally, no conformant cryptosuite can verify any proof in a set, and for chains the previous proofs are dropped from the hash by the cryptosuite itself. The note in step 3.3 only points back to 4.3 step 6. Not an editorial slip with one obvious fix, so CONFIRMED-NORMATIVE.
- Lean: `verifyProofSetsChains` takes the binding as a parameter; `bindLiteral` follows the text, `bindCurrent` adds the current proof. The theorems about the literal binding follow from the parameter and are a faithful rendering; the choice of repair is the translator's.
- Prior knowledge: searched issues and pull requests of w3c/vc-data-integrity for "inputDocument", "matchingProofs", "proof set", "previousProof": nothing on this step (#289 concerns step 6 of Add Proof Set/Chain, closed by PR #296). Text unchanged in the editor's draft (12b2be0).
- Minimal input: `cases/nvcx1_proofset.mjs` (same file as NVCX-1).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| jsonld-signatures with @digitalbazaar/data-integrity | 11.6.0, 2.5.0 | `both proofs intact       -> verified = true \| per-proof: [true,true] \| keys of result: verified,results \| has "status": false \| has "document": false` |

  The library verifies each proof of a set against the document with all proofs removed and the proof's own options, which is not what the text says; both proofs verify. Proof chains are not implemented: `lib/ProofChain.js` of jsonld-signatures contains only "TODO: implement", and a search of the Data Integrity library found no `previousProof` handling. Chains: NOT-TESTED. Output: `outputs/NVCX-2.jsigs-data-integrity.txt`.
- Field evidence: none found.
- Impact class: UNIFORM-REPAIR for proof sets (one implementation); chains cannot be tested. Affects anyone implementing proof chains from the text.

### NVCX-3: Instantiate Cryptosuite binds the wrong algorithm to verifyProof

- Source observation: `vc-data-integrity` Obs 3.
- Spec text: "Set cryptosuite.verifyProof to the algorithm in Section 3.2.7 Proof Verification (ecdsa-rdfc-2019)." (ECDSA Cryptosuites 1.0, section 3.1, step 3.2; file `vc-di-ecdsa.txt`; https://www.w3.org/TR/2025/REC-vc-di-ecdsa-20250515/#instantiate-cryptosuite). Recommendation.
- Review: 3.2.7 takes `hashData`, `proofBytes` and `options` and returns a boolean; Data Integrity 4.4 step 8 calls `verifyProof` with a secured document and uses `verified` and `verifiedDocument` of the result. The EdDSA Recommendation binds 3.2.2 Verify Proof (checked in `vc-di-eddsa.txt`, lines 282 and 285). The intended reading is clear (3.2.2 and 3.3.2), but the text is wrong in all three ECDSA branches. In the ECDSA 1.1 editor's draft the section was rewritten: Instantiate Cryptosuite now binds the common "Verify Proof" of Data Integrity 1.1 (commits d3b8b8e, c04ec96, 59df72c, Aug to Sep 2026). Verdict KNOWN (fixed in the successor draft); I found no issue for the 1.0 text.
- Lean: `ecdsaInstantiate` binds 3.2.2 and 3.3.2 (the repaired reading); there is no theorem for the literal binding, so Lean records only the choice.
- Prior knowledge: searched w3c/vc-di-ecdsa issues for "verifyProof", "Proof Verification", "Instantiate": nothing. ECDSA ED `index.html` at 5643f8b (2026-12-04) shows the new binding. Errata list for the 1.0 REC is empty in the saved copy.
- Minimal input: none (a specification-level wiring error).
- Implementations: NOT-TESTED. The Digital Bazaar libraries expose `createVerifier` and `createVerifyData` instead of a `verifyProof(hashData, proofBytes, options)` slot, so no tested code reaches this passage (`outputs/NVCX-3.data-integrity-source.txt` is only a source excerpt).
- Field evidence: none.
- Impact class: NOT-TESTED. Affects only readers implementing the algorithms literally.

### NVCX-4: ECDSA Verify Proof hashes a proof configuration it never canonicalizes

- Source observation: `vc-data-integrity` Obs 4.
- Spec text: "Let proofConfig be a copy of securedDocument.proof with proofValue removed." and "Let hashData be the result of running the algorithm in Section 3.2.4 Hashing (ecdsa-rdfc-2019) with transformedData and proofConfig passed as a parameters." (ECDSA 1.0, section 3.2.2, steps 2 and 5; file `vc-di-ecdsa.txt`). Recommendation.
- Review: 3.2.4 step 2 hashes `canonicalProofConfig`; the only algorithm that produces it is 3.2.5 Proof Configuration (canonicalization plus `@context` copy), which 3.2.2 never calls. Create Proof (3.2.1) does call it (the EdDSA verify algorithm calls Proof Configuration in step 5). Hash input would be a JSON object, not canonical N-Quads. The intended reading is clear, and it is an omission in normative text. Fixed in the successor: Data Integrity 1.1 common "Verify Proof" calls the Proof Configuration algorithm before hashing (step 8 of that algorithm). Verdict KNOWN (fixed), no issue found for the old text.
- Lean: `ecdsaRdfcVerifyProof` runs Proof Configuration before hashing (repaired reading); no theorem for the literal reading.
- Prior knowledge: w3c/vc-di-ecdsa issues #48 and #67 (proof configuration, closed) concern other points; Data Integrity 1.1 ED at 12b2be0, section "Verify Proof" of the Cryptosuite Common Algorithms.
- Minimal input: none.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @digitalbazaar/data-integrity (source read) | 2.5.0 | `this.canonizeProof(proof, {document, documentLoader})` |
| jsonld-signatures with ecdsa-rdfc-2019 (run) | 11.6.0, 1.3.0 | `both proofs intact       -> verified = true \| per-proof: [true,true] \| keys of result: verified,results \| has "status": false \| has "document": false` |

  The library canonicalizes the proof options and hashes them (source excerpt in `outputs/NVCX-4.data-integrity-source.txt`); the verification in `outputs/NVCX-1.jsigs-data-integrity.txt` succeeds, so it is not hashing a raw object.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation). Affects readers of the 1.0 text only.

### NVCX-5: the derived proof value check demands 36 bytes for a 35-byte key

- Source observation: `vc-data-integrity` Obs 7.
- Spec text: "five elements — a byte array of length 64; a byte array of length 36; an array of byte arrays, each of length 64; a map of integers to byte arrays, each of length 32; and an array of" (ECDSA 1.0, section 3.5.8 parseDerivedProofValue, step 4; file `vc-di-ecdsa.txt`). Recommendation.
- Review: Section 3.6.5 step 4 defines the proof-scoped public key as the bytes 0x80, 0x24 plus a 33-byte compressed point, 35 bytes, and CID 2.2.2 says "The resulting 35-byte value". The saved Example 90 proof value, decoded here, has a 35-byte key. Read literally, 3.5.8 rejects every derived proof including the specification's own example. A careful reader would not take the literal reading, but the text is a MUST-level rejection rule that is wrong. Fixed in Data Integrity 1.1 ED: ParseDerived-SIC accepts "an array of five elements" with no lengths. KNOWN (fixed); no issue found.
- Lean: `parse_ex90_literal` (the literal check rejects Example 90) and `parse_ex90_35` (accepted with 35): faithful, both are `decide` checks on the real example bytes.
- Prior knowledge: searched w3c/vc-di-ecdsa issues ("length", "35", "publicKey"): none; Data Integrity 1.1 ED (12b2be0) section ParseDerived-SIC.
- Minimal input: `cases/ecdsa_example90_proofvalue.txt` (Example 90 proofValue from the saved ECDSA spec), `cases/nvcx5_example90.py`, `cases/nvcx5_8_sd.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| cbor2 decode of spec Example 90 | 6.3.0 | `publicKey length 35 \| starts with 8024 \| spec 3.5.8 step 4 demands length 36` |
| @digitalbazaar/ecdsa-sd-2023-cryptosuite (derive and verify) | 3.4.1 | `component lengths: baseSignature 64 \| publicKey 35 \| signatures 2 x 64 \| mandatoryIndexes [1,3]` |

  The library requires exactly 35 (`_validateDerivedProofParams`) and verifies its own derived proofs (`NVCX-5 honest derived proof (implementation, 35-byte publicKey) -> verified = true`). Outputs: `outputs/NVCX-5.spec-example90.txt`, `outputs/NVCX-5.ecdsa-sd-2023-digitalbazaar.txt`.
- Field evidence: none beyond the library behaviour.
- Impact class: UNIFORM-REPAIR (one implementation). Affects readers who implement 3.5.8 from the text.

### NVCX-6: Multibase base64url as defined is not RFC 4648 base64url

- Source observation: `vc-data-integrity` Obs 8.
- Spec text: "u The base-64-url-no-pad alphabet is used to encode the bytes." and "To base-encode a binary value into a Multibase string, an implementation MUST apply the algorithm in Section 3.1 Base Encode to the binary value" (Controlled Identifiers 1.0, section 2.4 Multibase; file `cid-1.0.txt`; https://www.w3.org/TR/2025/REC-cid-1.0-20250515/#multibase-0). Recommendation, normative.
- Review: Section 3.1 is the base-x style big-integer conversion (leading-zero bytes are kept as the first alphabet symbol; the rest is one big number). For lengths not a multiple of 3 this differs from RFC 4648, whose bit grouping starts at the first byte. The ECDSA-SD test vectors (for example the label of Example 76) are RFC 4648 values. The MUST makes the literal reading conformant behaviour that no deployment follows. KNOWN: in the issue, a comment by msporny (an editor of the specification) says the discrepancy "is not intentional" and that the text is supposed to be aligned with RFC 4648.
- Lean: `cid_radix_differs` (the 43-character label decodes to 32 bytes by RFC 4648 and to 33 bytes by the CID algorithm): faithful, a `decide` check.
- Prior knowledge: https://github.com/w3c/cid/issues/158 (open since 2025-07-27); editor's draft (8d2398e, 2026-08-24) still has the text.
- Minimal input: `cases/nvcx6_base64url.mjs` with `cases/cid_base.cjs` (Examples 18 and 19 of CID, copied verbatim from the saved document).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| CID Example 18/19 code | verbatim from the spec | `CID 3.2 decode -> bytes 33` |
| Node Buffer base64url | Node 20.19.2 | `RFC 4648 decode -> bytes 32` |
| multiformats base64url | 14.0.8 | `multiformats decode -> bytes 32` |

  Also `"Hello" len 5 \| CID  uEhlbGxv \| RFC4648(node Buffer)  uSGVsbG8` in the same output. The spec's own HMAC-label test vector is RFC 4648. Output: `outputs/NVCX-6.node-multiformats.txt`.
- Field evidence: issue #158 above (the reporter is an implementer who notes that the Named Information expert agrees). No library using the CID algorithm for `u` was found.
- Impact class: UNIFORM-REPAIR. Affects any implementer who follows the CID text.

### NVCX-7: the BLS12-381 secret key prefix is not the varint it claims to be

- Source observation: `vc-data-integrity` Obs 11.
- Spec text: "BLS12-381 381-bit secret key The encoding of an BLS12-381 secret key in the G2 group MUST start with the two-byte prefix 0x8030 (the varint expression of 0x130a), followed by the 96-byte" (Controlled Identifiers 1.0, section 2.2.2 Multikey; file `cid-1.0.txt`). Recommendation; MUST.
- Review: The multicodec table gives `bls12_381-g2-priv` as 0x130a, whose varint is 0x8a26; 0x8030 is the varint of 0x1800. The same row says "96-byte compressed public key data" for a secret key (a G2 secret scalar has 32 bytes; the following "98-byte value" repeats the public-key figure). The G1 and P-256 rows are consistent (0x8926, 0x8626). The row cannot be satisfied: following the parenthesis gives a different prefix than following the hex. CONFIRMED-NORMATIVE: normative claim false, internally contradictory.
- Lean: `bls_secret_prefix_not_varint` states `varint 0x130a = [0x8a, 0x26]`, `varint 0x1800 = [0x80, 0x30]` and that the table row is inconsistent: faithful.
- Prior knowledge: searched w3c/cid issues (BLS12-381, varint, secret key, G2) and a GitHub-wide search for "0x130a 0x8030": nothing about this row. Text unchanged in the editor's draft (8d2398e).
- Minimal input: `cases/nvcx7_bls_prefix.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| varint (npm) | 6.0.0 | `varint(0x130a) = 8a26  (CID text says 8030)` |
| @digitalbazaar/bls12-381-multikey | 2.2.0 | `library secret key: prefix 8a26 total length 34 (2 + key bytes 32 )` |
| multicodec table (read) | master | `bls12_381-g2-priv,              key,            0x130a,         draft,      BLS12-381 G2 private key` |

  Outputs: `outputs/NVCX-7.bls12-381-multikey.txt`, `outputs/NVCX-7.multicodec-table.txt`. The library follows the multicodec table, not the 0x8030 in the text.
- Field evidence: none beyond the library.
- Impact class: UNIFORM-REPAIR (one implementation). Affects implementers of BLS secret-key serialization.

### NVCX-8: ECDSA-SD derived proof verification uses the proof-scoped key for the base signature

- Source observation: `vc-data-integrity` Obs 24.
- Spec text: "Initialize publicKeyBytes to the public key bytes expressed in publicKey." and "with toVerify as the data to be verified against the baseSignature using the public key specified by publicKeyBytes" (ECDSA 1.0, section 3.6.7 Verify Derived Proof, steps 4 and 7; file `vc-di-ecdsa.txt`). Recommendation.
- Review: The base signature is made with the issuer's key (3.6.5 step 6) and the proof-scoped key signs the individual statements (step 3). In 3.6.7 `publicKey` is the one carried in the derived proof value, and the proof's `verificationMethod` is never dereferenced. Consequence, stronger than the translator's note: read literally, an honest derived proof is rejected (the base signature was not made by the proof-scoped key), and a forger who signs everything with a fresh key of their own would be accepted, since no issuer key takes part. The intended reading is clear from the security argument in 3.6.5 and from the implementation. Fixed in Data Integrity 1.1 ED (VerifyDerived-SIC step 1 retrieves `publicKeyBytes` from `proof.verificationMethod`, and `publicKeyProofScoped` is used only for the statement signatures). KNOWN (fixed); no issue found.
- Lean: `verifyDerivedProof_ignores_retrieval` is proved by `rfl`: it records that the translated function never reads the retrieval parameter. It expresses the literal text but says nothing about the consequence found here (honest rejected, forgery accepted).
- Prior knowledge: searched issues of w3c/vc-di-ecdsa and w3c/vc-data-integrity for "proof-scoped", "baseSignature", "verification method retrieve": nothing on this; editor's draft 12b2be0.
- Minimal input: `cases/nvcx5_8_sd.mjs` (honest derived proof, the same with a switched verification method, and a forged proof signed only by an attacker key with the claim changed).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| literal 3.6.7 (my re-implementation on the library's primitives) | script | `literal 3.6.7 on forged proof (signed only by attacker key): true` and `literal 3.6.7 (proof-scoped key only) on honest derived proof: false` |
| @digitalbazaar/ecdsa-sd-2023-cryptosuite | 3.4.1 | `NVCX-8 forged derived proof (attacker key, name=Mallory)   -> verified = false \| Invalid signature.` |
| same | 3.4.1 | `NVCX-8 honest proof, verificationMethod switched to issuer B -> verified = false \| Invalid signature.` |

  The library checks the base signature with the key of the verification method (`verifier.verify({data: toVerify, signature: baseSignature})` in `lib/verify.js`) and the statements with the proof-scoped key. The "literal" row is computed by my own code that follows the text, so it shows what the text would do, not what a product does. Output: `outputs/NVCX-8.ecdsa-sd-2023-digitalbazaar.txt`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation). Affects implementers of ecdsa-sd-2023 who follow the 1.0 text.

### NVCX-9: a list generated at the minimum size fails Validate when statusSize is 2 or more

- Source observation: `vc-extras` Obs 1.
- Spec text: "The uncompressed bitstring MUST be at least 16KB in size." (section 2.2) and "If the length of the revocation bitstring divided by statusSize is less than minimumNumberOfEntries, raise a STATUS_LIST_LENGTH_ERROR." (section 3.2 step 9; file `vc-bitstring-status-list.txt`; https://www.w3.org/TR/2025/REC-vc-bitstring-status-list-20250515/#validate-algorithm). Recommendation; normative.
- Review: With step 2 `minimumNumberOfEntries` = 131,072. A list of exactly 16 KB (131,072 bits, valid by 2.2 and 3.3 step 1) holds 65,536 entries for `statusSize` 2, so Validate raises STATUS_LIST_LENGTH_ERROR on a data-model-conformant list; the generation algorithm does not say to make the list `statusSize` times longer. The spec elsewhere says "The default status list size is 131,072 entries, equivalent to 16 KB of single bit values", which suggests that the unit is entries, but the MUST in 2.2 is in bytes. Two normative requirements conflict on a concrete input. CONFIRMED-NORMATIVE. Also "size" in step 10 is never defined (the entry property is `statusSize`).
- Lean: `minimum_list_rejected_for_size2` (list made by `bitstringGeneration` at 131072 bits, size 2, is rejected by `validateCore`): faithful, with the explicit hypothesis that the issued credentials fit in 131072 bits.
- Prior knowledge: w3c/vc-bitstring-status-list#14 (relax minimum length, closed), #87 (validation should check size, closed), #208 (maximum entries, open): none treats this conflict. Editor's draft (804d044, 2026-11-11) still has both texts (`index.html` lines for "minimum size of 16KB" and "divided by statusSize").
- Minimal input: `cases/nvcx_bsl_size.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @4sure-tech/vc-bitstring-status-lists | 0.1.0 | `implementation decode: accepted, getLength() = 65536` (statusSize 2 list from its own 16 KB generator) |
| literal text (arithmetic in the script) | script | `literal 3.2 step 9: 65536 < minimumNumberOfEntries 131072 ? STATUS_LIST_LENGTH_ERROR` |

  The library implements "step 9" with `minimumEntries = floor(131072 / statusSize)`, i.e. it repairs the conflict by scaling the minimum. The other npm libraries found (@digitalbazaar/vc-bitstring-status-list 2.0.1, @interop/vc-bitstring-status-list 3.4.1) have no `statusSize` support, so they could not reach the passage. Output: `outputs/NVCX-9.4sure-bsl.txt`.
- Field evidence: none found.
- Impact class: UNIFORM-REPAIR (the only implementation with `statusSize`). Affects implementers of multi-bit statuses (the `message` purpose).

### NVCX-10: the range test looks only at the first bit of a multi-bit entry

- Source observation: `vc-extras` Obs 2.
- Spec text: "If the credentialIndex multiplied by the size is a value outside of the range of the bitstring, a RANGE_ERROR MUST be raised." (section 3.2 step 10; file `vc-bitstring-status-list.txt`). Recommendation.
- Review: "the value in the bitstring at the position indicated by the credentialIndex multiplied by the size" can be read as a position (first bit) or as the whole entry. With the first-bit reading, index 43,690 at `statusSize` 3 in a 131,072-bit list passes (first bit 131,070) while its last bit 131,072 does not exist; the stated purpose of the check (index out of range) favours the whole-entry reading. A reader can take either; the intended reading is clear enough. CONFIRMED-NARROW.
- Lean: `literalRangeOk` and the example in `StatusListChecks`: faithful to the first-bit reading; the choice of `validateCore` (whole entry) is the translator's.
- Prior knowledge: no issue found (searched "RANGE_ERROR", "statusSize", "range"); text unchanged in the editor's draft.
- Minimal input: `cases/nvcx_bsl_size.mjs` (second part).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @4sure-tech/vc-bitstring-status-lists | 0.1.0 | `index 43690: first bit 131070 (<131072, passes literal first-bit test: true), last bit 131072 (exists: false) -> implementation: StatusRangeError: credentialIndex 43690 exceeds buffer bounds` |

  Output: `outputs/NVCX-10.4sure-bsl.txt` (same run as NVCX-9).
- Field evidence: none found.
- Impact class: UNIFORM-REPAIR (one implementation).

### NVCX-11: a deactivated DID result breaks the output contract of section 4

- Source observation: `vc-extras` Obs 3.
- Spec text: "If the resolution is unsuccessful, this structure MUST contain an error property describing the error." and "If the resolution is successful, this MUST be a DID document that is capable of being represented" (section 4 DID Resolution, output descriptions; file `did-resolution.txt`; https://www.w3.org/TR/2026/CRD-did-resolution-1.0-20261130/). Status: Candidate Recommendation Draft, 30 November 2026; algorithm and MUST text normative.
- Review: Step 5.2 of the resolve algorithm returns `didDocument: null` and `didDocumentMetadata` with `deactivated` true and no error for a deactivated DID. Under "successful = no error" the output contract demands a DID document; under "successful = document returned" it demands an error and empty metadata. The group discussed it (see below) and keeps deactivation as a non-error. A real contradiction in normative text with a known resolution direction. KNOWN.
- Lean: `deactivated_breaks_contract` (the deactivated result violates the contract under both readings of "successful"; `resolve_contract` shows other outputs conform): faithful.
- Prior knowledge: https://github.com/w3c/did-resolution/issues/353 (open): the group on 2026-12-03 decided not to turn deactivation into an error but agreed in a comment that the statement "If the resolution is successful, this MUST be a DID document" is "conflicting with the DID Resolution algorithm and should be fixed" (the discussion of 3 December is minuted at https://www.w3.org/2026/12/03-did-minutes.html, cited there). Earlier history: #5 (closed). Editor's draft (71af474, 2026-11-30) unchanged.
- Minimal input: none (specification-level contradiction).
- Implementations: NOT-TESTED. did-resolver 6.0.0 only passes through what a method returns (a stub method I wrote returning `didDocument: null` is not a test of the passage); producing a deactivated result needs a method driver with state (ledger or network), which is not available offline.
- Field evidence: the issue above.
- Impact class: NOT-TESTED. Affects implementers of resolvers and consumers that check `didResolutionMetadata.error` only.

### NVCX-12: appending the path extension glues it onto the last segment

- Source observation: `vc-extras` Obs 6.
- Spec text: "Append the pathExtension to the path part of the serviceEndpoint to define the resourcePath." (section 5.3 Default Service Handler, step 2; file `did-resolution.txt`). Candidate Recommendation Draft 30 November 2026; normative.
- Review: With `serviceEndpoint` `https://example.com/files` and path extension `a.png` the literal append gives `https://example.com/filesa.png`; the step 3 prefix test still passes. With service path `/images` and endpoint `https://example.com/img/` the extension keeps its leading `/` and the result has a double slash. The text's single example uses a trailing slash. Observable result on concrete input, no resolving sentence. KNOWN: the same cases are in the working group's issue.
- Lean: `DidChecks` example: literal string append; faithful.
- Prior knowledge: https://github.com/w3c/did-resolution/issues/420 (open, 2026-12-08, from the didwebvh-ts project's issue 216), case 2: `https://provider.example/storagegovernance/issuers.json`, case 10 and 17: `//`; fix PR https://github.com/w3c/did-resolution/pull/421 (open).
- Minimal input: `cases/nvcx_didurl_pathext.mjs` (four services and DID URLs, fetching disabled).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| did-url-dereferencer, mode `literal` | 0.1.0 (commit 64bae9c) | `[literal] endpoint without trailing slash \| did:example:123/a.png -> not-fetched https://example.com/filesa.png` |
| did-url-dereferencer, mode `strict` (default) | same | `[strict] endpoint without trailing slash \| did:example:123/a.png -> failed DEREFERENCING_ERROR_PATH_NORMALIZATION_ERROR` |

  Also `[literal] path /images, endpoint with /   \| did:example:123/images/a.png -> not-fetched https://example.com/img//a.png`. The library (an independent implementation by a third party, built against this draft) follows the text in literal mode and adds an extra check by default. Output: `outputs/NVCX-12.did-url-dereferencer.txt`.
- Field evidence: issue #420 above (the discrepancy came up in implementation work on did:webvh).
- Impact class: FOLLOWS-TEXT. Affects DID controllers who write service endpoints without a trailing slash.

### NVCX-13: the SD-JWT summary says disclosures contain a digest

- Source observation: `vc-extras` Obs 9.
- Spec text: "base64url-encoded JSON arrays containing the digest of the disclosed claim, the claim name, and the claim value." (section 1.1.2.2 SD-JWT Format and Requirements; file `vc-jose-cose.txt`; https://www.w3.org/TR/2026/REC-vc-jose-cose-20261013/). Recommendation of 13 October 2026 as saved; section 1.1 says everything not marked non-normative is normative, but this bullet is a descriptive summary with no keyword, and the next sentence ("Each disclosable claim is combined with a salt value before hashing") and the SD-JWT reference carry the actual rules.
- Review: In SD-JWT a disclosure is `[salt, name, value]`; the digest is computed over the disclosure and appears in the `_sd` array. The specification's own Example 4 shows `["JtQRnmil_kopQmuPq94Vfg", "type", "ExampleBachelorDegree"]` with a separately listed "SHA-256 Hash". A wrong description in an introductory summary with the right reference: CONFIRMED-NARROW.
- Lean: `decodeDisclosure` reads the first element without interpreting it: a modelling choice, no defect theorem.
- Prior knowledge: searched w3c/vc-jose-cose issues for "disclosure", "salt" (#296, #264 on examples, closed): not about this sentence; editor's draft (169b78d, 2026-10-09) still has it (`index.html` line 335).
- Minimal input: `cases/nvcx_sdjwt_disclosure.mjs` (Example 4's first disclosure).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @sd-jwt/core | 0.25.1 | `library: salt = JtQRnmil_kopQmuPq94Vfg \| key = type \| value = "ExampleBachelorDegree"` |

  The library digest equals the value printed in the specification (`library digest        : rhMUp99l11L_m5aclao8ee-vnOQqWCtrVvRJmhFHC-0`). Output: `outputs/NVCX-13.sd-jwt-core.txt`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation; nothing to "repair", the library simply follows SD-JWT). Affects readers who build disclosures from the summary.

### NVCX-14: the SD-JWT verification algorithm accepts only credentials

- Source observation: `vc-extras` Obs 23.
- Spec text: "Verifying a Credential or Presentation Secured with SD-JWT" (title of section 5.2) and "inputMediaType: vc+sd-jwt" (the only input type in that algorithm; file `vc-jose-cose.txt`); the algorithm sets "mediaType to vc". Recommendation; normative.
- Review: The sibling algorithm 5.1 handles `vc+jwt or vp+jwt` and sets `mediaType` to `vc` or `vp`; sections 1.1.2 and 3.2.2 define `application/vp+sd-jwt`. As written, 5.2 has no way to verify a presentation. The remedy is obvious (copy 5.1's input/output pair), but the media type for presentations is itself contested in the group (#340, #344). CONFIRMED-NARROW.
- Lean: `JoseChecks` shows a `vp+sd-jwt` input failing: faithful to the text as written.
- Prior knowledge: https://github.com/w3c/vc-jose-cose/issues/340 (open: better SD-JWT signing of presentations), https://github.com/w3c/vc-jose-cose/issues/344 (closed: hold off registering `application/vp+sd-jwt`); nothing on this algorithm. Text unchanged in the editor's draft.
- Minimal input: none.
- Implementations: NOT-TESTED. The SD-JWT libraries on npm (@sd-jwt/sd-jwt-vc 0.25.1) implement the IETF SD-JWT VC profile, not this W3C algorithm, so a test would not reach the passage.
- Field evidence: none.
- Impact class: NOT-TESTED.

### NVCX-15: error types of RANGE_ERROR and MALFORMED_VALUE_ERROR in the status list specification

- Source observation: `vc-extras` Obs 25.
- Spec text: "The type value of the error object MUST be a URL that starts with the value https://www.w3.org/ns/credentials/status-list# and ends with the value in the section listed below." (section 3.5 Processing Errors; file `vc-bitstring-status-list.txt`). Recommendation.
- Review: The algorithms raise RANGE_ERROR and MALFORMED_VALUE_ERROR, which are not among the three errors listed in 3.5. But the saved HTML links both names to the Verifiable Credentials Data Model 2.0 (`https://www.w3.org/TR/vc-data-model-2.0/#RANGE_ERROR` and `#MALFORMED_VALUE_ERROR`), and that Recommendation defines them with type URLs `https://www.w3.org/TR/vc-data-model#RANGE_ERROR` and `https://www.w3.org/TR/vc-data-model#MALFORMED_VALUE_ERROR` (checked in the live text of VCDM 2.0, section on Problem Details). The 3.5 rule governs the errors the document defines. The type URLs are therefore defined, by reference. Remaining wrinkle: one could ask whether the status-list prefix should apply to them too, but the text does not say so. REFUTED (weaker verdict chosen).
- Lean: `ErrorCode` keeps both, flagged `listedIn35 = false`; no theorem claims undefined URLs.
- Prior knowledge: none needed; editor's draft (804d044) links the same names to `VC-DATA-MODEL-2.0#RANGE_ERROR`.
- Minimal input: none.
- Implementations: NOT-TESTED (refuted; no Part B).
- Field evidence: none.
- Impact class: NOT-TESTED.

### NVCX-16: base 45 through the Controlled Identifiers algorithm does not give the spec's own QR text

- Source observation: `vc-schema-barcodes` Obs 13.
- Spec text: "Let base45Value be the result of the Base Encoding algorithm, passing cborldDocument as bytes, the integer 45 as targetBase, and 0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./: as the baseAlphabet." (VC Barcodes 1.0, section 3.1.1, step 4; file `vc-barcodes-1.0.txt`; 3.1.2 step 3 is the decoding counterpart; https://www.w3.org/TR/2026/WD-vc-barcodes-1.0-20261130/). Status: Working Draft 30 November 2026; algorithms are normative.
- Review: The link goes to CID Base Encode (a big-integer radix conversion). Base 45 in Multibase (prefix `R`) is RFC 9285 (chunked: two bytes to three characters). The two differ for almost all inputs. Example 20 (an encoded EAD) is RFC 9285: decoding it with RFC 9285 gives 123 bytes beginning with the CBOR tag `d9cb1d` (CBOR-LD) and re-encodes to the same text; the CID algorithm gives 128 different bytes. The normative algorithm contradicts the normative-by-use test vector. CONFIRMED-NORMATIVE.
- Lean: `cid_base45_mismatch` (the CID encoding of the example bytes is not the example text, and the CID decoding of the text is not the example bytes) against `ead_qr_encodes` (RFC 9285 reproduces it): faithful, `decide` checks on real data.
- Prior knowledge: searched issues of w3c/vc-barcodes (base45, Base Encoding, 9285) and w3c/cid: none for base 45. The base64url form of the same problem is open as w3c/cid#158 (NVCX-6). The editor's draft of VC Barcodes (253960c, 2026-11-30) still links to `CID#base-encode`.
- Minimal input: `cases/vcb_example20.txt` (Example 20, taken from the saved HTML), `cases/nvcx16_base45.mjs`, `cases/nvcx16_base45.py`, `cases/cid_base.cjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| base45 (npm) | 2.0.1 | `RFC 9285 decode (npm base45 2.0.1): bytes = 123 \| first bytes d9cb1d821864 (d9cb1d = CBOR tag 0xcb1d, the CBOR-LD tag)` |
| base45 (PyPI) | 0.4.5 | `python base45 0.4.5 decode: bytes = 123 \| first bytes d9cb1d821864` |
| CID 3.2 code (Example 19) | verbatim | `CID 3.2 decode (Example 19 code)  : bytes = 128 \| first bytes 000318d25d71` |

  Python then parses the 123 bytes as CBOR (`CBOR parses; tag 0xcb1d`). Outputs: `outputs/NVCX-16.node-base45.txt`, `outputs/NVCX-16.python-base45.txt`.
- Field evidence: none found beyond the spec's example.
- Impact class: UNIFORM-REPAIR (both libraries use RFC 9285 and reproduce the example). Affects implementers of VC barcodes reading the algorithm text.

### NVCX-17: the proof configuration replacement names the wrong step

- Source observation: `vc-schema-barcodes` Obs 14.
- Spec text: "The proof configuration algorithm is what is defined in the Proof Configuration (ecdsa-rdfc-2019) section of the Data Integrity ECDSA Cryptosuites v1.0 with step 4 replaced with the following" (VC Barcodes 1.0, section 3.2.3.5 Proof Configuration (ecdsa-xi-2023); file `vc-barcodes-1.0.txt`). Working Draft; normative.
- Review: In the ECDSA Recommendation step 4 is "Set proofConfig.@context to unsecuredDocument.@context"; the check on type and cryptosuite is step 2. The replacement text is that check, so the evident intent is to replace step 2. Taken literally the context step disappears and step 2 still rejects `ecdsa-xi-2023`, so Add Proof can never succeed. A clearly intended reading; wrong step number only. Also, the referenced ECDSA sections no longer exist in the ECDSA 1.1 editor's draft (rewritten to use common algorithms), so the reference will need rework. CONFIRMED-NARROW.
- Lean: `proofConfigXiLiteral_rejects_xi` and `addProofXi_literal_fails` (the literal reading always fails) against the repaired `proofConfigXi`: faithful.
- Prior knowledge: searched issues of w3c/vc-barcodes ("proof configuration", "xi-2023", "INVALID_PROOF_CONFIGURATION"): only questionnaires and general issues (#45, #47: why ecdsa only, is "xi" general). Editor's draft (253960c) unchanged.
- Minimal input: `cases/nvcx_xi.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @digitalbazaar/ecdsa-xi-2023-cryptosuite with data-integrity and jsonld-signatures | 1.2.0, 2.5.0, 11.6.0 | `NVCX-17 Add Proof with ecdsa-xi-2023 succeeded; proof.type = DataIntegrityProof \| cryptosuite = ecdsa-xi-2023` |

  The library has no check of this kind; sign and verify round-trip, and the wrong optical data fails (`verify, wrong optical data                                   -> verified = false \| Invalid signature.`). Output: `outputs/NVCX-17.ecdsa-xi-2023-digitalbazaar.txt`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation). Affects implementers of ecdsa-xi-2023 who follow the text.

### NVCX-18: the replacement check uses "and", so a wrong type passes

- Source observation: `vc-schema-barcodes` Obs 15.
- Spec text: "If options.type is not set to DataIntegrityProof and proofConfig.cryptosuite is not set to ecdsa-xi-2023, an INVALID_PROOF_CONFIGURATION error MUST be raised." (VC Barcodes 1.0, section 3.2.3.5; file `vc-barcodes-1.0.txt`). Working Draft; MUST.
- Review: With "and" the error is raised only if both are wrong; type `SomethingElse` with cryptosuite `ecdsa-xi-2023` passes. The base ECDSA text uses "and/or" here; the reused Transformation step 1 of ecdsa-rdfc-2019 also says "and", which (by the same literal reading) lets an `ecdsa-xi-2023` options object through that step. A strictness slip with a clear intended reading (either one wrong), reachable only by malformed input. CONFIRMED-NARROW.
- Lean: `replaced_step_and_weak` (type wrong, cryptosuite right: not rejected by the literal check): faithful.
- Prior knowledge: none found (same searches as NVCX-17).
- Minimal input: `cases/nvcx_xi.mjs` (proof with `type` changed).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| @digitalbazaar/ecdsa-xi-2023-cryptosuite with data-integrity and jsonld-signatures | 1.2.0, 2.5.0, 11.6.0 | `NVCX-18 proof.type changed, cryptosuite still ecdsa-xi-2023 -> verified = false \| Did not verify any proofs; insufficient proofs matched the acceptable suite(s) and required purpose(s).` |

  The wrong type is rejected, but by the proof-matching code of the Data Integrity library, not by a proof-configuration check. Output: `outputs/NVCX-18.ecdsa-xi-2023-digitalbazaar.txt`.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation, stricter than the literal text).

### NVCX-19: the witness list generator starts writing at a negative offset

- Source observation: `vc-schema-barcodes` Obs 24.
- Spec text: "Write w into data at bit offset (i − 1) × b, most-significant-bit first." with the loop "For each integer i from 0 to N-1, inclusive:" (VC Forgery Defense 1.0, section 5.1 Generate Witness List, step 4; file `vc-forgery-defense-1.0.txt`; https://www.w3.org/TR/2026/WD-vc-forgery-defense-1.0-20260825/). Working Draft 25 August 2026; normative.
- Review: Section 4.1 and 5.3 put witness index i (1-based) at bits (i − 1) × b through i × b − 1, and 5.3 rejects i < 1. The generator's first iteration writes at −b and the last slot is never written. Whatever reading is chosen (loop from 1, or offset i × b), a list from the literal text does not verify with 5.3. The correction is obvious but the text is a normative algorithm that does not produce what the verifier expects. KNOWN: an open pull request fixes it, with the comment that it is a normative off-by-one.
- Lean: `generateLiteral_fails` (generation fails for any non-empty input and b > 0) and `verify_generate` (the corrected generator verifies): faithful.
- Prior knowledge: https://github.com/w3c/vc-forgery-defense/pull/9 "Use zero-based bit offsets when generating the Witness List" (open since 2026-11-04; proposes offset i × b and keeps the one-based extraction formulas); editor's draft (`c26da8f`, 2026-08-25) unchanged.
- Minimal input: none.
- Implementations: NOT-TESTED. Searched npm (forgery defense, witness list) and GitHub repositories; no implementation found.
- Field evidence: none.
- Impact class: NOT-TESTED.

### NVCX-20: implicit mode reuses a zero-based index as a one-based witness index

- Source observation: `vc-schema-barcodes` Obs 27.
- Spec text: "reuses the status list index as the witness index" (VC Forgery Defense 1.0, section 6.1 Implicit Mode; file `vc-forgery-defense-1.0.txt`; also the definition of implicit mode in section 2). Working Draft; normative.
- Review: Bitstring Status List indices start at 0 (its section 7.1 example says "the first index will be 0"); witness indices are positive ("MUST be greater than 0", 5.3 step 6 `i < 1` is an error). Read literally, the credential at status index 0 cannot be verified in implicit mode and the last witness slot is unused. The section also says the status index "corresponds 1:1 to a position in the witness list", which allows an issuer to shift by one or to skip index 0, so a workable reading exists but is not stated. CONFIRMED-NARROW.
- Lean: `implicit_index_zero` (implicit verification of index 0 returns `indexOutOfRange`): faithful to the literal reading.
- Prior knowledge: searched issues and pull requests of w3c/vc-forgery-defense (#6, #7, PR #9, #10, #11): none on this; PR #9 explicitly keeps one-based extraction. Text unchanged in the editor's draft.
- Minimal input: none.
- Implementations: NOT-TESTED (no implementation found).
- Field evidence: none.
- Impact class: NOT-TESTED.

## Tools and versions

- Node.js v20.19.2, npm 9.2.0; Python 3.12.12; `gh` (read-only searches of public issues, pull requests and repository files); `curl` for editor's drafts.
- npm packages in `$DATA/newdefects/new-vc/node`: jsonld-signatures 11.6.0, @digitalbazaar/data-integrity 2.5.0, @digitalbazaar/ecdsa-rdfc-2019-cryptosuite 1.3.0, @digitalbazaar/ecdsa-sd-2023-cryptosuite 3.4.1, @digitalbazaar/ecdsa-xi-2023-cryptosuite 1.2.0, @digitalbazaar/ecdsa-multikey 1.8.0, @digitalbazaar/bls12-381-multikey 2.2.0, @digitalbazaar/vc-bitstring-status-list 2.0.1, @interop/vc-bitstring-status-list 3.4.1, @4sure-tech/vc-bitstring-status-lists 0.1.0, @sd-jwt/core 0.25.1, @sd-jwt/sd-jwt-vc 0.25.1, did-resolver 6.0.0, multiformats 14.0.8, base45 2.0.1, varint 6.0.0, jsonld 9.0.0.
- Python venv `$DATA/newdefects/new-vc/venv`: base45 0.4.5, cbor2 6.3.0.
- did-url-dereferencer (GoPlausible, github.com/GoPlausible/did-url-dereferencer) at commit 64bae9c, built with TypeScript 6.0.3 into `$DATA/newdefects/new-vc/dl/dud`, run on Node 20 (its stated engine is Node 24; the run worked).
- Editor's drafts read (commits at fetch time): vc-data-integrity 12b2be0 (2026-12-11), vc-di-ecdsa 5643f8b (2026-12-04), cid 8d2398e (2026-08-24), vc-bitstring-status-list 804d044 (2026-11-11), did-resolution 71af474 (2026-11-30), vc-jose-cose 169b78d (2026-10-09), vc-barcodes 253960c (2026-11-30), vc-forgery-defense c26da8f (2026-08-25).
- Exact commands are in `semweb_ext/newdefects/new-vc/COMMANDS.md`.

## Not done

- Proof chains (`previousProof`): no open-source implementation found that supports them (jsonld-signatures `ProofChain` is a stub), so NVCX-2 is tested for proof sets only.
- NVCX-3, 11, 14, 15, 19, 20: no implementation reaches the passage (reasons in each entry).
- Only one implementation each for the Data Integrity, ecdsa-sd, status-list-with-statusSize, DID URL dereferencing and SD-JWT cases; a second independent library (for example Rust or Java) was not installed because of the disk limit.
- The "literal" rows in NVCX-8 and NVCX-9 are my own code or arithmetic that follows the text, not a product.
- The Lean files were read for the cited theorems only; nothing was compiled.
- Searches of issue trackers were done with GitHub's search for the terms given in each entry; mailing-list archives were not searched.
