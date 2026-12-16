# Verifiable Credential Data Integrity 1.0: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| Verifiable Credential Data Integrity 1.0 (main document) | W3C Recommendation, 15 May 2025 | https://www.w3.org/TR/vc-data-integrity/ | semweb-audit-scratch/full/vc-data-integrity/src/vc-data-integrity.html (.txt) |
| Data Integrity EdDSA Cryptosuites v1.0 (secondary) | W3C Recommendation, 15 May 2025 | https://www.w3.org/TR/vc-di-eddsa/ | semweb-audit-scratch/full/vc-data-integrity/src/vc-di-eddsa.html (.txt) |
| Data Integrity ECDSA Cryptosuites v1.0 (secondary) | W3C Recommendation, 15 May 2025 | https://www.w3.org/TR/vc-di-ecdsa/ | semweb-audit-scratch/full/vc-data-integrity/src/vc-di-ecdsa.html (.txt) |
| Controlled Identifiers v1.0 (definitions the main document refers to) | W3C Recommendation, 15 May 2025 | https://www.w3.org/TR/cid-1.0/ | semweb-audit-scratch/full/vc-data-integrity/src/cid-1.0.html (.txt) |

All four are Recommendations (none is a draft or a Community Group report).  The errata page
linked from the main document is filled in by a script and was empty when saved
(src/errata.html); no errata were taken into account.  The text versions were made with
`lynx -dump`.

Copied definitions: the date-time parser `DateTime` / `parseDateTime` in `Basic.lean` is
copied from `Owl2Verify/SemWeb/Full/VerifiableCredentials/Basic.lean` (with a day-of-month
check added); nothing is imported from other `Owl2Verify/SemWeb/Full/` modules.

## Summary

153 items: 108 full, 21 simplified, 17 parameter, 0 omitted, 7 informative.  The main document (Data Integrity 1.0) is covered completely; nothing is marked "not reached" (in the secondary documents only informative sections and some test vectors are omitted).

Lines of Lean: 5,144 in 21 files (the root file and 20 parts).  Theorems: 111 (checks against examples and test vectors are stated as theorems; there are no `example` blocks).

The three most important limits:

1. JSON-LD processing (expansion, compaction, conversion to RDF), RDF Dataset Canonicalization,
   JCS, SHA-2, HMAC, Ed25519 and ECDSA are parameters.  The test vectors are therefore checked
   with environments that answer these functions from the examples' own tables: what is checked
   is the algorithm steps around them (option checks, order of hashing, Multibase and Multikey
   encodings, CBOR, JSON pointer selection, index bookkeeping), not the cryptography.
2. JSON values are a simplified model (integers only, objects as association lists, equality up
   to a nesting depth of 64); URL parsing, document loading and dereferencing are parameters.
3. The round-trip theorems (a proof created by `eddsa-rdfc-2022` / `eddsa-jcs-2022` verifies)
   assume that base58-btc decoding inverts encoding and that signatures made with a key verify
   under the retrieved public key; neither is proved.  Security properties (unforgeability,
   unlinkability) are out of scope.

## Coverage table

Status: full = translated as written; simplified = translated with a stated simplification;
parameter = delegated to a parameter with the properties the text assumes; omitted = not
translated (reason given).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| DI 1.1-1.2 | How it works, design goals | (none) | informative | informative |
| DI 1.3 | conforming secured document (byte sequence that is a JSON document with a conforming proof) | `ConformingSecuredDocument`, `docReqs` | parameter | the conversion of the byte sequence to a JSON document is the explicit argument `parse`; every requirement of 2.1, 2.2, 2.3, 2.4 and 3.1 is checked on the result (`docReqs`) |
| DI 1.3 | conforming cryptographic suite specification | `CryptosuiteSpecification.Conforming` | simplified | only the checkable items |
| DI 1.3 | conforming processor: "MUST produce errors when non-conforming documents are consumed" | `consumeConforming`, `consumeConforming_rejects`, `docReqs`, `verifyProof` | full | `consumeConforming` produces an error (`none`) for every byte sequence whose JSON document violates a requirement (theorem `consumeConforming_rejects`); otherwise it runs the consumer side of 4.1 |
| DI 1.4 | terminology (data integrity proof, verification method, controller, ...) | `CidEnv`, `DiEnv` | parameter | terms used, defined by CID |
| DI 2.1 | proof property: "MUST be used"; "single object, or an unordered set of objects" | `DocReq.noProof`, `ProofReq.notObject`, `proofsOf` | full | |
| DI 2.1 | id: optional, MUST be a URL | `ProofReq.idNotUrl` | parameter | URL syntax is `DiEnv.mapsToUrl` / `CidEnv.isUrl` |
| DI 2.1 | type: MUST be specified, string that maps to a URL | `ProofReq.typeMissing`, `ProofReq.typeNotUrlString` | parameter | "maps to a URL" via JSON-LD is a parameter |
| DI 2.1 | proofPurpose: MUST be specified, string that maps to a URL | `ProofReq.proofPurposeMissing`, `proofPurposeNotUrlString` | parameter | |
| DI 2.1 | verificationMethod: if included, string that maps to a URL | `ProofReq.verificationMethodNotUrlString` | parameter | |
| DI 2.1 | cryptosuite: MUST be specified for DataIntegrityProof; MUST be a string | `ProofReq.cryptosuiteMissing`, `cryptosuiteNotString` | full | |
| DI 2.1 | created: dateTimeStamp | `ProofReq.createdInvalid`, `isDateTimeStamp` | full | |
| DI 2.1 | expires: dateTimeStamp | `ProofReq.expiresInvalid` | full | |
| DI 2.1 | domain: string or unordered set of strings | `ProofReq.domainInvalid` | full | |
| DI 2.1 | challenge: string; SHOULD be included if domain is given | `ProofReq.challengeNotString`, `ProofWarn.challengeMissingWithDomain` | full | |
| DI 2.1 | proofValue: Multibase header and encoding of 2.4 of CID | `ProofReq.proofValueNotMultibase`, `isMultibase` | full | |
| DI 2.1 | previousProof: string or unordered list of strings; each identifies another proof | `ProofReq.previousProofInvalid`, `DocReq.previousProofDangling` | full | |
| DI 2.1 | nonce: optional string | `ProofReq.nonceNotString` | full | |
| DI 2.1 | proof value object shape ("If present, its value MUST be either a single object...") | `DocReq.proofValueShape` | full | |
| DI 2.1.1 | proof sets | `isProofSet`, `proofsOf` | full | |
| DI 2.1.2 | proof chains (previousProof references) | `isProofChain`, `previousProofsResolve` | full | |
| DI 2.1.3 | proof graphs: each proof in its own named graph, separate from the default graph | `DocumentGraphs`, `documentGraphs`, `proofGraphType`, `documentGraphs_one_per_proof` | parameter | one graph per proof, each a single proof, and the data graph without `proof`; that a JSON-LD processor turns them into named graphs of type ProofGraph is the JSON-LD to RDF parameter (`ToRdf`) |
| DI 2.2 | proof purposes: authentication, assertionMethod, keyAgreement, capabilityDelegation, capabilityInvocation | `ProofPurpose`, `proofPurposes_are_relationships` | full | |
| DI 2.2 | "the proof purpose ... MUST match a verification relationship" (checked in verification) | `controllerMatches`, `CidEnv.dereference` | parameter | |
| DI 2.3 | digestMultibase: single string or list of strings, Multibase-encoded Multihash | `digestMultibaseOk`, `badDigests`, `isMultibaseMultihash` | full | |
| DI 2.3 | digest checking of a retrieved resource | `ex8_digest` (Examples) | parameter | retrieval and hashing are parameters |
| DI 2.4 | context URLs and SHA2-256 digests MUST be treated as already retrieved | `diContexts`, `LoaderRespectsTable` | parameter | document loader is a parameter |
| DI 2.4 | security vocabulary media types and digests | `securityVocabulary` | full | |
| DI 2.4 | security terms are of the form https://w3id.org/security#TERM | `diTermUrl` | full | |
| DI 2.4.1 | validating contexts: applications MUST use 4.6 or equivalent | `contextValidation`, `consume` | full | |
| DI 2.4.2 | context injection when @context is absent | `diInjectContext` | full | |
| DI 2.4.2 | no extensions without @context | `noExtensionWithoutContext`, `DocReq.extensionWithoutContext` | simplified | "extension" = member outside the base context terms |
| DI 2.4.3 | data loss detection: MUST throw DATA_LOSS_DETECTION_ERROR when data is dropped | `toRdfLossless` | parameter | JSON-LD to RDF is a parameter |
| DI 2.4.4 | cryptosuiteString datatype (lexical space, value space, mappings) | `cryptosuiteLexical`, `cryptosuiteLexToValue`, `cryptosuiteCanonical`, `cryptosuiteString_roundtrip` | full | |
| DI 2.4.4 | multibase datatype (defined in CID 4.3.1) | `multibaseLexical`, `multibaseLexToValue` | full | |
| DI 2.5 | relationship to Linked Data | (none) | informative | informative |
| DI 2.6 | relationship to VCs: validity period and controller checks | `proofValidAt`, `controllerMatches` | informative | advice ("it is important to ensure", "implementers are advised") with no MUST or SHOULD; the predicates `proofValidAt` and `controllerMatches` are kept as checks |
| DI 3 | cryptosuite instance struct (createProof, verifyProof) | `CryptosuiteInstance` | full | |
| DI 3 | cryptosuite verification result (verified, verifiedDocument, mediaType) | `CsVerificationResult` | full | |
| DI 3 | requirements on a cryptosuite specification (identifier, algorithms, protected context, ...) | `CryptosuiteSpecification`, `contextProtected` | simplified | prose requirements on documents, partly as fields |
| DI 3.1 | DataIntegrityProof: type, cryptosuite string, proofValue MUST be used | `isDataIntegrityProofShape`, `ProofReq.cryptosuiteUnknown`, `ProofReq.proofValueMissing` | full | |
| DI 4.1 | processing model, producer side | `secureWith` | full | |
| DI 4.1 | processing model, consumer side (transform, validate contexts, verify) | `consume` | parameter | the steps are translated (`consume`); "JSON Schema or an equivalent mechanism" (step 2) is the explicit argument `schemaOk`, and parsing is `parse` |
| DI 4.2 | Add Proof steps 1-9 | `addProofSteps1to6`, `addProof` | full | |
| DI 4.3 | Add Proof Set/Chain steps 1-8 | `addProofSetChain`, `matchPreviousProofs` | full | |
| DI 4.4 | Verify Proof steps 1-10, error results | `verifyProof`, `verifyProofSteps4to8`, `raiseError` | full | parsing of bytes is a parameter |
| DI 4.5 | Verify Proof Sets and Chains steps 1-8 | `verifyProofSetsChains`, `combineStep`, `verifyProofSetsChains_status_true` | full | literal; see Observations 1 and 2 |
| DI 4.6 | Context Validation steps 1-5 | `contextValidation`, `ContextEnv` | full | JSON-LD compaction is a parameter |
| DI 4.7 | processing errors, ProblemDetails, type URL prefix | `DiError`, `DiError.toProblem`, `toProblem_typeOk_proofGen` | full | |
| DI 5, 6, 7 | security, privacy, accessibility considerations | (none) | informative | informative advice |
| DI A | understanding proof sets and chains (examples) | `ex6_set_ex7_chain`, `appendixA_removal` | full | checked against Examples 6 and 7 |
| CID 2.1 | controlled identifier document: id required, URL | `CidReq.idMissing`, `CidReq.idNotUrl` | parameter | URL syntax is a parameter |
| CID 2.1.1 | authoritative document (base identifier = canonical URL) | `isAuthoritative` | full | |
| CID 2.1.2 | controller: string or set of URL strings | `CidReq.controllerInvalid` | full | |
| CID 2.1.3 | alsoKnownAs: set of URIs | `CidReq.alsoKnownAsInvalid` | full | |
| CID 2.1.4 | services: set of maps, id optional URL, unique ids, type, serviceEndpoint | `serviceOk`, `CidReq.serviceNotSetOfMaps` ... `serviceEndpointInvalid` | full | id optional (Observation 13) |
| CID 2.2 | verification method map: id, type, controller, expires, revoked | `VmReq`, `vmReqs`, `isConformingVm` | full | |
| CID 2.2 | verificationMethod: set of maps | `CidReq.vmNotSetOfMaps`, `CidReq.vmInvalid` | full | |
| CID 2.2.1 | at most one verification material property; private key material not in public documents | `VmReq.multipleMaterial`, `CidEnv.privateJwkMembers` | parameter | "at most one" and the private/secret material checks are translated (`VmReq.multipleMaterial`); what a JSON Web Key is (RFC 7517) and which members are private (RFC 7518 registry) are the parameters `CidEnv.isJwk` and `CidEnv.privateJwkMembers` |
| CID 2.2.2 | Multikey: publicKeyMultibase / secretKeyMultibase, header table | `KeyType`, `multikeyEncodePublic`, `multikeyDecodePublic`, `multikeyEncodeSecret`, `multikeyDecodeSecret`, `multikey_prefixes_disjoint` | full | BLS secret row as written (Observation 11) |
| CID 2.2.3 | JsonWebKey: publicKeyJwk / secretKeyJwk | `VmReq.publicJwkInvalid`, `VmReq.secretJwkInvalid`, `CidEnv.isJwk` | parameter | JWK validity is a parameter |
| CID 2.2.4 | referring to verification methods (embedded or by reference, relative URLs) | `associatedWith`, `cidReqs` | full | |
| CID 2.3 | verification relationships: set of maps or URL strings | `CidReq.relationshipInvalid`, `relationshipNames` | full | |
| CID 2.3.1-2.3.5 | authentication, assertionMethod, keyAgreement, capabilityInvocation, capabilityDelegation | `relationshipNames`, `ProofPurpose` | full | |
| CID 2.4 | Multibase headers u and z, encode / decode | `MultibaseHeader`, `multibaseEncode`, `multibaseDecode` | full | radix encoding as written (Observation 8) |
| CID 2.4 | base64url-no-pad as used by the ECDSA-SD vectors (RFC 4648) | `base64urlNoPadEncode`, `base64urlNoPadDecode` | full | |
| CID 2.5 | Multihash: SHA2-256, SHA2-384, SHA3-256, SHA3-384 headers and sizes | `MultihashAlg`, `multihashEncode`, `multihashDecode`, `varintEncode` | full | |
| CID 3.1 | Base Encode | `baseEncode`, `expandedSize` | simplified | exact integer size instead of logarithms (Observation 9) |
| CID 3.2 | Base Decode | `baseDecode` | simplified | step 8 offset read as in the JavaScript (Observation 10) |
| CID 3.3 | Retrieve Verification Method steps 1-12 | `retrieveVerificationMethod` | full | dereferencing is a parameter |
| CID 3.4 | Fragment Resolution | `fragmentResolution`, `findIdMap` | simplified | fragment taken with its "#" (Observation 14) |
| CID 3.5 | processing errors | `CidError`, `CidError.typeUrl` | full | |
| CID 4.1 | vocabulary URLs | `securityTermUrl` | full | |
| CID 4.2 | JSON-LD context URL and digest | `cidContextUrl`, `cidContextDigest` | full | |
| CID 4.2.1 | context injection | `cidInjectContext` | full | |
| CID 4.3.1 | multibase datatype | `multibaseDatatypeIri`, `multibaseLexical`, `multibaseLexToValue` | full | value space as integers (Observation 12) |
| CID 1, 5, 6 | introduction, security and privacy considerations | (none) | informative | informative, or not referred to by the main document |
| EdDSA 2.1.1 | Multikey: z header, 0xed01 prefix, 32-byte key, errors for other headers | `eddsaPublicKeyBytes`, `eddsaSecretKeyBytes`, `ex7_public_key`, `ex7_secret_key` | full | |
| EdDSA 2.2.1 | DataIntegrityProof: type, cryptosuite, 64-byte base58-btc proofValue | `eddsaProofShapeOk` | full | the proof value check is exercised through Verify Proof on Examples 17 and 39 |
| EdDSA 3 | SHA-256, UTF-8, RDFC, JCS, Ed25519 | `EddsaEnv` | parameter | with output lengths 32 and 64 |
| EdDSA 3.1 | Instantiate Cryptosuite | `eddsaInstantiate` | full | |
| EdDSA 3.2.1 | Create Proof (eddsa-rdfc-2022) | `eddsaRdfcCreateProof` | simplified | document passed to proof configuration (Observation 5) |
| EdDSA 3.2.2 | Verify Proof (eddsa-rdfc-2022) | `eddsaRdfcVerifyProof`, `eddsaRdfc_roundtrip` | full | |
| EdDSA 3.2.3 | Transformation (eddsa-rdfc-2022) | `eddsaRdfcTransformation`, `transformCheckLiteral` | full | "and" as written (Observation 6) |
| EdDSA 3.2.4 | Hashing | `eddsaHashing`, `eddsaHashing_len` | full | |
| EdDSA 3.2.5 | Proof Configuration (eddsa-rdfc-2022) | `eddsaRdfcProofConfiguration`, `configChecks` | full | |
| EdDSA 3.2.6 | Proof Serialization | `eddsaProofSerialization` | full | |
| EdDSA 3.2.7 | Proof Verification | `eddsaProofVerification` | simplified | relationship for retrieval = proofPurpose (Observation 18) |
| EdDSA 3.3.1 | Create Proof (eddsa-jcs-2022) | `eddsaJcsCreateProof`, `withDocContext` | full | |
| EdDSA 3.3.2 | Verify Proof (eddsa-jcs-2022) incl. context prefix check | `eddsaJcsVerifyProof`, `jcsContextStep`, `contextStartsWith`, `eddsaJcs_roundtrip` | full | |
| EdDSA 3.3.3 | Transformation (eddsa-jcs-2022) | `eddsaJcsTransformation` | full | error type as written (Observation 6) |
| EdDSA 3.3.4 | Hashing (eddsa-jcs-2022) | `eddsaHashing` | full | |
| EdDSA 3.3.5 | Proof Configuration (eddsa-jcs-2022) | `eddsaJcsProofConfiguration` | full | |
| EdDSA 3.3.6 | Proof Serialization (eddsa-jcs-2022) | `eddsaProofSerialization` | full | |
| EdDSA 3.3.7 | Proof Verification (eddsa-jcs-2022) | `eddsaProofVerification` | simplified | as 3.2.7 |
| EdDSA 4, 5 | security and privacy considerations | `eddsaRdfc_no_selective_disclosure` | informative | informative; one statement of 5.1 checked |
| EdDSA A.1.1.1 | Ed25519VerificationKey2020 | `ed25519VerificationKey2020Ok` | full | |
| EdDSA A.1.2.1 | Ed25519Signature2020 proof | `ed25519Signature2020ProofOk` | full | |
| EdDSA A.2.1.1-A.2.1.7 | Ed25519Signature2020 algorithms | `ed2020CreateProof`, `ed2020VerifyProof`, `ed2020Transformation`, `ed2020ProofConfiguration` | simplified | as the eddsa-rdfc-2022 algorithms with the A.2 differences |
| EdDSA B | test vectors B.1, B.3 | `EddsaVectors`, `create_ex17`, `verify_ex17`, `create_ex39`, `verify_ex39` | full | B.2, B.4, B.5 not checked |
| ECDSA 2.1.1 | Multikey: P-256 / P-384 public and secret keys | `ecdsaPublicKey`, `ecdsaSecretKey`, `example_keys` | full | |
| ECDSA 2.2.1 | DataIntegrityProof: type and three cryptosuites | `ecdsaProofShapeOk` | full | |
| ECDSA 3 | P1363 signatures, deterministic ECDSA, curve-dependent RDFC hash | `EcdsaEnv`, `Curve` | parameter | |
| ECDSA 3.1 | Instantiate Cryptosuite | `ecdsaInstantiate`, `ecdsaInstantiateAll` | simplified | verifyProof bound to 3.2.2 / 3.3.2 (Observation 3) |
| ECDSA 3.2.1 | Create Proof (ecdsa-rdfc-2019) | `ecdsaRdfcCreateProof` | simplified | Observations 5 and 20 |
| ECDSA 3.2.2 | Verify Proof (ecdsa-rdfc-2019) | `ecdsaRdfcVerifyProof` | simplified | proof configuration canonicalized (Observation 4) |
| ECDSA 3.2.3 | Transformation (ecdsa-rdfc-2019) | `ecdsaRdfcTransformation` | full | |
| ECDSA 3.2.4 | Hashing (SHA-256 / SHA-384 by curve) | `ecdsaHashing`, `ecdsaHashing_len`, `EcdsaEnv.hash` | full | |
| ECDSA 3.2.5 | Proof Configuration (ecdsa-rdfc-2019) | `ecdsaRdfcProofConfiguration` | full | |
| ECDSA 3.2.6 | Proof Serialization (64 / 96 bytes) | `ecdsaProofSerialization`, `ecdsaProofSerialization_len` | full | |
| ECDSA 3.2.7 | Proof Verification | `ecdsaProofVerification`, `ecdsaVmKey` | simplified | as EdDSA 3.2.7 |
| ECDSA 3.3.1 | Create Proof (ecdsa-jcs-2019) | `ecdsaJcsCreateProof` | full | |
| ECDSA 3.3.2 | Verify Proof (ecdsa-jcs-2019) | `ecdsaJcsVerifyProof` | full | |
| ECDSA 3.3.3 | Transformation (ecdsa-jcs-2019) | `ecdsaJcsTransformation` | full | |
| ECDSA 3.3.4 | Hashing (ecdsa-jcs-2019) | `ecdsaHashing` | full | |
| ECDSA 3.3.5 | Proof Configuration (ecdsa-jcs-2019) | `ecdsaJcsProofConfiguration` | full | |
| ECDSA 3.3.6 | Proof Serialization (ecdsa-jcs-2019) | `ecdsaProofSerialization` | full | |
| ECDSA 3.3.7 | Proof Verification (ecdsa-jcs-2019) | `ecdsaProofVerification` | simplified | as 3.2.7 |
| ECDSA 3.4.1 | labelReplacementCanonicalizeNQuads | `labelReplacementCanonicalizeNQuads` | simplified | step 3 read as relabel, deduplicate, sort (Observation 27) |
| ECDSA 3.4.2 | labelReplacementCanonicalizeJsonLd | `labelReplacementCanonicalizeJsonLd` | full | |
| ECDSA 3.4.3 | createLabelMapFunction | `createLabelMapFunction` | full | |
| ECDSA 3.4.4 | createHmacIdLabelMapFunction | `createHmacIdLabelMapFunction` | full | HMAC is a parameter |
| ECDSA 3.4.5 | skolemizeNQuads | `skolemizeNQuads` | full | |
| ECDSA 3.4.6 | deskolemizeNQuads | `deskolemizeNQuads`, `deskolemizeChars` | full | |
| ECDSA 3.4.7 | skolemizeExpandedJsonLd | `skolemizeExpandedJsonLd`, `skolemizeExpanded` | full | |
| ECDSA 3.4.8 | skolemizeCompactJsonLd | `skolemizeCompactJsonLd` | simplified | URN scheme without the trailing colon (Observation 23) |
| ECDSA 3.4.9 | toDeskolemizedNQuads | `toDeskolemizedNQuads` | full | |
| ECDSA 3.4.10 | jsonPointerToPaths | `jsonPointerToPaths`, `pointer_paths` | full | |
| ECDSA 3.4.11 | createInitialSelection | `createInitialSelection` | full | |
| ECDSA 3.4.12 | selectPaths | `selectPaths`, `getAt`, `setAt`, `objMerge`, `densify` | full | the algorithm with its mutable selection document as a functional update (the updated selection is returned); sparse arrays carry an `@undefined` marker that `densify` removes (3.4.13 step 6) |
| ECDSA 3.4.13 | selectJsonLd | `selectJsonLd`, `densify`, `select_ex85` | full | |
| ECDSA 3.4.14 | relabelBlankNodes | `relabelBlankNodes`, `relabel_ex76` | full | |
| ECDSA 3.4.15 | selectCanonicalNQuads | `selectCanonicalNQuads` | full | |
| ECDSA 3.4.16 | canonicalizeAndGroup | `canonicalizeAndGroup`, `groupOf` | full | |
| ECDSA 3.4.17 | hashMandatoryNQuads | `hashMandatoryNQuads` | full | |
| ECDSA 3.5.1 | serializeSignData | `serializeSignData` | full | |
| ECDSA 3.5.2 | serializeBaseProofValue (CBOR, header d95d00) | `serializeBaseProofValueCid`, `serializeBaseProofValue`, `Cbor.encode`, `serialize_ex82` | full | step 4 as written is the CID 3.1 Multibase encoding (`serializeBaseProofValueCid`); the test vectors use the RFC 4648 encoding (`serializeBaseProofValue`, checked by `serialize_ex82`; Observation 8) |
| ECDSA 3.5.3 | parseBaseProofValue | `parseBaseProofValue`, `Cbor.decode`, `parse_ex82` | full | |
| ECDSA 3.5.4 | createDisclosureData | `createDisclosureData`, `mandatoryIndexesOf`, `filterSignatures` | full | |
| ECDSA 3.5.5 | compressLabelMap | `compressLabelMap` | full | |
| ECDSA 3.5.6 | decompressLabelMap | `decompressLabelMap`, `label_map_roundtrip` | full | |
| ECDSA 3.5.7 | serializeDerivedProofValue (header d95d01) | `serializeDerivedProofValueCid`, `serializeDerivedProofValue`, `serialize_ex90` | full | step 4 as written is the CID 3.1 Multibase encoding (`serializeDerivedProofValueCid`); the test vectors use the RFC 4648 encoding (`serializeDerivedProofValue`, checked by `serialize_ex90`; Observation 8) |
| ECDSA 3.5.8 | parseDerivedProofValue | `parseDerivedProofValue`, `parse_ex90_literal`, `parse_ex90_35` | full | key length 36 as written, parameter (Observation 7) |
| ECDSA 3.5.9 | createVerifyData | `createVerifyData` | simplified | proof options get the document context (Observation 21) |
| ECDSA 3.6.1 | Create Base Proof | `createBaseProof` | simplified | no second encoding (Observation 26) |
| ECDSA 3.6.2 | Base Proof Transformation | `baseProofTransformation` | full | HMAC key is a parameter |
| ECDSA 3.6.3 | Base Proof Hashing | `baseProofHashing` | simplified | no second canonicalization (Observation 22) |
| ECDSA 3.6.4 | Base Proof Configuration | `baseProofConfiguration` | full | |
| ECDSA 3.6.5 | Base Proof Serialization | `baseProofSerialization` | full | proof-scoped key pair is a parameter |
| ECDSA 3.6.6 | Add Derived Proof | `addDerivedProof` | full | |
| ECDSA 3.6.7 | Verify Derived Proof | `verifyDerivedProof`, `verifyDerivedProof_ignores_retrieval` | simplified | takes the secured document (Observation 25); literal key use (Observation 24) |
| ECDSA 4, 5 | security and privacy considerations | (none) | informative | informative |
| ECDSA A | test vectors A.1, A.3 (keys and sizes), A.7 | `EcdsaVectors`, `create_ex15`, `verify_ex15`, `EcdsaSdVectors` | full | A.2, A.4 to A.6, A.8 not checked; P-384 signature encoding (Example 36) not checked |

## Validation

* Data Integrity Examples 1 to 14 and Appendix A (`Examples.lean`): the signed examples satisfy
  every requirement of sections 2.1, 2.3, 2.4 and 3.1 (`ex2_conforms` ... `ex7_conforms`);
  mutations of Example 2 give exactly the expected violations (`ex2_mutations`); Examples 6 and
  7 are a proof set and a proof chain; the `digestMultibase` of Example 8 decodes to a 34-byte
  SHA2-256 Multihash; context injection, date-time checks and the example keys.
* Controlled Identifiers examples (`ExamplesCid.lean`): Examples 20, 21 and 22 conform; Retrieve
  Verification Method finds the embedded, external and relative verification methods and rejects
  a foreign controller.
* Section 4 algorithms (`ExamplesAlg.lean`) with a toy cryptosuite: a three-proof chain built by
  Add Proof Set/Chain, Verify Proof including domain and challenge checks, Verify Proof Sets and
  Chains under both readings of step 3.4, Context Validation.
* EdDSA Appendix B.1 and B.3 (`EddsaVectors*.lean`): the keys of Example 7 decode to 32-byte
  Ed25519 keys; Example 14 is Example 13 followed by Example 10 (and 36 is 35 followed by 32);
  Create Proof on Example 8 with the options of Example 11 (33) gives exactly the proof of
  Example 17 (39), including the base58-btc proof value of Example 16 (38) computed with the CID
  3.1 algorithm; Verify Proof accepts Examples 17 and 39 and returns Example 8; a document
  context that the proof context is not a prefix of fails 3.3.2 step 4.1.
* ECDSA Appendix A.1 and A.3 (`EcdsaVectors*.lean`): P-256 and P-384 key types and sizes
  (Examples 5 and 27), hash data and signature sizes (Examples 12, 13, 34, 35); Create Proof on
  Example 6 gives the proof of Example 15 (with Example 14 as base58-btc value) and Verify Proof
  accepts it.
* How the vectors are checked: canonicalization, SHA-256 and the signature are answered from
  the examples' own tables (canonical forms are passed by short names; that Examples 10, 13, 32,
  35 and ECDSA 11 are the SHA-256 of the canonical forms was checked outside Lean when
  transcribing).  Each check that runs the CID 3.1 / 3.2 base58 algorithm on a 64-byte signature
  needs about 6 GB in the kernel, so they sit in separate files.
* ECDSA Appendix A.7 (`EcdsaSdVectors.lean`): selection of Example 85 from Example 72 with the
  pointers of Examples 73 and 84; relabelling and re-sorting statements of Example 75 gives
  those of Example 76; Examples 86 to 87 (adjusted mandatory indexes) and 88 to 89 (filtered
  signatures); parsing Example 82 gives the components of Example 81 and serializing them gives
  Example 82 back; Example 90 is rejected by 3.5.8 as written and parsed into Example 89 with a
  35-byte key length; serializing Example 89 gives Example 90.
* Proved properties: round trips of both EdDSA suites (`eddsaRdfc_roundtrip`,
  `eddsaJcs_roundtrip`), JSON object lemmas (`JsonLemmas.lean`), Multikey prefixes are varints and
  pairwise disjoint, hash and signature lengths, `status` of 4.5 is always true.

## Stated claims not proved

* CID 2.4 / 3.1-3.2: base-decoding inverts base-encoding (used as a hypothesis of the round-trip
  theorems; only checked on the test vectors).
* RFC 4648 base64url decoding inverts encoding (checked on the test vectors only).
* DI 5 and ECDSA 4.1: unforgeability of the signatures (EUF-CMA), and that a verified proof
  implies the document was signed by the controller; DI 6.1 / ECDSA 5.1 unlinkability claims.
* EdDSA 3.2.4: "proofConfigHash will be exactly 32 bytes", ECDSA 3.2.6 signature sizes: assumed
  as properties of the parameters, not proved of SHA-256 or ECDSA.
* DI 4.5 introduction: "any proof in that subset with a previousProof can only be considered
  verified if the proofs it references are also considered verified" is not proved about 4.5
  (and, by Observation 1, 4.5 as written does not establish it).
* ECDSA 3.4.6: deskolemization reverses skolemization for all inputs (checked on one example).

## Observations

1. DI 4.5 steps 5 to 7: "Set combinedVerificationResult.status to true ..." / "If
   cryptosuiteVerificationResult.verified is false, set combinedVerificationResult.verified to
   false." / "If combinedVerificationResult.status is false, set combinedVerificationResult.document
   to null".  Step 6.1 writes a `verified` item that step 5 never created, and step 7 tests
   `status`, which nothing sets to false; a failed proof therefore leaves `status` true and the
   document of an earlier successful proof in the result.  Choice: translated literally
   (`verifyProofSetsChains`, theorem `verifyProofSetsChains_status_true`, toy example in
   `ExamplesAlg.lean`).  Rating: possible defect in normative text.
2. DI 4.5 steps 3.3 and 3.4: "Let inputDocument be a copy of securedDocument with the proof value
   removed and then set inputDocument.proof to matchingProofs." / "Run steps 4 through 8 of the
   algorithm in section 4.4 Verify Proof on inputDocument".  The proof being verified is never
   put into `inputDocument`; the cryptosuite sees only the previous proofs (none, for a proof
   without `previousProof`).  Choice: the binding is a parameter of `verifyProofSetsChains`;
   `bindLiteral` follows the text, `bindCurrent` adds the current proof; both are exercised.
   Rating: possible defect in normative text.
3. ECDSA 3.1 steps 3.2 and 4.2: "Set cryptosuite.verifyProof to the algorithm in Section 3.2.7
   Proof Verification (ecdsa-rdfc-2019)."  3.2.7 takes hash data, proof bytes and options and
   returns a boolean; Data Integrity 4.4 calls `verifyProof` with a secured document and expects a
   verification result.  EdDSA 3.1 binds 3.2.2 Verify Proof.  Choice: 3.2.2 / 3.3.2 are bound
   (`ecdsaInstantiate`).  Rating: possible defect in normative text.
4. ECDSA 3.2.2 steps 2 and 5: "Let proofConfig be a copy of securedDocument.proof with proofValue
   removed." / "Let hashData be the result of running the algorithm in Section 3.2.4 Hashing ...
   with transformedData and proofConfig".  3.2.4 hashes a canonical proof configuration; the
   object is never canonicalized (EdDSA 3.2.2 step 5 runs Proof Configuration).  Choice: Proof
   Configuration is run before hashing (`ecdsaRdfcVerifyProof`).  Rating: possible defect in
   normative text.
5. EdDSA 3.2.5 / ECDSA 3.2.5 / EdDSA A.2.1.5: "The required inputs to this algorithm are proof
   options (options)" but step 4 says "Set proofConfig.@context to unsecuredDocument.@context";
   Create Proof step 2 passes "options" only.  Choice: the document is passed as well.  Rating:
   narrow (ambiguity).
6. EdDSA 3.2.3 step 1, ECDSA 3.2.3 step 1: "If options.type is not set to the string
   DataIntegrityProof and options.cryptosuite is not set to the string eddsa-rdfc-2022, an error
   MUST be raised" (both conditions needed), while Proof Configuration says "and/or" and ECDSA
   3.3.3 says "or"; EdDSA 3.3.3 step 1 conveys "PROOF_VERIFICATION_ERROR" where the others say
   PROOF_TRANSFORMATION_ERROR.  Choice: each translated as written (`transformCheckLiteral`,
   `ecdsaJcsTransformation`).  Rating: narrow (ambiguity).
7. ECDSA 3.5.8 step 4: "If the result is not an array of the following five elements — a byte
   array of length 64; a byte array of length 36; ...".  The proof-scoped public key is a P-256
   Multikey (3.6.5 step 4: "starting with the bytes 0x80 and 0x24 ... followed by the compressed
   public key bytes"), which is 2 + 33 = 35 bytes; Example 90 has 35.  Read literally, every
   derived proof is rejected.  Choice: the length is a parameter with default 36; theorems
   `parse_ex90_literal` (rejected) and `parse_ex90_35` (accepted).  Rating: possible defect in
   normative text.
8. CID 2.4 / 3.1 and ECDSA 3.5.2 step 4: "Initialize baseProof to a string with the Multibase
   base64url-no-pad-encoding of proofValue as described in the Multibase section of Controlled
   Identifiers v1.0".  CID 3.1 Base Encode is a big-integer radix conversion with leading-zero
   handling; for inputs whose length is not a multiple of 3 it differs from RFC 4648 base64url,
   which the ECDSA-SD test vectors use: the HMAC label `u3Lv2QpF...` of Example 76 decodes to 32
   bytes under RFC 4648 and to 33 bytes under CID 3.2 (theorem `cid_radix_differs`).  Choice: CID literal in `multibaseEncode`, RFC 4648 in the ECDSA-SD
   functions.  Rating: possible defect in normative text (CID).
9. CID 3.1 step 3: "Calculate the final size of baseValue by dividing log(256) by
   log(targetBase) and then multiplying the length of bytes minus the leading zeroes. Add 1 to
   the value of size." while the introduction says "All mathematical operations MUST be performed
   using integer arithmetic".  Choice: exact integer size (`expandedSize`).  Rating: narrow
   (ambiguity).
10. CID 3.2 step 8: "Starting at an offset equal to the number of zeroes in finalBytes plus 1,
   copy all bytes in decodedBytes".  The "plus 1" does not match the JavaScript given with the
   algorithm.  Choice: as the JavaScript (`baseDecode`).  Rating: narrow (ambiguity).
11. CID 2.2.2 Multikey table: "The encoding of an BLS12-381 secret key in the G2 group MUST start
   with the two-byte prefix 0x8030 (the varint expression of 0x130a), followed by the 96-byte
   compressed public key data."  The varint of 0x130a is 0x8a26 (0x8030 is the varint of 0x1800),
   and a secret key row speaks of public key data.  Choice: table as written; theorem
   `bls_secret_prefix_not_varint`.  Rating: possible defect in normative text (CID).
12. CID 4.3.1, the multibase datatype: "The value space: The standard mathematical concept of all
   integer numbers", reached "by base-decoding the value"; decoding to a number loses leading
   zero bytes, which Multibase keeps.  Choice: value space as byte lists.  Rating: narrow.
13. CID 2.1.4: "Each service map MUST contain id, type, and serviceEndpoint properties" and then
   "The id property is OPTIONAL."  Choice: id optional (`serviceOk`).  Rating: narrow
   (ambiguity).
14. CID 3.4 step 3: "Let fullyQualifiedFragment be the value of canonicalDocumentUrl with
   fragmentIdentifier appended to it."  No "#" is inserted; works only if the fragment identifier
   includes it.  Choice: fragment identifiers carry their "#".  Rating: narrow.
15. DI 4.4 step 2 and 2.4.3: "an error MUST be raised and SHOULD convey an error type of
   PARSING_ERROR" and "which SHOULD be DATA_LOSS_DETECTION_ERROR"; neither is in the list of 4.7
   Processing Errors.  Choice: both added to `DiError`.  Rating: narrow.
16. DI 4.3 step 5: "If any element of previousProof list has an id attribute that does not match
   ..." (the elements are strings, not maps).  Choice: read as "is not the id of".  Rating:
   narrow.
17. DI 4.6 step 3: "any subtree in result.validatedDocument contains an @context property" and
   step 4 "remove the document property from result" (the result has `validatedDocument`); no
   error type is given for the errors appended.  Choice: proper subtrees; `validatedDocument`
   removed; error kept as a string.  Rating: narrow.
18. EdDSA 3.2.7 / ECDSA 3.2.7: "retrieving the public key bytes associated with the
   options.verificationMethod value as described in the Controlled Identifiers v1.0
   specification, Section: Retrieve Verification Method" (that algorithm also needs a
   verification relationship, which is not named).  Choice: the proof's `proofPurpose`.  Rating:
   narrow.
19. EdDSA A.2.1.1: "the algorithm in Section 4.1: Add Proof in the Data Integrity
   [VC-DATA-INTEGRITY] specification MUST be executed"; Add Proof is 4.2 (4.1 is the processing
   model).  Choice: 4.2.  Rating: narrow.
20. ECDSA 3.2.1 step 3 and 3.6.1 step 3: "Transformation ... with unsecuredDocument, proofConfig,
   and options passed as parameters" (the algorithm has two inputs).  Choice: proofConfig not
   passed.  Rating: narrow.
21. ECDSA 3.5.9 step 1: "Initialize proofHash to the result of perform RDF Dataset Canonicalization
   [RDF-CANON] on the proof options" (no hashing verb, no @context; 3.6.4 adds the document
   context); step 8: "calling the "hashMandatory" primitive" (the algorithm is 3.4.17
   hashMandatoryNQuads).  Choice: proof options with the document's @context, canonicalized and
   hashed; 3.4.17.  Rating: narrow.
22. ECDSA 3.6.3 step 1: "calling the RDF Dataset Canonicalization algorithm [RDF-CANON] on
   canonicalProofConfig" (already canonical).  Choice: hash the canonical form.  Rating: narrow.
23. ECDSA 3.4.8: "a custom URN scheme (urnScheme) which defaults to "custom-scheme:"" while 3.4.5
   / 3.4.6 add their own colon ("urn:", plus urnScheme, plus a colon), giving `urn:custom-scheme::`
   with the default.  Choice: scheme `custom-scheme` throughout, colon added where 3.4.7 needs
   it.  Rating: narrow (ambiguity).
24. ECDSA 3.6.7 steps 4 and 7: "Initialize publicKeyBytes to the public key bytes expressed in
   publicKey" / "with toVerify as the data to be verified against the baseSignature using the
   public key specified by publicKeyBytes".  `publicKey` is the proof-scoped key carried in the
   proof; the base signature was made with the issuer's key (3.6.5 step 6), and the proof's
   verification method is never retrieved, so as written the issuer key plays no part in
   verification (theorem `verifyDerivedProof_ignores_retrieval`).  Choice: translated as
   written.  Rating: possible defect in normative text.
25. ECDSA 3.6.7: "The inputs include a JSON-LD document (document), an ECDSA-SD disclosure proof
   (proof)" while Data Integrity 4.4 calls `verifyProof` with a secured document.  Choice: the
   proof is taken from the document's `proof` member.  Rating: narrow.
26. ECDSA 3.6.1 step 6: "Let proof.proofValue be a base64-url-encoded Multibase value of the
   proofBytes." 3.6.5 already returns the `u`-prefixed string.  Choice: used as is.  Rating:
   narrow.
27. ECDSA 3.4.1 step 3: "Use the canonicalized dataset and labelMap to produce the canonical
   N-Quads representation as an array of N-Quad strings".  Whether the relabelled N-Quads are
   re-sorted is not said; Example 76 is sorted after relabelling (theorems `relabel_ex76`,
   `relabel_unsorted_differs`).  Choice: relabel, deduplicate, sort.  Rating: narrow (ambiguity).
