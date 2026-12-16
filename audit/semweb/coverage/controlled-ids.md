# Controlled Identifiers v1.0: Lean translation coverage

## Documents

- Controlled Identifiers v1.0, W3C Recommendation, 15 May 2025, https://www.w3.org/TR/cid-1.0/ (this version https://www.w3.org/TR/2025/REC-cid-1.0-20250515/), fetched 12 Dec 2026, saved as `$DATA/semweb-audit-scratch/full/controlled-ids/src/cid-1.0.html` with a text copy `cid-1.0.txt`. The whole document: sections 1 to 7 and appendices A to E.
- Errata: the document says "Errata exists." and links https://w3c.github.io/cid/errata.html (saved as `src/errata.html`). That page fills its list from GitHub issues by script; the saved HTML holds no errata text, and none was used.
- Context file https://www.w3.org/ns/cid/v1 (`src/cid-v1-context.jsonld`): its SHA-256 is `ea216ecc...43de85`, the digest stated in 4.2. Its term definitions are the data `cidContextTerms`.
- Vocabulary https://w3id.org/security as Turtle (`src/security-vocab.ttl`): its SHA-256 (`e446e484...6a9f70`) differs from the digest stated in 4.1 (Observation 23). It is used only for that observation.
- Delegated (parameters): the URL Standard (`Params.isUrl`, `isAbsoluteUrl`, `splitFragment`, `resolve`), RFC 3986 URIs (`isUri`), RFC 7517 JWK validity (`isJwk`), the JOSE registries' private members (`privateJwkMembers`), verification method types from other specifications (`vmTypes`), further Multibase headers (`otherBases`), whether a document is public (`isPublic`), SHA-2 and SHA-3 (`HashFns`), HTTP dereferencing and content negotiation, SHA-256 of served files (`Web`), the JSON-LD document loader (`DocumentLoader`), the media type's fragment rules plus dereferencing in 3.3 (`Dereferencer`), the registries for service types and relationship properties (`serviceTypeRegistered`, `propertyRegistered` of `registryWarnings`), and SHA-256 for the JWK thumbprint (`sha256` of `kidAdvice`). The defaults in `defaultParams` are approximations, written out.
- Lean: `Owl2Verify/SemWeb/Full/ControlledIds.lean` and its parts in `Owl2Verify/SemWeb/Full/ControlledIds/` (Multibase, Json, DataModel, Algorithms, Vocab, ExampleData, Examples), namespace `Owl2Verify.SemWeb.Full.ControlledIds`. No other repository module is imported. The XSD date-time parser in `Json` (`parseYear`, `parseTzRequired`, `takeDigits`, `daysInMonth`, `daysFromCivil`, the body of `parseDateTimeStamp`) is copied and adapted from `Owl2Verify/SemWeb/Full/DidCore/DataModel.lean`, with the timezone made compulsory for `dateTimeStamp`.
- No earlier fragment module or audit report exists for this specification (`audit/semweb/` has none), so every observation below is new.

## Summary

- 146 items in the inventory: 100 full, 14 simplified, 14 parameter, 4 omitted, 14 informative.
- 2,607 lines of Lean in 8 files; 77 theorems, no `example`.
- Main results:
  - every Multikey value in the examples decodes, with the document's own 3.2 algorithm, to the key type its example names, with the prefix and length the 2.2.2 table gives;
  - the 17 example documents and 11 example verification methods conform (Example 11 only when the document is not public);
  - 3.3 Retrieve Verification Method is proved to give the bindings the note after it promises, for every input (`retrieveVm_sound`);
  - a conforming processor that rejects every non-conforming document exists (`refProcessor_conforming`).
- Limits in plain words:
  1. URL syntax and parsing, JWK validity, the JOSE registries, hashing, HTTP and JSON-LD processing are parameters. The defaults are rough approximations, so "conforms" here means "conforms if those parameters are right".
  2. The meaning of control, proofs and signatures (who can update a document, what a proof assures) is only modelled as relations supplied from outside. Nothing cryptographic is checked.
  3. The Boolean checks on documents compare values with a structural equality (`Value.beq`), not proved equal to Lean equality. Context injection only looks at term names, not at JSON-LD expansion.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1, 1.1, 1.2 | Introduction, use cases, requirements | - | informative | Non-normative. |
| 1.3 | BCP 14 keywords; notes and examples non-normative | - | informative | Reading convention. |
| 1.3 | Conforming controlled identifier document (Sections 2 and 4) | `conformingCid`, `checkDocument` | full | Relative to `Params`. Section 4 puts no requirement on documents. |
| 1.3 | Conforming verification method (2.2 and 4) | `conformingVm`, `checkVm` | full | |
| 1.3 | Conforming document: either of the two | `conformingDocument` | full | |
| 1.3 | Conforming processor; "MUST produce errors when non-conforming documents are consumed" | `Processor`, `ConformingProcessor`, `refProcessor_conforming`, `refProcessor_accepts` | full | |
| 1.4 | Terminology | - | informative | Definitions of terms; they state no requirement. |
| 2 | "SHOULD contain verification relationships" | `Warning.noVerificationRelationship`, `documentWarnings` | full | As a warning. |
| 2 | Note: `id`, `type`, `controller` in maps of different types | `checkVm`, `checkService` | informative | Note; each map has its own check. |
| 2.1 | Property table (informative) | - | informative | Informative (Observation 14). |
| 2.1.1 | id "MUST be a string that conforms to the rules in the URL Standard" | `checkDocumentWith`, `Violation.idNotUrl` | full | URL syntax is `Params.isUrl`. |
| 2.1.1 | URL Standard syntax | `Params.isUrl`, `defaultIsUrl` | parameter | Default: scheme or relative start, no spaces. |
| 2.1.1 | "MUST contain an id value in the topmost map" | `Violation.missingId`, `no_id_rejected` | full | |
| 2.1.1 | Base identifier | `baseIdentifier` | full | |
| 2.1.1 | Canonical URL; "Dereferencing the canonical URL MUST return the current authoritative controlled identifier document" | `Store`, `authoritativeDoc` | simplified | "Current" is the state of the store. |
| 2.1.1 | Base identifier MUST equal canonical URL, otherwise not authoritative, identifier SHOULD be invalid | `authoritativeDoc`, `not_authoritative` | full | |
| 2.1.1 | Stored and retrieved by canonical URL, which MUST be the base identifier | `StoreWellFormed`, `authoritative_of_wellFormed` | full | |
| 2.1.2 | Controller: "Whoever can update the content ... is, by definition, a controller" | `ControlModel`, `ControlModel.isController` | simplified | Who can update is a parameter. |
| 2.1.2 | Proofs satisfying the methods are assurance that the controller made them | - | omitted | No proof semantics (cryptography). |
| 2.1.2 | controller OPTIONAL; SHOULD list controller URLs if possible | `checkController` | simplified | OPTIONAL modelled; the SHOULD cannot be checked. |
| 2.1.2 | value "MUST be a string or a set of strings" each a URL | `checkController`, `stringOrSetOfStrings` | full | |
| 2.1.2 | "Each entry ... MUST identify an entity capable of updating the canonical version" | `ControlModel.controllerPropertyOk` | simplified | Relative to the parameters `identifies`, `canUpdate`. |
| 2.1.2 | Absent controller: "control ... determined entirely by its storage location" | `controllerPropertyOk_absent` | simplified | |
| 2.1.3 | alsoKnownAs OPTIONAL; "a set where each item ... is a URI conforming to [RFC3986]" | `checkAlsoKnownAs` | full | URI syntax is `Params.isUri`. |
| 2.1.3 | RFC 3986 URI syntax | `Params.isUri` | parameter | Default is the absolute-URL approximation. |
| 2.1.3 | The subject is also identified by the other identifiers; reciprocity note | - | informative | The property rule is the row above; the sentence and the reciprocity note state no requirement (no BCP 14 keyword). `reciprocated` writes the note out for illustration. |
| 2.1.4 | service OPTIONAL; "a set of services, where each service is described by a map" | `checkServices`, `Violation.serviceNotSet` | full | |
| 2.1.4 | "Each service map MUST contain id, type, and serviceEndpoint" vs "The id property is OPTIONAL" | `checkService` (`strictId`), `ex6_service_id_readings` | full | Both readings (Observation 1). |
| 2.1.4 | Service extensions MAY add properties and MAY restrict them | - | informative | A pure permission (MAY). |
| 2.1.4 | id: "MUST be a URL conforming to URL Standard" | `Violation.serviceIdNotUrl` | full | |
| 2.1.4 | "MUST NOT include multiple service entries with the same id" | `Violation.duplicateServiceId`, `duplicate_service_rejected` | full | |
| 2.1.4 | type REQUIRED, "a string or a set of strings" | `Violation.serviceMissingType`, `serviceTypeBad` | full | |
| 2.1.4 | type SHOULD be registered | `registryWarnings`, `AdviceWarning.serviceTypeUnregistered`, `serviceTypes`, `ex6_registry` | parameter | SHOULD as a warning; the registry (Verifiable Credential Extensions) is the explicit argument `serviceTypeRegistered`. |
| 2.1.4 | serviceEndpoint REQUIRED; string, map, or set of one or more strings or maps; strings are URLs | `serviceEndpointOk` | full | |
| 2.2 | verificationMethod OPTIONAL; "a set of verification methods" as maps | `checkVerificationMethods` | full | |
| 2.2 | The map "MUST include the id, type, controller, and specific verification material properties" | `checkVm`, `Violation.vmNoMaterial` | full | At least one material property of the type (Observation 13). |
| 2.2 | "A verification method MAY include additional properties" | `checkVm` | full | |
| 2.2 | id: string, [URL] syntax; the verification method identifier | `Violation.vmIdBad` | full | |
| 2.2 | type: "a string that references exactly one verification method type"; this document defines JsonWebKey and Multikey | `vmMaterialProps`, `cidVmTypes`, `empty_relationship_and_unknown_type` | full | Further types through `Params.vmTypes`. |
| 2.2 | controller: string, [URL] syntax | `Violation.vmControllerBad` | full | |
| 2.2 | expires: OPTIONAL dateTimeStamp; SHOULD cease to be used; no proofs verified at or after it | `parseDateTimeStamp`, `vmUsableAt`, `ex7_expiry` | full | Whole seconds. |
| 2.2 | revoked: OPTIONAL dateTimeStamp; MUST NOT be used at or after it | `vmUsableAt`, `ex7_expiry` | full | |
| 2.2 | XMLSCHEMA11-2 dateTimeStamp lexical space | `parseDateTimeStamp`, `dateTimeStamp_examples` | full | Copied and adapted from DidCore. |
| 2.2 | Note: a method's controller is only an assertion; binding checked through 3.3 | `retrieveVm_sound` | full | |
| 2.2.1 | Method type determines compatibility; a cryptographic suite specifies type and material format | `Params.vmTypes` | parameter | |
| 2.2.1 | "MUST NOT contain multiple verification material properties for the same material" | `Violation.vmMultipleMaterial`, `both_materials_rejected` | full | Read as at most one public and one secret material property (Observation 26). |
| 2.2.1 | Key conversion MAY happen; MUST NOT affect external representation | - | omitted | Internal implementation detail, not observable. |
| 2.2.2 | type "MUST be a string that is set to Multikey" | `checkVm` | full | |
| 2.2.2 | publicKeyMultibase OPTIONAL, "a Multibase encoded value" | `checkMultikeyMaterial` | full | |
| 2.2.2 | secretKeyMultibase OPTIONAL, "a Multibase encoded value" | `checkMultikeyMaterial`, `checkMultikeySecret` | full | |
| 2.2.2 | Public key row P-256 (0x8024, 33 + 2 = 35 bytes, base-58-btc, `z`) | `publicKeyTable`, `ex25_key_p256` | full | |
| 2.2.2 | Public key row P-384 (0x8124, 49 + 2 = 51) | `publicKeyTable`, `ex26_key_p384` | full | |
| 2.2.2 | Public key row Ed25519 (0xed01, 32 + 2 = 34) | `publicKeyTable`, `ex9_key_ed25519`, `ex27_key_ed25519` | full | |
| 2.2.2 | Public key row BLS12-381 G2 (0xeb01, 96 + 2 = 98) | `publicKeyTable`, `ex28_key_bls` | full | |
| 2.2.2 | Public key row SM2 (0x8624, 33 + 2 = 35) | `publicKeyTable`, `ex30_key_sm2` | full | |
| 2.2.2 | Secret key row P-256 (0x8626, 32 + 2 = 34) | `secretKeyTable` | full | |
| 2.2.2 | Secret key row P-384 (0x8726, 48 + 2 = 50) | `secretKeyTable` | full | |
| 2.2.2 | Secret key row Ed25519 (0x8026, 32 + 2 = 34) | `secretKeyTable` | full | |
| 2.2.2 | Secret key row BLS12-381 (0x8030 "the varint expression of 0x130a", 96 + 2 = 98) | `secretKeyTable`, `bls_secret_prefix_not_varint` | full | Prefix as written; not the varint of the code (Observation 2). |
| 2.2.2 | Secret key row SM2 (0x9026, 32 + 2 = 34) | `secretKeyTable`, `secretKeyTable_consistent_except_bls` | full | |
| 2.2.2 | Errors for a header not in the public key table | `checkMultikeyWith`, `checkMultikeyPublic`, `bad_multikey_rejected` | full | |
| 2.2.2 | Other specifications MAY add headers, MUST NOT define alternate encodings for defined key types | `admissibleExtension` | full | |
| 2.2.3 | type "MUST be a string that is set to JsonWebKey" | `checkVm` | full | |
| 2.2.3 | publicKeyJwk OPTIONAL; "a map representing a JSON Web Key that conforms to [RFC7517]" | `checkJwkMaterial`, `Params.isJwk` | parameter | Default: `kty` present, `crv` for EC. |
| 2.2.3 | "MUST NOT include any members of the private information class, such as d" | `Violation.jwkPrivateMember`, `private_member_rejected` | full | Relative to `privateJwkMembers` (default `d`). |
| 2.2.3 | RECOMMENDED: kid as fragment identifier; kid = RFC 7638 thumbprint (SHA-256) | `kidAdvice`, `AdviceWarning.jwkKidNotFragment`, `AdviceWarning.jwkKidNotThumbprint`, `jwkThumbprint`, `thumbprintInput`, `b64urlNoPad`, `b64url_rfc4648_vectors`, `thumbprintInput_shape` | parameter | Both RECOMMENDED statements as warnings. The thumbprint is RFC 7638 (required members in order, no whitespace, SHA-256, RFC 4648 base64url without padding); the hash function is the explicit argument `sha256`. |
| 2.2.3 | alg "SHOULD be included" | `Warning.jwkNoAlg`, `jwk_warnings` | full | |
| 2.2.3 | crv REQUIRED (JWA 6.2.1.1) | `defaultIsJwk` | parameter | Delegated to JWA; default checks presence for EC. |
| 2.2.3 | kid "SHOULD match, or be included in, the id ... as part of the path, query, or fragment" | `vmWarnings`, `Warning.jwkKidNotInId`, `urlPathQueryFragment`, `isInfixL` | full | Warns unless the kid occurs in the id after its scheme and authority, that is in the path, query or fragment. |
| 2.2.3 | secretKeyJwk OPTIONAL, RFC 7517 map; "MUST NOT be used if the data structure containing it is public" | `checkJwkMaterial`, `ex11_secret` | full | `Params.isPublic`. |
| 2.2.3 | publicKeyJwk MUST NOT contain properties marked Private or Secret in the JOSE registries | `Params.privateJwkMembers` | parameter | Registry delegated. |
| 2.2.4 | Embedded (map) or referenced (URL string) methods; a reference is resolved by dereferencing and searching for the matching id | `relationshipEntryOk`, `retrieveVm`, `fragmentResolution` | full | |
| 2.3 | A verifier checks that the method is referred to by the right relationship property | `associatedWith`, `usableFor` | full | |
| 2.3 | Methods not associated with a relationship cannot be used for it | `usableFor`, `ex20_authenticates` | full | |
| 2.3 | A referenced method not in the latest document "is considered invalid or revoked" | `retrieveVm` (steps 4, 8) | simplified | Through retrieval from the current store. |
| 2.3 | MAY include these or other relationship properties; SHOULD register them | `registryWarnings`, `AdviceWarning.relationshipUnregistered`, `VerificationRelationship.other`, `checkDocumentWith`, `ex6_registry` | parameter | Other names allowed (MAY); the SHOULD for registered names is a warning with the registry (DID Document Property Extensions) as the explicit argument `propertyRegistered`. |
| 2.3.1 | authentication OPTIONAL; a set of one or more methods, embedded or referenced | `checkRelationship` | full | |
| 2.3.1 | Authentication only on behalf of the base identifier | `authenticatesFor`, `ex20_authenticates` | full | |
| 2.3.2 | assertionMethod OPTIONAL; a set of one or more methods | `checkRelationship` | full | |
| 2.3.3 | keyAgreement OPTIONAL; a set of one or more methods | `checkRelationship` | full | |
| 2.3.4 | capabilityInvocation OPTIONAL; a set of one or more methods | `checkRelationship` | full | |
| 2.3.5 | capabilityDelegation OPTIONAL; a set of one or more methods | `checkRelationship` | full | |
| 2.4 | A Multibase value: one header character, then the encoded value | `multibaseEncode`, `multibaseDecodeWith` | full | |
| 2.4 | Header row `u`: base-64-url-no-pad alphabet | `MultibaseHeader.u`, `base64UrlNoPadAlphabet` | full | Not RFC 4648 output (Observation 4). |
| 2.4 | Header row `z`: base-58-btc alphabet | `MultibaseHeader.z`, `base58BtcAlphabet` | full | |
| 2.4 | "Other Multibase encoding values MAY be used" | `OtherBases`, `multibaseDecodeWith` | full | |
| 2.4 | Encoding "MUST apply the algorithm in Section 3.1 ... ensuring to prepend the associated Multibase header" | `multibaseEncode`, `mk123_roundtrip` | full | |
| 2.4 | Decoding "MUST apply the algorithm in Section 3.2 ... to the string following the first character" | `multibaseDecode` | full | |
| 2.5 | Multihash table: sha2-256 0x12/32, sha2-384 0x20/48, sha3-256 0x16/32, sha3-384 0x15/48 | `MultihashAlg` | full | |
| 2.5 | "Other Multihash encoding values MAY be used" | - | informative | A pure permission (MAY); interoperability is explicitly not guaranteed. |
| 2.5 | Encoding: varint header, varint length, digest | `multihashEncode`, `varint` | full | varint written out (the document uses it without defining it). |
| 2.5 | Decoding: remove header, remove length, digest MUST match both lengths | `multihashDecode`, `multihash_roundtrip_sha2_256` | full | |
| 2.5 | Hash functions [RFC6234], [SHA3] | `HashFns` | parameter | |
| 3 | Alternative algorithms MAY be used if outputs are the same | - | informative | A pure permission (MAY). |
| 3.1 | Inputs bytes, targetBase, baseAlphabet; integer arithmetic | `baseEncode` | full | |
| 3.1 | Steps 1-2: initialise; count leading zero bytes | `leadingCount` | full | |
| 3.1 | Step 3: size from log(256)/log(targetBase) | `encodeSize`, `leastExpAbove` | simplified | Exact integer form of floor(n log 256 / log b) + 1 (Observation 5). |
| 3.1 | Step 4: outer loop and inner base-expansion loop (4.1-4.3, 4.2.1-4.2.4) | `encodeOuter`, `expandLoop` | full | baseValue stored reversed so the loop walks from the head; same operations. |
| 3.1 | Step 5: skip leading zeros of baseValue | `baseEncode` | full | Condition read as in the code (Observation 6). |
| 3.1 | Step 6: first alphabet character repeated zeroes times | `baseEncode`, `baseEncode_leading_zeroes` | full | |
| 3.1 | Step 7: append alphabet characters for the remaining digits | `baseEncode` | full | Read then increment (Observation 7). |
| 3.1 | Step 8: return | `baseEncode` | full | |
| 3.2 | Step 1: baseMap | `baseMap`, `indexIn` | full | Unknown characters give `none` (Observation 9). |
| 3.2 | Steps 2-3: initialise; count leading `baseAlphabet[0]` | `baseDecode`, `leadingCount` | full | |
| 3.2 | Step 4: decodedBytes size | `decodeSize` | simplified | As 3.1 step 3. |
| 3.2 | Step 5: outer loop and inner loop (5.1-5.3, 5.2.1-5.2.4) | `decodeOuter`, `contractLoop` | full | |
| 3.2 | Step 6: skip leading zero bytes | `baseDecode` | full | |
| 3.2 | Step 7: finalBytes with zeroes leading zero bytes | `baseDecode` | full | |
| 3.2 | Step 8: copy decodedBytes after the zeroes | `baseDecode` | full | Offset as in the code (Observation 8). |
| 3.3 | Inputs vmIdentifier, verificationRelationship, options; output a method | `retrieveVm`, `Dereferencer`, `DerefOptions` | full | |
| 3.3 | Step 1: not a valid URL, INVALID_VERIFICATION_METHOD_URL | `retrieveVm`, `relative_vmIdentifier` | full | "Valid URL" read as absolute (Observation 11). |
| 3.3 | Steps 2-3: primary resource identifier and fragment | `Params.splitFragment` | parameter | URL parsing delegated; default splits at the first `#`. |
| 3.3 | Step 4: dereference controllerDocumentUrl with options | `Dereferencer.deref` | parameter | Failure treated as step 5 (Observation 12). |
| 3.3 | Step 5: not conforming, INVALID_CONTROLLED_IDENTIFIER_DOCUMENT | `retrieveVm` | full | |
| 3.3 | Step 6: id does not match, INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID | `retrieveVm` | full | |
| 3.3 | Step 7: dereference the fragment by the media type's rules | `Dereferencer.fragmentDeref`, `cidFragmentDeref`, `FragmentForm` | full | 3.4 for application/cid; both fragment forms (Observation 10). |
| 3.3 | Step 8: not a conforming method, INVALID_VERIFICATION_METHOD | `retrieveVm`, `ex20_retrieve_bare` | full | |
| 3.3 | Step 9: absolute id differs from vmIdentifier | `retrieveVm` | full | Made absolute against controllerDocumentUrl. |
| 3.3 | Step 10: absolute controller differs from controllerDocumentUrl | `retrieveVm`, `cache_poisoning_refused` | full | |
| 3.3 | Step 11: not associated with the relationship, INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD | `retrieveVm`, `associatedWith`, `ex20_retrieve` | full | |
| 3.3 | Step 12: return the method; the bindings of the following note | `retrieveVm_sound` | full | |
| 3.4 | Steps 1-3: documentFragment, canonicalDocumentUrl, fullyQualifiedFragment | `fragmentResolution` | full | Literal concatenation. |
| 3.4 | Step 4: recursive search for a map whose id is either value | `findFragment` | full | Document order, a map before its contents (Observation 22). |
| 3.4 | Step 5: return | `fragmentResolution`, `ex20_fragment_forms` | full | |
| 3.4 | Note: several fragments with the same id, behaviour not defined | - | informative | The note says the behaviour is not defined and the situation is to be avoided; it states no requirement. `findFragment` returns the first match (Observation 22). |
| 3.5 | SHOULD use [RFC9457] over HTTP | `ProblemDetails` | simplified | Only the members this document constrains. |
| 3.5 | type "MUST be a URL that starts with ... https://w3id.org/security# and ends with" the error name | `problemTypeOk`, `toProblem_ok`, `problem_type` | full | Observation 19. |
| 3.5 | title and detail SHOULD be given | `ProblemDetails` | simplified | Fields only. |
| 3.5 | The five error types and their descriptions | `ProcessingError` | full | |
| 4.1 | Terms in the namespace https://w3id.org/security#, URLs `#TERM` or `#TERMmethod` | `vocabUrlForms`, `vocabFormOk`, `vocab_form_failures` | full | Eight terms fail against the context (Observation 15). |
| 4.1 | RDF implementations "MUST use these URLs" | `RdfMappingConforms` | simplified | Agreement with the context's IRIs. |
| 4.1 | Media type table with SHA2-256 digests | `vocabularyRepresentations`, `VocabularyAsStated`, `Web` | parameter | HTTP and hashing delegated. |
| 4.2 | Context URL "MUST [be treated] as already resolved, where the resolved document matches the corresponding hash" | `cidContextUrl`, `cidContextDigest`, `ContextPinned` | parameter | Loader and SHA-256 delegated; digest checked outside Lean (matches). |
| 4.2 | Context terms resolve into the security namespace | `cidContextTerms`, `contextIri` | full | From the fetched context file. |
| 4.2.1 | Missing @context or unmapped terms: "MUST inject or append" the cid/v1 context or equivalent | `injectContext`, `termsMapped`, `injectContext_absent`, `ex22_injection`, `injection_appends` | simplified | Term names only; embedded contexts not read; depth 16. |
| 4.2.1 | Implementations not using JSON-LD MAY omit @context | `ex22_conforms` | full | |
| 4.2.1 | Same semantics with or without JSON-LD processing | - | omitted | No JSON-LD or RDF semantics here. |
| 4.3.1 | Datatype URL https://w3id.org/security#multibase | `multibaseDatatypeUrl` | full | |
| 4.3.1 | Lexical space | `inMultibaseLexicalSpaceWith`, `lexical_example_decodes` | full | |
| 4.3.1 | Value space "all integer numbers" | `multibaseLexicalToValue` | simplified | Observation 17. |
| 4.3.1 | Lexical-to-value mapping by base-decoding | `multibaseLexicalToValue`, `bytesToNat`, `multibase_value_collisions` | simplified | Byte array read big-endian (not stated). |
| 4.3.1 | Canonical mapping "consists of using the lexical-to-value mapping" | - | omitted | Not definable as written (Observation 18). |
| 5, 6 | Security and privacy considerations | - | informative | Non-normative. |
| 7 | Accessibility considerations | - | informative | No formal content (advice on display). |
| A | IANA registration of application/cid | - | informative | Non-normative; its fragment rules are 3.4. |
| B, C, D, E | Examples, revision history, acknowledgements, references | `ExampleData`, `Examples` | informative | Non-normative; the examples are used for validation. |

## Validation

- Multikey values (2.2.2, 2.4, 3.2): `ex9_key_ed25519`, `ex25_key_p256`, `ex26_key_p384`, `ex27_key_ed25519`, `ex28_key_bls`, `ex30_key_sm2` decode each example key and find the table row of the key type named in the example's caption. `multikey_lengths_and_prefixes` checks the decoded lengths and prefixes against the table. The two round-trip theorems and `ex9_encodeMultikey` show that 3.2 then 3.1 gives back the original string.
- Table consistency: `publicKeyTable_consistent` and `secretKeyTable_consistent_except_bls` check that each prefix is the varint of its code and that the lengths add up; `bls_secret_prefix_not_varint` shows the BLS row does not.
- 3.1 against RFC 4648 section 10 test vectors: `base64_u_not_rfc4648`, `base64_u_decode_differs`.
- Section 2 conformance:
  - Examples 1, 2, 4, 5, 6, 7 (also 8), 12-17, 20, 21, 22, 29, 35 each conform (`exN_conforms`); Examples 3 and 8 are the same data as 1 and 7.
  - The verification methods of Examples 9, 10, 25-28 and 30-34 conform (`vm_examples_conform`, `ex28_vm_conforms`); Example 11 conforms only when the document is not public (`ex11_secret`).
  - Rejected variants: `no_id_rejected`, `both_materials_rejected`, `private_member_rejected`, `bad_multikey_rejected`, `empty_relationship_and_unknown_type`, `duplicate_service_rejected`, `refProcessor_rejects_no_id`.
- SHOULD-level warnings: `jwk_warnings` on Examples 10, 31 and 13.
- 2.2 expiry and revocation on Example 7: `ex7_expiry`, including a revocation instant written with a +01:00 offset.
- 3.3 and 3.4:
  - `ex20_fragment_forms`, `ex20_retrieve`, `ex20_retrieve_bare` (Example 20, "minimum conformant");
  - `ex1_ex2_retrieve` (Example 1 embedded, Example 2 relative reference);
  - `relative_vmIdentifier`, `ex21_retrieve` (Example 21, with a constructed external document);
  - `ex29_retrieve_fails` (Example 29), `cache_poisoning_refused` (the attack in the note after 3.3);
  - `not_authoritative` (2.1.1), `ex20_authenticates` (2.3, 2.3.1).
- Proved for all inputs: `retrieveVm_sound`, `refProcessor_conforming`, `refProcessor_accepts`, `authoritative_of_wellFormed`, `controllerPropertyOk_absent`, `multihash_roundtrip_sha2_256`, `injectContext_absent`, `toProblem_ok`.
- Other checks: XSD `dateTimeStamp` (`dateTimeStamp_examples`), default URL parameters (`default_url_examples`), 4.1 against the context file (`vocab_form_failures`), 4.2.1 on Example 22 (`ex22_injection`, `injection_appends`), 3.5 (`problem_type`), 4.3.1 (`lexical_example_decodes`, `multibase_value_collisions`).
- There is no official test suite in the document. The implementation report (https://w3c.github.io/cid/implementations/1.0/) was not fetched.

## Stated claims not proved

- 3.1 / 3.2: that the size computed in step 3 (step 4) is always large enough. If it were too small, carries would be silently dropped. Only the examples are checked; no general theorem was proved.
- 2.4: that base-decoding inverts base-encoding. This is checked on the example keys and on `[0, 0, 1]` only.
- Note after 3.3: that using the algorithm prevents cache poisoning. `retrieveVm_sound` proves the stated bindings; the security claim itself is not formalised.
- 4.2.1: "Any differences in semantics between documents processed in either mode are either implementation or specification bugs" (needs JSON-LD semantics).
- 2.2.3 / 4.2: the stated SHA-256 digests (checked outside Lean for the context file only).

## Observations

1. 2.1.4, "Each service map MUST contain id, type, and serviceEndpoint properties" against, in the same definition, "id: The id property is OPTIONAL". Example 6 has a service without id. Choice: both readings (`checkService` with `strictId`); the default follows "OPTIONAL", under which Example 6 conforms; the strict reading rejects it (`ex6_service_id_readings`). Rating: possible defect in normative text.
2. 2.2.2 secret key table, "The encoding of an BLS12-381 secret key in the G2 group MUST start with the two-byte prefix 0x8030 (the varint expression of 0x130a)". The varint of 0x130a is 0x8a26; 0x8030 is the varint of 0x1800 (`bls_secret_prefix_not_varint`). The other nine rows are consistent. Choice: the prefix as written is kept in the table. Rating: possible defect in normative text.
3. 2.2.2, same row, "followed by the 96-byte compressed public key data. The resulting 98-byte value" describes a secret key with public key data. The other secret rows say "secret key data". Choice: the length as written. Rating: narrow (ambiguity); the key size cannot be checked from the document.
4. 2.4, "u: The base-64-url-no-pad alphabet is used to encode the bytes", and "To base-encode ... an implementation MUST apply the algorithm in Section 3.1 Base Encode ... with the desired base encoding and alphabet". 3.1 is a big-number base conversion, not the RFC 4648 bit-group encoding: the byte 0x66 ("f") gives "Bm", not RFC 4648's "Zg" (`base64_u_not_rfc4648`). So a `u` value made as 2.4 directs cannot be read by a base64url decoder, and the reverse also fails. They agree only on some inputs (e.g. "foobar"). Choice: 3.1 as written. Rating: possible defect in normative text.
5. 3.1 step 3, "Calculate the final size of baseValue by dividing log(256) by log(targetBase) and then multiplying the length of bytes minus the leading zeroes. Add 1 to the value of size", against "All mathematical operations MUST be performed using integer arithmetic". There are other loose points too: no rounding is stated (the code uses floor), and the prose names the result `size` in 3.1 but `decodedSize` in 3.2. Choice: the exact integer form, the least k with b^k > 256^n. Rating: narrow (ambiguity).
6. 3.1 step 5, "While the baseEncodingPosition does not equal size and the baseValue[baseEncodingPosition] does not equal 0, increment baseEncodingPosition. This step skips the leading zeros". As written, the step skips the non-zero digits. The code (`=== 0`) and the step's own last sentence say "equals 0". Choice: "equals 0". Rating: possible defect in normative text.
7. 3.1 step 7, "While the baseEncodingPosition is less than size, increment the baseEncodingPosition: Set baseEncodedValue to baseValue[baseEncodingPosition]. Append ...". Incrementing before reading would skip the first digit and read past the end. Choice: read, append, then increment, as the code does. Rating: narrow (ambiguity).
8. 3.2 step 8, "Starting at an offset equal to the number of zeroes in finalBytes plus 1, copy all bytes". With 0-based offsets this leaves a gap; the code writes from index `zeroes`. Choice: the code's offset (a 1-based reading of the prose). Rating: narrow (ambiguity).
9. 3.2 step 5.1, "Set the carry value to the integer value in the baseMap that is associated with character": nothing is said for a character outside the alphabet (the JavaScript yields `undefined`). Choice: decoding fails (`none`). Rating: narrow (ambiguity).
10. 3.3 step 3, "the secondary resource identifier (the fragment identifier)", fed to 3.4 step 3, "Let fullyQualifiedFragment be the value of canonicalDocumentUrl with fragmentIdentifier appended to it". An RFC 3986 fragment has no `#`, so for Example 20 this builds `https://controller.example/123key-456` and finds nothing. Retrieval of the document's own "minimum conformant" example then fails at step 8 (`ex20_retrieve_bare`). Choice: both forms modelled (`FragmentForm`); `withHash` (put `#` back) is used in the checks. Rating: possible defect in normative text.
11. 3.3 step 1, "If vmIdentifier is not a valid URL", and steps 9-11, "the absolute URL value of verificationMethod.id". Example 2 references a method as "#key-20240828", but no step says what base turns relative values absolute. Choice: vmIdentifier must be absolute; relative ids, controllers and references are resolved against controllerDocumentUrl. Rating: narrow (ambiguity).
12. 3.3 step 4, "Let controllerDocument be the result of dereferencing controllerDocumentUrl": no step covers a failed dereference. Choice: INVALID_CONTROLLED_IDENTIFIER_DOCUMENT, as for a non-conforming document. Rating: narrow (ambiguity).
13. 2.2, "The verification method map MUST include the id, type, controller, and specific verification material properties that are determined by the value of type", while 2.2.2 and 2.2.3 make every material property OPTIONAL. Choice: at least one material property of the method's type is required. Rating: narrow (ambiguity).
14. 2.1 table, authentication etc. "A set of strings, each of which conforms to the URL syntax, or a set of verification method maps" (two homogeneous kinds), against 2.3.x "Each verification method MAY be embedded or referenced". Example 12 mixes both. Choice: mixed sets allowed (the table is informative). Rating: narrow (ambiguity).
15. 4.1, "For any TERM, the relevant URL is of the form https://w3id.org/security#TERM or https://w3id.org/security#TERMmethod. Implementations that use RDF processing ... MUST use these URLs." The document's own context maps the following terms elsewhere (`vocab_form_failures`):
    - `alsoKnownAs` to the ActivityStreams namespace;
    - `service` and `serviceEndpoint` to the DID namespace;
    - four relationships to `...Method` with a capital M (`authenticationMethod`);
    - `expires` to `#expiration`.
    Choice: the context's IRIs are taken as authoritative for `RdfMappingConforms`. Rating: possible defect in normative text.
16. Context file: `expires` and `revoked` are typed `xsd:dateTime`, while 2.2 requires a `dateTimeStamp`. Choice: 2.2. Rating: narrow (context file).
17. 4.3.1, "The value space: The standard mathematical concept of all integer numbers", with the lexical-to-value mapping "by base-decoding the value". 3.2 yields a byte array; reading it as an integer loses leading zero bytes, which the Multikey format needs. For example "z" and "z1" (and "uA") all map to 0 (`multibase_value_collisions`). The byte order of the reading is not stated, and negative integers are not reachable. Choice: big-endian non-negative reading. Rating: possible defect in normative text.
18. 4.3.1, "The canonical mapping consists of using the lexical-to-value mapping": a canonical mapping goes from values to lexical forms, so this does not define one. Choice: not modelled. Rating: possible defect in normative text.
19. 3.5, "The type value of the error object MUST be a URL that starts with the value https://w3id.org/security# and ends with the value in the section listed below". This also admits URLs with extra text in between (`problem_type`). Choice: the rule as written; `toProblem` gives the plain concatenation. Rating: narrow (ambiguity).
20. Examples 29 and 35 have a missing comma in `assertionMethod`, so they are not JSON. Their relationships reference `https://controller.example/123#key-N`, while the methods have ids under `https://multikey.example/issuer/123` (and `https://jsonwebkey.example/...`), with controllers different from the document's id. No method of Example 29 can be retrieved with 3.3 (`ex29_retrieve_fails`). Choice: comma supplied; data otherwise as given. Rating: narrow (example).
21. Example 12: the embedded method has id `https://controllerA.example/123456789abcdefghi#keys-2` and controller `https://controller.example/123456789abcdefghi`, inside the document `https://controller.example`. 3.3 would look for it in another document, so it cannot be retrieved from this one. Choice: data as given (it conforms to Section 2). Rating: narrow (example).
22. 3.4 step 4, "Recursively process every map in document": the traversal order is not stated, and the note says several maps with the same id give undefined behaviour. Choice: document order, a map before its contents, first match. Rating: narrow (ambiguity).
23. 4.1 media type table, "text/turtle ... SHA2-256 Digest: 9a5ba1e2...". The Turtle served at https://w3id.org/security on 12 Dec 2026 has digest e446e484...; the context file's digest does match 4.2. Choice: none (hashes are parameters). Rating: narrow (external resource changed after publication).
24. 2.2.3: it is "RECOMMENDED that JWK kid values are set to the JWK Thumbprint", and the kid "SHOULD match, or be included in, the id". Example 13 follows the first (a thumbprint kid) but its id `#keys-2` does not contain the kid (`jwk_warnings`). Choice: the kid-in-id advice as a warning. Rating: narrow (example).
25. 1.3, "Conforming processors MUST produce errors when non-conforming documents are consumed", while 3.3 step 5 checks conformance only for the controller document. Choice: `ConformingProcessor` states the duty for any consumer. Rating: none.
26. 2.2.1, "A verification method MUST NOT contain multiple verification material properties for the same material": "same material" is not defined. Choice: public material (`publicKey...`) and secret material (`secretKey...`) are different materials; at most one property of each. Rating: narrow (ambiguity).
