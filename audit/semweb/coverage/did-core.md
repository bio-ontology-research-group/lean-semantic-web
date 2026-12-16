# Decentralized Identifiers (DIDs) v1.0: Lean translation coverage

## Documents

- Decentralized Identifiers (DIDs) v1.0, W3C Recommendation, 19 July 2022, https://www.w3.org/TR/did-core/ (fetched 11 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/did-core/src/did-core.html`, text copy `did-core.txt`). The whole document: sections 1 to 10 and appendices A to F.
- Errata: the document says "Errata exists." and links https://w3c.github.io/did-core/errata.html, which returned 404 on 11 Dec 2026 (also `/errata` and the working group page). The GitHub issues of `w3c/did-core` have no errata label (`src/errata-issues.json`). No errata were used.
- Context files: https://www.w3.org/ns/did/v1 (`src/did-v1-context.jsonld`) and five suite contexts (Ed25519 2020 and 2018, JWS 2020, X25519 2019, secp256k1 2019) whose term lists are the default `ContextTerms`. The DID v1 context defines neither `publicKeyJwk` nor `publicKeyMultibase` (Observation 7).
- Delegated to other documents (parameters): RFC 3986 URI syntax and normalisation beyond what is written out (`Params.isUri`, `Params.uriNormalized`, with approximations as defaults), RFC 7517 JWK validity, the IANA private JWK members, Multibase, verification method types and their material properties (DID Specification Registries), cryptographic verification (`Crypto`), JSON text parsing (`JsonParser`, only its contract), JSON-LD processing (only the term-dropping rule, by term lists), the JSON-LD fragment rules, DID method behaviour (`MethodSpec`, `MethodOps`), the verifiable data registry (`Vdr`), the path dereferencing of a method (`pathDeref`).
- Lean: `Owl2Verify/SemWeb/Full/DidCore.lean` and the parts in `Owl2Verify/SemWeb/Full/DidCore/` (Syntax, SyntaxProofs, Rfc3986, DataModel, Properties, Representations, Resolution, ResolutionProofs, Methods, Examples, Examples2), namespace `Owl2Verify.SemWeb.Full.DidCore`. No other module of the repository is imported and nothing was copied from one.

## Summary

- 165 items in the inventory: 121 full, 18 simplified, 13 parameter, 5 omitted, 8 informative.
- 4,484 lines of Lean in 12 files; 162 theorems, no `example`.
- Main results: the executable DID and DID URL recognisers equal the ABNF (`isDidL_iff`, `isDidUrlL_iff`); JSON consumption inverts production for every value that fits the type hints (`consume_produce`); the reference resolver, representation resolver and dereferencer meet the Section 7 contracts for every well-formed registry (`refResolve_contract`, `refResolveRepr_contract`, `refDeref_contract`); a toy DID method meets the formal parts of Section 8 (`exampleOps_ok`); the JSON and JSON-LD producers and the media-type consumer are conforming (`produceJson_conforming`, `produceJsonLd_conforming`, `consumeByMediaType_conforming`).
- Limits in plain words:
  1. Cryptography, JSON-LD processing, URI validity and normalisation, JWK validity, Multibase and verification method types are parameters; the defaults are approximations, so a document accepted with the defaults may still be rejected by a real implementation.
  2. The JSON text level is only partly covered: printing is written out, parsing is a parameter with a contract (`JsonParser.parse_print`), and no RFC 8259 parser is proved; the round trip theorem is on the JSON tree.
  3. The DID method requirements (8.1 to 8.4) are modelled as a record of claims and checklists of booleans: the prose duties of a method specification ("MUST discuss", "MUST document") cannot be checked, only recorded.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1-1.3 | Introduction, simple example, design goals, architecture overview | - | informative | Non-normative. |
| 1.4 | BCP 14 keywords; sections marked non-normative are not normative | - | informative | Reading convention. |
| 1.4 | Conforming DID: complies with Section 3 | `conformingDid`, `isDid` | full | |
| 1.4 | Conforming DID document: complies with Sections 4 and 5 | `conformingDocument`, `checkDocument` | full | Relative to `Params`. |
| 1.4 | "A serialization format for the conforming document is deterministic, bi-directional, and lossless" | `consume_produce`, `datetime_lossy` | simplified | Lossless only for values that fit the hints; datetimes are normalised (Observation 8). |
| 1.4 | Conforming producer | `ConformingProducer`, `produceJson_conforming`, `produceJsonLd_conforming` | full | |
| 1.4 | Conforming consumer | `ConformingConsumer`, `consumeByMediaType_conforming` | full | |
| 1.4 | Conforming DID resolver | `ConformingResolver`, `exResolver_conforming` | full | |
| 1.4 | Conforming DID URL dereferencer | `ConformingDereferencer`, `refDeref_refResolve_conforming` | full | |
| 1.4 | Conforming DID method | `ConformingMethod` | simplified | Prose duties as booleans (see 8.3, 8.4). |
| 2 | Terminology | - | informative | Definitions used through the other items; no requirement of their own. |
| 3.1 | ABNF rules `did`, `method-name`, `method-char`, `method-specific-id`, `idchar`, `pct-encoded` | `DidRule`, `MethodName`, `MethodSpecificId`, `IdChar`, `PctEncoded`, `isDidL_iff` | full | Relations, recogniser, equivalence proof. |
| 3.1 | "All DIDs MUST conform to the DID Syntax ABNF Rules" | `isDid`, `isDid_iff` | full | `"did:"` read case-sensitively (Observation 1). |
| 3.1 | Rule names not defined are those of RFC 3986 / RFC 5234 (ALPHA, DIGIT, HEXDIG) | `isALPHA`, `isDIGIT`, `isHEXDIG` | full | HEXDIG with lower case, as RFC 3986 uses it. |
| 3.2 | ABNF `did-url`, `path-abempty`, `query`, `fragment` | `DidUrlRule`, `PathAbempty`, `Query`, `Fragment`, `isDidUrlL_iff` | full | |
| 3.2 | "All DID URLs MUST conform to the DID URL Syntax ABNF Rules" | `isDidUrl`, `isDidUrl_iff` | full | |
| 3.2 | DID path "identical to a generic URI path" | `PathAbempty`, `path_iff` | full | |
| 3.2 | DID query "identical to a generic URI query" | `Query`, `query_iff` | full | |
| 3.2 | DID fragment "identical to a generic URI fragment"; meaning from the media type | `Fragment`, `Representation.fragmentRule` | full | |
| 3.2 | A DID is a DID URL (did rule is a prefix of did-url) | `didRule_didUrl` | full | |
| 3.2 | Semicolon reserved for future use (note) | `usesSemicolon` | full | Allowed by the grammar. |
| 3.2.1 | `service`: "MUST be an ASCII string" | `paramOk`, `endpointUrl` | full | |
| 3.2.1 | `relativeRef`: "MUST be an ASCII string and MUST use percent-encoding for certain characters" | `paramOk`, `endpointUrl` | full | The value must be ASCII and use percent-encoding only for characters outside the plain URI characters (checked on the raw value; Observation 6 records that "certain characters" is not named). |
| 3.2.1 | `versionId`: "MUST be an ASCII string" | `paramOk`, `selectVersion` | full | |
| 3.2.1 | `versionTime`: XML datetime "normalized to UTC 00:00:00 and without sub-second decimal precision" | `paramOk`, `isNormalizedDateTime`, `versionTime_rules` | full | |
| 3.2.1 | `hl`: "MUST be an ASCII string" (non-normative parameter) | `paramOk` | full | The value must be an ASCII string, as stated for the non-normative parameter; the hashlink content is not constrained by the text (Observation 9). |
| 3.2.1 | Additional parameters allowed; RECOMMENDED to register | `parseParams` | full | Unknown parameters pass through; registration omitted. |
| 3.2.1 | Processing of parameters defined in DID Resolution | `pathDeref`, `refDeref` | parameter | Reference behaviour only for `service`, `relativeRef`, `versionId`, `versionTime`. |
| 3.2.2 | Relative DID URL: "any URL value in a DID document that does not start with did:<method-name>:<method-specific-id>" | `isRelativeDidUrl` | full | |
| 3.2.2 | "the algorithm specified in RFC3986 Section 5: Reference Resolution MUST be used" | `parseRef`, `removeDotSegments`, `merge`, `transform`, `resolveRef`, `rfc3986_examples` | full | 27 examples of RFC 3986 5.4. |
| 3.2.2 | "The base URI value is the DID that is associated with the DID subject" | `didBaseRfc`, `resolveDidUrl`, `ex9_relative` | full | |
| 3.2.2 | "The authority is a combination of <method-name>:<method-specific-id>" | `didBaseSpecReading`, `resolveDidUrlSpecReading`, `spec_reading_breaks` | simplified | Both readings modelled; neither works for path references (Observation 3). |
| 3.2.2 | "Relative DID URLs MAY contain relative path components, query parameters, and fragment identifiers" | `relative_path_breaks`, `relative_query` | full | Path references do not give DID URLs (Observation 3). |
| 4 | A DID document is a map of entries; properties and representation-specific entries | `Value`, `Rse`, `Violation.notAMap` | full | |
| 4 | "All entry keys ... are strings" | `Value.map` | full | |
| 4 | map: no key twice | `Value.wf`, `infra_constraints` | full | |
| 4 | list | `Value.list` | full | |
| 4 | set: no item twice | `Value.wf` | full | |
| 4 | datetime: "losslessly expressing all values expressible by a dateTime" | `DateTime`, `parseDateTime`, `normalizeUtc` | simplified | Fraction as digit list, timezone in minutes, no-timezone read as UTC for comparison. |
| 4 | string | `Value.string` | full | |
| 4 | integer | `Value.integer` | full | Unbounded. |
| 4 | double | `Dbl` | simplified | Decimal mantissa and scale, not IEEE 754. |
| 4 | boolean, null | `Value.boolean`, `Value.null` | full | |
| 4.1 | Extensions RECOMMENDED to use the registries; representations MAY define other mechanisms that SHOULD be lossless | - | omitted | Registry process; extension properties are kept as unknown entries. |
| 5 | Table of document properties (`id`, `alsoKnownAs`, `controller`, `verificationMethod`, five relationships, `service`) and their value constraints | `coreDocumentProperties`, `checkDocument` | full | |
| 5 | Table of verification method properties (`id`, `controller`, `type`, `publicKeyJwk`, `publicKeyMultibase`) | `checkVM` | full | |
| 5 | Table of service properties (`id`, `type`, `serviceEndpoint`) | `checkService` | full | |
| 5.1.1 | `id` "MUST be a string that conforms to the rules in 3.1" | `Violation.idNotDid` | full | |
| 5.1.1 | `id` "MUST exist in the root map" | `Violation.idMissing`, `ex32_no_id` | full | Examples 31, 32 lack it (Observation 4). |
| 5.1.1 | `id` in a nested map does not denote the DID subject | `docId` | full | |
| 5.1.2 | `controller` "a string or a set of strings that conform to the rules in 3.1" | `controllerOk`, `ex11` | full | |
| 5.1.2 | Controller documents SHOULD contain relationships; their methods SHOULD be accepted as authoritative | `controllerVMs`, `controllerProofAccepted` | simplified | SHOULD read as an acceptance rule. |
| 5.1.3 | `alsoKnownAs` "MUST be a set where each item in the set is a URI conforming to [RFC3986]" | `Violation.alsoKnownAsNotSet`, `alsoKnownAsItemNotUri` | full | URI test is `Params.isUri`. |
| 5.1.3 | Reciprocal `alsoKnownAs` check (informal) | `akaReciprocated` | full | |
| 5.2 | `verificationMethod` "MUST be a set of verification methods ... expressed using a map" | `checkVerificationMethod` | full | |
| 5.2 | VM map "MUST include the id, type, controller, and specific verification material properties that are determined by the value of type" | `checkVM`, `Params.materialFor` | full | Which material a type needs is a parameter. |
| 5.2 | VM `id` "MUST be a string that conforms to the rules in Section 3.2" | `Violation.vmIdNotDidUrl` | simplified | Relative values absolutised first (Observation 5). |
| 5.2 | VM `type` "references exactly one verification method type"; SHOULD be registered | `Params.vmTypeOk` | parameter | |
| 5.2 | VM `controller` "MUST be a string that conforms to the rules in 3.1" | `Violation.vmControllerNotDid` | full | |
| 5.2 | Verification methods MAY include additional properties | `checkVM` | full | Ignored. |
| 5.2.1 | Verification material properties (registry) | `Params.materialProps` | parameter | |
| 5.2.1 | `publicKeyJwk` "MUST be a map representing a JSON Web Key that conforms to [RFC7517]" | `checkJwk`, `Params.jwkValid` | parameter | Default: a map with `kty`. |
| 5.2.1 | JWK "MUST NOT contain "d", or any other members of the private information class" | `Params.jwkPrivate`, `bad_vm` | full | List from the IANA registry. |
| 5.2.1 | RECOMMENDED: `kid` as fragment, `kid` as fingerprint | - | omitted | RFC 7638 thumbprint is cryptography. |
| 5.2.1 | `publicKeyMultibase` "MUST be a string representation of a [MULTIBASE] encoded public key" | `Params.multibaseKey` | parameter | Default: `z` + base58 (Observation 9). |
| 5.2.1 | "MUST NOT contain multiple verification material properties for the same material" | `Violation.vmMultipleMaterial`, `bad_vm`, `Params.sameMaterial` | parameter | Two distinct material properties that express the same material (`Params.sameMaterial`, default: any two) are a violation; which properties express the same material is registry knowledge and an argument. |
| 5.2.2 | Referring to a VM by URL; dereferencing and searching for a map with that `id` | `findVMIn`, `findVM`, `ex9_lookup` | full | Other documents through a parameter. |
| 5.3 | Verifier checks the VM is in the appropriate relationship; VMs not associated cannot be used for it | `verifyFor`, `verifyFor_requires_relationship`, `ex15_relationships` | full | |
| 5.3 | "If a referenced verification method is not in the latest DID Document ... invalid or revoked" | `revoked`, `revoked_not_verified`, `revocation` | full | |
| 5.3 | Other relationship properties MAY be used, SHOULD be registered | `Params.relationships` | parameter | |
| 5.3.1 | `authentication`: "MUST be a set of one or more verification methods", embedded or referenced | `checkRelationship`, `ex14_to_19_conform` | full | |
| 5.3.2 | `assertionMethod`: same | `checkRelationship` | full | |
| 5.3.3 | `keyAgreement`: same | `checkRelationship` | full | |
| 5.3.4 | `capabilityInvocation`: same | `checkRelationship` | full | |
| 5.3.5 | `capabilityDelegation`: same | `checkRelationship` | full | |
| 5.3.1-5.3.5 | Purpose of each relationship (authenticate, issue claims, key agreement, invoke, delegate) | `verifyFor` | simplified | Purpose is a relationship name; protocols not modelled. |
| 5.4 | `service` "MUST be a set of services, where each service is described by a map" | `checkServices` | full | |
| 5.4 | "Each service map MUST contain id, type, and serviceEndpoint properties" | `checkService` | full | |
| 5.4 | Service `id` "MUST be a URI conforming to [RFC3986]" | `Violation.serviceIdNotUri` | full | URI test is a parameter. |
| 5.4 | Producer MUST NOT produce, consumer MUST error on, multiple services with the same `id` | `Violation.serviceDuplicateId`, `service_rules` | full | |
| 5.4 | `type` "MUST be a string or a set of strings"; SHOULD be registered | `serviceTypeOk` | full | Registration omitted. |
| 5.4 | `serviceEndpoint` "a string, a map, or a set composed of one or more strings and/or maps"; strings "valid URIs ... and normalized" | `endpointOk`, `Params.uriNormalized` | full | Normalisation default: upper-case hex, no unreserved percent-encodings. |
| 6 / 6.1 | Representation MUST define deterministic production and consumption rules | `produceJ`, `consumeJ` | full | Functions, hence deterministic. |
| 6.1 | Representation "MUST be uniquely associated with an IANA-registered Media Type" | `RepresentationOk`, `didJsonRepr_ok` | parameter | Registry is a list. |
| 6.1 | Representation "MUST define fragment processing rules ... conformant with ... Fragment" | `Representation.fragmentRule`, `RepresentationOk` | full | |
| 6.1 | SHOULD use lexical representations; MAY use others; MAY define representation-specific entries; SHOULD register | - | omitted | Advice. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| 6.1 | Producer MUST take a data model and a representation-specific entries map | `produceJson`, `produceJsonLd` | full | |
| 6.1 | Producer MUST serialize all entries of the data model and the entries map | `ConformingProducer`, `produceMap_keys` | full | |
| 6.1 | Producer MUST return the Media Type string | `ConformingProducer` | full | |
| 6.1 | Producer MUST NOT produce non-conforming DIDs or DID documents | `ConformingProducer` | full | |
| 6.1 | Consumer MUST take a representation and the Media Type string | `consumeByMediaType` | full | |
| 6.1 | Consumer MUST determine the representation using the Media Type | `consumeByMediaType` | full | |
| 6.1 | Consumer MUST detect representation-specific entries known for the representation | `splitRoot`, `knownRseKeys` | full | |
| 6.1 | Consumer MUST add all non-representation-specific entries to the data model | `splitRoot` | full | |
| 6.1 | Consumer MUST return the data model and the entries map | `consumeJson` | full | |
| 6.1 | Consumer MUST produce errors when consuming non-conforming DIDs or DID documents | `ConformingConsumer` | full | |
| 6.2 | JSON representation defines no representation-specific entries | `consumeJson` | full | |
| 6.2.1 | Production rules for map, list, set, datetime, string, integer, double, boolean, null | `produceJ` | full | One function, nine cases. |
| 6.2.1 | "All entries of a DID document MUST be included in the root JSON Object" | `rootObject` | full | |
| 6.2.1 | Producer "MUST specify a media type of application/did+json" | `mtJson`, `ex21_roundtrip` | full | |
| 6.2.1 | INFRA serialisation and RFC 8259 number advice | `Json.print`, `printNum`, `print_example` | simplified | Printer written out; parser a parameter. |
| 6.2.2 | Consumption rules for JSON Object, Array, String, Number, true/false, null, with type hints | `consumeJ`, `Hint`, `docHint`, `consume_produce` | full | Numbers with exponent not modelled (Observation 10). |
| 6.2.2 | JSON Object with duplicate member names | `ConsumeError.duplicateKey` | simplified | Error chosen (Observation 11). |
| 6.2.2 | Root element "MUST be a JSON Object"; otherwise "MUST report an error" | `ConsumeError.rootNotObject`, `json_root_not_object` | full | |
| 6.3 | `@context` is a representation-specific entry, a string or a list of strings and maps | `contextValueOk` | full | |
| 6.3.1 | Production uses the JSON production rules | `produceJsonLd` | full | |
| 6.3.1 | "JSON-LD production MUST include the representation-specific @context entry" | `produceJsonLd` | full | Adds it when missing. |
| 6.3.1 | `@context` "MUST be the JSON String https://www.w3.org/ns/did/v1, or a JSON Array where the first item is" that string | `contextOk`, `ex22_ex23` | full | |
| 6.3.1 | Contexts SHOULD be registered; producer SHOULD NOT produce terms not defined via `@context` | `onlyDefinedTerms` | parameter | Term lists stand in for JSON-LD expansion. |
| 6.3.1 | Producer "MUST specify a media type of application/did+ld+json" | `mtJsonLd`, `ex30_jsonld` | full | |
| 6.3.2 | Consumption by the JSON consumption rules | `consumeJsonLd` | full | |
| 6.3.2 | Consumers "SHOULD drop all terms ... not defined via the @context" | `dropUndefined`, `ex17_jsonld_drops_material` | parameter | Term lists; full JSON-LD processing not modelled. |
| 7 | Resolvers MUST implement resolution for at least one method and return at least one conformant representation | `ConformingResolver.someRepresentation` | full | |
| 7.1 | `resolve` and `resolveRepresentation` signatures | `ResolveFn`, `ResolveReprFn` | full | |
| 7.1 | Input `did`: REQUIRED, MUST conform to 3.1, else `invalidDid` | `ResolveContract.invalidDid` | full | |
| 7.1 | Input `resolutionOptions`: REQUIRED metadata structure, MAY be empty | `resolveOptionsOk`, `reprOptionsOk` | full | |
| 7.1 | Output `didResolutionMetadata`: MUST NOT be empty on error; `error` on failure; `contentType` for `resolveRepresentation` | `ResolveContract`, `ResolveReprContract` | full | |
| 7.1 | Output `didDocument`: a conforming document whose `id` is the resolved DID on success; empty on failure | `ResolveContract.success`, `errorEmpty` | full | |
| 7.1 | Output `didDocumentStream`: the representation's byte stream on success, empty on failure | `ResolveReprContract`, `resolveRepr_stream` | full | Bytes read as a string. |
| 7.1 | Output `didDocumentMetadata`: metadata structure on success, empty on failure | `ResolveContract.metaOk`, `errorEmpty` | full | |
| 7.1.1 | `accept`: Media Type as ASCII string, only for `resolveRepresentation`, "MUST NOT be used with the resolve function" | `resolveOptionsOk`, `ex24_ex25` | full | |
| 7.1.2 | `contentType`: REQUIRED on success of `resolveRepresentation`, MUST NOT be present for `resolve`, ASCII | `ResolveContract.noContentType`, `ResolveReprContract.success` | full | |
| 7.1.2 | `error`: REQUIRED on error, single keyword ASCII string; `invalidDid`, `notFound`, `representationNotSupported` | `isKeyword`, `resolve_errors`, `resolveRepr_unsupported` | full | Registry of further values omitted. |
| 7.1.3 | `created`: SHOULD; normalised XML datetime | `docMetaOk`, `docMetaFor` | full | |
| 7.1.3 | `updated`: SHOULD; same format; omitted if never updated | `docMetaOk`, `resolve_version1` | full | |
| 7.1.3 | `deactivated`: MUST be `true` when deactivated; if included otherwise, `false` | `docMetaFor`, `resolve_deactivated` | full | |
| 7.1.3 | `nextUpdate`: same format as `created` | `docMetaOk` | full | |
| 7.1.3 | `versionId`: SHOULD; ASCII string | `docMetaOk` | full | |
| 7.1.3 | `nextVersionId`: ASCII string | `docMetaOk` | full | |
| 7.1.3 | `equivalentId`: set of DIDs of the same method, guaranteed by the method | `docMetaOk`, `VdrWf` | simplified | Guarantee is a registry assumption. |
| 7.1.3 | `canonicalId`: a DID of the same method, guaranteed by the method | `docMetaOk`, `VdrWf` | simplified | Same. |
| 7.2 | `dereference` signature; all conforming resolvers implement it | `DerefFn` | simplified | Separate conformance class kept (Observation 12). |
| 7.2 | Input `didUrl`: complete DID URL including fragment, REQUIRED, else `invalidDidUrl` | `DerefContract.invalidDidUrl` | full | |
| 7.2 | Input `dereferenceOptions`: REQUIRED metadata structure, MAY be empty | `reprOptionsOk` | full | |
| 7.2 | Output `dereferencingMetadata`: MUST NOT be empty on error; `error` on failure | `DerefContract.errorKeyword` | full | |
| 7.2 | Output `contentStream`: the resource on success, empty on failure | `DerefContract.successContent`, `errorEmpty` | full | |
| 7.2 | Output `contentMetadata`: `didDocumentMetadata` when the content is a DID document; empty on failure | `DerefContract.documentMeta`, `deref_document` | full | |
| 7.2 | The dereferencing algorithm itself (DID Resolution document) | `refDeref`, `pathDeref` | parameter | Reference behaviour for fragments, `service`, `relativeRef`, versions. |
| 7.2.1 | `accept`: Media Type, ASCII | `reprOptionsOk` | full | |
| 7.2.2 | `contentType`: Media Type of the content stream, ASCII | `DerefContract.contentTypeAscii` | full | |
| 7.2.2 | `error`: single keyword ASCII string; `invalidDidUrl`, `notFound` | `deref_errors` | full | |
| 7.3 | Metadata structure: a map; names strings; values string, map, list, set, boolean, null, recursively | `metadataOk`, `metadata_types` | full | |
| 7.3 | Registered properties MUST define value type; RECOMMENDED strings | - | omitted | Registry. |
| 7.3 | "The entire metadata structure MUST be serializable according to the JSON serialization rules" | `produceJ` | full | Every allowed value has a JSON form by construction. |
| 8.1 | "MUST define exactly one method-specific DID method name" | `MethodSpec.name`, `MethodSyntaxOk.name_ok` | full | |
| 8.1 | MUST specify how to generate the method-specific-id; formats MUST comply with the ABNF | `MethodSyntaxOk.formats_ok`, `generate_ok`, `didOf_isDid` | full | |
| 8.1 | MUST define sensitivity and normalisation of the method-specific-id | `MethodSpec.normalize` | parameter | |
| 8.1 | method-specific-id unique within the method; DIDs globally unique | `MethodSyntaxOk.unique`, `generated_dids_distinct`, `same_method_unique` | full | |
| 8.1 | Method name SHOULD be registered | - | omitted | Registry. |
| 8.1 | Methods using path, query, fragment MUST restrict within the ABNF | `MethodSyntaxOk.path_restricts`, `query_restricts`, `fragment_restricts` | full | |
| 8.2 | MUST specify Create, Read/Resolve, Update, Deactivate | `MethodOps` | full | |
| 8.2 | MUST define how authorization is performed, including cryptographic operations | `MethodOpsOk.update_auth`, `deactivate_auth`, `exampleAuthorized` | simplified | Authorisation as a predicate; toy method uses `capabilityInvocation`. |
| 8.2 | Read MUST produce a conforming resolution result | `MethodOpsOk.read_ok`, `exampleOps_ok` | full | |
| 8.2 | Operations keep the registry well formed | `MethodOpsOk.create_wf`, `update_wf`, `deactivate_wf` | simplified | Well-formedness is the modelling choice of `VdrWf`. |
| 8.3 | Security Considerations MUST follow RFC 3552, document eight attack forms, residual risks, integrity, authentication, uniqueness policy, endpoint authentication, DLT topology, protected portions | `SecuritySection`, `AttackForm` | simplified | Booleans; content not checkable. |
| 8.3 | SHOULD clauses (other attacks, labels, DLT burdens, service privacy) | - | omitted | |
| 8.4 | Privacy Considerations MUST discuss each applicable RFC 6973 section 5 topic | `PrivacySection`, `PrivacyTopic` | simplified | Booleans. |
| 9, 10 | Security and privacy considerations | - | informative | Non-normative. |
| A | Further examples (proving, encrypting) | - | informative | Non-normative; uses Verifiable Credentials and JWE. |
| B.9 | DID subject is (or is not) the DID controller | `subjectIsController`, `ex11` | simplified | Equivalence arc of Figure 10 not expressible. |
| B.11 | DID subject immutable for the lifetime of the document | `idImmutable`, `VdrWf.idImmutable`, `exampleUpdate_keeps_id` | full | |
| B (other) | Architectural diagrams and discussion | - | informative | Architectural diagrams and discussion; no requirement. |
| C, D, F | Revision history, acknowledgements, references | - | informative | Revision history, acknowledgements, references; no requirement. |
| E.1 | `application/did+json`: extension `.didjson`, fragments per Fragment | `didJsonRepr`, `didJsonRepr_ok` | full | |
| E.2 | `application/did+ld+json`: extension `.didjsonld`, fragments per JSON-LD | `didLdJsonRepr` | parameter | JSON-LD fragment rules a parameter. |

## Validation

- Syntax: Figure 1, Examples 2 to 8 (paths, queries, fragments, `service`, `relativeRef`, `versionTime`), six non-DIDs and three unusual DIDs, all by `decide +kernel` (`fig1_did`, `ex2_path` to `ex8`, `not_dids`, `odd_dids`).
- RFC 3986 5.4: 27 of the normal and abnormal examples of the RFC, with the RFC's answers (`rfc3986_examples`).
- Relative DID URLs: Example 9's stated result `did:example:123456789abcdefghi#key-1` (`ex9_relative`).
- Documents: Examples 1, 9, 10, 11, 13, 14 to 19, 20, 30 check with no violations; Example 17 without `@context`; Examples 31/32 report `idMissing`; hand-made violating documents for JWK private members, double material, duplicate service ids, non-normalised endpoints, empty relationships.
- Representations: Example 21 produced as JSON and consumed back; Examples 22 and 23; Example 30 through JSON-LD and back; JSON number and string printing; root-not-object error.
- Resolution: a registry with two versions of one DID and one deactivated DID: `created`, `updated`, `nextUpdate`, `nextVersionId`, `deactivated`, `versionTime` selection, the `notFound`/`invalidDid`/`representationNotSupported` errors, the byte stream of a small document; Examples 24 to 29 as metadata structures; dereferencing of Examples 3, 4/5 style fragments, 6 and 8 (`ex8_deref`: `https://example.com/resume.pdf`), errors `invalidDidUrl` and `notFound`; the reference resolver over this registry is proved conforming (`exResolver_conforming`).
- Axioms: `#print axioms` on 19 main theorems and checks (scratch file outside the repository) shows only `propext`, `Classical.choice`, `Quot.sound`.
- Not checked: Example 12 (placeholders only), Examples 33 to 38 (other specifications), the CBOR box of Figure 4.

## Stated claims not proved

- JSON text: that an RFC 8259 parser inverts `Json.print` (stated as the field `JsonParser.parse_print` of a parameter, not proved for any parser).
- That `parseDateTime` inverts `printUtc` for all normalised datetimes (checked on examples only).
- That a DID document survives JSON-LD expansion and compaction (JSON-LD processing is a parameter; only the term-dropping rule is modelled).
- 6.1 "deterministic": holds because production is a function; no statement about byte-level canonical forms.
- 8.1 global uniqueness across methods follows from distinct method names (`same_method_unique`, `generated_dids_distinct`); uniqueness inside a method is an assumption of `MethodSyntaxOk`.
- Security and privacy claims of Sections 9 and 10.

## Observations

1. "did = "did:" method-name ":" method-specific-id" (3.1). ABNF string literals are case-insensitive (RFC 5234 2.3), so `DID:example:123` matches the rule as written, while the data model and examples use lower case and 8.1 asks for lower-case method names. Choice: the prefix is matched case-sensitively. Rating: narrow (ambiguity).
2. Examples 1, 9, 12 and 13 lack a comma after the closing `]` of `@context`; Example 11 has a trailing comma before `}`. All are invalid JSON as printed. Choice: encoded as intended. Rating: narrow (example).
3. "The authority is a combination of <method-name>:<method-specific-id>" and "Relative DID URLs MAY contain relative path components" (3.2.2). Under RFC 3986 a DID has no authority (`//` is absent) and its path is `example:123`; resolving `/path` gives `did:/path`, and `key-1` gives `did:key-1`, neither a DID URL (`relative_path_breaks`). Reading the authority as the text says, RFC 3986 5.3 recomposition writes `did://example:123...`, so even Example 9 fails (`spec_reading_breaks`). Choice: RFC reading as the reference; fragment and query references work. Rating: possible defect in normative text.
4. Examples 31 and 32 (Appendix A) have no `id`, so as printed they are not conforming DID documents (`ex32_no_id`); Figure 4's data model box writes `"id" → "example:123"` while its JSON boxes write `did:example:123` (`fig4_id`). Rating: narrow (example).
5. Section 5 tables require verification method `id` and relationship references to conform to the DID URL syntax of 3.2, but Example 9 uses `"#key-1"`. Choice: relative values are resolved against the document's DID before the check (`absUrl`). Rating: narrow (ambiguity).
6. "If present, the associated value MUST be an ASCII string and MUST use percent-encoding for certain characters" (3.2.1 `relativeRef`). A raw query value is always ASCII under the ABNF, so the ASCII rule only constrains the decoded value, which is not said; "certain characters" are not named. Choice: parameter values are taken as they appear, not decoded. Rating: narrow (ambiguity).
7. Example 17 has only `https://www.w3.org/ns/did/v1` as `@context`, which defines neither `publicKeyMultibase` nor `X25519KeyAgreementKey2019`; a JSON-LD consumer following "SHOULD drop all terms from a DID document that are not defined via the @context" (6.3.2) drops the key material and the document no longer conforms (`ex17_jsonld_drops_material`). Rating: narrow (example).
8. "A date and time value that is capable of losslessly expressing all values expressible by a dateTime" (4) and "A serialization format for the conforming document is deterministic, bi-directional, and lossless" (1.4), but JSON production writes a datetime "normalized to UTC 00:00:00 and without sub-second decimal precision" (6.2.1). Two different datetimes produce the same JSON (`datetime_lossy`), and the timezone is lost. Choice: production normalises and truncates; a datetime without timezone is read as UTC; the round trip theorem holds for values already normalised. Rating: possible defect in normative text.
9. "This parameter is non-normative. If present, the associated value MUST be an ASCII string" (3.2.1 `hl`) and "This feature is non-normative. If present, the value MUST be a string representation of a [MULTIBASE] encoded public key" (5.2.1). Choice: both checked as stated. Rating: narrow (ambiguity).
10. "integer: A JSON Number without a decimal or fractional component" and "double: A JSON Number with a decimal and fractional component" (6.2.2). Numbers with exponent (`1e3`) fit neither row clearly. Choice: JSON numbers without exponent; a fraction part gives a double unless the hint says otherwise. Related: without a type hint a JSON array is consumed as a list, so a set under an unregistered property comes back as a list (`unknown_set_becomes_list`); the round trip is lossless only for properties whose types the consumer knows. Rating: narrow (ambiguity).
11. 6.2.2 does not say what to do with a JSON Object that repeats a member name (RFC 8259 allows it, a data model map forbids it). Choice: consumption error. Rating: narrow (ambiguity).
12. "All conforming DID resolvers implement the DID URL dereferencing function" (7.2, as `dereference(didUrl, dereferenceOptions)`) while 1.4 lists the DID URL dereferencer as its own conformance class, and the input list names the second argument `dereferencingOptions`. Choice: separate classes. Rating: narrow (ambiguity).
13. The errata link of the document ("Errata exists.") returns 404. Rating: none.
