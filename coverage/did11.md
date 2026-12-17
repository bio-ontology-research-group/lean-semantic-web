# Decentralized Identifiers (DIDs) v1.1, with the did:key and did:web methods: Lean translation coverage

## Documents

- Decentralized Identifiers (DIDs) v1.1, W3C Candidate Recommendation Snapshot, 5 March 2026, https://www.w3.org/TR/did-1.1/ (this version https://www.w3.org/TR/2026/CR-did-1.1-20260305/; fetched 12 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/did11/src/did-1.1.html`, text copy `did-1.1.txt`). Main document: sections 1 to 9 and appendices A to F; covered completely. A Candidate Recommendation has no errata page; none was used.
- The did:key Method v0.9, W3C Credentials Community Group draft (`specStatus: CG-DRAFT`, no publication date; served copy last modified 2 Nov 2025), https://w3c-ccg.github.io/did-key-spec/ (fetched 12 Dec 2026; `src/did-key.html`, `did-key.txt`). A community-group draft, not a W3C standard.
- did:web Method Specification, W3C Credentials Community Group draft (`specStatus: unofficial`, no date; served copy last modified 8 May 2026), https://w3c-ccg.github.io/did-method-web/ (fetched 12 Dec 2026; `src/did-web.html`, `did-web.txt`). A community-group draft written against DID 1.0; here read against the DID 1.1 model.
- Delegated to other documents (parameters): Controlled Identifiers v1.0 (everything DID 1.1 does not restate; `Params.cidConforming`), the WHATWG URL Standard (`Params.isUrl`), Multibase public keys (`Params.isMultibaseKey`), JSON Web Keys (`Params.isJwk`), XML Schema 1.1 datetime and double (type parameters `DT`, `DB` and `Codecs`), JSON-LD processing (only the `@context` rules and the term-dropping rule, with `ContextTerms`), the SHA-256 digest of the base context (`BaseContextLoader`), IANA registration and fragment rules of a representation, the CID 1.0 fragment resolution (`FragmentResolution`), DID method behaviour (`MethodSpec`, `MethodOps`), the cryptography of did:key (`KeyCrypto`), and HTTP, DNS and TLS for did:web (`Web`).
- Lean: `LeanSemanticWeb/Specs/Did11.lean` and the parts in `LeanSemanticWeb/Specs/Did11/` (Syntax, SyntaxProofs, Relative, DataModel, Properties, Representations, Methods, Examples, DidKey, DidWeb), namespace `LeanSemanticWeb.Specs.Did11` (sub-namespaces `DidKey`, `DidWeb`). No other module of the repository is imported and nothing was copied from one; the DID 1.0 module (`DidCore`) was read only to compare observations.

## Summary

- 200 items in the inventory: 123 full, 28 simplified, 25 parameter, 3 omitted, 21 informative.
- 3,204 lines of Lean in 12 files; 124 theorems, no `example`.
- Main results: the executable DID and DID URL recognisers equal the ABNF (`isDidL_iff`, `isDidUrlL_iff`); JSON consumption inverts JSON production for every value that fits its data model type (`consume_produce`); the JSON producer and consumer meet the 6.1 requirements (`produceJson_conforming`, `consumeJson_conforming`); RFC 3986 reference resolution reproduces RFC 3986 5.4 examples and Example 6; Examples 1-15 and Figure 3 are checked; did:key meets the formal parts of 7.1 (`didKey_syntax_reqs`, so every did:key identifier is a DID, `didKey_is_did`), its algorithms decode the eight test-vector keys of the supported key types and rebuild the spec's Ed25519/X25519 document; did:web's DID-to-URL examples and a create/read/deactivate cycle are checked.
- Limits in plain words:
  1. Much of DID 1.1 now lives in Controlled Identifiers v1.0, which is a parameter here: only the restrictions DID 1.1 adds (DID syntax for `id` and `controller`, DID URL syntax for verification method ids, the property tables) are checked, so a document accepted here may still break a CID rule.
  2. URL validity, Multibase keys, JWKs, XSD datetimes and doubles, JSON-LD processing, cryptography, HTTP and TLS are parameters; the defaults used in the checks are rough stand-ins, and the JSON text level (RFC 8259 parsing) is not modelled at all, only JSON trees.
  3. The duties a DID method specification has to "define", "document" or "discuss" (7.1-7.4) are recorded as checklists of yes/no fields; they cannot be checked from a model.

## Coverage table

### DID 1.1 (main document)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1-1.3, 1.5 | Introduction, example, design goals, architecture, audience | - | informative | Non-normative. |
| 1.4 | BCP 14 keywords; non-normative parts | - | informative | Reading convention. |
| 1.4 | Conforming DID | `conformingDid`, `isDidL_iff` | full | |
| 1.4 | Conforming DID document | `conformingDocument`, `checkDocument` | full | Relative to `Params`. |
| 1.4 | "deterministic, bi-directional, and lossless" serialization | `consume_produce` | simplified | Lossless only for values that fit their hint and normalised datetimes (Observation 4). |
| 1.4 | Conforming producer | `ConformingProducer`, `produceJson_conforming` | full | |
| 1.4 | Conforming consumer | `ConformingConsumer`, `consumeJson_conforming` | full | |
| 1.4 | Conforming DID method | `ConformingMethod` | simplified | Prose duties as checklists. |
| 2 | DID path, DID query, DID fragment | `didUrlParts?`, `DidUrlParts` | full | Section 2 is non-normative; used for the components. |
| 2 | Other terminology | - | informative | Non-normative definitions. |
| 3.1 | RFC 5234 `ALPHA`, `DIGIT`, `HEXDIG` | `isALPHA`, `isDIGIT`, `isHEXDIG` | full | |
| 3.1 | `did` | `Did`, `isDidL`, `isDidL_iff` | full | `"did:"` read as lower case (Observation 8). |
| 3.1 | `method-name` | `MethodName`, `methodNameB_iff` | full | |
| 3.1 | `method-char` | `isMethodChar` | full | |
| 3.1 | `method-specific-id` | `Msid`, `msidB_iff` | full | |
| 3.1 | `idchar` | `Idchar`, `idPlain` | full | |
| 3.1 | `pct-encoded` | `Tok.pct` | full | |
| 3.1 | "All DIDs MUST conform to the DID Syntax ABNF Rules" | `conformingDid` | full | |
| 3.2 | `did-url` | `DidUrl`, `isDidUrlL`, `isDidUrlL_iff` | full | |
| 3.2 | `path-abempty`, `segment`, `pchar` (RFC 3986) | `PathAbempty`, `Segment`, `Pchar`, `pathAbemptyB_iff` | full | |
| 3.2 | `query` (RFC 3986 3.4) | `Query`, `query_iff` | full | |
| 3.2 | `fragment` (RFC 3986 3.5) | `Fragment`, `query_iff` | full | Same rule as `query`. |
| 3.2 | "All DID URLs MUST conform"; methods can restrict | `isDidUrl`, `MethodSyntaxReqs` | full | |
| 3.2 | Semicolon reserved (note) | `usesSemicolon`, `semicolon_allowed` | full | Non-normative note. |
| 3.2 | Query comparison and fragment interpretation notes | - | informative | Advice. |
| 3.2.1 | Definition of a relative DID URL | `isRelativeDidUrl` | full | |
| 3.2.1 | "MAY contain relative path components, query parameters, and fragment identifiers" | `resolveRelativeDidUrl`, `relative_path_breaks` | full | Path references give non-DID results (Observation 1). |
| 3.2.1 | "the algorithm specified in RFC3986 Section 5 ... MUST be used" | `parseUriRef`, `transformRef`, `mergePaths`, `removeDotSegments`, `recompose`, `rfc3986_normal_examples` | full | `rds` uses fuel (input length + 1, each step consumes input). |
| 3.2.1 | Base URI: the DID; scheme `did`; authority `<method-name>:<method-specific-id>` | `didBaseRfc`, `didBaseSpec`, `spec_reading_breaks` | simplified | Both readings modelled (Observation 1). |
| 4 | A DID document is a map of entries with string keys | `Value.map` | full | |
| 4 | Table: map | `Value.map`, `Value.wf` | full | "no key appearing twice". |
| 4 | Table: list | `Value.list` | full | |
| 4 | Table: set | `Value.set`, `Value.wf` | full | "does not contain the same item twice". |
| 4 | Table: datetime | `Value.datetime` (`DT`) | parameter | XSD 1.1 dateTime. |
| 4 | Table: string | `Value.string` | simplified | Lean strings are Unicode scalar values, INFRA strings are code units (lone surrogates not representable). |
| 4 | Table: integer | `Value.integer` | full | |
| 4 | Table: double | `Value.double` (`DB`) | parameter | XSD double. |
| 4 | Table: boolean | `Value.boolean` | full | |
| 4 | Table: null | `Value.null` | full | |
| 4 | "ordering of a map or set is not important" | `sameUpToOrder`, `Value.sameUO`, `set_order_irrelevant` | full | Fuel = sizes of the values. |
| 4.1 | Extensions RECOMMENDED in the DID Extensions repository | `ExtensionsRepository.termsRegistered` | parameter | The DID Extensions repository is an argument (`ExtensionsRepository`); the recommendation is that every extension term is listed in it. |
| 4.1 | Other extension mechanisms SHOULD convert losslessly and map into the data model | - | omitted | Prose about mechanisms not modelled. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| 5 | A DID document is an extension of a CID 1.0 document | `Params.cidConforming` | parameter | |
| 5 | Table: `id` (required, DID) | `checkDocumentWith` | full | |
| 5 | Table: `controller` (DID or set of DIDs) | `checkDocumentWith` | full | |
| 5 | Table: `alsoKnownAs` (set of URL or DID strings) | `checkDocumentWith` | full | URL syntax is a parameter. |
| 5 | Table: `service` (set of service maps) | `checkService` | full | |
| 5 | Table: `verificationMethod` (set of verification method maps) | `checkVerificationMethod` | full | |
| 5 | Table: `authentication` | `relationshipOk`, `checkRelRef` | full | String elements read as DID URL or relative DID URL (Observation 2). |
| 5 | Table: `assertionMethod` | `relationshipOk` | full | As above. |
| 5 | Table: `keyAgreement` | `relationshipOk` | full | As above. |
| 5 | Table: `capabilityInvocation` | `relationshipOk` | full | As above. |
| 5 | Table: `capabilityDelegation` | `relationshipOk` | full | As above. |
| 5 | VM table: `id` | `vmIdOk` | full | With 5.2 (a) (Observation 5). |
| 5 | VM table: `type` (string) | `checkVerificationMethod` | full | |
| 5 | VM table: `controller` (DID) | `checkVerificationMethod` | full | |
| 5 | VM table: `publicKeyMultibase` | `Params.isMultibaseKey` | parameter | CID 2.2.2. |
| 5 | VM table: `publicKeyJwk` | `Params.isJwk` | parameter | CID 2.2.3. |
| 5 | Service table: `id` | `checkService` | full | With 5.4 (Observation 6). |
| 5 | Service table: `type` (string or set of strings) | `checkService` | full | |
| 5 | Service table: `serviceEndpoint`; "Each string value MUST be a valid URL" | `serviceEndpointOk`, `service_rules` | full | URL syntax is a parameter. |
| 5.1.1 | DID subject: `id` property, extended to DIDs | `checkDocumentWith` | full | |
| 5.1.1 | Intermediate representations (note) | - | informative | Note. |
| 5.1.2 | DID controller; authorization defined by the method | `checkDocumentWith`, `MethodOps.authorized` | full | |
| 5.1.3 | Subject and controller ids cannot use query or fragment | `did_no_query_fragment`, `subject_id_no_query_fragment`, `identifier_restrictions` | full | |
| 5.1.3 | Fragment ids expected unique | `fragmentsUnique`, `fragments_unique_check` | full | Not a MUST. |
| 5.2 | Verification methods per CID 2.2 with (a) id DID URL or relative, (b) controller DID | `checkVerificationMethod` | full | CID part is a parameter. |
| 5.3 | Verification relationships per CID 2.3 | `relationshipOk`, `Params.cidConforming` | parameter | Only the shape is checked; meaning is CID's. |
| 5.4 | Services per CID 2.1.4; ids by 3.1 or 3.2 | `checkService` | full | |
| 6 | Production and consumption; one JSON representation | `produceJson`, `consumeJson` | full | |
| 6.1 | Other representations must be properly specified | - | informative | Prose. |
| 6.1 | Rep: deterministic production and consumption rules for all data types | `Representation` | full | Functions are deterministic. |
| 6.1 | Rep: unique IANA-registered media type | `RepresentationReqs.media` | parameter | |
| 6.1 | Rep: fragment processing rules | `RepresentationReqs.fragments` | parameter | |
| 6.1 | Rep: SHOULD lexical forms; MAY others if lossless | `RepresentationReqs.lossless`, `Codecs.Lawful` | simplified | |
| 6.1 | Rep: MAY representation-specific entries map | `Rse` | full | |
| 6.1 | Rep: SHOULD register | `ExtensionsRepository.representationRegistered` | parameter | Predicate on the repository parameter. |
| 6.1 | Producer: takes data model and entries map; MAY options | `produceJson` | full | |
| 6.1 | Producer: serialises all entries with the data type rules | `rootObject`, `consume_produce` | full | |
| 6.1 | Producer: returns the media type | `produceJson_conforming` | full | |
| 6.1 | Producer: MUST NOT produce non-conforming DIDs or documents | `produceJson_conforming` | full | |
| 6.1 | Consumer: takes representation and media type | `consumeJson` | full | |
| 6.1 | Consumer: determines the representation by media type | `consumeJson_conforming` | full | |
| 6.1 | Consumer: detects representation-specific entries of all known representations | `consumeJson` (`knownRse`) | simplified | The list of known entries is an argument; the core knows `@context`. |
| 6.1 | Consumer: adds all other entries to the data model | `consumeJson` | full | |
| 6.1 | Consumer: errors on non-conforming input | `consumeJson_conforming` | full | |
| 6.1 | Conversion between representations (note) | - | informative | Note. |
| 6.2.1 | Production: map → JSON Object | `produceJ` | full | |
| 6.2.1 | Production: list → JSON Array | `produceJ` | full | |
| 6.2.1 | Production: set → JSON Array | `produceJ` | full | |
| 6.2.1 | Production: datetime → normalised XML datetime string | `Codecs.printDatetime` | parameter | |
| 6.2.1 | Production: string → JSON String | `produceJ` | full | |
| 6.2.1 | Production: integer → Number without fraction | `produceJ`, `JNum.ofInt` | full | |
| 6.2.1 | Production: double → Number with fraction | `Codecs.doubleToJson`, `Codecs.Lawful.double_frac` | parameter | |
| 6.2.1 | Production: boolean → JSON Boolean | `produceJ` | full | |
| 6.2.1 | Production: null → JSON null | `produceJ` | full | |
| 6.2.1 | "All entries ... MUST be included in the root JSON Object" | `rootObject` | full | |
| 6.2.1 | Producer MUST specify media type `application/did` | `produceJson` | full | |
| 6.2.1-6.2.2 | INFRA and RFC 8259 alignment advice | - | informative | Advice. |
| 6.2.2 | Consumption: JSON Object → map | `consumeJ` | simplified | Repeated member names keep the last value (Observation 7). |
| 6.2.2 | Consumption: Array, entry list or unknown → list | `consumeJ` | full | |
| 6.2.2 | Consumption: Array, entry set → set | `consumeJ` | full | Repeated items dropped (INFRA append). |
| 6.2.2 | Consumption: String, entry datetime → datetime | `Codecs.parseDatetime` | parameter | |
| 6.2.2 | Consumption: String, entry string or unknown → string | `consumeJ` | full | |
| 6.2.2 | Consumption: Number without fraction → integer | `consumeJ` | full | |
| 6.2.2 | Consumption: Number with fraction, or entry double → double | `consumeJ`, `Codecs.doubleOfJson` | full | Value conversion via the codec. |
| 6.2.2 | Consumption: Boolean → boolean | `consumeJ` | full | |
| 6.2.2 | Consumption: null → null | `consumeJ` | full | |
| 6.2.2 | JSON type not matching the entry's data model type | `consumeJ` | simplified | Falls back to the "unknown" row; Section 5 catches type errors (Observation 7). |
| 6.2.2 | Root MUST be a JSON Object for `application/did`, else error | `consumeJson`, `consume_errors` | full | |
| 6.2.2 | JSON text (RFC 8259) | - | informative | The sentence is not in the saved text of DID 1.1 (no "JSON text" occurs); the text only advises alignment with RFC 8259 number precision. |
| 6.2.3 | Same semantics with or without JSON-LD processing | - | omitted | JSON-LD processing not modelled. |
| 6.2.3 | `@context` MUST be specified for JSON-LD processing | `produceJsonLd`, `jsonld_needs_context` | full | |
| 6.2.3 | `@context` is a string or a list of strings and maps | `contextShapeOk` | full | |
| 6.2.3 | Serialised by the JSON production rules | `produceJsonLd` | full | |
| 6.2.3 | `@context` value: the v1.1 URL or an array starting with it | `contextJsonOk`, `example10_11_context` | full | |
| 6.2.3 | Contexts and terms SHOULD be registered | `ExtensionsRepository.contextsAndTermsRegistered` | parameter | Predicate on the repository parameter. |
| 6.2.3 | Producer SHOULD NOT produce undefined terms | `onlyDefinedTerms`, `ContextTerms` | simplified | Top-level terms only. |
| 6.2.3 | JSON-LD producer MUST specify `application/did` | `produceJsonLd` | full | |
| 6.2.3 | Consumers SHOULD drop undefined terms | `dropUndefinedTerms` | simplified | Top-level terms only. |
| 6.2.4 | Base context treated as already retrieved; its SHA-256 digest | `BaseContextLoader`, `baseContextDigest` | parameter | Hash function and file content are parameters. |
| 6.2.4 | Protecting other linked resources (best practice) | - | informative | Advice. |
| 6.3 | Media types SHOULD be used; one media type `application/did` | `mediaTypeDid` | full | |
| 6.3.1 | Lower-precision media type heuristic | `looksLikeDidDocument`, `example9_json` | full | Non-normative. |
| 7 | Introduction | - | informative | Introduction of Section 7; states no requirement. |
| 7.1 | Exactly one method name per the `method-name` rule | `MethodSyntaxReqs.name` | full | |
| 7.1 | MUST specify how to generate the method-specific-id | `MsidUnique` (generator function) | simplified | Only that a generator exists. |
| 7.1 | MUST define sensitivity and normalization | `MethodSpec.caseSensitive`, `normalize` | simplified | Fields; content unchecked. |
| 7.1 | method-specific-id unique within the method | `MsidUnique` | full | |
| 7.1 | Generated DIDs globally unique | `dids_unique` | full | Proved from uniqueness within the method. |
| 7.1 | SHOULD register the method | `ExtensionsRepository.methodRegistered`, `MethodSpec.registered` | parameter | Predicate on the repository parameter (the Boolean field is kept). |
| 7.1 | MAY define several method-specific-id formats | `MethodSpec.msidFormats` | full | |
| 7.1 | Colons comply with the `method-specific-id` rule | `MethodSyntaxReqs.formats`, `method_did_conforms` | full | |
| 7.1 | MAY restrict paths, queries, fragments | `MethodSyntaxReqs.path`, `query`, `fragment` | full | |
| 7.2 | MUST define authorization | `MethodOps.authorized` | simplified | Field. |
| 7.2 | MUST specify create | `MethodOps.create` | simplified | Field. |
| 7.2 | MUST specify resolve, including authenticity | `MethodOps.resolve`, `verifyAuthentic` | simplified | Fields. |
| 7.2 | MUST specify update or state it is impossible | `MethodOps.update` | simplified | `none` = impossible. |
| 7.2 | MUST specify deactivate or state it is impossible | `MethodOps.deactivate` | simplified | `none` = impossible. |
| 7.2 | Returned DID documents fully conformant | `MethodOpsReqs` | full | |
| 7.3 | Security section MUSTs (RFC 3552, eight attacks, residual risks, integrity, authentication, unique assignment, endpoint authentication, topology, protected portions) | `SecuritySection.mustOk`, `requiredAttacks` | simplified | Checklist. |
| 7.3 | Security section SHOULDs (other attacks, secrets labelled, signatures, P2P burdens, new auth service types) | `SecuritySection` | simplified | Checklist fields, not in `mustOk`. |
| 7.4 | Privacy section: RFC 6973 Section 5 subsections | `PrivacySection.mustOk`, `rfc6973Topics` | simplified | Checklist. |
| 8, 9 | Security and privacy considerations | - | informative | Non-normative. |
| A, B, C, D | Examples, architecture, history, acknowledgements | - | informative | Non-normative; A.1 examples are checked (Validation). |
| E.1 | `application/did` registration template | `applicationDid`, `applicationDid_name` | full | |
| E.1 | Fragment identifiers: JSON-LD rules, CID 1.0 3.4 fragment resolution | `FragmentResolution`, `simpleFragmentResolution` | parameter | A simple instance is given. |

### did:key Method v0.9 (CCG draft)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Syntax | `did-key-format`, `mb-value` | `isDidKeyFormat`, `isMbValue` | full | |
| Syntax | `MULTIBASE(base58-btc, MULTICODEC(type, raw bytes))` | `encodeMultibase`, `b58Encode`, `b58Decode`, `varintEncode`, `varintDecode` | full | Fuel on the digit loops. |
| Syntax | base64url form `MULTIBASE(base64url, ...)` | - | omitted | Accepted by the ABNF, rejected by Document Creation; not decoded (Observation 12). |
| Operations | Purely generative; no registry | `documentCreation` | full | |
| Create | Generate a key pair and encode the public key | `KeyCrypto` | parameter | Key generation not modelled. |
| Document Creation | Option defaults (experimental false, default context v1) | `recommendedOptions` | full | |
| Document Creation | Split into scheme, method, version, multibaseValue (version 1 if three parts) | `splitColon`, `documentCreation` | full | |
| Document Creation | Validity checks, `invalidDid` | `documentCreation`, `version_component`, `base64url_rejected` | full | |
| Document Creation | Signature verification method; `id`; `verificationMethod`; four relationships | `documentCreation`, `tv_document` | full | |
| Document Creation | Encryption key derivation branch, `keyAgreement` | `documentCreation` | full | |
| Document Creation | `@context` from Context Creation | `documentCreation` | full | |
| Document Creation | "Any alternative algorithm ... equivalent result" | - | informative | A permission ("can be used"), not a requirement. |
| Signature Method | Decode, key length table (five rows), `invalidPublicKeyLength` | `signatureMethod`, `signatureKeyLengths`, `checkLength` | full | Unlisted codecs raise `invalidPublicKeyLength` (Observation 14). |
| Signature Method | Proper key encoding, `invalidPublicKey` | `KeyCrypto.validPublicKey` | parameter | |
| Signature Method | `id` = identifier # ..., `invalidDidUrl` | `signatureMethod` | simplified | Uses multibaseValue as the examples do (Observation 10). |
| Signature Method | Format known / allowed, `unsupportedPublicKeyType`, `invalidPublicKeyType` | `finishMethod`, `experimental_types` | full | |
| Signature Method | `type`, `controller`, `invalidDid`; `publicKeyMultibase` or `publicKeyJwk` | `finishMethod` | full | |
| Decode Public Key | base58-btc decode, varint header, remaining bytes | `decodePublicKey`, `test_vector_codecs` | full | Undecodable input raises `invalidDid` (Observation 18). |
| Encode JWK | JWK per JOSE RFCs, no `d` | `KeyCrypto.encodeJwk` | parameter | |
| Encryption Method | Length table (0xec, 32) | `encryptionMethod`, `encryptionKeyLengths` | full | |
| Encryption Method | multibaseValue = `z` + base58(codec ++ raw) | `encodeMultibase` | full | Codec as varint (Observation 17). |
| Encryption Method | `id`, format checks, `type`, `controller`, key material | `encryptionMethod`, `finishMethod` | full | |
| Derive Encryption Key | Ed25519 → X25519 (OSCORE 2.4.2) | `deriveEncryptionKey`, `KeyCrypto.deriveX25519` | parameter | Non-0xed input raises an error (Observation 16). |
| Context Creation | Default context plus table rows for objects in relationships | `contextCreation`, `contextCreationVm`, `contextTable` | simplified | Literal reading; second reading also given (Observation 11). |
| Read | Deterministic expansion | `documentCreation` | full | |
| Update, Deactivate | Not supported | `didKeyMethod` (no operations) | full | |
| Privacy, Security considerations | Informative sections | - | informative | Informative sections. |
| 7.1 of DID 1.1 | did:key meets the method syntax requirements | `didKey_syntax_reqs`, `didKey_is_did` | full | |

### did:web Method (CCG draft)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Target system | The host resolved through DNS | `Web.httpsGet` | parameter | |
| Method name | `web`; prefix `did:web` MUST, lower case | `methodName`, `methodName_ok`, `isWebDid` | full | |
| Method-specific identifier | Fully qualified domain name (RFC 1035, 1123, 2181) | `isDomainName`, `isLabel` | simplified | Label syntax and length; RFC 2181 details not modelled. |
| Method-specific identifier | MUST match the TLS certificate common name | `Web.httpsGet` | parameter | |
| Method-specific identifier | MUST NOT include IP addresses | `isDomainName`, `identifier_examples` | simplified | All-numeric top label rejected. |
| Method-specific identifier | Port MAY; colon MUST be percent-encoded | `isPortSuffix`, `port_must_be_encoded` | full | |
| Method-specific identifier | Paths delimited by colons | `isWebDid`, `toUrl` | full | |
| ABNF | `web-did = "did:web:" domain-name * (":" path)` | `isWebDid` | simplified | `path` undefined; segments are idchars (Observation 19). |
| Document handling | Three processing rules for `did.json` | `didJsonAcceptable`, `lifecycle` | full | JSON-LD processing is a parameter (Observation 20). |
| Document handling | DID URLs must be absolute | `allDidUrlsAbsolute`, `id_and_relative_checks` | full | |
| Create | Register domain, DNS, store `did.json` at the URL | `create`, `Store` | simplified | Registrar and DNS outside the model. |
| Read 1-5 | DID → HTTPS URL | `toUrl`, `url_examples` | full | |
| Read 6 | HTTPS GET with the security requirements | `Web.httpsGet` | parameter | |
| Read 7 | Verify the document id matches the DID | `read`, `id_and_relative_checks` | full | |
| Read 8 | SHOULD use DNS over HTTPS | `WebClient.dnsOverHttps`, `DnsLookup` | parameter | The client's DNS lookup is plain or an RFC 8484 lookup (argument); the SHOULD is the predicate that it is the latter. |
| Update | Replace `did.json` | `update` | full | |
| Deactivate | Remove `did.json` | `deactivate`, `lifecycle` | full | |
| Security | Authentication and authorization left to implementations | - | informative | Informative. |
| Security | DNS security and privacy considerations | - | informative | Advice. |
| Security | Hashlinks MAY be used | - | informative | A permission (MAY). |
| Security | In-transit: NIST SP 800-52 MUST, SHA256 MUST, SHOULD stronger, cipher suites | `TlsConfig.mustOk` | simplified | Checklist. |
| Security | Delete MAY be performed by registrars | - | informative | A permission (MAY). |
| Security | International domain names, optional paths, CORS | - | informative | Advice. |
| Reference implementations | Implementations and test suite | - | informative | Pointers to code; the sentence "should ensure that they pass the test suite" has lower-case "should" and names no conformance requirement. |
| 7.1 of DID 1.1 | did:web as a method | `didWebMethod` | simplified | Name only; formats not packaged as `MethodSyntaxReqs`. |

## Validation

- RFC 3986 5.4: ten normal and four abnormal reference resolution examples (`rfc3986_normal_examples`, `rfc3986_abnormal_examples`).
- DID 1.1 Figure 1 (`fig1_did`), Example 1 (`example1_conforms`), Examples 2-5 (`example2_path`, `example3_query`, `example4_5_fragment`), Example 6 (`example6_rfc`, `example6_conforms`), Examples 7-8 (`example7`, `example8`), Example 9 (`example9_json`, JSON round trip and the 6.3.1 heuristic), Examples 10-11 (`example10_11_context`), Figure 3 (`figure3_checks`), Examples 12, 13 (two of eight keys) and 15 (`appendixA_conform`, `example15_relative_equals_absolute`). Examples 14 and A.2/A.3 (verifiable credentials) are not checked.
- ABNF edge cases (`abnf_edge_cases`): upper-case method, empty or colon-terminated method-specific id, bad percent-encoding rejected; `did:example::a` accepted.
- Section 4 constraints (`map_dup_key_not_wf`, `set_order_irrelevant`); Section 5 restrictions (`identifier_restrictions`, `service_rules`, `fragments_unique_check`); Section 6 errors (`consume_errors`, `jsonld_needs_context`).
- did:key test vectors: the Multicodec value and key length of the eight test-vector keys of the tabled key types (two Ed25519, the derived X25519, three secp256k1, P-256, P-384) (`test_vector_codecs`), re-encoding (`test_vector_reencode`), BLS12-381 (`bls_vector_not_in_table`), the full Ed25519 + X25519 document (`tv_document`, with a lookup fixture for the X25519 conversion), its conformance to DID 1.1 Section 5 (`tv_document_conforms`).
- did:web: identifier examples (`identifier_examples`), the three URL examples plus `did:web:example.com:u:bob` (`url_examples`), a create/read/deactivate cycle with the draft's first example (`lifecycle`).
- Structural results: `isDidL_iff`, `isDidUrlL_iff`, `did_no_query_fragment`, `did_is_didUrl`, `consume_produce`, `produceJson_conforming`, `consumeJson_conforming`, `dids_unique`, `method_did_conforms`, `didKey_syntax_reqs`, `didKey_is_did`.
- No earlier fragment module exists for DIDs under `LeanSemanticWeb/Logic/*.lean`. The 1.0 translation's relative-URL finding is reproduced independently on the 1.1 text (`relative_path_breaks`, `spec_reading_breaks`).
- `#print axioms` (scratch file outside the repository) on 25 main theorems: only `propext`, `Classical.choice`, `Quot.sound` (`isDidL_iff`: `propext`, `Quot.sound`).

## Stated claims not proved

- 1.4: a serialization format is "deterministic, bi-directional, and lossless": proved only for values fitting their type hints with normalised datetimes and lawful codecs (`consume_produce`); not for arbitrary datetimes (Observation 4).
- 6.2.3: "The semantics of a DID document are the same whether JSON-LD Processing ... is performed or not": not stated (JSON-LD processing is not modelled).
- 6.1 note: converting through the data model gives "the same target representation" as any other mechanism: not stated.
- did:key: the THORMARKER safety argument for Ed25519 → X25519 conversion; "Any alternative algorithm can be used that produces an equivalent result": not stated.
- did:web: that the processing rules prevent "key confusion attacks": not stated.

## Observations

1. "The base URI value is the DID that is associated with the DID subject ... The scheme is did. The authority is a combination of <method-name>:<method-specific-id>" and "Relative DID URLs MAY contain relative path components" (3.2.1). RFC 3986 parses a DID with no authority (no `//`) and path `example:123`; then `/path` resolves to `did:/path` and `key-1` to `did:key-1`, neither a DID URL (`relative_path_breaks`). Taking the authority as the text says, RFC 3986 5.3 recomposition writes `did://example:...`, which breaks even Example 6 (`spec_reading_breaks`). Choice: RFC reading as the reference; fragment and query references work. Unchanged from DID 1.0 (Observation 3 of the 1.0 coverage). Rating: possible defect in normative text.
2. "A set of data where each element is either a string which conforms to rules defined in Section 3.1 DID Syntax, or a map ..." (Section 5 table, the five verification relationship rows). A string reference is a DID URL with a fragment (`did:example:123#keys-1`, Figure 3, Example 9) or a relative DID URL (`#key-1`, Examples 6 and 15); neither matches 3.1 (`relationship_table_literal`). The section calls the tables "informative references", yet the `serviceEndpoint` row of the same tables carries a MUST. Choice: DID URL or relative DID URL (`checkRelRef`). Rating: possible defect in normative text.
3. Figure 3's data model box writes `"id" → "example:123"` while its JSON boxes write `did:example:123` (`figure3_checks`). Rating: narrow (example).
4. "A date and time value that is capable of losslessly expressing all values expressible by a dateTime" (4) and "deterministic, bi-directional, and lossless" (1.4), but JSON production writes a datetime "normalized to UTC 00:00:00 and without sub-second decimal precision" (6.2.1), so a datetime with an offset or fractional seconds does not survive production and consumption. Choice: the round trip theorem assumes normalised datetimes. Unchanged from DID 1.0 (Observation 8 there). Rating: possible defect in normative text.
5. Verification method table: `id` "A string that conforms to the rules in 3.2 DID URL Syntax"; 5.2: "the id value MUST conform to Section 3.2 DID URL Syntax or Section 3.2.1 Relative DID URLs". Choice: 5.2 (Example 15 uses `"id": "#key-1"`). Rating: narrow (ambiguity).
6. Service table: `id` "conforms to the rules of either the URL Standard standard, or Section 3.1 DID Syntax"; 5.4: "Identifiers used in services can be expressed according to Section 3.1 DID Syntax or Section 3.2 DID URL Syntax". Choice: URL, DID or DID URL. Rating: narrow (ambiguity).
7. 6.2.2's consumption rows are conditioned on the entry's data model type but say nothing when the JSON type does not fit it, nor about repeated member names or repeated set items; numbers with an exponent fit neither number row clearly. Choice: fall back to the "unknown" rows, keep the last value of a repeated member, drop repeated set items (INFRA append); exponents not modelled. Rating: narrow (ambiguity).
8. `did = "did:" method-name ":" method-specific-id` (3.1). ABNF quoted strings are case-insensitive (RFC 5234 2.3), so `DID:example:123` matches the rule as written, while every example is lower case. Choice: lower case (`abnf_edge_cases`). Unchanged from DID 1.0 (Observation 1 there). Rating: narrow (ambiguity).
9. 5.3 says "See Section 2.3: Verification Relationships of the Controlled Identifiers v1.0 specification for a description of verification methods" (relationships are meant). Rating: narrow (typo).
10. did:key Signature Method Creation: "Set the verificationMethod.id value by concatenating identifier, a hash character (#), and the multicodecValue"; every example uses the multibaseValue (`#z6Mkha...`), as does Encryption Method Creation. Choice: multibaseValue (`tv_document`). Rating: possible defect in normative text (CCG draft).
11. did:key: "The options.defaultContext value SHOULD be set to an array where the first element is the string value https://www.w3.org/ns/did/v1", and Context Creation adds a context "For every object in every verification relationship"; the created relationships hold only id strings, so the output is `["https://www.w3.org/ns/did/v1"]`, while the example shows `["https://www.w3.org/ns/did/v1.1"]`. Reading "objects" as the verification methods gives `[v1, v1.1]`, still not the example (`tv_document`, `context_creation_readings`). Choice: literal reading. Rating: possible defect in normative text (CCG draft).
12. did:key: the ABNF allows `mb-value := ... | u[A-Za-z0-9_-]+` and the text names a base64url format, but Document Creation requires "multibaseValue MUST be a string and begin with the letter z" (`base64url_rejected`). Rating: possible defect in normative text (CCG draft).
13. did:key: Document Creation splits the identifier into "a scheme, a method, a version, and a multibaseValue", but `did-key-format` has no version component (`version_component`). Rating: narrow (ambiguity).
14. did:key: the BLS12-381 test vector decodes to Multicodec 0xeb with 96 bytes, which the Signature Method Creation table does not list, so the algorithm cannot produce its verification method (`bls_vector_not_in_table`); the text says "Address BLS12-381 Encoding" as an open item. Choice: unlisted codec raises `invalidPublicKeyLength`. Rating: narrow (test vector).
15. did:key: the Create example and the "Ed25519 with X25519" test vector embed the X25519 method in `keyAgreement` and list one `verificationMethod`; the algorithm adds the encryption method to `verificationMethod` and puts its id in `keyAgreement`. Choice: the algorithm. Rating: narrow (example).
16. did:key Derive Encryption Key: "If the multicodecValue is 0xed, derive ..." then unconditionally "Set rawPublicKeyBytes ... to generatedPublicEncryptionKeyBytes", undefined for other codecs. Choice: error. Rating: narrow (ambiguity).
17. did:key Encryption Method Creation: "the base58-btc encoding of the concatenation of the multicodecValue and the rawPublicKeyBytes" does not say the codec is varint-encoded, which Decode Public Key requires. Choice: varint (reproduces `z6LSj72...`). Rating: narrow (ambiguity).
18. did:key Decode Public Key names no error for a value that is not base58-btc or has no varint header. Choice: `invalidDid`. Rating: narrow (ambiguity).
19. did:web: `web-did = "did:web:" domain-name * (":" path)`: `path` is not defined, `* (` is spaced oddly, and a second rule with the same name precedes it. Choice: nonempty idchar segments. Rating: narrow (ambiguity).
20. did:web: a `did.json` with `@context` "may be further processed as a DID document" only if it "contains the context https://www.w3.org/ns/did/v1", citing DID 1.0 section numbers; a DID 1.1 document whose `@context` is only the v1.1 context (as 6.2.3 of DID 1.1 requires) is refused (`lifecycle`). Choice: the rule takes the required context as an argument. Rating: narrow (the draft targets DID 1.0).
21. did:web: "Whenever a DID URL is present within a did:web document, it must be an absolute URL" uses lower-case "must". Choice: enforced. Rating: narrow (ambiguity).
22. did:web: the first example document has a trailing comma (`},\n  ],`), invalid JSON. Choice: encoded as intended (`draftExample1`). Rating: narrow (example).
