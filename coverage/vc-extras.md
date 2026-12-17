# Bitstring Status List v1.0, DID Resolution, Securing VCs using JOSE and COSE: Lean translation coverage

## Documents

- **Bitstring Status List v1.0** (main document), W3C Recommendation 15 May 2025, https://www.w3.org/TR/2025/REC-vc-bitstring-status-list-20250515/ (latest: https://www.w3.org/TR/vc-bitstring-status-list/). Saved: `$DATA/semweb-audit-scratch/full/vc-extras/src/vc-bitstring-status-list.html` (text `.txt`). The document says "Errata exists" and links https://w3c.github.io/vc-bitstring-status-list/errata.html; that page is filled in by script from GitHub issues, and the saved copy (`bsl-errata.html`) lists no erratum, so none could be applied.
- **DID Resolution**: the task names "DID Resolution v0.3 (W3C draft)". The URL https://www.w3.org/TR/did-resolution/ now serves **"Decentralized Identifier Resolution (DID Resolution) v1", W3C Candidate Recommendation Draft 30 November 2026** (https://www.w3.org/TR/2026/CRD-did-resolution-1.0-20261130/). It is a draft (CR Draft, "work in progress"); the DID URL dereferencing feature (section 5) is marked "at risk". That saved version is what is translated. Saved: `.../src/did-resolution.html` (text `.txt`). No errata page.
- **Securing Verifiable Credentials using JOSE and COSE**: the task names the 2025 Recommendation; the URL now serves the edition **"W3C Recommendation 13 October 2026"** (https://www.w3.org/TR/2026/REC-vc-jose-cose-20261013/). That edition is translated. Saved: `.../src/vc-jose-cose.html` (text `.txt`); errata page (script-filled, empty when saved): `.../src/jose-errata.html`.
- Lean files: `LeanSemanticWeb/Specs/VcExtras.lean` (umbrella) and `LeanSemanticWeb/Specs/VcExtras/{Common,StatusList,StatusListChecks,DidResolution,DidDeref,DidHttp,DidChecks,JoseCose,JoseChecks}.lean`, namespaces `LeanSemanticWeb.Specs.VcExtras` (shared), `.StatusList`, `.DidRes`, `.Jose`. No other `LeanSemanticWeb` module is imported (the VC Data Model, Data Integrity and DID Core translations are being written by other agents and are not used). No small definitions were copied from other modules: the JSON type, base64url, Problem Details and the DID URL splitter are written afresh in `VcExtras.Common` / `DidResolution`. There is no earlier fragment module or audit report for these three documents, so every observation is new.
- `$DATA` = `<data>`.

## Summary

- Inventory: 171 normative items (47 Bitstring Status List, 78 DID Resolution, 46 JOSE/COSE): **113 full, 16 simplified, 27 parameter, 2 omitted, 13 informative** (per document, in that order: 33/2/7/2/3, 54/7/12/0/5, 26/7/8/0/5). Non-normative sections (introductions, privacy, security and accessibility considerations, appendices, examples) are not counted; where they contain checkable content (DID Resolution 3.2, 10.7) it is translated and listed.
- Lean: 3,945 lines in 11 files (`Gap` holds the parameterised statements of the VC Data Model, localisation, RFC 3987, DID Core and TLS dependencies and the COSE_Sign1 reader for any unprotected header); 40 theorems and 121 `example`s, all proved (`decide`, `decide +kernel`, `rfl` or short tactic proofs). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`. `#print axioms` on the 16 main theorems: only `propext`, `Classical.choice`, `Quot.sound` (some use fewer).
- Main results: `expansion_generation` (Bitstring Expansion undoes Bitstring Generation), `read_generated` and `validateCore_generated` (Generate then Validate reads back the status written for a credential, at any index and status size, if no later entry overlaps), `minimum_list_rejected_for_size2` (Observation 1), `resolve_contract` (every non-deactivated output of the 4.4 algorithm meets the section-4 output rules under both readings of "successful"), `deactivated_breaks_contract` (Observation 3), `determineStrategy_errors` and `strategy_errors_reported` (5.5/5.6: every 5.1.3 error is a non-ending error and reaches the caller with the DID document), `respond_conforms` (a reference HTTP responder meets 9.1 steps 5-7), `validateJwt_integrity` ("alg": "none" is never accepted), `b64uDecode_b64uEncode`, `unpack_pack`.
- The three most important limits, in plain words: (1) Everything cryptographic or delegated to another standard is a parameter: GZIP, signatures (JWS, SD-JWT, COSE_Sign1 verification), hashing, JSON parsing, the DID Core syntax rules, XML Schema dateTime, the Accept-header grammar, a DID method's Resolve operation, and fetching URLs; the examples use base64url and Multibase for real but an identity codec and toy signatures in place of GZIP and real cryptography. (2) The VC Data Model itself is not translated here: a credential is a JSON value, and "MUST be a conforming verifiable credential" is not checked. (3) Several algorithm steps are under-specified and are translated in one stated reading (how several status bits form one value, which `statusSize` / `statusMessage(s)` step 9 and 14 use, step 10's range test, what "successful" resolution means, what happens when no resolver is configured, how DID URL path and endpoint path are joined); each is in the doc comment and in Observations.

## Coverage table

### Bitstring Status List v1.0

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.3 | Conforming document: follows the MUSTs of section 2 | `EntryWF`, `ListCredentialWF` | full | |
| 1.3 | Conforming processor; "MAY choose to only support bitstring entry sizes of 1" | - | informative | A permission (MAY) that states no requirement; the document gives no error for an unsupported size. |
| 1.3 | "MUST produce errors when non-conforming documents are consumed" | `validate`, `validate_rejects_malformed_entry` | full | For entries and list credentials (both parsed inside `validate`). |
| 2.1 | Entry "MUST be expressed in a conforming verifiable credential" | `StatusEntriesInConformingVc`, `credentialStatusEntries` | parameter | VC Data Model conformance (`vcConforms`) is an explicit argument; the entry rules are `EntryWF`. |
| 2.1 | `id` optional; "MUST NOT be the URL for the status list" | `parseEntry` | full | |
| 2.1 | `type` "MUST be BitstringStatusListEntry" | `parseEntry` | full | Read as the string value (Observation 10). |
| 2.1 | `statusPurpose` "MUST be a string" | `parseEntry` | full | |
| 2.1 | Purpose table: refresh, revocation, suspension, message "MUST be used for their intended purpose" | `KnownPurpose`, `.reversible`, `.invalidates` | simplified | The table as data; "intended purpose" is not checkable. |
| 2.1 | `statusListIndex`: integer ≥ 0 as base-10 string | `parseDec`, `parseEntry` | full | Leading zeros accepted (not excluded by the text). |
| 2.1 | "Implementations SHOULD assign indexes randomly" | - | omitted | Not a property of data. |
| 2.1 | `statusListCredential` "MUST be a URL to a verifiable credential" | `parseEntry` | full | URL validity is the parameter `isUrl`. |
| 2.1 | Dereferenced credential "MUST have type ... BitstringStatusListCredential" | `DereferencesToList`, `parseListCredential` | full | |
| 2.1 | `statusSize` default 1; "MUST be an integer greater than zero" | `Entry.size`, `parseEntry` | full | |
| 2.1 | statusSize > 1 ⇒ `statusMessage` present, count = number of possible values | `parseEntry` | full | |
| 2.1 | `statusMessage` array of length 2^statusSize; MAY if size 1 | `parseEntry`, `parseStatusMessages` | full | |
| 2.1 | Without `statusMessage`: messages "set" / "unset" | `defaultMessage` | full | |
| 2.1 | Element: `status` hex with 0x, `message` string; MAY extra properties | `StatusMessage`, `parseStatusMessage`, `parseHex0x` | full | Extra members are accepted and dropped. Uniqueness / coverage of values not required by the text (Observation 11). |
| 2.1 | `message` "SHOULD NOT be displayed to end users" | - | omitted | User-interface rule. |
| 2.1 | MAY use "undefined" for a status not yet defined | (no constraint) | full | Any message string is allowed. |
| 2.1 | `statusReference` "MUST be a URL or an array of URLs" | `parseStatusReference` | full | |
| 2.2 | Status list credential "MUST be a conforming document" of the VC Data Model | `ListCredentialConforming`, `parseListCredential` | parameter | VC Data Model conformance (`vcConforms`) is an explicit argument; the 2.2 rules are `ListCredentialWF`. |
| 2.2 | Issuers of the two credentials MAY differ | (no constraint) | full | |
| 2.2 | `id` MAY match `statusListCredential` | (no constraint) | full | Checked on Examples 1/3. |
| 2.2 | `type` MUST include BitstringStatusListCredential | `parseListCredential` | full | |
| 2.2 | `validFrom`, `validUntil` (VC Data Model 4.6) | `ListCredentialDatesOk`, `ListCredential.validFrom/validUntil` | parameter | The VC Data Model `dateTimeStamp` is an explicit argument; each present value must satisfy it. The Validate algorithm does not evaluate validity periods. |
| 2.2 | `credentialSubject.type` "MUST be BitstringStatusList" | `parseListCredential` | full | Subject read as one object (Observation 8). |
| 2.2 | `credentialSubject.statusPurpose` "one or more strings"; `message` needs `statusMessages` and `statusSize` | `parseListCredential` | full | |
| 2.2 | `encodedList`: Multibase base64url of the GZIP-compressed bitstring | `EncodedListWF`, `Multibase`, `Gzip`, `mbDecodeRef` | parameter | GZIP is a parameter; Multibase is a parameter with a reference base64url instance (`mbRef`). |
| 2.2 | "The uncompressed bitstring MUST be at least 16KB" | `EncodedListWF` | full | 16KB read as 16384 bytes (7.1 says 131,072 bits). |
| 2.2 | Index 0 is the left-most bit; last index length-1 is the right-most | `byteBits`, `unpack`, `pack` | full | Most significant bit of the first byte. |
| 2.2 | `ttl` in ms; SHOULD refresh; SHOULD align caching information | `ListCredential.ttl`, `TtlAligned` | simplified | Alignment read as max-age (s) × 1000 = ttl (ms) (Observation 12). |
| 3 | Malformed MUST-values raise MALFORMED_VALUE_ERROR | `malformed`, `parseEntry`, `parseListCredential` | full | |
| 3.1 | Generate algorithm steps 1-5 | `generate`, `GenEnv` | full | Proof generation is the parameter `prove`; publishing is outside the model; issued credentials given as `Issued`. |
| 3.1 | Issuers SHOULD publish cacheably and without tracking | - | omitted | Deployment advice. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| 3.2 | Validate algorithm steps 1-15 | `validate`, `validateCore` | full | Step 9: natural-number division of the bit length; step 10: whole-entry range test (Observation 2); step 14 source of messages (Observation 4); expansion failure → MALFORMED_VALUE_ERROR (Observation 7). |
| 3.2 | Step 2: minimum 131,072 unless an ecosystem sets another | `validate` argument `minimumNumberOfEntries` | full | |
| 3.2 | Step 4: dereference and proof verification; RETRIEVAL / VERIFICATION errors | `Env.dereference`, `Env.proofsVerify` | parameter | |
| 3.2 | Point-in-time dereferencing: parameter `timestamp`, dateTimeStamp value, result or STATUS_RETRIEVAL_ERROR; MAY retry | `TimestampRule` | full | dateTimeStamp validity and URL-encoding are parameters; the retry permission has no constraint. |
| 3.2 | Verifiers SHOULD cache and use proxies | - | omitted | Deployment advice. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| 3.3 | Bitstring Generation algorithm steps 1-4 | `initialBitstring`, `setStatuses`, `generationBits`, `bitstringGeneration` | full | "The appropriate status" is an input (`Issued.status`); overlapping entries: later wins. |
| 3.4 | Bitstring Expansion algorithm steps 1-3 | `bitstringExpansion`, `expansion_generation` | full | |
| 3.5 | The three listed error codes | `ErrorCode`, `ErrorCode.listedIn35` | full | |
| 3.5 | Problem Details: type URL starts with the namespace and ends with the code; title, detail, localisation SHOULDs | `ProblemTypeOk`, `ProblemShouldOk`, `ProblemFullOk`, `ErrorCode.problem` | parameter | Type URL (MUST) as before; title and detail (SHOULD) present and localised, with the language-negotiated localisation (RFC 9457 / HTTP Accept-Language) an explicit argument. |
| 3.6 | SHOULD use the same securing mechanism, parameters and media type | `SameSecuring` | full | |
| 5.1 | Namespace; term URL = namespace + TERM; MUST use these URLs | `vocabNamespace`, `termUrl`, `terms`, `UsesVocabUrls` | full | |
| 5.1 | Media types and SHA2-256 digests of the vocabulary | `vocabularyDigests` | full | Data only; digests not recomputed. |
| 5.2 | Context URL MUST be treated as resolved, matching the hash | `ContextPinned` | parameter | SHA-256 is a parameter. |

### DID Resolution (CR Draft 30 November 2026)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2 | Conforming DID resolver / network-based resolver / DID URL dereferencer | `ResolverConforms`, `ResponseConforms`, `dereference` | simplified | The classes are the predicates and functions listed; no single "conforms" predicate for the dereferencer. |
| 2 | Terms with formal content (DID resolution result, binding, local/remote binding) | `ResolutionResult`, `HttpRequest` | full | The terms with formal content are translated; the remaining terms (client, DID URL User, verifiable resolution, UUID, ...) are definitions that state no requirement. |
| 3 | DID parameter values "MUST be a scalar value string serialized into ASCII according to section 3.1 of RFC3987" | `DidParamsRfc3987`, `DidParamsWF` | parameter | Value is ASCII (`DidParamsWF`) and is the RFC 3987 section 3.1 serialisation, which is an explicit argument (`rfc3987Serialized`). |
| 3 | Parameter table: service, serviceType, relativeRef, versionId, versionTime | `DidParam`, `DidParam.name` | full | `service` is used by 5.2; `relativeRef` is a strategy-independent parameter (`applyStrategyIndependent`); `serviceType` is not used by any algorithm of the document. |
| 3 | versionTime value in the datetime format of 3.1 | `DidParamsWF` | full | |
| 3 | SHOULD function the same way across methods; RECOMMENDED extension registry; applications advised not to pass unknown parameters | - | omitted | Advice to specification and application authors (SHOULD function the same way, RECOMMENDED registry, do not pass unknown parameters); no checkable requirement on data. Status omitted: SHOULD and RECOMMENDED on specification authors are requirements. |
| 3.1 | Datetime: ASCII, XML datetime, UTC, no sub-second precision | `isDidDatetime` | full | XML Schema dateTime is a parameter; UTC read as `Z`. |
| 3.2.1-3.2.3 | Query normalisation, duplicates, canonicalisation (non-normative guidance) | `hasDuplicateDidParam`, `logicallyEquivalent`, `splitDidUrl`, `parseQuery` | parameter | Percent-encoding normalisation is an explicit argument (`normalize`); duplicates and order-independent comparison are translated. |
| 4 | Abstract `resolve(did, resolutionOptions)`; MUST implement for ≥ 1 method and be able to return a DID document | `resolve`, `ResolverConforms` | full | |
| 4 | Inputs: `did` REQUIRED, conformant DID; options REQUIRED, MAY be empty | `InputOk` | full | |
| 4 | `didResolutionMetadata` REQUIRED; not empty on error; error property if unsuccessful | `OutputContract` | full | |
| 4 | `didDocument`: a DID document in a conformant representation; `id` string-equal to the DID; empty if unsuccessful | `DidDocumentConformant`, `OutputContract`, `Resolver.MethodWF` | parameter | Conformance of the representation (DID Core) is an explicit argument; `id` equals the DID and the empty case are `OutputContract`. |
| 4 | `didDocumentMetadata`: a metadata structure if successful, empty if unsuccessful | `OutputContract` | full | "Successful" has two readings (Observation 3). |
| 4.1 | Option properties SHOULD be registered | - | omitted | Registration advice for specification authors; no requirement on data. Status omitted: a SHOULD on specification authors is a requirement. |
| 4.1 | `accept`: Accept-header syntax MUST; resolver SHOULD use it | `optionsWF` | parameter | Accept grammar is a parameter; the SHOULD has no counterpart in the 4.4 algorithm (Observation 15). |
| 4.1 | `versionId`, `versionTime` options | `optionsWF` | full | |
| 4.2 | `contentType`: ASCII media type of a conformant representation; caller MUST use it | `ResolutionMetadataWF`, `CallerUsesContentType` | full | Representation list is a parameter. |
| 4.2 | `error`: RFC 9457 object; extensions SHOULD be registered | `ResolutionMetadataWF` | full | |
| 4.2 | `proof`: set of maps | `ProofIsSet`, `ResolutionMetadataProofSet`, `ResolutionMetadataWF` | full | Set = array of objects without duplicates. |
| 4.2 / 4.3 | Metadata properties SHOULD be registered | - | omitted | Registration advice for specification authors; no requirement on data. Status omitted: a SHOULD on specification authors is a requirement. |
| 4.3 | `created`: SHOULD; datetime MUST | `DocumentMetadataWF` | full | Presence (SHOULD) not required. |
| 4.3 | `updated`: SHOULD; datetime; omitted if never updated; MAY equal created | `DocumentMetadataWF`, `UpdatedOmittedIfNeverUpdated` | full | |
| 4.3 | `deactivated`: MUST be true when deactivated; false if present otherwise | `DocumentMetadataWF` | full | |
| 4.3 | `nextUpdate`: MAY if not latest; datetime | `DocumentMetadataWF`, `NextOnlyIfNotLatest` | full | |
| 4.3 | `versionId`: SHOULD; ASCII string | `DocumentMetadataWF` | full | |
| 4.3 | `nextVersionId`: MAY if not latest; ASCII string | `DocumentMetadataWF`, `NextOnlyIfNotLatest` | full | |
| 4.3 | `equivalentId`: set of DIDs of the same method; method MUST guarantee equivalence | `DocumentMetadataWF` | simplified | "Same method" = same method name; logical equivalence not checkable. |
| 4.3 | `canonicalId`: single DID of the same method | `DocumentMetadataWF` | simplified | As above. |
| 4.3 | `proof`: set of maps | `ProofIsSet`, `DocumentMetadataProofSet`, `DocumentMetadataWF` | full | Set = array of objects without duplicates. |
| 4.4 | Step 1: invalid DID → INVALID_DID result | `resolve`, `errorResult` | full | `did` rule is the parameter `isDid`. |
| 4.4 | Step 2: method not supported → METHOD_NOT_SUPPORTED | `resolve` | full | |
| 4.4 | Step 3: options not supported → FEATURE_NOT_SUPPORTED | `resolve` | full | Support decision is `supportsOptions`. |
| 4.4 | Step 4: options invalid → INVALID_OPTIONS | `resolve`, `optionsWF` | full | |
| 4.4 | Step 5.1: DID does not exist → NOT_FOUND | `resolve`, `MethodResult.notFound` | full | |
| 4.4 | Step 5.2: deactivated → null document, `deactivated` true | `resolve`, `deactivatedResult` | full | Contradicts section 4 (Observation 3). |
| 4.4 | Step 5.3: the method's Resolve operation, output in a conformant representation | `Resolver.resolveOp` | parameter | |
| 4.4 | Step 6: result with `contentType` | `resolve` | full | |
| 4.4 | Unexpected error → INTERNAL_ERROR | `resolve`, `MethodResult.unexpected` | full | |
| 5 | Applications MUST execute the steps; MUST let users set trusted resolvers per method; SHOULD let them set handlers | `dereference`, `DerefEnv.resolverFor`, `DerefEnv.hasHandler` | simplified | The user's settings are the environment; how they are set is out of scope (as the document says). |
| 5.1.1 | Steps 1-4: validate DID URL, select resolver, extract DID, prepare options | `dereference`, `splitDidUrl`, `DerefEnv.prepareOptions` | full | No resolver for the method: Observation 5. |
| 5.1.2 | Steps 1-3: resolve, interpret, repeat | `resolveWithRetry` | simplified | Repetition bounded by `retries`; "if appropriate" read as "no DID document" (Observation 16). |
| 5.1.3 | Step 1, Services Step | `determineStrategy`, `secondaryTypeStrategy` | full | Several defining types: the first is used (Observation 17). |
| 5.1.3 | Step 2, PathHandlers Step | `pathHandlersStep`, `propertyStrategy` | full | |
| 5.1.3 | Step 3, Document Properties Step | `documentPropertiesStep` | parameter | Which properties define strategies and apply: `documentPropertyStrategies`. |
| 5.1.3 | Step 4, Method-Specific Step | `methodStep` | parameter | `methodStrategy`. |
| 5.1.3 | Step 5, Query Parameters Step | `queryStep` | parameter | `queryParamStrategy`; the counting logic is translated. |
| 5.1.3 | Step 6, Metadata Step | `metadataStep` | parameter | `metadataStrategies`; counting logic translated. |
| 5.1.3 | Step 7, Default DID Document Step | `toDefault`, `metadataStep` | full | |
| 5.1.4 | Invoke the handler; HANDLER_NOT_FOUND; handler inputs | `invokeHandler`, `HandlerInput` | full | |
| 5.1.4 | Handler MAY process strategy-independent parameters; MUST ignore unsupported query parameters | `HandlerIgnoresUnsupported` | full | |
| 5.1.5 | Use the handler result (display, fragment, return); FAILED; MAY apply strategy-independent parameters | `DerefOutcome` | simplified | Display and scrolling are out of scope; the fragment is returned with the resource. |
| 5.2 | Service selection steps 1-5 | `selectService`, `fragmentOf`, `services` | full | |
| 5.3 | Step 1: single or array endpoints; random start; MUST try each until success | `endpointsOf`, `tryEndpoints`, `DerefEnv.endpointOrder`, `DerefEnv.WF` | full | "Random" = any permutation (field `endpointOrder_perm`). Map-valued endpoints are skipped. |
| 5.3 | Step 2: pathExtension, default path "/", SERVICE_PATH_MISMATCH; append to endpoint path | `pathExtension`, `resourceUrl` | full | Literal append (Observation 6). |
| 5.3 | Step 3: remove dot segments; prefix test; PATH_NORMALIZATION_ERROR | `removeDotSegments`, `resourceUrl` | full | RFC 3986 5.2.4 implemented. |
| 5.3 | Step 4: replace endpoint path; query and fragment not copied | `urlWithPath`, `urlParts` | full | |
| 5.3 | Step 5: strategy-independent parameters; result MUST pass the step-3 check again | `resourceUrl`, `normalizedInside` | full | The parameters themselves (`applyStrategyIndependent`) are a parameter. |
| 5.3 | Step 6: dereference by scheme | `DerefEnv.fetch` | parameter | |
| 5.4 | Path matching: longest complete prefix; ties → MULTIPLE_MATCHING_PATH_HANDLERS | `matchPath`, `pathCandidates`, `pathHandlers` | full | Character prefix, not segment prefix (Observation 18). |
| 5.5 | Return DID document; MUST make 5.1.3 errors available | `invokeHandler`, `strategy_errors_reported` | full | |
| 5.6 | Error list; SHOULD use them; 5.1.3 errors do not end dereferencing, others do | `DerefError`, `.step`, `.raisedIn513`, `determineStrategy_errors` | full | |
| 6 | Metadata structure: map, string names, value kinds, JSON-serialisable; MAY other formats | `isMetadata`, `metaValueOk` | simplified | Numbers are integers; sets are arrays. |
| 7 | DID resolution result; media type application/did-resolution | `ResolutionResult`, `.toJson`, `didResolutionMediaType` | full | |
| 8 | Error types and their URLs | `ErrorType`, `.url`, `.seeSection` | full | Cross-references: Observation 14. |
| 8 | RFC 9457 SHOULD; type MUST be a URL; title/detail SHOULD | `ErrorObjectOk`, `ErrorObjectFullOk`, `ErrorType.problem` | parameter | Type URL (MUST) as before; title and detail (SHOULD) present and localised, localisation an explicit argument. |
| 8 | New error types MUST define a URL, MAY refine a type here | `ExtensionError` | full | |
| 9.1 | MUST implement GET, MAY POST; MUST use TLS; certificates for IP addresses allowed | `getRequest`, `postRequest`, `usesTls`, `HttpsBindingUsesTls` | parameter | GET and POST requests as data; TLS and its certificate rules (RFC 8446) are an explicit argument (`tlsSession`) beside the https URL check (Observation 19). |
| 9.1 | Steps 1-2: request URL from endpoint and DID; Accept header | `getRequest`, `postRequest`, `acceptHeader` | full | No `accept` option and no result wanted: Observation 20. |
| 9.1 | Step 3: GET: URL-encode the DID, options as query parameters | `getRequest`, `pctEncode` | full | Value serialisation of non-string options is a choice (`optionText`). |
| 9.1 | Step 4: POST: options as JSON body | `postRequest` | full | |
| 9.1 | Step 5: error type → status code table; others implementation-defined | `statusTable`, `statusFor`, `ResponseConforms` | full | |
| 9.1 | Step 6: deactivated → 410 | `ResponseConforms` | full | |
| 9.1 | Step 7: response with did-resolution content type or with the DID document | `ResponseConforms`, `respond`, `respond_conforms` | full | |
| 10.2 | `noCache` option values; denying resolvers MUST answer FEATURE_NOT_SUPPORTED | `optionsWF`, `NoCacheRule`, `noCache_by_support` | full | Values read as strings (Observation 21). |
| 10.4 | versionId and versionTime mutually exclusive; versionId MAY change on update | `optionsWF` | full | |
| 10.5 | Methods SHOULD specify fork disambiguation | - | omitted | Advice to DID method specification authors (SHOULD specify fork disambiguation); no requirement on a processor. Status omitted: a SHOULD on method authors is a requirement. |
| 10.7 | Path traversal (non-normative guidance) | `resourceUrl`, check in `DidChecks` | full | The guidance coincides with 5.3 step 3. |
| 10.1, 10.3, 10.6, 10.8, 11 | Considerations without data rules | - | informative | Advice only. |

### Securing Verifiable Credentials using JOSE and COSE (Recommendation, 13 October 2026)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1.1 | Nine conformance classes | `ConformanceClass`, `.section` | full | The nine classes as data; their content is the predicates of 3.x. |
| 1.1.2 | Normative statements apply to the six media types | `mediaType`, `Envelope`, `Kind` | full | |
| 1.1.2.1 | `"alg": "none"` means no integrity protection; MUST be understood | `hasIntegrity` | full | |
| 1.1.2.1 | MUST ignore claims sets without integrity protection | `validateJwt`, `validateJwt_integrity` | full | |
| 1.1.2.1 / 3.1.3 | Claim names `vc`, `vp` MUST NOT be present | `noVcVpClaims` | full | |
| 1.1.2.2 | SD-JWT layout: parts separated by `~`; must end with `~` without KB-JWT; disclosures | `SdJwtParts`, `parseSdJwt`, `decodeDisclosure` | full | Disclosure content: Observation 9. |
| 3 | Media types RECOMMENDED; most specific SHOULD; defined types MUST be used when unsure | `MostSpecific`, `defaultMediaType` | parameter | The specificity order is an explicit argument (`moreSpecific`). |
| 3.1.1 | Issuer MUST use RFC 7515; payload is the unsecured credential | `secureJws`, `Crypto` | parameter | Signing is a parameter; compact serialisation implemented. |
| 3.1.1 / 3.1.2 | `typ` SHOULD be vc+jwt / vp+jwt; `cty` SHOULD be vc / vp | `recommendedTyp`, `recommendedCty`, `TypCtyRecommended` | full | |
| 3.1.1 / 3.1.2 | Verifier MUST use RFC 7515 | `validateJwt` | simplified | RFC 7519 7.2 reduced to: three parts, JSON header and payload, alg ≠ none, signature check; `crit`, nested JWTs and time claims not modelled. |
| 3.1.1 / 3.1.2 | MAY encrypt with JWE (nested JWT) | - | informative | A permission (MAY encrypt with JWE) that states no requirement. |
| 3.1.2 | Credentials in presentations MUST be Enveloped Verifiable Credentials and secured | `envelopedCredentialOk`, `presentationCredentialsOk` | simplified | Credentials only; nested Enveloped Verifiable Presentations not checked; "secured" read as a data URL of the secured media type. |
| 3.1.2 | MUST support compact serialisation; JSON serialisation NOT RECOMMENDED | `secureJws`, `validateJwt` | full | Only compact serialisation is produced or accepted. |
| 3.1.3 | Registered names interpreted by their registries; JOSE header is JSON; RECOMMENDED to use the registries | - | omitted | Registered names are interpreted by their registries and use of the registries is RECOMMENDED: advice, no requirement beyond the JSON header that `validateJwt` parses. Status omitted: a RECOMMENDED is a requirement. |
| 3.1.3 / 3.3.3 | `iat`/`exp` concern the signature; `nbf` NOT RECOMMENDED | `noNbf` | simplified | Time semantics not modelled. |
| 3.1.3 | SHOULD avoid conflicting iss/issuer, jti/id, sub/credentialSubject.id | `NoConflictingClaims` | full | |
| 3.1.3 / 3.3.3 / 5.4 | Unknown header parameters and claims MUST be ignored | `IgnoresUnknownMembers` | full | Section 3.1.3 is marked non-normative (Observation 22). |
| 3.2.1 | Issuer MUST use SD-JWT; `typ` SHOULD vc+sd-jwt; `cty` SHOULD vc | `SdJwtOps`, `TypCtyRecommended` | parameter | SD-JWT issuance is a parameter. |
| 3.2.1 / 3.2.2 | Verifier MUST use SD-JWT | `SdJwtOps.verify` | parameter | |
| 3.2.1 / 3.2.2 | SHOULD NOT make @context, type, credentialStatus, credentialSchema, relatedResource selectively disclosable | `mustStayDisclosed`, `NotSelectivelyDisclosed` | full | |
| 3.2.1 / 3.2.2 | MAY encrypt with JWE | - | informative | A permission (MAY encrypt with JWE) that states no requirement. |
| 3.2.2 | Presentation rules (enveloped, secured with SD-JWT) | `presentationCredentialsOk` | simplified | As 3.1.2. |
| 3.2.2 | MUST support compact `application/sd-jwt`; MAY JSON; profile RECOMMENDED | `parseSdJwt` | full | Compact form (the MUST); the JSON serialisation is a permission and the profile a recommendation. |
| 3.3 | MAY secure with COSE; SHOULD identify by content types | `mediaType` | full | |
| 3.3.1 / 3.3.2 | Issuer MUST use COSE_Sign1; payload is the unsecured credential | `CoseSign1`, `parseCoseSign1`, `parseCoseSign1U`, `verifyCoseU`, `cborHead`, `cborSkip`, `cborBstr` | parameter | COSE_Sign1 read with any unprotected header map (kept as raw CBOR); signing and verification are an explicit argument. |
| 3.3.1 / 3.3.2 | `typ` (16) SHOULD application/vc+cose / vp+cose; content type (3) SHOULD application/vc / vp | `CoseTypRecommended`, `cborHeaderMap` | full | |
| 3.3.1 / 3.3.2 | Verifier MUST use COSE_Sign1 | `CoseOps.verify` | parameter | |
| 3.3.1 | COSE credentials in presentations MUST be base64 data URLs (RFC 2397) | `parseDataUrl`, `envelopedCredentialOk` | full | |
| 3.3.1 / 3.3.2 | MAY encrypt with COSE encryption | - | informative | A permission (MAY encrypt with COSE encryption) that states no requirement. |
| 3.3.2 | Presentation rules (enveloped, secured with COSE) | `presentationCredentialsOk` | simplified | As 3.1.2. |
| 3.3.3 | Registered COSE/CWT names; CWT claims MAY be in headers; registries RECOMMENDED | `coseHeaderNames` | full | Label table of the registered COSE/CWT names; the permission to carry CWT claims in headers and the recommendation to use registries state no further requirement. |
| 4.1.1 | `kid` is a hint; MUST be present when the key is expressed as a DID URL | `KidRule` | full | DID URL rule is a parameter. |
| 4.1.2 | `iss` MUST match `issuer` (string) or `issuer.id` (object) | `issuerId`, `issMatches` | full | |
| 4.1.2 | With `kid` also present, it distinguishes the key | `discoverKey` | full | |
| 4.1.3 | `cnf` MAY identify a proof-of-possession key; RECOMMENDED | - | omitted | A permission (MAY use `cnf`) and a recommendation; no requirement on a verifier. Status omitted: the RECOMMENDED part is a requirement. |
| 4.2 | VM type MUST be JsonWebKey; material MUST be in `publicKeyJwk` | `vmOk`, `discoverKey` | full | |
| 4.2 | iss absent, issuer (or holder) a URL ⇒ `kid` MUST be an absolute URL to a listed VM | `KidRule42`, `discoverKey`, `isAbsoluteUrl` | full | "Absolute URL" simplified to "has a scheme". |
| 4.2 | `kid` RECOMMENDED to include a JWK Thumbprint URI | `kidHasThumbprint` | simplified | Recognises the URN prefix in a path segment or fragment. |
| 4.2 | Fetching the controlled identifier document | `discoverKey` argument `fetchDoc` | parameter | |
| 5 | Key discovery precedes verification; SHOULD minimise untrusted processing; SHOULD validate afterwards; outputs status/document/mediaType | `VerifyResult`, `failed` | simplified | The SHOULDs are not modelled. |
| 5.1 | Verifying with JOSE, steps 1-3 | `verifyJose`, `kindOf` | full | RFC 7519 is `validateJwt` (see 3.1.1). |
| 5.2 | Verifying with SD-JWT, steps 1-3 | `verifySdJwt` | full | Input media type vc+sd-jwt only, as written (Observation 23). |
| 5.3 | Verifying with COSE, steps 1-3 | `verifyCose` | full | RFC 9052 verification is `CoseOps`. |
| 5.4 | Expected claims MUST be present; understood claims evaluated; unknown ignored; compact JSON-LD MUST | `Validation`, `expectedClaimsPresent` | parameter | Expected claims, policy and JSON-LD well-formedness are parameters. |
| 5.4 | credentialSchema / credentialStatus SHOULD be checked; unknown types MUST be ignored; MAY extra checks | `extensionsToCheck` | full | |
| 6.1 | Six media type registrations (section marked non-normative) | `registrations`, `encodingConsiderations` | full | |

## Validation

Bitstring Status List (`StatusListChecks`):
- Example 1: both entries parse with the values in the text; size defaults to 1; two entries found.
- Example 2: the three shown `statusMessage` elements are rejected for statusSize 2 (the text: "4 elements if statusSize has 2 bits"); completed with a fourth element it parses (size 2, index 492847, statuses 0-3, statusReference).
- Example 3: parses; its `id` matches Example 1's `statusListCredential`; its `encodedList` decodes with the reference Multibase base64url to 51 bytes forming a GZIP member (31, 139, 8) whose ISIZE is 16384 bytes = 131,072 bits, the 16KB minimum (checked by `decide +kernel`; the expected numbers come from 2.2 and 7.1).
- MUST violations rejected: statusSize 0, statusSize 2 without statusMessage, `id` equal to the list URL, negative or numeric statusListIndex, list credential without the type, `message` purpose without statusMessages.
- Bit layout (2.2, 7.1): index 0 is the left-most bit; last index of two bytes is 15; 131,072-bit list ends at 131,071; a 2-bit entry at index 3 reads bits 6-7.
- Generate → Validate on a 16-bit list (identity codec in place of GZIP, real base64url): revoked and non-revoked indexes, and each error of steps 4, 5, 9 and 10.
- General theorems: `expansion_generation`, `read_generated`, `validateCore_generated`, `validate_rejects_malformed_entry`.

DID Resolution (`DidChecks`):
- Examples 1-3 and 5.1.1's "did:ex:abc#key-1": DID URL splitting and parameters; 3.2.2 duplicate detection; 3.1 example datetime accepted, sub-second and offset forms rejected; 10.4 exclusive options; Examples 6/7 options well formed.
- 4.4 on a small resolver: Example 12 (contentType application/did, `id` equal to the DID), Examples 8/9 (NOT_FOUND URL, null document, empty metadata), INVALID_DID, METHOD_NOT_SUPPORTED, FEATURE_NOT_SUPPORTED for refused `noCache` (10.2), INVALID_OPTIONS, deactivated DID; Observation 3 on that resolver.
- 9.1/9.2: Examples 13-16 request URLs (including the encoded `did%3Aexample%3A1234?option1=value1&option2=value2` of Example 15) and POST body; Examples 17/19 Accept headers; the status table; Examples 18/20 responses (200, content types), 404, 410; `respond_conforms` instance.
- Dereferencing: Example 4 resource URL `https://example.com/didimages/image.png` and pathExtension `image.png`; endpoint fall-through and NO_SERVICE_ENDPOINTS_SUCCEED; path traversal caught (PATH_NORMALIZATION_ERROR); SERVICE_NOT_FOUND and MULTIPLE_SERVICE_PARAMETERS reported with the document; fragment-only DID URL returns the document; INVALID_DID_URL; Example 3 service selection (absolute and bare-fragment ids, and two matches); Example 5 selects `#SecuredImage` in `linkedResource`; equal-length tie raises the error; two RFC 3986 5.2.4 examples for dot-segment removal.

JOSE / COSE (`JoseChecks`):
- Media types, typ/cty values, the six registrations.
- The JWT protected header of Examples 1-5 decodes (real base64url) to the "Protected Headers" shown: `{"kid":"ExHk...","alg":"ES256"}`.
- An SD-JWT disclosure of Example 4 decodes to `["JtQRnmil_kopQmuPq94Vfg", "type", "ExampleBachelorDegree"]` (Observation 9); SD-JWT layout with and without KB-JWT, and without the final `~`.
- Data URLs of Examples 21 and 23; enveloped credential rules including COSE base64.
- Key discovery with Examples 11/15 (P-384 key found), Example 17's JsonWebKey2020 method refused, relative `kid` refused, the thumbprint `kid` of 4.2 recognised; `iss` against Example 10's issuer object.
- The COSE example of Bitstring Status List Example 4: tag 18, protected header bytes `a1 01 28` = {1: -9}, empty unprotected header, 540-byte payload starting with `{"@context"`, 64-byte signature; no typ (16) label.
- JWS round trip with toy cryptography: secure then verify gives status true, mediaType vc and the credential; alg none and a tampered signature fail.

## Stated claims not proved

- Bitstring Status List 1: "a status list ... for 100,000 verifiable credentials that is roughly 12,500 bytes in size in the worst case" and "GZIP compresses the bitstring to a few hundred bytes": compression ratios (GZIP is a parameter). The 2 comparison table (privacy, compressibility of CRL, OCSP, Bloom filters, accumulators): not formal.
- Bitstring Status List 6.1: 16KB "is enough to give holders an adequate amount of group privacy": not formal.
- DID Resolution 4.3: "A conforming DID method specification MUST guarantee that each equivalentId value is logically equivalent": a rule on method specifications; not checkable.
- DID Resolution 5.3: "each value in the array is expected to resolve to the same set of resources": assumption on deployments.
- JOSE/COSE 1.1.2 / 7: security properties of JWS, SD-JWT and COSE (integrity, authenticity): cryptographic, out of scope.

## Observations

1. "The uncompressed bitstring MUST be at least 16KB in size" (2.2) and "Let bitstring be a list of bits with a minimum size of 16KB" (3.3 step 1), against "Let minimumNumberOfEntries be 131,072" and "If the length of the revocation bitstring divided by statusSize is less than minimumNumberOfEntries, raise a STATUS_LIST_LENGTH_ERROR" (3.2 steps 2, 9). Choice: translated as written. Consequence: a list generated at the minimum size for entries of statusSize 2 or more is always rejected by Validate (`minimum_list_rejected_for_size2`); the generator must make the list statusSize times longer, which 3.3 does not say. Rating: possible defect in normative text.
2. "If the credentialIndex multiplied by the size is a value outside of the range of the bitstring, a RANGE_ERROR MUST be raised" (3.2 step 10). Choice: RANGE_ERROR whenever the entry does not fit wholly (`validateCore`); the literal test of the first bit only is `literalRangeOk`, and with statusSize 3 in a 131,072-bit list index 43,690 passes it although its last bit does not exist (example in `StatusListChecks`). Rating: possible defect in normative text.
3. DID Resolution 4: "If the resolution is unsuccessful, this structure MUST contain an error property", "If the resolution is successful, this MUST be a DID document", "If the resolution is unsuccessful, this output MUST be an empty metadata structure"; 4.4 step 5.2: "didResolutionMetadata: «[ ... ]» ... didDocument: null ... didDocumentMetadata: «[ "deactivated" → true, ... ]»". Choice: both readings of "successful" (a document returned / no error) are defined. The deactivated result breaks section 4 under both: unsuccessful without an error and with non-empty document metadata, or successful without a DID document (`deactivated_breaks_contract`; all other outputs conform, `resolve_contract`). Rating: possible defect in normative text.
4. "statusMessage" and "statusSize" belong to the entry in 2.1 (credentialStatus.statusMessage), but 2.2 requires "credentialSubject.statusMessages" and "credentialSubject.statusSize" on the list, and 3.2 step 14 reads "the statusMessages array", step 9 "statusSize" without saying whose. Choice: step 9 uses the entry's statusSize (default 1); step 14 uses the entry's statusMessage, else the list's statusMessages (`lookupMessage`). Rating: narrow (ambiguity).
5. DID Resolution 5.1.1 step 2: "Select a resolver that is capable of handling the DID's method, using the resolvers that the DID URL User has set for that method" gives no outcome when there is none. Choice: RESOLUTION_ERROR carrying a METHOD_NOT_SUPPORTED resolution result. Rating: narrow (ambiguity).
6. DID Resolution 5.3 step 2: "Append the pathExtension to the path part of the serviceEndpoint", with the pathExtension computed by "removing the leading match with the service's path value". Choice: literal string append. With an endpoint path not ending in "/" the extension is glued onto the last segment (`https://example.com/files` + `a.png` = `https://example.com/filesa.png`), and the step-3 prefix test still passes; with a service path "/images" the extension keeps its leading "/". Example in `DidChecks`. Rating: possible defect in normative text.
7. Bitstring Status List 3.4 / 3.2 step 8 give no error for a Multibase or GZIP decoding failure. Choice: MALFORMED_VALUE_ERROR (the `encodedList` value is malformed). Rating: narrow (ambiguity).
8. Bitstring Status List 2.2 refers to "credentialSubject" properties as if the subject is one object; the VC Data Model allows an array. Choice: a single object is required. Rating: narrow (ambiguity).
9. JOSE/COSE 1.1.2.2 (normative section): disclosures "are base64url-encoded JSON arrays containing the digest of the disclosed claim, the claim name, and the claim value". The disclosures of Example 4 decode to `["JtQRnmil_kopQmuPq94Vfg", "type", "ExampleBachelorDegree"]`, a salt, the name and the value, as in SD-JWT; the digest is computed over the disclosure and listed separately ("SHA-256 Hash: ..."). Choice: `decodeDisclosure` reads the first element without interpreting it. Rating: possible defect in normative text.
10. "The type property MUST be BitstringStatusListEntry" (2.1): a string, or an array containing it? Choice: the string. Rating: narrow (ambiguity).
11. 2.1 `statusMessage`: the elements must number 2^statusSize, but nothing says their `status` values must be distinct or cover 0 .. 2^statusSize-1, nor whether hex digits are case-insensitive or may have leading zeros. Choice: numeric comparison of the parsed hex value, first match wins. Rating: narrow (ambiguity).
12. 2.2 `ttl` is in milliseconds; HTTP Cache-Control max-age is in seconds; "align" is not defined. Choice: max-age × 1000 = ttl. Rating: narrow (ambiguity).
13. JOSE/COSE 4.2: "The value of the type property of the verification method MUST be JsonWebKey", but Example 17 lists a method of type "JsonWebKey2020"; Examples 11 and 13 lack a closing quote on `kid`. Choice: the MUST is translated; the example method is refused. Rating: narrow (example).
14. DID Resolution 8: INVALID_DID_DOCUMENT says "See Section 4.4", but 4.4 never raises it; REPRESENTATION_NOT_SUPPORTED speaks of "the accept DID URL dereferencing option" and "See Section 5.1", but 5.1 never raises it and `accept` is a resolution option (4.1). Choice: both kept as error types (and in the 9.1 table) but raised by no algorithm. Rating: narrow (ambiguity).
15. DID Resolution 4.1 `accept`: "The DID resolver implementation SHOULD use this value to determine the representation of the returned didDocument", but the 4.4 algorithm takes the representation from the method only. Choice: the SHOULD is not modelled in `resolve`. Rating: narrow (ambiguity).
16. DID Resolution 5.1.2 step 2: "If appropriate, return without further processing and raise a DEREFERENCING_ERROR_RESOLUTION_ERROR ... Otherwise, continue processing if the response provided enough information". Choice: an error, or no DID document (also the deactivated case), ends dereferencing with RESOLUTION_ERROR after the bounded retries. Rating: narrow (ambiguity).
17. DID Resolution 5.1.3 step 1: "If one of the selected service's types, other than PathHandler, defines a handling strategy" does not say what happens when several do. Choice: the first in the `type` list. Rating: narrow (ambiguity).
18. DID Resolution 5.4: "the longest complete match from the beginning of the path part of the DID URL. The entire value of the path property must be present". Choice: character prefix, as Example 5 implies ("/image" is a candidate for "/image.png"); a segment-wise reading would differ. Rating: narrow (ambiguity).
19. DID Resolution 9.1 is titled "HTTP(S) Binding" yet says "All HTTPS bindings MUST use TLS" and "MUST implement the GET version of the HTTPS binding"; whether plain HTTP is allowed is unclear. Choice: `usesTls` checks an https URL; the request builders do not enforce it. Rating: narrow (ambiguity).
20. DID Resolution 9.1 step 2.3 sets the Accept header "to the value of the accept resolution option" but no option may be given. Choice: application/did-resolution then. Rating: narrow (ambiguity).
21. DID Resolution 10.2 `noCache`: values "false" and "true" are written as quoted strings, unlike the boolean `deactivated`. Choice: strings. Rating: narrow (ambiguity).
22. JOSE/COSE 3.1.3 is marked "This section is non-normative" but contains "The JWT Claim Names vc and vp MUST NOT be present" and "If they are not understood, they MUST be ignored". Choice: translated as normative (the same rules appear in normative 1.1.2.1, 3.3.3, 5.4). Rating: narrow (ambiguity).
23. JOSE/COSE 5.2 is titled "Verifying a Credential or Presentation Secured with SD-JWT", but its only input type is "inputMediaType: vc+sd-jwt" and it sets "mediaType to vc", while 1.1.2 and 3.2.2 define application/vp+sd-jwt. Choice: as written; a vp+sd-jwt input fails (`JoseChecks`). Rating: possible defect in normative text.
24. Bitstring Status List 3.2 opening: the algorithm "takes a status list verifiable credential as input and ... returns a status list credential as output", while step 1 takes the credential to validate and step 15 returns the result map. Choice: the steps. Rating: narrow (ambiguity).
25. Bitstring Status List 3.5 lists three errors, and its Problem Details rule says the type "ends with the value in the section listed below", but RANGE_ERROR (3.2 step 10) and MALFORMED_VALUE_ERROR (3) are raised by the algorithms and not listed, so their type URLs are undefined. Choice: both kept in `ErrorCode`, marked not listed (`listedIn35`). Rating: possible defect in normative text.
26. Examples: Bitstring Status List Examples 6 and 7 use `issuanceDate` (a VC 1.1 property) where the others use `validFrom`; Example 2 elides `statusMessage` elements with "..."; the JOSE header of the JWT examples has no `typ` and the COSE example of Bitstring Status List Example 4 has protected header {1: -9} (no `typ` (16), no content type (3)) although both are SHOULDs, and -9 is not the ES256 (-7) the "Protected Headers" panel shows; DID Resolution Example 12 uses floating-point numbers that section 6 advises against. Choice: not acted on. Rating: narrow (example).
