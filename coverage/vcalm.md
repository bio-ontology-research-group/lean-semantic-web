# VC API for Lifecycle Management (VCALM) v1.0: Lean translation coverage

## Documents

- VCALM v1.0, "A Verifiable Credential API for Lifecycle Management", **W3C Working Draft 07 December 2026** (this version https://www.w3.org/TR/2026/WD-vcalm-1.0-20261207/, fetched from https://www.w3.org/TR/vcalm-1.0/). It is a draft on the Recommendation track ("This specification is in active development"); the saved version is what is translated. Saved: `$DATA/semweb-audit-scratch/full/vcalm/src/vcalm-1.0.html` (text copy `vcalm-1.0.txt`).
- The QueryByExample JSON Schema the document links ("A JSON Schema for a QueryByExample is provided in a separate file"), https://www.w3.org/TR/vcalm-1.0/schemas/qbe.json, saved as `.../src/qbe.json`. Used only for comparison (Observations).
- No errata page exists for a Working Draft; none was saved.
- Lean files: `LeanSemanticWeb/Specs/Vcalm.lean` (umbrella) and `LeanSemanticWeb/Specs/Vcalm/{Json,Architecture,Schemas,Issuing,Query,Workflow,Interact,Examples,Findings}.lean`, namespace `LeanSemanticWeb.Specs.Vcalm`. No other `LeanSemanticWeb` module is imported. The JSON value type and the string helpers in `Vcalm.Json` are copied, with small changes, from `LeanSemanticWeb/Specs/VcDataIntegrity/Basic.lean`. There is no earlier fragment module or audit report for VCALM, so every observation below is new.

## Summary

- Inventory: 213 items (one row per MUST / SHOULD / MAY clause, schema table, definition or delegated mechanism; non-normative sections get one row each). Status: 128 full, 26 simplified, 18 parameter, 2 omitted, 39 informative. The informative rows are non-normative or advisory prose (introduction, threat model, privacy and security considerations, notes, figures, swimlanes, relationship and IANA sections), scope statements and pure permissions.
- Lean: 3475 lines in 10 files; 55 theorems and 46 `example`s. Of these 101 declarations, 68 are checks evaluated by `decide` (64 with `decide +kernel`: the document's examples, the consistency checks of `Vcalm.Findings`, a run of the reference workflow engine, small grammar checks); the other 33 are general proofs about the reference handlers and definitions. The main theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (`delete_needs_only_read` on none). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`.
- How the translation is organised. Every request and response body is a `Json` value. The OpenAPI tables of the document are transcribed as values of a small schema language (`Schema`: object with members and required members, array, string, boolean, integer, constant, `data:` URL, `oneOf`, `anyOf`, empty object) with a validator. Each MUST / SHOULD clause with formal content is a `Prop` or a Boolean check; reference handlers (issuer, credential / presentation store, verifiers, challenge service, workflow creation, exchange creation, the workflow engine `participate`, current VPR, interaction URL answer, status service) are executable and proved to meet the clauses they implement. Everything the document delegates is a parameter: cryptography and proof creation / verification (`IssuerConfig.sign`, `VcEnv`, `VpEnv`), DID resolution (`VpEnv.vmController`), JSON Schema validation and the template language (`EngineEnv`), the URL Standard (`UrlEnv`), QR symbology, date-time parsing, JWE, Recognized Entities, ZCAP chain verification.
- The three most important limits, in plain words: (1) the document gives no algorithm for running a workflow, so the workflow engine is one reading of the prose of 3.6 (when a step "runs", what happens at expiry, how `sequence` moves, whether an issue result with `result` is still delivered); its theorems are about that reading. (2) Everything cryptographic and every external format (proofs, status lists, DIDs, JSON Schema, JSONata, URLs, `data:` URLs beyond the prefix, JWE, QR codes, `dateTimeStamp`) is an opaque parameter, so nothing here says whether a credential is actually valid. (3) The Query By Example matching relation is a modelling choice built from one note ("Any field included ... is a required field", `""` = any value); the document defines no matching algorithm.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Status | Abstract and status of the document | - | informative | No formal content; the draft status is recorded under Documents. |
| 1 | Introduction | - | informative | Non-normative. |
| 1.1 | Design goals table | - | informative | Non-normative. |
| 1.1 | "JSON Schema ... is used to define the acceptable inputs to the APIs" | `Schema`, `Schema.valid` | simplified | Only the JSON Schema features the tables use; fuel 32 bounds nesting. |
| 1.2 | Roles: issuer, verifier, holder; coordinator, service, admin, storage, status service | `Role`, `Component` | full | Non-normative section, modelled as data. |
| 1.3 | RFC 2119 keywords; non-normative parts | - | informative | Editorial. |
| 1.3 | Issuer service MUST provide 3.2.1 | `requiredEndpoints .issuerService`, `Conforms`, `table_conformance` | full | |
| 1.3 | Verifier service MUST provide 3.3.1 and 3.3.2 | `requiredEndpoints .verifierService`, `table_conformance` | full | |
| 1.3 | Holder service MUST provide 3.6.4 and 3.6.6 | `requiredEndpoints .holderService`, `holder_conformance_vs_table`, `holder_table_not_conforming` | full | Observation 1. |
| 1.3 | Status service MUST provide E.3 | `requiredEndpoints .statusService`, `status_conformance_nonnormative` | full | Observation 2. |
| 1.3 | Workflow service MUST provide "all interfaces Section 3.6" | `requiredEndpoints .workflowService`, `workflow_conformance_includes_callbacks` | full | Literal reading (Observation 7). |
| 1.3 | Service client MUST communicate with all REQUIRED interfaces | `ClientConforms` | full | |
| 1.3 | "All implementations MAY provide functionality beyond this specification" | `conforms_mono` | full | |
| 1.3 | Note: secure coding practices | - | informative | Note. |
| 1.4 | Terminology from VC Data Model 2.0 | - | informative | Non-normative; terms are used as the Lean names. |
| 2 | "this is not a prescriptive architecture" | - | informative | No formal content. |
| 2.1 | Coordinators (issuer, verifier, holder) and their business rules | `Component.coordinator` | informative | Out of scope of the document; no requirement. |
| 2.1 | "With the exception of the status service, all role-to-role communication is between coordinators" | `RoleToRoleAllowed` | full | |
| 2.1 | Holder coordinator initiates all flows; organisational credentials out of scope | - | informative | Descriptive; states no requirement (organisational credentials are out of scope). |
| 2.2 | Services expose only HTTP endpoints to authorised coordinators | `Exposer`, `componentOverview` | simplified | Authorisation is a flag of the handlers. |
| 2.2 | Issuer service issues VCs with access to keys | `IssuerConfig.sign` | parameter | Key management delegated. |
| 2.2 | Verifier service checks proofs and status only | `VcEnv`, `verifyCredential` | simplified | |
| 2.2 | Holder service creates presentations | `createPresentationHttp` | simplified | Signing is `prove`. |
| 2.2 | Status service | `StatusService` | simplified | See appendix E rows. |
| 2.2 | Storage service | - | informative | No interface is defined; descriptive. |
| 2.2 | Workflow service | `Workflow`, `participate` | full | See 3.6 rows. |
| 2.2 | Administration service ("configuration is largely out of scope") | - | informative | Configuration is stated to be out of scope; no requirement. |
| 2.3 | Endpoints attached to a configured instance | `endpointUrl`, `IssuerConfig`, `OptionsConfig` | informative | Descriptive presumption about deployments; no requirement. |
| 2.3 | Note: a coordinator can use multiple instances | - | informative | Note. |
| 2.4 | Base URL MAY be host, subdomain or path | `endpointUrl` | full | |
| 2.4 | "Each HTTP endpoint ... specifies whether or not authorization is required" | `getRecord`, `deleteRecord` (`authorized`) | simplified | The tables only list 401; which endpoints require it is not stated per endpoint. |
| 2.4 | Use-case classes Public / Permissioned / Bound | `AuthClass` | full | Data only. |
| 2.4 | MUST NOT use protocols with long-lived static credentials; HTTP Basic is forbidden | `AuthAllowed`, `httpBasic_forbidden` | full | |
| 2.4 | ZCAP delegated "as defined in [ZCAP]" | `Zcap`, `zcapPermits` (`chainValid`) | parameter | Proof and chain checks delegated. |
| 2.4 | ZCAP `read` / `write` actions and the path-prefix rule | `neededAction`, `pathCovers`, `zcapPermits`, `delete_needs_only_read` | full | Observations 3, 4. |
| 2.4 | ZCAP best practice: pin `invocationTarget` and `controller` | `zcapPermits` | full | Controller compared to the caller. |
| 2.4 | Method mapping "GET -> read, POST -> write" | `methodAction` | full | No mapping for DELETE (Observation 5). |
| 2.4 | Delegated capability subsets (three examples) | Examples (`ex1`, `exIssueZcap`) | full | |
| 2.4 | OAuth 2.0 token and grant types | `AccessToken` | parameter | RFC 6749 / 6750 delegated. |
| 2.4 | Scope grammar `operation ":" path-absolute` | `parseScope`, `isPathAbsolute` | full | RFC 3986 `path-absolute` implemented. |
| 2.4 | Scope operations and prefix rule; `aud` pins the instance | `tokenPermits`, `scope_prefix_literal` | full | |
| 2.4 | Scope examples (`read:/`, `write:/exchanges`, ...) | Examples | full | |
| 2.4 | Options all OPTIONAL; instance MAY prohibit / require options | `OptionsConfig`, `checkOptions` | full | |
| 2.4 | Implementations MAY extend options | `OptionsConfig.understood` | full | |
| 2.4 | MUST throw an error on data, options or option values not understood | `OptionsMust`, `checkOptions_must`, `issue_unknown_option` | simplified | Proved for option names; unknown option values and body members are only caught where the schema rejects them. |
| 2.4 | Entity bodies MUST be JSON with `Content-Type: application/json` | `EntityOk`, `Json` | full | |
| 2.4 | Credential / presentation objects in API descriptions (non-normative) | `credentialS`, `presentationS`, `envelopedVcS`, `envelopedVpS` | full | |
| 2.4 | Default maximum 10MB per VC RECOMMENDED | `SizeRecommended` | full | Observation 31. |
| 2.4 | Large binary values linked with a hash | - | omitted | Expectation without testable form. |
| 3 | HTTP API intro | - | informative | Section introduction; no requirement. |
| 3.1 | The eight endpoint tables (29 rows) | `componentOverview`, `exposedBy` | full | |
| 3.2 | Issuing API table | `endpointSpecs`, `definedEndpoints` | full | |
| 3.2.1 | Note: other media types via enveloped VC | `vcOrEnvelopedS` | full | |
| 3.2.1 | Request schema (`credential`, `options.mandatoryPointers`, `options.credentialId`) | `issueCredentialRequestS` | full | |
| 3.2.1 | `credentialId` auto-populated from `credential.id` | `effectiveCredentialId` | full | |
| 3.2.1 | `credentialId` SHOULD NOT be set when `credential.id` is set | `CoordinatorIdShould` | full | |
| 3.2.1 | Service SHOULD NOT auto-generate a `credentialId` | `issue_no_autogen` | full | |
| 3.2.1 | 201 body; 400 when `issuer` does not match the configuration | `issueCredentialResponseS`, `issueCredential` | full | |
| 3.2.1 | MUST attach all required proofs in a single call | `issueCredential`, `issue_all_proofs_sets`, `issue_chain_count` | simplified | The reference attaches every proof `sign` returns; "required by a use case" is not modelled. |
| 3.2.1 | Existing proofs SHOULD be handled by proof sets, proof chains or an error | `ProofMode`, `attachProofs`, `chainProofs` | simplified | Chains link `previousProof` to a proof `id` when there is one ("potentially"). |
| 3.2.1 | Enveloped VC: `id` MUST be a `data:` URL, `type` MUST be `EnvelopedVerifiableCredential` | `envelopedVcS`, `dataUrlOk` | simplified | Only the `data:` prefix is checked; RFC 2397 delegated. |
| 3.2.2 | GET responses 200/400/401/404/410/418 | `getRecord`, `getRecord_codes`, `getCredentialResponseS` | full | |
| 3.2.2 | 418 MUST not be returned outside pre-arranged scenarios | `TeapotRule`, `getRecord_no_teapot` | full | |
| 3.2.2 | Retrieval by `credentialId` when `credential.id` is unset | `Record.key`, `issueCredential` | full | |
| 3.2.3 | DELETE responses, 202 soft delete | `deleteRecord`, `deleteRecord_codes` | full | |
| 3.2.3 | Right to be forgotten, partial deletion pointers | - | informative | Pointers to other sections; no requirement. |
| 3.3 | Verifying API table | `endpointSpecs` | full | |
| 3.3.1 | Request schemas (VC or enveloped VC, options) | `verifyCredentialRequestS` | full | |
| 3.3.1 | Options `returnResults`, `returnProblemDetails`, `returnCredential` | `verifyCredential`, `verifyCredentialHttp`, `verifyCredential_return` | full | |
| 3.3.1 | 200 body (verified, credential, problemDetails, results with validFrom ... proof) | `credentialVerificationResultS`, `vcResultsJson` | full | |
| 3.3.1 | `verified` true iff no errors | `verifyCredential_rule`, `warnings_keep_verified` | full | |
| 3.3.1 | Proof, status, schema and validity checks | `VcEnv` | parameter | Data Integrity, Bitstring Status List, JSON Schema, date-time comparison. |
| 3.3.2 | Verification process (VP proof with domain and challenge; each VC; holder matches VM) | `verifyPresentation`, `challengeCheck`, `domainCheck`, `holderCheck` | simplified | Proof checks and DID resolution are `VpEnv` parameters. |
| 3.3.2 | Business rules outside the endpoint | - | informative | Scope statement; no requirement. |
| 3.3.2 | Request schemas (three alternatives) | `verifyPresentationRequestS` | full | Read inclusively (`anyOf`). |
| 3.3.2 | Options MAY be extended | (not constrained) | full | |
| 3.3.2 | `returnPresentation`: MUST return if true, MUST NOT otherwise | `verifyPresentation_return` | full | |
| 3.3.2 | `challenge` / `domain` results "If provided in the verification options" | `verifyPresentation`, `challenge_mismatch_fails` | full | |
| 3.3.2 | 200 body (presentation and per-credential results) | `presentationVerificationResultS` | full | |
| 3.3.2 | `verified` true if the VP and all checked VCs passed | `verifyPresentation_verified` | full | Observation 32. |
| 3.3.2 | 400 / 413 / 429 | `endpointSpecs`, `verifyPresentationHttp` | full | |
| 3.3.3 | POST with empty body creates a challenge | `createChallenge`, `createChallenge_valid` | full | Nonce source is a parameter. |
| 3.3.3 | SHOULD track uses as `options.challenge` | `recordChallengeUse`, `challengeUses` | full | |
| 3.4 | Intro | - | informative | Section introduction; no requirement. |
| 3.4.1 | `query` REQUIRED, one or more maps each with a string `type` | `vprQueries`, `vprQueryOk` | full | |
| 3.4.1 | `domain` OPTIONAL string; holder checks it | `vprOptionalStringsOk`, `HolderChecksDomain` | full | |
| 3.4.1 | `challenge` OPTIONAL unique string | `vprOptionalStringsOk`, `createChallenge` | simplified | Uniqueness depends on the nonce source. |
| 3.4.1 | `acceptedEncryption`: `required` REQUIRED boolean; `jwks` REQUIRED, one or more; no private key material | `acceptedEncryptionOk`, `jwkPrivateMembers` | full | Private member names copied from RFC 7518. |
| 3.4.1 | Holder MUST encrypt if `required` is true, MAY otherwise | `EncryptionObligation` | full | JWE key use is a parameter. |
| 3.4.1 | Encrypted result: enveloped object, `data:application/jwt`, five segments | `encryptedEnvelopeOk`, `jweCompactShape` | full | |
| 3.4.1 | Note: encryption in addition to TLS | - | informative | Note. |
| 3.4.2 | `credentialQuery` is a single object | `qbeShapeOk` | full | |
| 3.4.2 | `reason`, `example` | `credentialQueryOk` | full | |
| 3.4.2 | `acceptedIssuers` items: URL, `{id}`, `{recognizedIn}` | `acceptedIssuerItemOk`, `acceptedIssuerItems`, `issuerAccepted` | full | Observation 13. |
| 3.4.2 | Recognized Entities lookup for `recognizedIn` | `QbeEnv.recognizedIn` | parameter | |
| 3.4.2 | `acceptedCryptosuites` SHOULD be objects, MAY be strings | `cryptosuiteName`, `AcceptedListsShould`, `cryptosuiteAccepted` | full | |
| 3.4.2 | `acceptedEnvelopes` SHOULD be objects, MAY be strings | `envelopeMediaType`, `envelopeAccepted` | full | |
| 3.4.2 | Separate QueryByExample JSON Schema file | `credentialQueryOk` | simplified | The prose is followed; differences in Observations 11, 12. |
| 3.4.2 | Note: every field required; `""` requests a field without a value | `exampleMatches`, `qbeMatches` | simplified | Matching algorithm is a modelling choice. |
| 3.4.2 | Verifiers SHOULD list selective-disclosure suites | `SelectiveDisclosureShould` | full | Which suites are SD is a parameter. |
| 3.4.3 | DID Authentication request / response overview | `didAuthQueryOk`, `didAuthResponseOk` | full | |
| 3.4.3.1 | Query format: `type` MUST be `DIDAuthentication`; `acceptedMethods` items MUST have `method`; `acceptedCryptosuites` items MUST have `cryptosuite` | `didAuthQueryOk` | full | |
| 3.4.3.2 | Response: `type` VerifiablePresentation; `holder` a DID of a requested method; proofs of requested types with domain and challenge | `didAuthResponseOk`, `didMethod` | full | Proof verification delegated; DID method grammar from DID Core. |
| 3.4.3.2 | Holder MUST check the domain against the channel | `HolderChecksDomain`, `checkedHolder`, `checkedHolder_ok` | full | |
| 3.4.4 | Authorization Capability Request (Issue 2: "might not be standardized") | `zcapQueryShape` | simplified | Shape of Example 12 only. |
| 3.4.5.1 | Same `group` = AND; missing group = shared undefined group | `groupOf`, `groupsOf`, `vprSatisfied`, `vpr_all_ungrouped` | full | |
| 3.4.5.2 | Different groups = OR | `vprSatisfied`, `vprSatisfiedB`, `group_readings_differ` | full | Observation 15. |
| 3.5 | Presenting API table; `exchange-id` opaque to clients | - | informative | Table contents are covered by the 3.5.x rows; the remark that `exchange-id` is opaque states no requirement. |
| 3.5.1 | Derive: request / response schemas, 201 / 400 | `deriveCredentialRequestS`, `deriveCredentialResponseS`, `deriveCredentialHttp` | full | |
| 3.5.1 | Selective disclosure by JSON pointers | `deriveCredentialHttp` (`derive`) | parameter | Pointer syntax checked (`isJsonPointer`). |
| 3.5.2 | Note: enveloped VP for other media types | `vpOrEnvelopedS` | full | |
| 3.5.2 | Options with defaults (`DataIntegrityProof`, `assertionMethod`, default VM) | `proofOptionsOf`, `proofOptions_defaults` | full | |
| 3.5.2 | Request / 201 / 400 | `createPresentationRequestS`, `createPresentationResponseS`, `createPresentationHttp` | full | Signing is `prove`. |
| 3.5.3 | GET presentations: 200 array / 400 / 401 / 410 | `getPresentationsResponseS`, `endpointSpecs` | simplified | Schema and codes only; no list handler. |
| 3.5.4 | GET presentation by id | `getRecord`, `getPresentationResponseS` | full | |
| 3.5.5 | DELETE presentation, 202 | `deleteRecord` | full | |
| 3.6 | Workflow: steps, credential templates, created by administrators | `Workflow`, `createWorkflow` | full | |
| 3.6 | Exchange state stored by the workflow service | `Exchange` | full | |
| 3.6 | Default maximum number of steps | `runFrom` fuel | full | Fuel = number of steps. |
| 3.6 | Coordinator creates an exchange with `expires` and variables | `createExchange` | full | |
| 3.6 | Initiating needs no authorisation beyond the exchange URL | `participate` (no auth input) | simplified | Capability URLs are a deployment property. |
| 3.6 | Querying exchange state needs additional authorisation | - | omitted | No GET handler with authorisation is modelled; the state document is `Exchange.toJson`. |
| 3.6 | Transmission of the exchange URL; other protocols (OID4VCI, OID4VP, DIDComm) | - | informative | Out of scope (how the URL is transmitted); the other protocols are named only. |
| 3.6 | Message members `verifiablePresentation`, `verifiablePresentationRequest`, `redirectUrl`, `referenceId` | `exchangeRequestS`, `exchangeResponseS`, `responseOf` | full | |
| 3.6 | Custom properties expected to trigger errors | `knownExchangeMembers`, `unrecognisedMembers`, `participateStrict`, `CustomPropertiesError`, `participateStrict_customPropertiesError` | full | A service that recognises a given set of members answers 400 with unchanged state to a message with another member (Vcalm.Interact); the schemas themselves still tolerate unknown members. |
| 3.6 | Initiation with `{}` | `participate` | full | |
| 3.6 | Meaning of a response (empty = complete, VPR = not complete, VP = offer, redirectUrl = complete) | `responseSaysComplete`, `responseSaysIncomplete`, `response_rules_overlap` | full | Observation 23. |
| 3.6 | Unacceptable message: 4xx with a JSON error | `participate` (`fail`) | full | |
| 3.6 | Local ids vs fully qualified URLs | `exchangeUrl` | full | |
| 3.6.1 | Request schema; `initialStep` and `steps` REQUIRED | `createWorkflowRequestS`, `stepsOk`, `createWorkflowRequestOk` | full | |
| 3.6.1 | `initialStep` is one of the steps; references valid | `Workflow.wf`, `createWorkflow_wf` | full | |
| 3.6.1 | `stepTemplate` or step data, not both | `stepExclusive`, `workflowJsonOk` | full | |
| 3.6.1 | `createChallenge` directive | `stepVpr`, `runFrom` | full | Challenge source is a parameter. |
| 3.6.1 | Issue requests: template by id or index, `variables`, default inclusion, `result` | `IssueReq`, `runIssue`, `Workflow.template?`, `varRefOk`, `resolveVarRef` | simplified | Observations 25, 26. |
| 3.6.1 | Step MAY include `verifiablePresentation` | `deliveryVp` | full | |
| 3.6.1 | Step MAY include `redirectUrl` | `responseOf_redirect` | full | |
| 3.6.1 | Step `callback` | `StepData.callback`, `participate` | full | |
| 3.6.1 | `presentationSchema`, `verifyPresentationResponseSchema` | `presentationSchemaS`, `EngineEnv.schemaCheck` | parameter | JSON Schema validation delegated (Observation 30). |
| 3.6.1 | `nextStep` MUST NOT be on the final step | `FinalStepRule` | simplified | "Final" is a parameter (Observation 24). |
| 3.6.1 | `openId`: `createAuthorizationRequest` or `authorizationRequest`, not both | `openIdS`, `openIdExclusive` | full | OID4VP request generation not modelled (Observation 29). |
| 3.6.1 | Responses 201 / 204 / 400 / 401 / 500 | `endpointSpecs`, `createWorkflow` | full | |
| 3.6.1 | Example 17 (OID4VP authorization request) | - | informative | Example of a delegated format. |
| 3.6.2 | GET workflow: 200 schema, 400 / 401 / 404 / 500 | `workflowConfigS`, `endpointSpecs` | simplified | Schema and codes only. |
| 3.6.2 | Challenge bound to an exchange ceases at `expires` | `challengeValidAt` | full | |
| 3.6.3 | Request schema; `expires` as `dateTimeStamp` | `createExchangeRequestS`, `createExchange` (`parseTime`) | full | Date-time parsing is a parameter. |
| 3.6.3 | Responses 201 / 204 / 400 / 401 / 404 / 500 | `endpointSpecs` | full | |
| 3.6.4 | Protocols response schema | `exchangeProtocolsS` | full | |
| 3.6.4 | Delegation through the HTTPS domain | - | informative | Trust-model prose; no requirement. |
| 3.6.5 | MUST return the current VPR; SHOULD NOT change state; MUST be `{}` when none | `currentVpr`, `currentVpr_empty` | full | No state change by construction. |
| 3.6.5 | Digital Credentials: coordinator MUST provide the interaction URL; browser MUST GET `vcapi` + `/request` | `dcRequestUrl` | simplified | |
| 3.6.5 | Signed requests / encrypted responses MAY ("in flux") | - | informative | Pure permission (MAY) on a mechanism the text says is in flux. |
| 3.6.6 | `referenceId`: server MAY include; client SHOULD echo; SHOULD be `urn:uuid` | `ClientEchoesReference`, `ReferenceIdShould`, `isUrnUuid` | full | |
| 3.6.6 | Request schemas (empty, VPR, VP(s), enveloped VP, `exchangeVerifiablePresentation`, `redirectUrl`, `done`) | `exchangeRequestS` | full | |
| 3.6.6 | Client MAY send an interaction URL as `redirectUrl` | `participate` | simplified | The reference does not engage with it. |
| 3.6.6 | `done` from client or server; omitted = false | `participate`, `responseSaysComplete` | full | |
| 3.6.6 | Response schemas | `exchangeResponseS` | full | |
| 3.6.6 | Client MAY follow a server `redirectUrl` interaction URL | - | informative | Client permission (MAY). |
| 3.6.6 | Client VPR answered by VPs, a VPR or a 4xx | `EngineEnv.answerClientVpr` | parameter | |
| 3.6.6 | Every accepted message advances the exchange | `participate_sequence`, `participate_ended`, `runFrom_sequence` | full | Reading of `sequence` (Observation 27). |
| 3.6.7 | State document; `sequence` 0 and `state` pending on creation; four state values | `exchangeStateS`, `exchangeStateOk`, `XState`, `createExchange_initial`, `Exchange.toJson` | full | |
| 3.6.8 | Callback after a step; notification that never blocks | `callbacksOf`, `PostResult.callbacks` | simplified | Non-blocking holds structurally (no callback outcome is an input). |
| 3.6.8 | Callback URL SHOULD be a capability URL; `localCallbackId` at least 128 random bits | `CallbackIdOk` | parameter | Randomness is a parameter. |
| 3.6.8 | Callback body and 200 / 400 | `callbackRequestS`, `callbackBody`, `callbackBody_valid` | full | |
| 3.6.9 | Exchange flow (initiate, request, present, deliver) | `participate`, Examples (engine run) | simplified | Run on Example 15. |
| 3.6.9 | Holder coordinator MAY call a discovery endpoint | - | informative | Pure permission (MAY). |
| 3.6.9 | Examples 18, 19 | Examples (`ex18`, `ex19`) | full | |
| 3.7 | Intro, notes, figures | - | informative | Introduction, notes and figures; no requirement. |
| 3.7.1 | MUST follow URL Standard syntax and carry `iuv=1` | `InteractionUrlMust`, `UrlEnv`, `ex20_must` | full | URL parsing is a parameter; `refParseUrl` for examples. |
| 3.7.1 | SHOULD be HTTPS with an interaction-specific identifier, opaque | `InteractionUrlShould` | simplified | Only the scheme is checkable. |
| 3.7.1 | SHOULD NOT put response information in query parameters | `InteractionQueryShould` | simplified | Read as "no query parameter but `iuv`". |
| 3.7.1 | Note: interaction URL hosted on the coordinator | `HostedOnCoordinator` | informative | A note, and the text declares notes non-normative. |
| 3.7.2 | QR code MUST encode an interaction URL per ISO 18004 | `QrMust` (`decodeQr`) | parameter | |
| 3.7.2 | Length SHOULD NOT exceed 400, MUST NOT exceed 4,296 | `QrMust`, `QrShould` | full | |
| 3.7.2 | Notes (cross-device pickup, bounce-backs) | - | informative | Notes. |
| 3.7.3 | `scheme = ("interaction:" / "web+interaction:") interaction-url` | `parseInteractionScheme`, `InteractionSchemeMust` | full | |
| 3.7.4 | `Accept: application/json` MUST give a `protocols` map of identifier to URL | `protocolsResponseOk`, `answerInteraction`, `answerInteraction_must` | full | |
| 3.7.4 | Other `Accept` values MUST give a text/html document | `InteractionAnswer.html`, `answerInteraction_must` | full | |
| 3.7.4 | Table of protocols (interact, inviteRequest, vcapi, didcomm, oid4vci-1.0, oid4vp-1.0, OID4VCI, OID4VP) | `interactionProtocols`, `usesOnlyCurrent` | full | |
| 3.7.4 | Notes: versioning, mapping to exchange URLs | - | informative | Notes. |
| 3.7.5 | inviteRequest POST data (`url`, `purpose`, `referenceId`) | `inviteResponseS`, `inviteResponseOk` | full | |
| 3.7.6 | vcapi protocol initiates 3.6.6 | `vcapiRequestOk` | full | |
| 3.8 | ProblemDetails `type` MUST be present and a URL | `ProblemDetails`, `ProblemTypeOk` | full | URL validity is a parameter. |
| 3.8 | `title`, `detail` SHOULD | `ProblemShould` | full | |
| 3.8 | `UNKNOWN_OPTION_PROVIDED` type | `unknownOptionProvided`, `unknownOptionProblem` | full | |
| 3.8 | Lists of problem types in other specifications | - | informative | Pointer to problem-type lists of other specifications; no requirement. |
| 3.8 | Sanitise errors; gather problems instead of raising during verification | `verifyCredential` | full | The reference gathers problems. |
| 3.8.1 | Errors = cryptography, data model, context; warnings = status, validity | `ProblemCategory`, `ProblemCategory.isError` | full | Unclassified problems carry their own flag. |
| 3.8.1 | `verified` MUST be false with an error, true without | `VerifiedRule`, `verifyCredential_rule` | full | |
| A.1 | Accept-Language | - | informative | "Encouraged" and "advised" are not RFC 2119 keywords; advice, no requirement. |
| B | Threat model | - | informative | Non-normative. |
| C | Privacy considerations (delegation, phoning home) | - | informative | Advisory privacy prose; no requirement. |
| D.1 | Proofs not understood are removed before presentation; base proofs never presented | `ProofPolicy`, `presentableProofs`, `stripForPresentation`, `presentable_safe` | full | |
| E | Intro; "operations ... are non-normative"; privacy advice | `nonNormativeSections` | full | Used by `status_conformance_nonnormative`. |
| E.1 | Create list: schema, MAY `indexAllocator`, 201 / 400 | `createStatusListRequestS`, `createStatusList` | full | List credential built by a parameter. |
| E.1 | Updates MUST reuse the `indexAllocator` unless a single default is inferable | `allocatorOk`, `updateStatus_allocator` | full | |
| E.2 | Get list: 200 / 404 | `getStatusList` | full | |
| E.2 | Privacy-preserving retrieval flow | - | informative | Advice. |
| E.3 | Update status: schema, 200 / 400 / 404 | `updateStatusRequestS`, `updateStatus` | full | |
| E.3 | No over- or misallocation of status entries | - | informative | Appendix E is declared non-normative ("recommended implementation approach"); this sentence is an expectation inside it. |
| F | Examples 30 to 33 | Examples (`ex30` .. `ex33`) | full | Long JSON Schema and ZCAP bodies shortened. |
| G | Swimlane figures | - | informative | Figures. |
| H | Relationship to other specifications | - | informative | No requirement. |
| I.1 | URI scheme registrations `interaction`, `web+interaction` | `SchemeRegistration`, `schemeRegistrations`, `schemeRegistrations_names`, `parseInteractionScheme` | full | The template fields of both registrations (name, status Provisional, users, contact, change controller, reference) as data; the names are the two prefixes the scheme parser accepts. |
| J, K | Acknowledgements, references | - | informative | No requirement. |
| delegated | VC Data Model 2.0 (document semantics) | `Json`, `issuerOf` | parameter | |
| delegated | Data Integrity / securing mechanisms | `IssuerConfig.sign`, `VcEnv.proofs`, `VpEnv.vpProofs` | parameter | |
| delegated | Bitstring Status List | `VcEnv.statuses`, `createStatusList` (`mkListCredential`) | parameter | |
| delegated | DID Core resolution | `VpEnv.vmController` | parameter | |
| delegated | JSON Schema and the template language (JSONata) | `EngineEnv.schemaCheck`, `EngineEnv.evalTemplate` | parameter | |
| delegated | URL Standard, RFC 2397 `data:` URLs | `UrlEnv`, `dataUrlOk`, `exUrl` | parameter | |
| delegated | JWE / JWK (RFC 7516, 7517) | `EncryptionObligation` | parameter | |
| delegated | XML Schema `dateTimeStamp` | `createExchange` (`parseTime`) | parameter | |
| delegated | OID4VCI, OID4VP, DIDComm, Digital Credentials | - | informative | Only protocol identifiers appear; no requirement. |

## Validation

- 2.4: Example 1 and the three delegated subsets (`zcapPermits` true and false cases); the five scope examples parse; token checks for `write:/exchanges` and `read:/exchanges`; `scope_prefix_literal`; `ex1_seconds_out_of_range`.
- 3.4: Examples 2, 3, 5, 6, 7, 10, 27 are valid VPRs (`vprOk`); Example 4 has the encrypted-envelope shape and satisfies `envelopedVpS`; a JWK with `d` is rejected; the four `acceptedIssuers` example values; matching of credentials against Examples 5 and 6 (accepted and rejected issuers and suites); Example 8 answers Example 7, and fails with another domain; Examples 9 and 10 queries well-formed; Example 12 shape; Examples 13 (AND) and 14 (OR); `group_readings_differ`.
- 3.6: Example 15 is a well-formed workflow but fails the 3.6.1 schema (`ex15_fails_api_schema`); Examples 16, 30, 31, 32, 33 well-formed; `ex31_index_type`; Example 32's array `credentialQuery`; Examples 18, 19 (valid VPRs, rejected by the printed request schema).
- 3.7: Example 20 (`ex20_must`, HTTPS, length), Examples 21 and 22 (schemes), Examples 23 and 24 (protocols responses, `dcRequestUrl`), Examples 25 and 26 (invite responses), Example 27.
- 3.8: Example 28 (`problemDetailsS`, `ex28_type`, `ex28_should`); Example 29 members (`ex29_members`).
- Engine run on Example 15 (`demoEnv`, file Examples): creation gives `pending`, sequence 0, step `didAuthRequest`; `{}` returns the VPR with the challenge; a presentation from the expected holder completes the exchange with an issued credential in the delivered presentation and stores `results.didAuthRequest.verifiablePresentation`; a further POST is refused; a wrong holder gives 400 with `lastError`; expiry gives 400 and `invalid`; the 3.6.5 current VPR before and after; the 3.6.7 state document satisfies its schema.
- There is no official VCALM test suite in the document; none was sampled.

## Stated claims not proved

- 3.4.3.2: "This attack is mitigated as long as implementations ensure that the appropriate domain is used" (a security claim; only the domain-check obligation is formalised).
- 2.4: "This also accommodates the 16MB size limit of most document-based database storage solutions."
- 3.7.1: "the suggested URL length limit is roughly 2,000 characters" (an informative statement about libraries).
- 3.6.4 / 3.7.4: delegation through the HTTPS domain lets the client "depend on their trust in brand.example" (trust-model claim).
- 3.6: "Many verifiable credential use cases can be implemented using these basic primitives."
- D.1, C, B: the security and privacy claims of the considerations and threat model.

## Observations

1. 1.3: "A conforming holder service implementation MUST provide the interface described in Section 3.6.4 Get Exchange Protocols and Section 3.6.6 Participate in an Exchange." Section 3.1 lists both endpoints under the Workflow Service and none of them under the Holder Service (whose endpoints are derive, credentials and presentations). Choice: the clause is translated as written; `holder_conformance_vs_table` and `holder_table_not_conforming` show that an implementation of exactly the 3.1 holder service endpoints does not conform. Rating: possible defect in normative text.
2. 1.3: "A conforming status service implementation MUST provide the interface described in Section E.3 Update Status", while appendix E says "The status list operations described in this specification (create list, get list, and set status) are non-normative and represent a recommended implementation approach." Choice: both translated; `status_conformance_nonnormative`. Rating: possible defect in normative text.
3. 2.4 Authorization: "The read action enables operations that do not create or update resources in the system". A DELETE neither creates nor updates, so the literal text lets a `read` ZCAP or `read:` scope delete credentials and presentations (3.2.3, 3.5.5). Choice: literal reading in `neededAction`; `delete_needs_only_read`. Rating: possible defect in normative text.
4. 2.4: "on the provided path, or on any path containing the provided path as a prefix". Whether the prefix is a string prefix or a path-segment prefix is not said; as a string prefix `read:/exchanges` also covers `/exchanges-archive` (`scope_prefix_literal`). Choice: string prefix. Rating: narrow (ambiguity).
5. 2.4: "based on the HTTP method (e.g., GET -> read, POST -> write)" gives no mapping for DELETE, the third method the API uses. Choice: `methodAction .delete = none`. Rating: narrow (ambiguity).
6. 3.6.5 defines `GET /workflows/{localWorkflowId}/exchanges/{localExchangeId}/request`, but no table of 3.1 ("all endpoints expected to be exposed by the Workflow Service") lists it (`request_endpoint_unlisted`). Rating: narrow.
7. 1.3: "A conforming workflow service implementation MUST provide all interfaces Section 3.6". Read literally this includes `POST /callbacks/{localCallbackId}` (3.6.8), which 3.1 places on coordinators and which the workflow service calls rather than exposes (`workflow_conformance_includes_callbacks`). Choice: literal reading. Rating: narrow (ambiguity).
8. 3.1 lists `POST /{inviteId}/invite-request/response` with definition "3.7.4 Interaction Protocols Response"; 3.7.4 defines no such endpoint (3.7.5 describes the POST data) (`invite_row_undefined`). Rating: narrow.
9. 3.4.1: each query map "MUST define a type property with an associated string value", but every OpenAPI table that prints the VPR (3.6.1, 3.6.2, 3.6.5, 3.6.6) says "type [array] ... Each item in the type array MUST be a string". Every example uses a string, so Examples 18 and 19 fail the printed 3.6.6 request schema. Choice: `vprQueryOk` follows the prose; `vprApiS` follows the tables. Rating: possible defect in normative text (two MUSTs that no query can meet together).
10. Example 15: its `query` is a single object; 3.4.1 allows "one or more maps", but the 3.6.1 table prints `query [array]`, so the example fails the create-workflow schema (`ex15_fails_api_schema`). Rating: narrow (example).
11. 3.6.1 and others print `acceptedIssuers` items as "an object of the following form: issuer [string]", while 3.4.2 allows a URL string, `{id}` or `{recognizedIn}`, and Example 5 uses `{id}` and a string. Choice: prose (`acceptedIssuerItemOk`). Rating: narrow (schema).
12. 3.4.2 says the `recognizedIn` object has `type` "set to RecognizedEntityCredential"; the linked `qbe.json` requires the constant "VerifiableRecognitionCredential". Choice: prose. Rating: narrow (schema file).
13. 3.4.2 `acceptedIssuers`: "An OPTIONAL array of items, or lists that contain items"; the meaning of a nested list is not given. Choice: flattened one level. Rating: narrow (ambiguity).
14. The tables print `acceptedCryptosuites` and `acceptedEnvelopes` items as "MUST be a undefined:" (a rendering gap). Choice: the 3.4.2 prose (object or string). Rating: narrow (schema).
15. 3.4.2 / 3.4.5: "queries with a missing group value are to be processed under a shared undefined group, where each query would need to be satisfied to fulfill the requirements of the VPR". With grouped and ungrouped queries mixed, the undefined group can be one more alternative (reading A) or always required (reading B); `group_readings_differ` shows the readings differ. Choice: reading A in `vprSatisfied`, reading B as `vprSatisfiedB`. Rating: narrow (ambiguity).
16. Example 10 uses `"required": false` on a query ("optionally include a cryptographic proof"); no section defines `required` on queries, and under 3.4.5 both ungrouped queries are in one AND group, so the BBS proof is in fact required. Rating: narrow (example).
17. Example 9 prose: "the verifier would like the holder to use the DID Web method", but the query lists only `{"method": "key"}`. Rating: narrow (example).
18. Example 32's `credentialQuery` is an array, while 3.4.2 says "The credentialQuery property in a QueryByExample query is a single object" (`qbeShapeOk ex32qbe = false`). Rating: narrow (example).
19. 3.6.1 prints `credentialTemplateIndex [string]`; Example 31 uses the integer `0` (`ex31_index_type`). Choice: both accepted. Rating: narrow (schema / example).
20. Example 1's `expires` and `created` values "2027-06-30T16:45:73Z" have 73 seconds, outside the `dateTime` range (`ex1_seconds_out_of_range`). Rating: narrow (example).
21. Example 15 lists `{"cryptosuite": "ed25519-2020"}`, which is neither a Data Integrity cryptosuite name nor the legacy `Ed25519Signature2020` that 3.4.3.1 allows. Not checked in Lean (the suite registry is not modelled). Rating: narrow (example).
22. 3.8.1 speaks of "the verified property of the VerificationResponse object", a name used nowhere else; Example 29 uses `document`, `warnings`, `errors`, while the 3.3.1 response table uses `credential` and `problemDetails` (`ex29_members`). Choice: the 3.3.1 table. Rating: narrow (example).
23. 3.6: "If the object includes verifiablePresentationRequest, then the exchange is not yet complete ... If the object includes redirectUrl, the exchange is complete". A response with both is both (`response_rules_overlap`). Choice: both predicates kept; the reference engine never sends both. Rating: narrow (ambiguity).
24. 3.6.1 `nextStep`: "This field MUST NOT be present on the final step configuration." With branching and repeated steps (3.6) and templated steps, "final step" has no definition other than the absence of `nextStep`. Choice: `isFinal` is a parameter of `FinalStepRule`. Rating: narrow (ambiguity).
25. 3.6.1: "By default, the result of each issue request is included in the verifiable presentation ... An issue request object MAY include an optional result property ... identifying where the result of the issue request is to be stored." Whether a stored result is still delivered is not said. Choice: `result` replaces delivery. Rating: narrow (ambiguity).
26. 3.6.1: a `result` / `createAuthorizationRequest` value "MUST be either the name of a top-level variable ... or a JSON pointer"; a top-level name such as `/x` or the empty string is also a pointer. Choice: values starting with `/` (and the empty string) are pointers. Rating: narrow (ambiguity).
27. 3.6.7 `sequence`: "A sequence number for the exchange. Set to 0 on creation." When it changes is not said. Choice: every accepted message adds one (`participate_sequence`). Rating: narrow.
28. 3.6.3 / 3.6.2: `expires` is defined, and challenges bound to the exchange end with it, but what a POST to an expired exchange returns is not said. Choice: 400 and state `invalid`. Rating: narrow.
29. 3.6.1 `openId` is "Either `createAuthorizationRequest` or `authorizationRequest` or `clientProfiles`", while the description of `createAuthorizationRequest` says "Either this or authorizationRequest MUST be present, but not both", which would exclude the `clientProfiles`-only form. Choice: `openIdS` has three alternatives; `openIdExclusive` checks the stated pair. Rating: narrow (schema).
30. 3.6.1 `presentationSchema`: "Either A JSON Schema ... type ... MUST be JsonSchema ... or An alternate presentation schema format ... type [string]". Every value of the first form also matches the second, so an exclusive "either" can never hold for a JSON Schema. Choice: inclusive (`anyOf`). Rating: narrow (schema).
31. 2.4: "A default maximum size of 10MB per verifiable credential" does not say whether MB is 10^6 or 2^20 bytes. Choice: 10 * 2^20. Rating: narrow.
32. 3.3.2: `verified` "is set to true if the VerifiablePresentation and all checked VerifiableCredentials passed verification", while 3.8.1 lets warnings (status, validity period) leave `verified` true. Whether a revoked credential "passed verification" is left open. Choice: "passed" = no error (3.8.1). Rating: narrow (ambiguity).
33. The 3.5 table lists `GET /presentations` and `POST /presentations` twice and two rows "Error: API Endpoint not defined - /exchanges/" and ".../{exchangeId}" (rendering artefacts of the OpenAPI source). Rating: narrow (rendering).
