# Verifiable Credentials Data Model v2.0: Lean translation coverage

## Documents

- Verifiable Credentials Data Model v2.0, W3C Recommendation, 15 May 2025, https://www.w3.org/TR/vc-data-model-2.0/ (fetched 11 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/verifiable-credentials/src/vc.html`, text extracts `vc.txt`, `vcn.txt`, `vcc.txt`). The whole document: sections 1 to 11 and Appendices A to G; every example extracted to `ex/`.
- Base context https://www.w3.org/ns/credentials/v2 (`src/ctx.json`): digest equals the one printed in B.1. Contexts `examples/v2` and `undefined-terms/v2` (`src/examples_ctx.json`, `src/undefined_ctx.json`) are `@vocab`-only.
- Vocabulary https://www.w3.org/2018/credentials# (`src/vocab.ttl`, `src/vocab.jsonld`): the version served on 11 Dec 2026 is "v2.1" (draft); its digest differs from B.2 (Observation 13).
- Errata: the errata page is rendered by script and could not be read (`src/errata3.html`); the GitHub issues labelled "errata" (`src/errata_issues.json`) date from the 1.x era and were not used.
- Delegated to other documents (parameters): JSON-LD 1.1 processing, URL Standard syntax, BCP 47, Multibase, hash functions, the securing specifications (Data Integrity, JOSE/COSE, SD-JWT), Bitstring Status List, media type registry.
- Lean: `Owl2Verify/SemWeb/Full/VerifiableCredentials.lean` and the parts in `Owl2Verify/SemWeb/Full/VerifiableCredentials/` (namespace `Owl2Verify.SemWeb.Full.VerifiableCredentials`). No other module of the repository is imported. No earlier fragment exists.

## Summary

- 94 items in the inventory: 53 full, 15 simplified, 9 parameter, 17 omitted.
- 4,128 lines of Lean in 13 files; 140 theorems and 1 `example`; 57 requirement constructors (`Req`), each with a violating document (`every_req_has_violation`, `Req.all_complete`) except `notSecured`, which is shown by `notSecured_violation`; 38 example documents encoded (all but Examples 16 and 32, which are fragments and a regular expression) and 9 secured variants checked; no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`; `#print axioms` on all 140 theorems gives only `propext`, `Classical.choice`, `Quot.sound` (134), `propext` (3) or no axioms (3).
- Limits in plain words:
  1. JSON-LD processing, cryptographic verification, URL, `data:` URL, media type and language tag syntax, and `digestMultibase` are parameters; the reference instance (`refEnv`) uses approximations, so a document accepted here may still be rejected by a real JSON-LD processor or a real securing mechanism.
  2. The 4.8 and 5.2 rules that need the meaning of a term (every key must be defined by a context; every object must be the subject of a claim) are decided by a coarse key scan of the JSON, not by expansion.
  3. The security and privacy properties (5.7 non-leakage, 4.10 no tracking in full, trust, authorization, section 8 to 10) are not proved; only the verifier algorithm of 7.1 is proved sound relative to a lawful securing mechanism.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1 | What is a verifiable credential (prose) | - | omitted | Informative. |
| 1.2 | Ecosystem roles: issuer, holder, verifier, subject, verifiable data registry | `Role`, `Entity` | simplified | Roles as data; the flows are not modelled. |
| 1.3 | Everything not marked non-normative is normative; BCP 14 keywords | - | omitted | Reading convention. |
| 1.3 | Conforming document is a compacted JSON-LD document | `Req.documentNotObject`, `Req.notCompactedJsonLd`, `Env.isCompacted` | parameter | Default: a JSON object. JSON-LD compaction is not decided. |
| 1.3 | MUST be a verifiable credential (application/vc) or presentation (application/vp) | `Req.neitherCredentialNorPresentation`, `checkDocument` | full | Enveloped types also accepted (Observation 8). |
| 1.3 | MUST be secured by at least one securing mechanism | `checkSecured`, `ConformingSecured`, `isEmbeddedSecured` | simplified | Embedded proof, or an envelope verified elsewhere (flag). |
| 1.3 | Conforming issuer implementation | `IssuerConforms` | full | Predicate on an issue function. |
| 1.3 | Conforming verifier implementation | `Verifier.Conforms`, `Verifier.verify_conforms` | full | Proved for the algorithm of 7.1. |
| 1.3 | Optional properties MAY be ignored | - | omitted | Permission. |
| 2 | claim, credential, graph, default graph, named graph | `Claim`, `Credential`, `Graph`, `Dataset` | full | Local RDF-like terms. |
| 2 | presentation, verifiable credential, verifiable presentation | `Dataset.isCredentialDataset`, `Dataset.isPresentationDataset` | simplified | Graph shape only. |
| 2 | decentralized identifier, URL, verification material | `Env.isUrl` | parameter | URL Standard / DID syntax delegated. |
| 2 | entity, holder, issuer, subject, verifier, verifiable data registry | `Entity`, `Role` | simplified | |
| 2 | credential repository, selective disclosure, unlinkable disclosure, validation | - | omitted | Definitions with no formal content (validation is out of scope by its own text). |
| 2 | verification | `Verifier.verify` | full | |
| 3.1 | Claims as subject-property-value; Figures 2 to 4 | `Claim`, `fig3`, `fig4` | full | Figure 4 has three claims. |
| 3.2 | Credential graph and proof graph; Figures 5 to 7 | `fig6`, `fig7`, `Dataset.graphCount` | full | 2 and 1 graphs. |
| 3.3 | Presentation graphs; Figures 8 to 10 | `fig9`, `fig10` | full | 4 and 2 graphs. |
| 3.3 | Figure 11 (over 21) | `fig11` | full | |
| 4.1 | Template (Example 1) | `ex1` | full | Has no issuer (Observation 19). |
| 4.2 | Properties defined for a credential | `section42Listed`, `vcProperties`, `section42Undefined` | full | `status` not defined (Observation 1). |
| 4.3 | `@context` MUST be present | `Req.contextMissing` | full | |
| 4.3 | Value MUST be an ordered set | `Req.contextShape`, `Req.contextDuplicate` | simplified | Single string accepted; duplicates rejected (Observation 6). |
| 4.3 | First item MUST be the base context URL | `Req.contextFirstNotBase` | full | |
| 4.3 | Later items URLs or objects, processable as JSON-LD context | `Req.contextItemInvalid`, `Req.contextItemNotProcessable`, `Env.contextProcessable` | parameter | Processability is a parameter. |
| 4.3 | Developers MUST understand every context; integrity-protected contexts MAY be required | - | omitted | Not decidable on a document. |
| 4.3 | Examples context not for production | `examplesContextUrl` | simplified | Data only. |
| 4.4 | `id` optional, single URL | `checkId`, `Req.idNotUrl` | parameter | URL syntax approximated. |
| 4.4 | Dereferenceable, RECOMMENDED machine-readable | - | omitted | Needs network. |
| 4.5 | `type` MUST be present, terms and absolute URLs, order irrelevant | `Req.typeMissing`, `Req.typeInvalid`, `typesOf_reverse_vc` | full | "terms and URLs" read as "or" (Observation 17). |
| 4.5 | Table: objects that MUST have a type (7 rows) | `Req.typeMissingVerifiableCredential`, `Req.statusTypeMissing`, `Req.termsTypeMissing`, `Req.evidenceTypeMissing`, `Req.refreshTypeMissing`, `Req.schemaTypeMissing`, `Req.neitherCredentialNorPresentation` | full | One requirement per row. |
| 4.5 | SHOULD narrower types | `Warn.typeNotSpecific` | full | |
| 4.6 | `name`, `description`: string or language value object | `checkLangString`, `Req.nameInvalid`, `Req.descriptionInvalid` | full | Arrays accepted (Observation 5). |
| 4.7 | `issuer` MUST be present; URL or object with URL `id` | `checkIssuer`, `Req.issuerMissing`, `Req.issuerInvalid` | full | |
| 4.8 | `credentialSubject` MUST be present; set of objects; each subject of a claim; optional `id` | `checkSubject`, `Req.subjectMissing/NotObjects/NoClaims` | simplified | "subject of a claim" read as having a property besides `id` (Observation 18). |
| 4.9 | `validFrom`, `validUntil`: dateTimeStamp strings | `isDateTimeStamp`, `Req.validFromInvalid`, `Req.validUntilInvalid` | full | |
| 4.9 | validFrom temporally same or earlier than validUntil | `temporallyLe`, `Instant.le`, `Req.validityOrder` | full | Exact rational comparison. |
| 4.9 | Temporal comparison on a timeline; valid indefinitely when absent | `DateTime.toInstant`, `validAt` | full | |
| 4.10 | `credentialStatus`: object or non-empty set; `id` optional, `type` required | `checkObjects`, `Req.statusNotObjects`, `Req.statusTypeMissing` | full | |
| 4.10 | Status specifications MUST NOT enable tracking | `StatusProtocol.NonTracking` | simplified | Observation view must not depend on the credential. |
| 4.10 | Conflicting statuses are business logic | - | omitted | Out of scope by its text. |
| 4.11 | `credentialSchema`: one or more, with `type` and URL `id` | `Req.schemaNotObjects`, `Req.schemaTypeMissing`, `Req.schemaIdInvalid` | full | Type-specific processing is a parameter. |
| 4.12 | Enveloping and embedded proofs | `SecuringClass`, `isEmbeddedSecured`, `SecuringMechanism` | parameter | The mechanism is a parameter. |
| 4.13 | Presentation `id`, `type` MUST contain VerifiablePresentation | `checkVP`, `Req.neitherCredentialNorPresentation` | full | |
| 4.13 | `verifiableCredential`: objects only, secured | `Req.presentationCredentialNotObject`, `Req.presentationCredentialNotSecured` | simplified | Secured = own proof or proof of the presentation. |
| 4.13 | `holder`: URL or object with `id` | `checkHolder`, `Req.holderInvalid` | full | |
| 4.13 | EnvelopedVerifiableCredential: context, data: URL id, type | `checkEnveloped`, `Req.envelopedContextMissing/ContextTerms/IdNotDataUrl/TypeInvalid` | full | `data:` URL syntax approximated. |
| 4.13 | EnvelopedVerifiablePresentation | `checkEnveloped true` | full | Example 19. |
| 4.13 | Self-asserted credential, holder MUST be present | `selfAsserted`, `Req.selfAssertedHolderMissing` | simplified | Observation 7. |
| 4.13 | Presentations SHOULD be short-lived and bound to a challenge | - | omitted | Mechanism-dependent. |
| 5.1 | Trust model | - | omitted | Non-normative. |
| 5.2 | Extensibility: contexts, protected terms not redefinable | `protectedRedefinitions`, `Req.protectedTermRedefined` | full | |
| 5.2 | New terms MUST map to URLs; context MUST map each term | `extensionTermsWithoutUrl` | full | |
| 5.2 | Human-readable documentation MUST be published | - | omitted | Not on the document. |
| 5.2 | SHOULD NOT use `@vocab`; undefined-terms context MUST be last | `Req.undefinedTermsContextMissing`, `Warn.usesVocab` | simplified | Coarse term scan; `@vocab` contexts count as defining all. |
| 5.3 | `relatedResource`: objects, `id` URL unique, `mediaType`, digests, at least one digest | `checkRelatedResource`, `Req.relatedResource*` | full | `digestMultibase` check is a parameter. |
| 5.3 | `digestSRI` grammar | `parseSriString` | full | Option expressions skipped. |
| 5.3 | Verifier MUST compute digest and error on mismatch | `checkResourceDigests`, `ResourceAccess` | parameter | Fetch and hash functions are parameters. |
| 5.3 | HTTP Accept / Content-Type SHOULDs; sha384 minimum | `Warn.digestWeak` | simplified | HTTP part omitted. |
| 5.4 | `refreshService` | `Req.refreshNotObjects`, `Req.refreshTypeMissing` | full | Also in presentations. |
| 5.5 | `termsOfUse` | `Req.termsNotObjects`, `Req.termsTypeMissing` | full | Credentials and presentations. |
| 5.6 | `evidence` | `Req.evidenceNotObjects`, `Req.evidenceTypeMissing` | full | |
| 5.7 | Zero-knowledge proofs; MUST NOT leak correlation | Examples 30, 31 as data | omitted | Property not formalisable without a crypto model. |
| 5.8 | dateTimeStamp regular expression (Example 32) | `parseDateTime`, `matchesDateTimeStampRegex` | full | Hand parser, not a regex engine. |
| 5.8 | No offset interpreted as UTC; SHOULD use dateTimeStamp | `DateTime.toInstant`, `Warn.timeWithoutOffset` | full | Observation 3. |
| 5.9 | Authorization | - | omitted | Non-normative. |
| 5.10 | Reserved `confidenceMethod`, `renderMethod`: type MUST be given; vocabulary URL | `Req.reservedTypeMissing`, `reserved_iris` | full | |
| 5.11 | Ecosystem compatibility rules | `Transformation`, `Transformation.Compatible` | parameter | Registered media type and conversion are parameters. |
| 5.12 | Verifiable credential graphs | `Graph.isVerifiableCredentialGraph`, `scopeNode`, `JsonLdProcessor.GraphContainerLaw` | full | Processor is a parameter. |
| 5.13 | Securing mechanism specification rules | `SecuringSpecification`, `securesAllGraphs`, `Dataset.graphsToSecure`, `SecuringMechanism.Lawful` | parameter | Prose obligations kept as propositions. |
| 5.13 | Verification result: verified, verifiedDocument, mediaType | `SecuringResult` | full | |
| 6 | Arity: id, issuer, validFrom, validUntil single | `checkSingle`, `Req.singleValueExpected` | full | |
| 6 | Syntaxes other than JSON-LD map to the model | - | omitted | No syntax defined. |
| 6.1 | JSON-LD 1.1; features, graph containers, `@protected` | `baseContextJson`, `graph_containers`, `all_terms_protected` | full | |
| 6.1 | Compacted form MUST; advice on `@base`, `@vocab`, inline contexts, full URLs | `Env.isCompacted`, `Warn.inlineContext/usesVocab` | simplified | Full-URL advice not reported. |
| 6.1 | Lists and arrays, `@json` (Examples 33, 34) | `ex33`, `ex34` | full | Data only. |
| 6.2 | Media types application/vc, application/vp; precision algorithm | `inferMediaType`, `applicationVc`, `applicationVp` | full | |
| 6.3 | Type-specific processing rule | `contextsAsExpected` | full | Hashes are a parameter. |
| 7.1 | Verification algorithm (steps 1-4, output map) | `Verifier.verify`, `Verifier.finish`, `VerificationOutput` | full | Missing-mechanism case is an unspecified gap (Observation 9). |
| 7.1 | Steps may be reordered; implementations MAY produce other errors | - | omitted | Permission. |
| 7.1 / B.1 | JSON-LD processing error is a verification failure | `Verifier.verifyWithJsonLd` | parameter | Processor is a parameter. |
| 7.2 | ProblemDetails (type URL, title, detail) and four types | `ProblemDetails`, `ProblemType` | full | |
| 8, 9, 10 | Privacy, security, accessibility | - | omitted | Non-normative; contain no MUST. |
| 11.1 | Language value object (MUST @value, MUST NOT other keys, @direction) | `checkLangValue`, `Req.langValue*` | full | Tag well-formedness is a SHOULD (`Warn`). |
| 11.2 | Defaults und / auto | `effectiveLanguage`, `effectiveDirection` | full | |
| A | Validation (non-normative) | `validAt` | simplified | Only the validity period. |
| B.1 | Base context: digest, term table, `@protected` | `baseContextDigest`, `baseContextJson`, `baseTerms`, `baseTable` | full | The file digest is stated, not recomputed in Lean (no hash function). |
| B.2 | Vocabulary files and digests | `vocabEntries`, `vocabMentions` | simplified | Turtle fetched is the 2.1 draft; digest differs (Observation 13). |
| B.2 | Seven base classes | `baseClassProperty`, `baseClassRangesAgree` | full | |
| B.3.1 | `sriString` datatype | `parseSriString`, `parseBase64Value` | full | |
| B.4 | Contexts, types, schemas (non-normative) | - | omitted | |
| C | IANA registrations | `MediaTypeRegistration` | full | Data. |
| D | Additional diagrams | `fig14` | full | Six graphs. |
| E, F, G | History, acknowledgements, references | - | omitted | |

## Validation

- Every example document of the Recommendation is encoded as Lean data (`ExampleData`) and checked with `decide`: all conform (`exN_conforms`) except Example 1 (template without `issuer`; `ex1_not_conforming`, `ex23_not_a_credential`) and Example 23 (a context file, not a credential). Nine secured variants are conforming and carry an embedded proof (`exN_secured_conforms`).
- One violating document per MUST (`Violations`): each makes `checkVC`, `checkVP` or `checkDocument` report exactly that requirement; `every_req_has_violation` covers all constructors of `Req`.
- Dates: `isDateTimeStamp` is checked on accepted and rejected strings including 31 February, leap seconds and offsets (`Validation`); timeline order is checked on pairs across offsets and fractions.
- Base context: the term table read from the embedded JSON equals a stated table (`baseTable_eq`); every term is protected (`all_terms_protected`); scope definitions for the seven types are checked (`ContextFacts`).
- Vocabulary: every property, class and datatype of the document is declared in the vocabulary (`doc_properties_declared`, `doc_classes_declared`), and the vocabulary entries absent from the document are listed (`ContextFacts`, `Vocab`).
- Figures 3, 4, 6, 7, 9, 10, 14 are datasets with the expected graph counts (`Figures`). A toy securing mechanism is proved lawful and the verifier run on it (`toyMech_lawful`, `toy_sound`, rejection cases).
- All files compile with zero errors; `#print axioms` run over every theorem.

## Stated claims not proved

- 1.3 "A conforming document MUST be secured": only the structural part and the presence of an embedded proof are decided; validity of a proof is a parameter.
- 5.7 "MUST NOT leak" information that enables correlation: not formalisable without a model of the zero-knowledge mechanism.
- 4.10 status protocols "MUST NOT enable tracking": stated for an abstract observation view (`StatusProtocol`), not proved for a protocol.
- 4.3 "Developers MUST understand every context" and 5.2 documentation duties: not about documents.
- B.1 digest of the base context file: the stated digest is recorded; Lean has no hash function, so it is not recomputed (the file was hashed outside Lean and matches).
- The comparison of the context IRIs with the vocabulary's list of mentioned terms (Observation 14) was done by evaluation and is not a theorem: the kernel proof ran out of memory.

## Observations

Quotes are from the saved text of the Recommendation. "Earlier audit": no earlier module or report exists for this specification (`audit/semweb/` has no Verifiable Credentials report), so every item below is new.

1. 4.2 lists `status`: "status Defined in Section 4.10 Status." The property defined there and in the base context is `credentialStatus`. Choice: the check uses `credentialStatus`; `section42Undefined = ["status"]` is proved. New.
2. 1.3: "A conforming document MUST be secured by at least one securing mechanism". 5.13: the verification algorithm returns the document "without including any securing mechanism information, such as proof". 7.1 step 4: "ensure that result.document is a conforming document". The document returned by a mechanism can therefore never be secured, so step 4 cannot require securedness. Choice: step 4 checks the structural requirements only (`checkDocument`); securedness is `checkSecured`. New.
3. 4.9: validFrom "MUST be a [XMLSCHEMA11-2] dateTimeStamp string"; 5.8: "Time values that are incorrectly serialized without an offset MUST be interpreted as UTC" and "SHOULD be specified in dateTimeStamp format". A value without offset is both forbidden (4.9) and given a meaning (5.8). Choice: 4.9 is the MUST (`Req.validFromInvalid`); `toInstant` implements the 5.8 reading. The base context types the values `xsd:dateTime`, which accepts them, so no RDF-level check catches it. New.
4. 5.8: "the regular expression below allows for 31 days in every month". Choice: `isDateTimeStamp` also checks the day against the month (the lexical space of dateTimeStamp excludes 31 February); `matchesDateTimeStampRegex` is the regular expression alone. New.
5. 4.6: "the value of the name property MUST be a string or a language value object"; 11.1: "Multiple language value objects MAY be provided as an array value for the property". Choice: arrays of strings and language value objects accepted. New.
6. 4.3: "The value of the @context property MUST be an ordered set where the first item is a URL". Examples 18, 19 and 31 write `"@context": "https://www.w3.org/ns/credentials/v2"`, a bare string. Choice: a string counts as a set of one; a repeated item is rejected because it is not a set. New.
7. 4.13: "A verifiable presentation that includes a self-asserted verifiable credential, which is secured only using the same mechanism as the verifiable presentation, MUST include a holder property", but self-asserted is defined as "the value of the issuer property ... is identical to the value of the holder property". Without a holder nothing is self-asserted, so the requirement is circular. Choice: an embedded credential without its own proof requires a `holder`. New.
8. 1.3: "A conforming document MUST be either a verifiable credential ... or a verifiable presentation", yet Example 19 shows a top-level object of type `EnvelopedVerifiablePresentation`. Choice: enveloped objects are accepted as documents. New.
9. 7.1 step 1 and 2 do not say what happens when no `verifyProof` function matches the media type, when the bytes are not JSON although a map is expected, or when the call is unsuccessful. Choice: status false and a PARSING_ERROR. New.
10. 5.13 names the result items `verified`, `verifiedDocument`, `mediaType`; 7.1 names them `status`, `document`, `mediaType`. Choice: both records kept (`SecuringResult`, `VerificationOutput`). New.
11. B.2: RefreshService "placed into the credentialRefresh property"; the property is `refreshService`. New.
12. 4.5: "The value of the type property MUST be one or more terms and absolute URL strings." Choice: each value is a term or an absolute URL. New.
13. B.2 gives the digest `9db03c54...` for `https://www.w3.org/2018/credentials#`; the file now served (11 Dec 2026) has digest `4c03cf32...` and is "Verifiable Credentials Vocabulary v2.1" (date 2026-11-29). The base context file still matches the digest `59955ced...` of B.1. The vocabulary compared here is therefore the 2.1 draft; differences from the document are `exchangeData` (new) and the deprecated `expirationDate`, `issuanceDate`. New.
14. The Turtle file lists as mentioned by the context `sec:authentication`, `sec:capabilityDelegation`, `sec:capabilityInvocation`, `sec:keyAgreement` and `cred:exchangeData`; the context defines `...authenticationMethod`, `...capabilityDelegationMethod`, `...capabilityInvocationMethod`, `...keyAgreementMethod`, and the top-level `kid` as `jose#kid` (not listed). Found by evaluation only (not a theorem: a `decide` proof of the comparison exhausts memory). New.
15. 5.10 calls `confidenceMethod` and `renderMethod` reserved ("none of these properties are defined by this specification"); the vocabulary gives the classes status `reserved` and the properties `stable`. New.
16. 5.2 requires the undefined-terms context when "the contexts do not define all terms"; the example context is a bare `@vocab` context. Choice: `@vocab` contexts count as defining every term. New.
17. 4.2 does not list `relatedResource`, `confidenceMethod`, `renderMethod`, although the base context defines them for credentials (5.3, 5.10). New.
18. 4.8: "each object MUST be the subject of one or more claims". An object with only an `id` has no claim. Choice: at least one property other than `id` (a `type` counts). New.
19. Example 1 has no `issuer`, which 4.7 requires; it is a template for an issuer to complete. `checkDocument` reports `issuerMissing`. New.
20. Sources of examples that are not valid JSON: Example 28 (stray second brace), Example 31 (unquoted keys, missing commas), Examples 17, 20, 21 (`{ ... }`), Example 36 (placeholders `LANGUAGE`, `DIRECTION`, missing comma). The data files repair them (comment on each definition). New.
