# Verifiable Credentials Data Model v2.0: Lean translation coverage

## Documents

- Verifiable Credentials Data Model v2.0, W3C Recommendation, 15 May 2025, https://www.w3.org/TR/vc-data-model-2.0/ (fetched 11 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/verifiable-credentials/src/vc.html`, text extracts `vc.txt`, `vcn.txt`, `vcc.txt`). The whole document: sections 1 to 11 and Appendices A to G; every example extracted to `ex/`.
- Base context https://www.w3.org/ns/credentials/v2 (`src/ctx.json`): digest equals the one printed in B.1. Contexts `examples/v2` and `undefined-terms/v2` (`src/examples_ctx.json`, `src/undefined_ctx.json`) are `@vocab`-only.
- Vocabulary https://www.w3.org/2018/credentials# (`src/vocab.ttl`, `src/vocab.jsonld`): the version served on 11 Dec 2026 is "v2.1" (draft); its digest differs from B.2 (Observation 13).
- Errata: the errata page is rendered by script and could not be read (`src/errata3.html`); the GitHub issues labelled "errata" (`src/errata_issues.json`) date from the 1.x era and were not used.
- Delegated to other documents (parameters): JSON-LD 1.1 processing, URL Standard syntax, BCP 47, Multibase, hash functions, the securing specifications (Data Integrity, JOSE/COSE, SD-JWT), Bitstring Status List, media type registry.
- Lean: `Owl2Verify/SemWeb/Full/VerifiableCredentials.lean` and the parts in `Owl2Verify/SemWeb/Full/VerifiableCredentials/` (namespace `Owl2Verify.SemWeb.Full.VerifiableCredentials`). No other module of the repository is imported. No earlier fragment exists.

## Summary

- 99 items in the inventory: 71 full, 6 simplified, 13 parameter, 0 omitted, 9 informative.
- 5,295 lines of Lean in 17 files; 176 theorems and 1 `example`; 57 requirement constructors (`Req`), each with a violating document (`every_req_has_violation`, `Req.all_complete`) except `notSecured`, which is shown by `notSecured_violation`; 38 example documents encoded (all but Examples 16 and 32, which are fragments and a regular expression) and 9 secured variants checked; no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`; `#print axioms` on all theorems gives only `propext`, `Classical.choice`, `Quot.sound` (or a subset).
- Limits in plain words:
  1. JSON-LD processing, cryptographic verification, hashing, URL, media type and language tag syntax, and `digestMultibase` are parameters; the reference instance (`refEnv`) uses approximations, so a document accepted here may still be rejected by a real JSON-LD processor or a real securing mechanism.
  2. Which keys a document's contexts define (5.2) follows the JSON-LD 1.1 scoping rules the base context uses, not full JSON-LD expansion; contexts of unknown content count as defining every term.
  3. The privacy properties (4.10 no tracking, 5.7 no correlation) are abstract models, not proved for any protocol or mechanism; trust and authorization (5.1, 5.9, 8 to 10) are not formalised; Appendix A is translated with the verifier's business rules as parameters.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1 | What is a verifiable credential (prose) | - | informative | Informative. |
| 1.2 | Ecosystem roles: issuer, holder, verifier, subject, verifiable data registry; Figure 1 flows | `Role`, `Entity`, `Flow`, `Flow.ends` | full | Non-normative; roles as data, the five arrows of Figure 1 (labels from `diagrams/ecosystem.svg`). Completion pass. |
| 1.3 | Everything not marked non-normative is normative; BCP 14 keywords | - | informative | Reading convention. |
| 1.3 | Conforming document is a compacted JSON-LD document | `Req.documentNotObject`, `Req.notCompactedJsonLd`, `Env.isCompacted` | parameter | Default: a JSON object. JSON-LD compaction is not decided. |
| 1.3 | MUST be a verifiable credential (application/vc) or presentation (application/vp) | `Req.neitherCredentialNorPresentation`, `checkDocument` | full | Completion pass (review NAP-51): an enveloped object on its own (Example 19) is no longer accepted as a document; its 4.13 rules are `checkEnvelopedObject`. |
| 1.3 | MUST be secured by at least one securing mechanism | `SecuredBy`, `checkSecured`, `ConformingSecured`, `isEmbeddedSecured` | parameter | Secured = a known mechanism (parameter) verifies the secured form and returns the document; `checkSecured` is the structural shadow (embedded proof, or an envelope verified elsewhere). Completion pass. |
| 1.3 | Conforming issuer implementation | `IssuerConforms` | full | Predicate on an issue function. |
| 1.3 | Conforming verifier implementation | `Verifier.Conforms`, `Verifier.verify_conforms` | full | Proved for the algorithm of 7.1. |
| 1.3 | Optional properties MAY be ignored | `optionalCredentialProperties`, `requiredCredentialProperties`, `ignoreOptional` | full | Checked: ignoring them keeps Example 14 conforming. Completion pass. |
| 2 | claim, credential, graph, default graph, named graph | `Claim`, `Credential`, `Graph`, `Dataset` | full | Local RDF-like terms. |
| 2 | presentation, verifiable credential, verifiable presentation | `IsVerifiableCredential`, `IsVerifiablePresentation`, `Dataset.isCredentialDataset`, `Dataset.isPresentationDataset` | full | Conforming document of the type, secured by a mechanism (cryptography is the `SecuringMechanism` parameter); graph shape. Completion pass. |
| 2 | decentralized identifier, URL, verification material | `Env.isUrl` | parameter | URL Standard / DID syntax delegated. |
| 2 | entity, holder, issuer, subject, verifier, verifiable data registry | `Entity`, `Role`, `Flow` | full | Roles have no formal content beyond the role names and the flows of Figure 1. Completion pass. |
| 2 | credential repository, selective disclosure, unlinkable disclosure, validation | - | informative | definitions of terms; the text itself says validation is out of scope |
| 2 | verification | `Verifier.verify` | full | |
| 3.1 | Claims as subject-property-value; Figures 2 to 4 | `Claim`, `fig3`, `fig4` | full | Figure 4 has three claims. |
| 3.2 | Credential graph and proof graph; Figures 5 to 7 | `fig6`, `fig7`, `Dataset.graphCount` | full | 2 and 1 graphs. |
| 3.3 | Presentation graphs; Figures 8 to 10 | `fig9`, `fig10` | full | 4 and 2 graphs. |
| 3.3 | Figure 11 (over 21) | `fig11` | full | |
| 4.1 | Template (Example 1) | `ex1` | full | Has no issuer (Observation 19). |
| 4.2 | Properties defined for a credential | `section42Listed`, `vcProperties`, `section42Undefined` | full | `status` not defined (Observation 1). |
| 4.3 | `@context` MUST be present | `Req.contextMissing` | full | |
| 4.3 | Value MUST be an ordered set | `Req.contextShape`, `Req.contextDuplicate`, `Env.contextStringIsSet` | full | Both readings of a bare string: set of one (default) or not a set (`contextStringIsSet := false`, the W3C JSON Schema reading); duplicates rejected (Observation 6). Completion pass. |
| 4.3 | First item MUST be the base context URL | `Req.contextFirstNotBase` | full | |
| 4.3 | Later items URLs or objects, processable as JSON-LD context | `Req.contextItemInvalid`, `Req.contextItemNotProcessable`, `Env.contextProcessable` | parameter | Processability is a parameter. |
| 4.3 | Developers MUST understand every context; integrity-protected contexts MAY be required | `ApplicationUnderstandsContexts`, `contextItemsOf`, `understands_nil` | simplified | `ApplicationUnderstandsContexts`: every `@context` item is understood by the application; "understand ... to the extent that it affects the meaning" is not defined by the text, so it is an argument (`understands`); the MAY about integrity-protected contexts is a permission |
| 4.3 | Examples context not for production | `examplesContextUrl`, `Warn.examplesContext` | full | "Implementations are expected to not use this URL for any other purpose" (no MUST): reported as advice. Completion pass. |
| 4.4 | `id` optional, single URL | `checkId`, `Req.idNotUrl` | parameter | URL syntax approximated. |
| 4.4 | Dereferenceable, RECOMMENDED machine-readable | `IdDereferencesToMachineReadable`, `undereferenceable_id_ok` | simplified | `IdDereferencesToMachineReadable`: if the `id` dereferences (argument `deref`, by the URL scheme) the result is machine-readable about the id; "machine-readable information about the id" is not defined by the text, so it is an argument (`machineReadable`) |
| 4.5 | `type` MUST be present, terms and absolute URLs, order irrelevant | `Req.typeMissing`, `Req.typeInvalid`, `typesOf_reverse_vc` | full | "terms and URLs" read as "or" (Observation 12). |
| 4.5 | Table: objects that MUST have a type (7 rows) | `Req.typeMissingVerifiableCredential`, `Req.statusTypeMissing`, `Req.termsTypeMissing`, `Req.evidenceTypeMissing`, `Req.refreshTypeMissing`, `Req.schemaTypeMissing`, `Req.neitherCredentialNorPresentation` | full | One requirement per row. |
| 4.5 | SHOULD narrower types | `Warn.typeNotSpecific` | full | |
| 4.6 | `name`, `description`: string or language value object | `checkLangString`, `Req.nameInvalid`, `Req.descriptionInvalid` | full | Arrays accepted (Observation 5). |
| 4.7 | `issuer` MUST be present; URL or object with URL `id` | `checkIssuer`, `Req.issuerMissing`, `Req.issuerInvalid` | full | |
| 4.8 | `credentialSubject` MUST be present; set of objects; each subject of a claim; optional `id` | `checkSubject`, `Req.subjectMissing/NotObjects/NoClaims` | full | A subject object has a property besides `id` (a `type` is a claim); review NAP-61 confirms this is the requirement (Observation 18). |
| 4.9 | `validFrom`, `validUntil`: dateTimeStamp strings | `isDateTimeStamp`, `Req.validFromInvalid`, `Req.validUntilInvalid` | full | |
| 4.9 | validFrom temporally same or earlier than validUntil (and the symmetric sentence on validUntil) | `temporallyLe`, `Instant.le`, `Req.validityOrder` | full | Exact rational comparison. |
| 4.9 | Temporal comparison on a timeline; valid indefinitely when absent | `DateTime.toInstant`, `validAt` | full | |
| 4.10 | `credentialStatus`: object or non-empty set; `id` optional, `type` required | `checkObjects`, `Req.statusNotObjects`, `Req.statusTypeMissing` | full | |
| 4.10 | Status specifications MUST NOT enable tracking | `StatusProtocol.NonTracking` | simplified | Observation view must not depend on the credential. Stays simplified: "tracking" and "phoning home" are properties of a protocol and its network, which the document does not define. |
| 4.10 | Conflicting statuses are business logic | - | informative | the text says it is business logic and out of scope |
| 4.11 | `credentialSchema`: one or more, with `type` and URL `id` | `Req.schemaNotObjects`, `Req.schemaTypeMissing`, `Req.schemaIdInvalid` | full | Type-specific processing is the next row. |
| 4.11 | "validity is determined according to the processing rules outlined by each associated type property" | `SchemaProcessors`, `schemaObjects`, `schemasValid` | parameter | Row added in the completion pass; the processing rule of each schema type (for example JSON Schema) is a parameter. |
| 4.12 | Enveloping and embedded proofs | `SecuringClass`, `isEmbeddedSecured`, `SecuringMechanism` | parameter | The mechanism is a parameter. |
| 4.13 | Presentation `id`, `type` MUST contain VerifiablePresentation | `checkVP`, `Req.neitherCredentialNorPresentation` | full | |
| 4.13 | `verifiableCredential`: objects only, secured | `Req.presentationCredentialNotObject`, `Req.presentationCredentialNotSecured`, `Env.outerSecured` | full | Secured = own proof, proof of the presentation, enveloped, or the presentation secured by a mechanism whose information is no longer visible (`outerSecured`, set by step 4 of 7.1). Cryptographic validity is the mechanism parameter. Completion pass. |
| 4.13 | `holder`: URL or object with `id` | `checkHolder`, `Req.holderInvalid` | full | |
| 4.13 | EnvelopedVerifiableCredential: context, data: URL id, type | `checkEnveloped`, `Req.envelopedContextMissing/ContextTerms/IdNotDataUrl/TypeInvalid`, `isDataUrlRfc2397` | full | `data:` URL: the grammar of RFC 2397 (completion pass; quoted-string parameter values not accepted). |
| 4.13 | EnvelopedVerifiablePresentation | `checkEnveloped true`, `checkEnvelopedObject` | full | Example 19 (`ex19_enveloped_not_a_conforming_document`). |
| 4.13 | Self-asserted credential, holder MUST be present | `selfAssertedIn`, `literalSelfAssertedHolderViolated`, `literalSelfAssertedHolder_never_violated`, `selfAsserted`, `Req.selfAssertedHolderMissing` | full | The literal rule is transcribed and proved never violable; the checker keeps the repair (an unsecured embedded credential needs a holder) as `Req.selfAssertedHolderMissing` (Observation 7, review NAP-50). Completion pass. |
| 4.13 | Presentations SHOULD be short-lived and bound to a challenge | `ShortLivedAndBound` | full | Lifetime and challenge are read through mechanism parameters. Completion pass. |
| 5.1 | Trust model | - | informative | Non-normative. |
| 5.2 | Extensibility: contexts, protected terms not redefinable | `protectedRedefinitions`, `Req.protectedTermRedefined` | full | |
| 5.2 | New terms MUST map to URLs; context MUST map each term | `extensionTermsWithoutUrl` | full | |
| 5.2 | Human-readable documentation MUST be published | `ExtensionContextsDocumented`, `baseContext_needs_no_documentation` | simplified | `ExtensionContextsDocumented`: every context URL other than the base context has published documentation; "published human-readable documentation" is not defined, so it is an argument (`documented`) |
| 5.2 | SHOULD NOT use `@vocab`; undefined-terms context MUST be last | `Req.undefinedTermsContextMissing`, `Warn.usesVocab`, `undefinedTerms`, `undefinedKeyPaths`, `applyContext`, `baseTermsLit` | simplified | Completion pass: the coarse key scan is replaced by the JSON-LD 1.1 scoping rules (embedded, type-scoped non-propagating, property-scoped, `null` reset, `@vocab`), so a term defined only for the credential (`validFrom`) is undefined inside `credentialSubject`. Stays simplified because full JSON-LD 1.1 context processing is another specification: `@propagate`, `@import`, `@nest`, `@reverse` are not modelled, and a context URL of unknown content counts as defining every term. |
| 5.3 | `relatedResource`: objects, `id` URL unique, `mediaType`, digests, at least one digest | `checkRelatedResource`, `Req.relatedResource*` | full | `digestMultibase` check is a parameter. |
| 5.3 | `digestSRI` grammar | `parseSriString` | full | Option expressions skipped. |
| 5.3 | Verifier MUST compute digest and error on mismatch | `checkResourceDigests`, `ResourceAccess` | parameter | Fetch and hash functions are parameters. |
| 5.3 | HTTP Accept / Content-Type SHOULDs; sha384 minimum | `acceptHeaderFor`, `rejectResponse`, `Warn.digestWeak` | full | The HTTP exchange itself is outside Lean; the two SHOULDs are functions of the related-resource object and the response header. Completion pass. |
| 5.3 | Objects for selective or unlinkable disclosure SHOULD NOT be in `relatedResource` | `relatedResourceDisclosureClash` | full | Row added in the completion pass; which identifiers are meant for selective disclosure is an input. |
| 5.4 | `refreshService` | `Req.refreshNotObjects`, `Req.refreshTypeMissing` | full | Also in presentations. |
| 5.5 | `termsOfUse` | `Req.termsNotObjects`, `Req.termsTypeMissing` | full | Credentials and presentations. |
| 5.6 | `evidence` | `Req.evidenceNotObjects`, `Req.evidenceTypeMissing` | full | |
| 5.7 | Zero-knowledge proofs; MUST NOT leak correlation | `ZkpMechanism`, `ZkpMechanism.NonCorrelating`, Examples 30, 31 as data | simplified | Completion pass: an abstract model (what a verifier can compare across presentations does not depend on the holder); not proved for any real mechanism, and the model of "leak" is the translator's. |
| 5.8 | dateTimeStamp regular expression (Example 32) | `parseDateTime`, `matchesDateTimeStampRegex` | full | Hand parser, not a regex engine. |
| 5.8 | No offset interpreted as UTC; SHOULD use dateTimeStamp | `DateTime.toInstant`, `Warn.timeWithoutOffset` | full | Observation 3. |
| 5.9 | Authorization | - | informative | Non-normative. |
| 5.10 | Reserved `confidenceMethod`, `renderMethod`: type MUST be given; vocabulary URL | `Req.reservedTypeMissing`, `reserved_iris` | full | |
| 5.11 | Ecosystem compatibility rules | `Transformation`, `Transformation.Compatible` | parameter | Registered media type and conversion are parameters. |
| 5.12 | Verifiable credential graphs | `Graph.isVerifiableCredentialGraph`, `scopeNode`, `JsonLdProcessor.GraphContainerLaw` | full | Processor is a parameter. |
| 5.13 | Securing mechanism specification rules | `SecuringSpecification`, `securesAllGraphs`, `Dataset.graphsToSecure`, `SecuringMechanism.Lawful` | parameter | Prose obligations kept as propositions. |
| 5.13 | Verification result: verified, verifiedDocument, mediaType | `SecuringResult` | full | |
| 6 | Arity: id, issuer, validFrom, validUntil single | `checkSingle`, `Req.singleValueExpected` | full | |
| 6 | Syntaxes other than JSON-LD map to the model | `AlternativeSyntax`, `AlternativeSyntax.MapsBack` | full | A syntax is a media type with a (deterministic) translation that must give a conforming document. Completion pass. |
| 6.1 | JSON-LD 1.1; features, graph containers, `@protected` | `baseContextJson`, `graph_containers`, `all_terms_protected` | full | |
| 6.1 | Compacted form MUST; advice on `@base`, `@vocab`, inline contexts, overriding contexts, full URLs | `Env.isCompacted`, `Warn.inlineContext/usesVocab/contextOverride/fullUrlTerm`, `fullUrlTerms` | full | Compaction itself is the parameter of the 1.3 row; full URLs are reported when the base context has a short form for them (completion pass). |
| 6.1 | Lists and arrays, `@json` (Examples 33, 34) | `ex33`, `ex34` | full | Data only. |
| 6.2 | Media types application/vc, application/vp; precision algorithm | `inferMediaType`, `applicationVc`, `applicationVp` | full | |
| 6.3 | Type-specific processing rule | `contextsAsExpected` | full | Hashes are a parameter. |
| 7.1 | Verification algorithm (steps 1-4, output map) | `Verifier.verify`, `Verifier.finish`, `Verifier.stepEnv`, `VerificationOutput` | full | Missing-mechanism case reported as PARSING_ERROR, allowed by "MAY produce different errors" (Observation 9). Step 4 checks with `outerSecured` (completion pass). |
| 7.1 | Steps may be reordered; implementations MAY produce other errors | `Verifier.finishStructureFirst`, `finishStructureFirst_same_status`, `finishStructureFirst_errors_iff` | full | The reordered algorithm gives the same status and fails on the same inputs. Completion pass. |
| 7.1 / B.1 | JSON-LD processing error is a verification failure | `Verifier.verifyWithJsonLd` | parameter | Processor is a parameter. |
| 7.2 | ProblemDetails (type URL, title, detail) and four types | `ProblemDetails`, `ProblemType` | full | |
| 8, 9, 10 | Privacy, security, accessibility | - | informative | Non-normative; contain no MUST. |
| 11.1 | Language value object (MUST @value, MUST NOT other keys, @direction) | `checkLangValue`, `Req.langValue*` | full | Tag well-formedness is a SHOULD (`Warn`). |
| 11.2 | Defaults und / auto | `effectiveLanguage`, `effectiveDirection` | full | |
| A | Validation (non-normative), A.1 to A.10 | `ValidationPolicy`, `ValidationFailure`, `validateCredential`, `validatePresentation`, `validityFailures`, `statusFailures`, `holderIsSubject`, `validAt` | full | Business rules (requested types, trusted issuers, status and schema evaluation, fitness) are policy parameters; A.11 is prose. Completion pass. |
| B.1 | Base context: digest, term table, `@protected` | `baseContextDigest`, `baseContextJson`, `baseTerms`, `baseTable`, `baseTermsLit` | full | The file digest is stated, not recomputed in Lean (no hash function). |
| B.1 | "MUST treat the base context value ... as already retrieved" | `DocumentLoader`, `DocumentLoader.TreatsBaseAsRetrieved`, `DocumentLoader.pinBase` | full | Row added in the completion pass. |
| B.1 | Errors when a context file does not match its expected hash | `contextDigestErrors`, `expectedContextDigests` | parameter | Row added in the completion pass; fetching and SHA-256 are parameters. |
| B.2 | Vocabulary files and digests | `v2VocabularySource`, `vocabEntries`, `vocabMentions`, `vocabularyFiles` | full | Completion pass: the Recommendation's vocabulary 2.0 is taken from its source file (which generates the JSON-LD file of B.2; the file at the URL is now the 2.1 draft, Observation 13); `vocabEntries` is the 2.1 draft. |
| B.2 | "MUST ensure that the following vocabulary URLs ... resolve to the following files" | `VocabularyResolutionOk`, `vocabularyFiles` | parameter | Row added in the completion pass; resolution, fetching and SHA-256 are parameters. |
| B.2 | Seven base classes | `baseClassProperty`, `baseClassRangesAgree` | full | |
| B.3.1 | `sriString` datatype | `parseSriString`, `parseBase64Value` | full | |
| B.4 | Contexts, types, schemas (non-normative) | - | informative | non-normative |
| C | IANA registrations | `MediaTypeRegistration` | full | Data. |
| D | Additional diagrams | `fig14` | full | Six graphs. |
| E, F, G | History, acknowledgements, references | - | informative | history, acknowledgements and references |

## Validation

- Every example document of the Recommendation is encoded as Lean data (`ExampleData`) and checked with `decide`: all conform (`exN_conforms`) except Example 1 (template without `issuer`; `ex1_not_conforming`, `ex23_not_a_credential`) and Example 23 (a context file, not a credential). Nine secured variants are conforming and carry an embedded proof (`exN_secured_conforms`).
- One violating document per MUST (`Violations`): each makes `checkVC`, `checkVP` or `checkDocument` report exactly that requirement; `every_req_has_violation` covers all constructors of `Req`.
- Dates: `isDateTimeStamp` is checked on accepted and rejected strings including 31 February, leap seconds and offsets (`Validation`); timeline order is checked on pairs across offsets and fractions.
- Base context: the term table read from the embedded JSON equals a stated table (`baseTable_eq`); every term is protected (`all_terms_protected`); scope definitions for the seven types are checked (`ContextFacts`).
- Vocabulary: every property, class and datatype of the document is declared in the vocabulary (`doc_properties_declared`, `doc_classes_declared`), and the vocabulary entries absent from the document are listed (`ContextFacts`, `Vocab`).
- Figures 3, 4, 6, 7, 9, 10, 14 are datasets with the expected graph counts (`Figures`). A toy securing mechanism is proved lawful and the verifier run on it (`toyMech_lawful`, `toy_sound`, rejection cases).
- Completion pass (`CompletionChecks`): JSON-LD scoping of 5.2 (nested, type-scoped, property-scoped, graph-container reset, inline `@vocab`, Example 28 without its last context); both readings of the 4.3 ordered set; credentials of a presentation before and after verification; the literal self-asserted rule (general theorem, Example 20) against the repair; a verifiable credential with the toy mechanism; ignoring optional properties of Example 14; schema processing of Example 14; HTTP advice and selective disclosure on Example 25; pinned base context, context digests, B.2 file list; new advice; Appendix A on Examples 40 and 13 and on a presentation; Figure 1. `ex19_enveloped_not_a_conforming_document` replaces `ex19_conforms`; `v2_reserved_agrees_with_5_10`, `v21_minus_v2` compare the vocabulary versions; `finishStructureFirst_same_status`, `finishStructureFirst_errors_iff`, `validityFailures_eq_validAt` are general theorems.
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

1. 4.2 lists `status`: "status Defined in Section 4.10 Status." The property defined there and in the base context is `credentialStatus`. Choice: the check uses `credentialStatus`; `section42Undefined = ["status"]` is proved. New. Review (2nd round): confirmed-narrow, NAP-44 (still in the Editor's Draft; no tool reacts to a `status` key).
2. 1.3: "A conforming document MUST be secured by at least one securing mechanism". 5.13: the verification algorithm returns the document "without including any securing mechanism information, such as proof". 7.1 step 4: "ensure that result.document is a conforming document". The document returned by a mechanism can therefore never be secured, so step 4 cannot require securedness. Choice: step 4 checks the structural requirements only (`checkDocument`); securedness is `checkSecured`. New. Review (2nd round): confirmed-normative, NAP-45 (read literally, step 4 fails for every input; implementations check structure only). Extended by Observation 21.
3. 4.9: validFrom "MUST be a [XMLSCHEMA11-2] dateTimeStamp string"; 5.8: "Time values that are incorrectly serialized without an offset MUST be interpreted as UTC" and "SHOULD be specified in dateTimeStamp format". A value without offset is both forbidden (4.9) and given a meaning (5.8). Choice: 4.9 is the MUST (`Req.validFromInvalid`); `toInstant` implements the 5.8 reading. The base context types the values `xsd:dateTime`, which accepts them, so no RDF-level check catches it. New. Review (2nd round): confirmed-normative, NAP-46 (the W3C VC JSON Schema rejects a value without offset, `@digitalbazaar/vc` 7.3.0 accepts it).
4. 5.8: "the regular expression below allows for 31 days in every month". Choice: `isDateTimeStamp` also checks the day against the month (the lexical space of dateTimeStamp excludes 31 February); `matchesDateTimeStampRegex` is the regular expression alone. New. Review (2nd round): refuted, NAP-47 (the text itself says the regular expression admits 31 days and that XML Schema is normative; no defect). `dts_regex_vs_calendar` only records the stated behaviour.
5. 4.6: "the value of the name property MUST be a string or a language value object"; 11.1: "Multiple language value objects MAY be provided as an array value for the property". Choice: arrays of strings and language value objects accepted. New. Review (2nd round): confirmed-narrow, NAP-48 (Section 11 is non-normative).
6. 4.3: "The value of the @context property MUST be an ordered set where the first item is a URL". Examples 18, 19 and 31 write `"@context": "https://www.w3.org/ns/credentials/v2"`, a bare string. Choice: a string counts as a set of one; a repeated item is rejected because it is not a set. New. Review (2nd round): confirmed-narrow, NAP-49 (Examples 18 and 19 put the string on enveloped objects, governed by 4.13; the question stays real for a credential or presentation). Completion pass: both readings are now available (`Env.contextStringIsSet`).
7. 4.13: "A verifiable presentation that includes a self-asserted verifiable credential, which is secured only using the same mechanism as the verifiable presentation, MUST include a holder property", but self-asserted is defined as "the value of the issuer property ... is identical to the value of the holder property". Without a holder nothing is self-asserted, so the requirement is circular. Choice: an embedded credential without its own proof requires a `holder`. New. Review (2nd round): confirmed-normative, NAP-50. Completion pass: the literal rule is transcribed (`literalSelfAssertedHolderViolated`) and proved never violable (`literalSelfAssertedHolder_never_violated`); the checker's rule is marked as a repair.
8. 1.3: "A conforming document MUST be either a verifiable credential ... or a verifiable presentation", yet Example 19 shows a top-level object of type `EnvelopedVerifiablePresentation`. Choice: enveloped objects are accepted as documents. New. Review (2nd round): refuted, NAP-51 (the text never calls Example 19 a conforming document; `EnvelopedVerifiablePresentation` is not a subclass of `VerifiablePresentation`). Completion pass: `checkDocument` no longer accepts enveloped objects as documents; `ex19_conforms` is replaced by `ex19_enveloped_not_a_conforming_document`.
9. 7.1 step 1 and 2 do not say what happens when no `verifyProof` function matches the media type, when the bytes are not JSON although a map is expected, or when the call is unsuccessful. Choice: status false and a PARSING_ERROR. New. Review (2nd round): refuted, NAP-52 ("Implementations MAY produce different errors than described above" leaves error handling open on purpose). The PARSING_ERROR is a permitted choice, not a gap.
10. 5.13 names the result items `verified`, `verifiedDocument`, `mediaType`; 7.1 names them `status`, `document`, `mediaType`. Choice: both records kept (`SecuringResult`, `VerificationOutput`). New. Review (2nd round): confirmed-narrow, NAP-53 (the mapping is implied, not stated).
11. B.2: RefreshService "placed into the credentialRefresh property"; the property is `refreshService`. New. Review (2nd round): confirmed-narrow, NAP-54 (typo).
12. 4.5: "The value of the type property MUST be one or more terms and absolute URL strings." Choice: each value is a term or an absolute URL. New. Review (2nd round): refuted, NAP-55 ("one or more terms and absolute URL strings" reads naturally as each value being one of the two, which is the translation's reading).
13. B.2 gives the digest `9db03c54...` for `https://www.w3.org/2018/credentials#`; the file now served (11 Dec 2026) has digest `4c03cf32...` and is "Verifiable Credentials Vocabulary v2.1" (date 2026-11-29). The base context file still matches the digest `59955ced...` of B.1. The vocabulary compared here is therefore the 2.1 draft; differences from the document are `exchangeData` (new) and the deprecated `expirationDate`, `issuanceDate`. New. Review (2nd round): confirmed-narrow, NAP-56; the security vocabulary `https://w3id.org/security#` no longer matches its B.2 digest either (`02c4b488...` instead of `689af6f3...`). Completion pass: the Recommendation's vocabulary 2.0 is now taken from its source file (`v2VocabularySource`).
14. The Turtle file lists as mentioned by the context `sec:authentication`, `sec:capabilityDelegation`, `sec:capabilityInvocation`, `sec:keyAgreement` and `cred:exchangeData`; the context defines `...authenticationMethod`, `...capabilityDelegationMethod`, `...capabilityInvocationMethod`, `...keyAgreementMethod`, and the top-level `kid` as `jose#kid` (not listed). Found by evaluation only (not a theorem: a `decide` proof of the comparison exhausts memory). New. Review (2nd round): refuted, NAP-57 (the "mentions" list belongs to the 2.1 draft and its unpublished context `v2.1rc1`, not to the Recommendation; cause is Observation 13).
15. 5.10 calls `confidenceMethod` and `renderMethod` reserved ("none of these properties are defined by this specification"); the vocabulary gives the classes status `reserved` and the properties `stable`. New. Review (2nd round): refuted, NAP-58 (the Recommendation's vocabulary 2.0 marks all four reserved, in agreement with 5.10: `v2_reserved_agrees_with_5_10`; "stable" is the 2.1 draft). The doc comment of `reserved_status` is reworded accordingly.
16. 5.2 requires the undefined-terms context when "the contexts do not define all terms"; the example context is a bare `@vocab` context. Choice: `@vocab` contexts count as defining every term. New. Review (2nd round): refuted, NAP-59 (the undefined-terms context the text requires is itself an `@vocab` context, so the choice is the document's own model).
17. 4.2 does not list `relatedResource`, `confidenceMethod`, `renderMethod`, although the base context defines them for credentials (5.3, 5.10). New. Review (2nd round): confirmed-narrow, NAP-60, for `relatedResource` only; the reserved `confidenceMethod` and `renderMethod` are rightly absent from 4.2.
18. 4.8: "each object MUST be the subject of one or more claims". An object with only an `id` has no claim. Choice: at least one property other than `id` (a `type` counts). New. Review (2nd round): refuted, NAP-61 (the requirement is clear and a `type` is a claim; the translation's reading is the requirement, the coverage row is now `full`).
19. Example 1 has no `issuer`, which 4.7 requires; it is a template for an issuer to complete. `checkDocument` reports `issuerMissing`. New. Review (2nd round): refuted, NAP-62 (Section 4.1 is non-normative and calls Example 1 a template; `ex1_not_conforming` records that the template is incomplete, not a defect).
20. Sources of examples that are not valid JSON: Example 28 (stray second brace), Example 31 (unquoted keys, missing commas), Examples 17, 20, 21 (`{ ... }`), Example 36 (placeholders `LANGUAGE`, `DIRECTION`, missing comma). The data files repair them (comment on each definition). New. Review (2nd round): confirmed-narrow, NAP-63 for Examples 28 and 31 (malformed JSON); Examples 17, 20, 21 and 36 are deliberate elisions or patterns.
21. 4.13: credentials in a presentation "MUST express information that is secured using a securing mechanism"; 5.13: the verification algorithm returns the document "without including any securing mechanism information, such as proof"; 7.1 step 4: "ensure that result.document is a conforming document". For a presentation whose credentials are secured only by the presentation's own embedded proof (the self-asserted case of Examples 20 and 21 without a proof of their own), the document returned by the mechanism has lost that proof, so its credentials no longer show any securing: read literally, step 4 rejects every such presentation. This is the presentation-level form of Observation 2 (NAP-45). Choice: step 4 checks with `outerSecured := true` (`Verifier.stepEnv`), so the removed proof of the presentation counts; `presentation_after_verification` shows both outcomes. New; possible specification defect (same root as NAP-45).
22. Figure 1 has two arrows labelled "Verify Identifiers and use Schemas" (holder and verifier to the registry) and one "Register Identifiers and Schemas" (issuer); the figure is an image whose layout, not text, says which arrow belongs to which role. Choice: holder and verifier both verify, issuer registers (`Flow.ends`). New; not a defect (non-normative figure).
23. With the JSON-LD scoping of the base context, the key `kid` means `https://www.iana.org/assignments/jose#kid` at the top level and `https://www.iana.org/assignments/jwt#kid` inside `cnf` (property-scoped context), and the terms of the `VerifiableCredential` scope (`issuer`, `validFrom`, `credentialStatus`, ...) are undefined inside `credentialSubject` because type-scoped contexts do not propagate. A document that relies on the base context alone and repeats such a key in a subject therefore needs the undefined-terms context (5.2), although every key "looks" defined by the base context. Choice: the scoping rules of JSON-LD 1.1 are followed (`scope_type_scoped_not_propagated`). New; not rated a defect (JSON-LD behaviour, but easy to miss for type-specific processing, 6.3).

## Completion pass (December 2026)

Done under the completion brief, with the review report `audit/semweb/newdefects/annot-policy.md` (NAP-44 to NAP-63). Counts now: 99 rows, 71 full, 6 simplified, 13 parameter, 0 omitted, 9 informative; 5,295 lines in 17 files; 176 theorems and 1 `example`.

Corrections from the review:

- NAP-51 (Observation 8, refuted): `checkDocument` no longer accepts an `EnvelopedVerifiableCredential` or `EnvelopedVerifiablePresentation` object as a document; such an object is checked by the new `checkEnvelopedObject`. The theorem `ex19_conforms` claimed the opposite and is deleted; it is replaced by `ex19_enveloped_not_a_conforming_document` (Example 19 meets the 4.13 rules for enveloped presentations and is reported as neither a credential nor a presentation).
- NAP-50 (Observation 7): the literal 4.13 rule is now transcribed (`selfAssertedIn`, `literalSelfAssertedHolderViolated`) and proved never violable (`literalSelfAssertedHolder_never_violated`); the checker's rule is documented as a repair.
- NAP-49 (Observation 6): both readings of a bare-string `@context` are available (`Env.contextStringIsSet`).
- NAP-57, NAP-58 (Observations 14, 15, refuted): the Recommendation's vocabulary 2.0 is added from its source (`v2VocabularySource`); `v2_reserved_agrees_with_5_10` shows it agrees with 5.10; the doc comment of `reserved_status` and the comment on the mentions comparison now say they concern the 2.1 draft.
- NAP-61 (Observation 18, refuted): the 4.8 row is `full` (the reading is the requirement).
- NAP-56: the security vocabulary digest mismatch is added to Observation 13.
- Every observation carries its "Review (2nd round)" verdict. The 4.5 row pointed to Observation 17 instead of 12 (fixed).

Other corrections:

- Step 4 of 7.1 checks the returned document with `outerSecured := true` (`Verifier.stepEnv`): a presentation whose credentials were secured by the presentation's own proof (removed by the mechanism, 5.13) is no longer rejected (Observation 21). `Verifier.Conforms`, `finish_sound`, `run_sound`, `verify_sound`, `finish_nonconforming` now state conformance under `v.stepEnv` (same names; the statements are refined, not reversed).
- The 5.2 check now follows the JSON-LD 1.1 scoping rules (`TermScope`) instead of a key scan. Two violating documents of `Violations` had to be adjusted: without the type `VerifiableCredential`, `issuer` and `credentialSubject` are undefined, so the documents for `typeMissing` and `typeMissingVerifiableCredential` now add the example context to stay single-violation.
- `ex6_warnings` now expects the one new advice `examplesContext` (it still shows that the language values of Example 6 give no warning).
- `data:` URLs follow the RFC 2397 grammar (`isDataUrlRfc2397`, now the default of `Env.isDataUrl`), instead of "starts with data: and has a comma".

Rows moved from simplified to full: 1.2 roles and Figure 1; 2 verifiable credential / presentation; 2 roles; 4.3 ordered set; 4.3 examples context; 4.8 subjects; 4.13 secured credentials of a presentation; 4.13 self-asserted; 5.3 HTTP advice; 6.1 advice; Appendix A; B.2 vocabulary. From simplified to parameter: 1.3 "MUST be secured" (`SecuredBy`). From omitted to full: 1.3 optional properties; 4.13 short-lived presentations; 6 other syntaxes; 7.1 reordering. From omitted to simplified: 5.7 non-correlation.

Rows added: 4.11 processing by schema type (parameter); 5.3 related resources and selective disclosure (full); B.1 base context treated as already retrieved (full); B.1 hash errors (parameter); B.2 vocabulary resolution MUST (parameter).

New files: `TermScope.lean` (JSON-LD scoping for 5.2, `baseTermsLit` with `baseTermsLit_eq`), `Processing.lean`, `AppendixA.lean`, `CompletionChecks.lean` (checks of everything above; expected values from the text: for example Example 40's validity window, Example 13's two status entries, Example 14's two schemas, Example 28's need for the undefined-terms context).

Still simplified or omitted, with reasons:

- 4.10 status protocols MUST NOT enable tracking (simplified): tracking is a property of a protocol and network the document does not define.
- 5.2 undefined terms (simplified): full JSON-LD 1.1 context processing is another specification; `@propagate`, `@import`, `@nest`, `@reverse` are not modelled and contexts of unknown content count as defining every term.
- 5.7 zero-knowledge non-correlation (simplified): an abstract model only, not proved for any mechanism.
- Omitted, no formal content or not about documents: 1.1 (informative), 1.3 BCP 14 convention, 2 credential repository / selective disclosure / validation definitions, 4.3 developers MUST understand contexts, 4.4 dereferenceable identifiers (network), 4.10 conflicting statuses (out of scope by its text), 5.1 trust model, 5.2 documentation MUST be published, 5.9 authorization, 8 to 10 (non-normative), B.4 (non-normative comparison), E to G.
