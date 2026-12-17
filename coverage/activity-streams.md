# Activity Streams 2.0 and Activity Vocabulary: Lean translation coverage

## Documents

| Document | Version / date | URL | Saved file |
|---|---|---|---|
| Activity Streams 2.0 (Core) | W3C Recommendation, 23 May 2017 | https://www.w3.org/TR/activitystreams-core/ | `<scratch>/full/activity-streams/src/core.html` (and `core.txt`) |
| Activity Vocabulary (Vocab) | W3C Recommendation, 23 May 2017 | https://www.w3.org/TR/activitystreams-vocabulary/ | `<scratch>/full/activity-streams/src/vocab.html` (and `vocab.txt`, `terms.json`) |
| Errata (both documents) | GitHub file linked from both documents, fetched 11 December 2026 | https://github.com/w3c/activitystreams/blob/master/ERRATA.md | `<scratch>/full/activity-streams/src/errata.md` |
| Normative JSON-LD context | served with `Accept: application/ld+json` | https://www.w3.org/ns/activitystreams.jsonld | `<scratch>/full/activity-streams/src/context.jsonld` |
| Ontology (Vocab Appendix A, non-normative) | Turtle | https://www.w3.org/ns/activitystreams-owl | `<scratch>/full/activity-streams/src/owl.ttl` |
| Test suite (sample) | repository `test/`, 20 files of `test/fail` and `simple0001`-`simple0025` | https://github.com/w3c/activitystreams/tree/master/test | `<scratch>/full/activity-streams/src/test/` |

`<scratch>` is `<scratch>`. Both documents are Recommendations;
the errata are not part of the Recommendations, and the translation follows the published text,
with each errata item translated alongside as a variant (`...Errata`, `vocExNe`, `coreExNe`).
All examples and table rows were converted mechanically from the saved HTML (scripts in
`<scratch>/full/activity-streams/scripts/`), then checked by the theorems listed below.

## Summary

- Items in the inventory: 113 (rows of the coverage table).
- Status counts: full 74, simplified 19, parameter 11, omitted 6, informative 3.
- Lean: 4,654 lines (4,600 in 20 part files under `LeanSemanticWeb/Specs/ActivityStreams/` plus
  54 in `LeanSemanticWeb/Specs/ActivityStreams.lean`); 334 theorems, no `example` declarations.
  All 32 Core examples, all 158 Vocabulary examples that are JSON, the 12 errata versions and 45
  test-suite documents are encoded and checked.
- Nothing is imported from other modules of `LeanSemanticWeb.Logic`; JSON values, the context and the
  ontology are defined locally.
- Three most important limits:
  1. The JSON-LD algorithms are not run. The context is processed and IRIs are expanded as far as
     Core 2.1 and 5 need (terms, compact IRIs, `@vocab`, containers, coercions), but the Core 2.1
     requirement of consistency with JSON-LD compaction is checked only through its syntactic
     consequences.
  2. What the documents delegate or leave to judgment is a parameter: URI syntax, HTML markup
     detection, the table of extension types and properties that "overlap" with the vocabulary,
     extension types that extend Link, remote contexts, the Unicode Bidi_Class table, and the
     dereferencing of collection pages. Obligations on implementations are predicates on what an
     implementation supports or documents (Extended and Place properties, privacy documentation);
     security, rendering and the publisher duties of Core 9.2.1 are omitted.
  3. Several clauses are the author's reading of loose text: the "Domain" rows as restrictions on
     typed nodes (a separate severity), Core 9.1 "must include properties and types" read with Core
     4.1, the AS1 terms as MUST-level, `items`/`orderedItems` as SHOULD-level, and the fallback order
     of the text representation.

## Coverage table

Status: full = translated as stated; simplified = translated with a stated reduction; parameter =
delegated to a parameter (`Config`, a function argument, or a store); omitted = not translated.
Lean names are in namespace `LeanSemanticWeb.Specs.ActivityStreams`; the part file is given in
brackets.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Core 1 | RFC 2119 keywords | `Sev`, `Code.info` (Model) | full | every clause carries section, strength and quote |
| Core 1.2 | `displayName`, `verb`, `title`, `objectType` "SHOULD NOT be used" | `Code.as1Term` (Model) | simplified | counted as MUST by Core 9.1 "must not include deprecated ... syntax" (Observation 3) |
| Core 2 | JSON [RFC7159] serialization | `Json`, `Dec` (Base) | simplified | numbers are decimals without exponent; objects are ordered lists of pairs |
| Core 2 | absent = `null` or omitted, "semantically equivalent" | `Json.has`, `Json.flat`, `null_value_no_codes` (Model) | full | |
| Core 2 | empty array "MUST be represented by omitting the property entirely or by setting the value to null" | `Code.emptyArray`, `empty_array_code` (Model) | full | |
| Core 2 | Activity Streams Document: root is an Object, media type `application/activity+json` | `Code.rootNotObject`, `checkDoc`, `non_object_root` (Model); `rulesFor` (Grammar) | full | |
| Core 2 | UTF-8 MUST | `isUtf8`, `utf8Encode` (Base); `checkSerialized`, `Code.notUtf8` (Model) | full | RFC 3629 byte table |
| Core 2.1 | serialized form "MUST be consistent with" JSON-LD compaction with the normative context | `checkDoc` (Model) | simplified | the JSON-LD algorithms are not run; the consequences checked are the value forms, containers, coercions and empty arrays |
| Core 2.1 | "MAY augment ... MUST NOT override or change the normative context" | `overridesNormative`, `Code.contextOverride` | simplified | a redefinition of a normative term; `@vocab` only with `strictVocab` (Observation 1) |
| Core 2.1 | properties not in the context "will likely be unsupported and ignored" | `consumerView`, `consumerView_keys` (Processing) | full | |
| Core 2.1 | `@context` SHOULD reference `https://www.w3.org/ns/activitystreams` (MAY `http://`) | `isNormativeRef`, `includesNormative`, `Code.contextNoNormative` (Context, Model) | full | |
| Core 2.1.1-2.1.3 | context as string, object, array; Examples 1-3 | `ctxItems`, `addLocal`, `activeContext`, `ex2_context`, `ex3_context` (Context, ContextChecks) | full | |
| Core 2.1 | without a reference "the implementation MUST assume that the normative @context definition still applies" | `activeContext` starts from `normative` | full | |
| Core 2.1 | the normative context (148 entries and `@vocab`) | `normativeTerms`, `normative`, `normative_size` | full | transcribed entry by entry |
| Core 2.1 | `@context` value as defined by JSON-LD | `ctxValueOk`, `Code.contextBadValue` | full | JSON-LD 1.0 Syntax 8.7 |
| Core 2.2 | IRI to URI mapping for dereferencing (RFC 3987 3.1) | `iriToUri`, `dereferenceTarget`, `iriToUri_ascii`, `iriToUri_rfc3987_example`, `example6_iri_mapping` (Base) | simplified | step 1 (normalisation to UCS) is the identity on Lean strings |
| Core 2.2 | an `id` value "MUST NOT be so mapped" | `idValue`, `example6_iri_mapping` | full | |
| Core 2.2 | relative references SHOULD NOT be used | `hasScheme`, `Code.relativeIri`, `iriRefCodes` | full | absolute = has an RFC 3986 scheme |
| Core 2.3 | `as2-partial-time`, `as2-full-time`, `as2-date-time`; RFC 3339 `full-date`, `time-*` | `fullDate`, `timeHour`, `timeMinute`, `timeSecond`, `timeOffset`, `fullTime`, `as2DateTime`, `dateTime_checks` (Grammar) | simplified | leap-second table not modelled (60 always allowed) |
| Core 2.3 | upper-case `T` and `Z` MUST | `DtFlavour.lowerOk = false` | full | |
| Core 2.3 (errata) | `as2-partial-time` with `time-secfrac` only after seconds | `as2DateTimeErrata`, `secfrac_without_seconds` | full | |
| Core 3 | Examples 4-6 | `coreEx4`-`coreEx6` (ExData1), `coreEx4_verdict` ... (ExCheck1) | full | |
| Core 4 | eight core types | `coreTypes`, `core_types_section2` (Vocab, VocabChecks) | full | |
| Core 4 | every JSON object is an Object or a Link; Link if a type is `Link` or extends Link | `isLinkNode`, `Kind`, `kindOf`, `every_type_object_or_link`, `link_types`, `ex6_kinds` | parameter | extension types that extend Link: `Config.extLinkTypes` |
| Core 4.1 | Object properties list | `core41ObjectTerms`, `core41_vs_vocab` | full | |
| Core 4.1 | `id` "expressed as an absolute IRI"; "All properties are optional" | `Code.idNotString`, `Code.relativeIri`; `checkDoc` requires no property | full | |
| Core 4.1, 4.3, 4.4 | overlapping extension type "MUST also specify the core vocabulary type" | `Code.extTypeWithoutCore`, `Config.overlapTypes`, `overlap_needs_core_type` (ExCheck1) | parameter | which extension types overlap is not decidable; the table holds the three of the text |
| Core 4.1 | "MUST favor the use of properties defined by the Activity Vocabulary" | `Code.extPropOverlap`, `Config.overlapProps` | parameter | default table empty |
| Core 4.1.1 | `name` SHOULD be derived from input by the creator | none | omitted | provenance of a value, not visible in a document |
| Core 4.1.1 | without `name`, `summary` SHOULD NOT include markup and SHOULD be short | `Code.summaryMarkup`, `Config.hasMarkup` | simplified | markup detection is a parameter; "short enough" not checked |
| Core 4.1.1 | consumers SHOULD have fallback strategies; Examples 9, 10 | `textRepresentation`, `text_representation` | simplified | the strategy (name, then summary, by language) is a choice |
| Core 4.2 | Link: required `href`; optional `id`, `name`, `hreflang`, `mediaType`, `rel`, `height`, `width` | `Code.linkNoHref`, `core42LinkTerms`, `core42_vs_vocab` | full | |
| Core 4.2 (errata) | full list of Link properties | `core42LinkTermsErrata`, `core42_vs_vocab` | full | |
| Core 4.2 | three ways to reference a resource (IRI string, Link, array); Examples 11-14 | `checkOne` reference ranges; `coreEx11_verdict` ... | full | |
| Core 4.2 | `rel`: single string or array; unspecified when absent | `checkValue` (each value checked) | full | the scope sentence is descriptive |
| Core 4.2 | link relations "MUST" be valid for [RFC5988] and [HTML5] | `rfc5988LinkRel`, `html5LinkRel`, `validLinkRel`, `linkRel_checks` (Grammar); `Code.badLinkRel` | parameter | URI syntax (for `ext-rel-type`) is `Config.isUri` |
| Core 4.2 | Link and Object are disjoint | `disjointCls`, `Code.linkAndObject`, `object_link_disjoint` | full | |
| Core 4.3 | five actor types | `actorTypes`, `actor_types_section32` | full | |
| Core 4.3 | VCard SHOULD be used for Person, Group, Organization metadata | none | omitted | a recommendation about other vocabularies, with no test in a document |
| Core 4.4 | Activity properties | `core44ActivityTerms`, `core44_46_vs_vocab` | full | |
| Core 4.4 | passive or imperative use | none | informative | The text says implementations are "free to use" Activities passively or imperatively and that no normative processing model is defined: a permission, no requirement. |
| Core 4.5 | IntransitiveActivity "do not have an object property" | `Code.intransitiveObject`, `intransitive_object` | full | |
| Core 4.6 | Collection properties; `items` for unordered, `orderedItems` for ordered | `core46CollectionTerms`, `Code.itemsForm`, `items_forms` | simplified | no RFC 2119 keyword: treated as SHOULD (Observation 5) |
| Core 4.6.1 | CollectionPage `partOf`, `next`, `prev`; OrderedCollectionPage extends both and adds `startIndex` | `core461PageTerms`, `ordered_page_two_parents`, `core44_46_vs_vocab` | full | |
| Core 4.6.1 | paging values are a CollectionPage or a Link | `termInfo` ranges, `checkOne`, `classRangeOk` | full | |
| Core 4.6.1 | reconstruct order: first then `next`, or last then `prev`; Example 20 | `followPages`, `collectForward`, `collectBackward`, `paging_example20` | parameter | dereferencing is a `PageStore`; fuel bounds the number of pages |
| Core 4.6.1 | pages of an OrderedCollection SHOULD be OrderedCollectionPage | `Code.orderedPageType` | simplified | embedded pages only (referenced pages are not dereferenced) |
| Core 4.7 | string form or language map; `name`/`nameMap` naming convention | `checkLangMap`, `Code.nlForm`, `nlValues`, `nl_values` | full | the map form is recognised by the context's `@container: @language` |
| Core 4.7 | map keys MUST be well-formed BCP 47, values MUST be strings | `bcp47`, `bcp47_checks` (Grammar); `Code.nlMapKey`, `Code.nlMapValue` | full | RFC 5646 ABNF including grandfathered tags |
| Core 4.7 | `und` | `undetermined`, `nl_values` | full | |
| Core 4.7.1 | default language by `@language` | `Ctx.lang`, `nlValues`, `nl_values` (Example 24) | full | |
| Core 4.7.2 | base direction: default LTR, first strong character outside markup, control characters, HTML `dir` | `firstStrong`, `markupDir`, `baseDirection`, `bidi_table` (Processing) | parameter | Bidi_Class table is a parameter (`bidiDefault` covers Latin, Hebrew, Arabic) |
| Core 4.7.2 | consumers MUST render by the Unicode Bidirectional Algorithm | none | omitted | rendering is outside a document model |
| Core 4.8 | publishers SHOULD mark the language "if they are known" | `Code.languageUnmarked` | simplified | "if known" is not decidable: reported for every string-form value without a default language |
| Core 5 | extensions: consumers MUST NOT stop, MUST continue as if absent | `checkNode` (extension values not examined), `consumerView` | full | |
| Core 5 | extensions SHOULD use JSON-LD; SHOULD provide a `@context` for all extensions | `Code.extNoContext` | simplified | an undefined key is detected as one that expands to a `_:` blank node |
| Core 5 | arrays of arrays (GeoJSON) cannot be JSON-LD; Examples 25-28 | `coreEx25_verdict` ... (ExCheck1) | full | an array inside a vocabulary property value is a range violation |
| Core 5.1 | compact IRIs; MUST support expansion for names and `@id`-typed values; Example 29 | `expandN`, `expandIri`, `resolveKey`, `ex29_expansion` | simplified | the IRI expansion cases of JSON-LD-API 6.3 used by AS2 |
| Core 5.1 (errata) | `"@type": "@id"` in Example 29 and in the paragraph | `ctxEx29`, `ex29_expansion` | full | |
| Core 5.1 | compact IRIs SHOULD be avoided except for names and `type` values | `Code.compactIriValue`, `iriRefCodes` | full | |
| Core 5.2 | re-serialization SHOULD preserve the original context; Examples 30, 31 | `compactKey`, `reserializeKeys`, `reserialize_example30` | simplified | keys only; compaction cases of JSON-LD-API 6.5 used by the example |
| Core 6 | privacy MUSTs on implementations (document what is collected, why, with whom) | `PrivacyDocumentation`, `PrivacyDocumented`, `privacy_complete`, `privacy_missing_e` (Implementations) | full | The five items (a) to (e) of the MUST and the requirement that they are open, public and communicated, as a predicate on what an implementation has documented. |
| Core 7 | security considerations | none | omitted | advisory; the one MUST ("take reasonable measures") has no formal content |
| Core 8.1 | media type; `profile` parameter "MUST be quoted", list of URIs | `profileValue`, `profileParam`, `mediaType_checks` | parameter | URI syntax is a parameter |
| Core 8.1 | `application/ld+json; profile=...` SHOULD be equivalent | `rulesFor` | full | |
| Core 8.1 (errata) | fragment identifiers as in RDF syntaxes | `FragmentTreatment`, `FragmentsAsInRdf`, `fragments_refl` (Implementations) | parameter | The treatment of fragment identifiers of RDF 1.1 Concepts is the argument `rdfConcepts`; the clause says the treatment for application/activity+json is that one. |
| Core 9 | examples, notes non-normative | (ExCheck files treat examples as checks, not as rules) | full | |
| Core 9.1 | conforming documents: no AS1 syntax; vocabulary terms; equivalent AS types with other vocabularies; no disallowed JSON-LD features; extensions per Section 5 | `checkDoc`, `Code.as1Term`, `Code.noVocabTerm`, `usesVocabulary`, `usesOther`, `Code.extTypeWithoutCore`, `Code.contextBadValue` | simplified | "must include properties and types" read with Core 4.1 (Observation 2) |
| Core 9.2.1 | publishers make conforming documents available, consider privacy and security | none | omitted | implementation behaviour |
| Core 9.2.2 | consumers tolerate AS1, ignore inapplicable properties | `as1ToAs2`, `consumerView` | full | |
| Core 9.2.2 | consumers faithfully translate into other formats | none | informative | no formal content |
| Core App. B | media types `stream+json`/`json` follow AS1, `activity+json` AS2 | `Rules`, `rulesFor`, `mediaType_checks` | full | |
| Core App. B | `id`, `objectType`, `verb`, `displayName` aliases; `title` as extension; `post` to Create/Add | `as1ToAs2`, `as1_post`, `as1_converted_no_reserved` | full | |
| Core App. B | `upstreamDuplicates`, `downstreamDuplicates` SHOULD be avoided | `Code.as1Duplicates` | full | |
| Core App. C | Example 32 | `coreEx32_verdict` | full | |
| Vocab 1 | implementations MUST be able to (de)serialize the Extended properties | `Implementation`, `extendedProps`, `CapableOfExtended`, `fullImpl_extended`, `extended_violation` (Implementations) | simplified | An implementation serializes and deserializes every Extended property; the Extended properties are read as the properties of Section 4 that no Core type of Core 4 lists. Status simplified: "Extended properties" is read by the translator; the text does not define the set. |
| Vocab 1.1 | `xsd:dateTime` values per Core 2.3 | `checkOne` (dateTime ranges), `Code.badDateTime` | full | |
| Vocab 2 | 8 core type rows (URI, Extends, Disjoint With, Properties) | `Cls`, `ClsInfo`, `clsInfo`, `cls_uris`, `inherits_eq_extends` (Vocab, VocabChecks) | full | |
| Vocab 2 | IntransitiveActivity "Inherits all properties from Activity except object" | `ClsInfo.exceptProps`, `listedProps` | full | |
| Vocab 3 | implementations "MUST avoid using extension types or properties that unduly overlap" | `Config.overlapTypes`, `Config.overlapProps` | parameter | "unduly overlap" is a judgment |
| Vocab 3.1 | 28 activity type rows | `clsInfo`, `activity_types` | full | |
| Vocab 3.1 | notes of the activity types (meaning of actor, object, target, origin per type) | none | informative | prose meaning without formal content |
| Vocab 3.1 | Question: "MUST NOT have both" `anyOf` and `oneOf` | `Code.questionAnyAndOne` | full | |
| Vocab 3.2 | 5 actor type rows | `clsInfo`, `actor_types_section32` | full | |
| Vocab 3.3 | 13 object and link type rows | `clsInfo`, `link_types` | full | |
| Vocab 4 | 62 property rows (URI, Domain, Range, Subproperty Of, Functional) | `Term`, `TermInfo`, `termInfo`, `RangeItem`, `counts`, `term_uris`, `functional_terms` | full | |
| Vocab 4 | "Domain" | `domainApplies`, `Code.domainMismatch`, `listed_within_domain`, `domain_within_listed` | simplified | closed reading for typed nodes (severity `domain`, Observation 6) |
| Vocab 4 | "Range" | `checkOne`, `classRangeOk`, `Code.rangeViolation`, `badNonNegInt`, `badFloat`, `badUnits`, `badMediaType`, `badHreflang` | simplified | untyped embedded nodes pass any class range |
| Vocab 4 | "Subproperty Of" | `superTerms`, `subproperties` | full | |
| Vocab 4 | "Functional" "can have only one value" | `Term.functional`, `Code.functionalMulti` | full | |
| Vocab `name` | "HTML markup MUST NOT be included" | `Code.nameMarkup`, `Config.hasMarkup` | parameter | markup detection |
| Vocab `duration` | MUST be `xsd:duration` | `xsdDuration`, `duration_checks`, `Code.badDuration` | full | XSD 1.1 `durationLexicalRep` |
| Vocab `hreflang` | MUST be a BCP 47 tag | `bcp47`, `Code.badHreflang` | full | |
| Vocab `rel` | MUST conform to HTML5 and RFC 5988 | `validLinkRel` | parameter | URI syntax |
| Vocab `mediaType` | MIME media type; content defaults to `text/html` | `mimeType`, `mime_checks`, `contentMediaType`, `defaults` | simplified | parameters after `;` not analysed |
| Vocab `units`, `altitude`, `radius` | default unit `m`; unit literals | `unitLits`, `effectiveUnits`, `defaults`, `units_published_spaces` | full | |
| Vocab `accuracy`, `radius` | float bounds | `RangeItem.float`, `inBounds`, `float_bounds` | full | |
| Vocab `content` | HTML by default, may be language-tagged | `contentMediaType`, `nlValues` | full | |
| Vocab 5.1 | Primary/Secondary, public/private audiences (`to`, `bto`, `cc`, `bcc`) | `audienceOf`, `audience`, `audience_examples` | full | |
| Vocab 5.1 | intermediary MUST remove `bto`/`bcc`; SHOULD keep `to`/`cc` | `redistribute`, `redistribute_removes`, `audience_examples` | full | removal at every level |
| Vocab 5.2 | relationships (non-normative); Examples 145-148 | `Cls.Relationship`, `vocEx145_verdict` ... | full | Example 146 see Observation 4 |
| Vocab 5.3 | consumers supporting Place MUST support its properties | `placeProps`, `SupportsPlaceProps`, `fullImpl_place`, `place_violation` (Implementations) | full | An implementation that supports Place supports longitude, latitude, radius, altitude and accuracy, the properties named in 5.3. |
| Vocab 5.4 | questions (non-normative); Examples 151-154 | `vocEx151_verdict` ... | full | |
| Vocab 5.5 | inverse activities, semantically distinct | `inversePairs`, `inverse_pairs_distinct` | full | |
| Vocab 5.6 | microsyntaxes; publishers SHOULD use `tag` | none | omitted | no test in a document beyond the `tag`/`Mention` rows |
| Vocab 5.7, 5.8 | origin/target and use cases (non-normative) | examples checked | full | |
| Vocab App. A | ontology (non-normative) | `OClass`, `OProp`, `owlClasses`, `owlProps`, `owl_*` (Ontology) | full | compared with the tables (Observation 8) |
| Vocab examples | 159 numbered examples | `vocEx1`-`vocEx159` (ExData2-4), `vocExN_verdict` (ExCheck2-4) | full | Example 157 is not JSON (errata version used) |
| Errata (Vocab) | Examples 58, 75, 77, 79, 80, 87 (properties outside the domain) | `vocab_ex58_domain` ..., `vocEx58e_verdict` ... | full | reproduced: exactly these six examples are flagged |
| Errata (Vocab) | Example 150 strings for latitude/longitude; Example 157 invalid JSON; Example 60 context; Example 102 type | `vocab_ex150_must`, `vocEx150e_verdict`, `vocEx157e_verdict`, `vocEx60e_verdict`, `vocEx102e_verdict` | full | |
| Errata (Vocab) | `units` leading spaces; `altitude` domain; `attributedTo` on Link | `units_published_spaces`, `altitude_domain_vs_list`, `attributedTo_link` | full | |
| Errata (Vocab) | notes of `to`, `bto`, `cc`, `bcc`, `audience`, `tag`; microsyntax paragraph | `audienceOf` | full | wording only; the audience table follows the corrected notes |
| Errata (Vocab) | `formerType` range should be that of `type` | `termInfo .formerType` (published) | simplified | the published range is kept; Example 60 then has a relative reference (Observation 7) |

## Validation

- Core examples: all 32 (and the errata versions of 2 and 29) by `coreExN_verdict` in ExCheck1:
  29 violate no MUST-level clause and no Domain row; the GeoJSON Examples 25 and 27 and the JSON-LD
  illustration 29 fail Core 9.1 only, as they use no vocabulary term.
- Core feature checks: `overlap_needs_core_type` (Examples 8, 15, 17), `ex6_kinds` (Link vs
  Object), `nl_values` (Examples 21-24), `text_representation` (Examples 9, 10, 22),
  `paging_example20`, `items_forms` (Examples 18, 19), `serialization_clauses`, `ex2_context`,
  `ex3_context`, `ex29_expansion`, `ex30_expansion`, `reserialize_example30` (Examples 30, 31),
  `bidi_table` (all seven rows of Core 4.7.2), `example6_iri_mapping`, `dateTime_checks`,
  `secfrac_without_seconds`.
- Vocabulary examples: all 158 JSON examples and the 10 errata versions by `vocExN_verdict`
  (ExCheck2-4): 150 of the 158 published examples and all 10 errata versions are clean; the six errata domain cases are flagged with exactly one Domain
  mismatch; Example 150 violates the float range (errata); Example 146 violates Core 2.3
  (Observation 4).
- Vocabulary tables: VocabChecks (counts, URIs, hierarchy, disjointness, inheritance against
  domains, sub-properties, functional rows, Core lists against Vocab rows, errata on units,
  altitude, attributedTo).
- Context: ContextChecks (every type and property is a context term with the right IRI;
  coercions against ranges; the extra context terms).
- Ontology: Ontology (`owl_classes_agree`, `owl_missing`, `owl_domains`, `owl_ranges`,
  `owl_functional`, `owl_subprops`, `owl_labels`, `owl_only`).
- Test suite (45 documents, TestSuite, one theorem per document): each of the 16 failing
  documents whose fault is MUST-level is rejected with the clause the file name describes
  (`t_..._must`); the 4 failing documents whose fault is SHOULD-level in the text are accepted with
  that SHOULD reported (`t_..._should`); 23 of the 25 accepted documents are accepted
  (`t_simpleNNNN_accepted`), `simple0011` and `simple0012` are rejected (`t_simple0011_rejected`).
  The translation and the suite thus disagree on exactly six documents (Observations 5, 9).
- Grammar checks: `bcp47_checks` (including the suite's `de-419-DE`), `duration_checks`,
  `mime_checks`, `mediaType_checks`, `linkRel_checks`, `utf8_rfc3629_example`, `utf8_rejects`,
  `iriToUri_rfc3987_example`.
- `#print axioms` (scratch file outside the repository) on 30 main theorems across all parts:
  only `propext`, `Classical.choice`, `Quot.sound` (some use none).

## Stated claims not proved

- Core 2.1: that the serialization is "consistent with" JSON-LD compaction is not proved for any
  document (the JSON-LD algorithms are not modelled).
- Core 4.7.2: the rendering by the Unicode Bidirectional Algorithm is not modelled.
- Core Appendix B: "By following these guidelines, all JSON Activity Streams 1.0 serializations
  can be processed successfully by 2.0 implementations" is not proved (AS1 is not modelled).
- The fuel of `checkNode` (depth 16), `followPages` and `redistribute` is sufficient for the
  examples; no general bound is proved.

## Observations

1. Core 2.1, "Implementations MAY augment the provided @context with additional @context
   definitions but MUST NOT override or change the normative context", and Core Example 2, whose
   local context sets `"@vocab"` although the normative context defines `"@vocab": "_:"`.
   Choice: a redefinition of a normative term counts as overriding; a new `@vocab` does not unless
   `Config.strictVocab` is set (`ex2_context` shows both readings). The published Example 2 also
   omits the `#` of the namespace in `@vocab` (in the errata). Narrow (example, ambiguity).
2. Core 9.1, "Conforming documents must include properties and types from the Activity
   Vocabulary", against Core 4.1, "All properties are optional (including the id and type)". The
   test suite accepts `{}` and `{"id": ...}` (`simple0001`, `simple0003`). Choice: a root node
   violates the clause only when it uses other vocabularies and no Activity Vocabulary term.
   Possible defect in normative text.
3. Core 1.2, "The terms displayName, verb, title and objectType ... SHOULD NOT be used", against
   Core 9.1, "Conforming documents must not include deprecated or obsolete syntax from Activity
   Streams 1.0", and Appendix B, where `upstreamDuplicates`/`downstreamDuplicates` "MAY continue
   to be used" but "SHOULD" be avoided. Choice: the four reserved terms are MUST-level (9.1), the
   two duplicates properties SHOULD-level. Possible defect in normative text.
4. Vocab Example 146 has `"startTime": "2015-04-21T12:34:56"`, with no time offset; Core 2.3
   requires `as2-full-time = as2-partial-time time-offset`. Choice: reported (`vocab_ex146_must`).
   Not in the errata. Narrow (example).
5. Core 4.6, "the unordered items of a Collection are represented using the items property while
   ordered items are represented using the orderedItems property", has no RFC 2119 keyword; the
   test suite rejects an OrderedCollection with `items` and a Collection with `orderedItems`.
   Choice: SHOULD-level. Narrow (ambiguity, test suite).
6. Vocab 4, "The "Domain" indicates the type of Object the property term applies to": the text
   does not say whether this is RDFS-style inference or a restriction; the errata call six
   examples "not allowed" for using a property outside its domain. Choice: a separate severity
   (`domain`) for typed nodes; it flags exactly the six errata examples. Narrow (ambiguity).
7. Vocab `formerType`, range `Object` and coerced to `@id` by the context, while Vocab Example 60
   writes `"formerType": "Image"`, which then reads as a relative IRI reference. The errata say the
   range should be that of `type`. Choice: the published range; Example 60 gets a SHOULD-level
   relative-reference report. Already in the errata.
8. The non-normative ontology differs from the normative tables (all as theorems in `Ontology`):
   `Page` is a sub-class of `Object` (Vocab: Extends Document); `altitude` has domain `Place`;
   `replies` is not functional and `formerType` is; `closed` is missing; `accuracy` has no upper
   bound; `hreflang`, `mediaType`, `rel`, `url`, `relationship` have other ranges; `anyOf` is
   labelled "oneOf" and `subject` "a". Narrow (ontology file); the `altitude` domain is in the
   errata, the rest is new here.
9. The test suite disagrees with itself on `name` with an object value: `fail/namemap-as-name.json`
   is "known bad" while `simple0011.json` and `simple0012.json` (same shape) are accepted. Core 4.7
   assigns the object form to `nameMap`. Choice: rejected (`nlForm`). Also rejected by the suite
   but SHOULD-level in the text: a relative `url` (Core 2.2) and a document with another context
   (Core 2.1). Narrow (test suite).
10. The context coerces `closed` to `xsd:dateTime` although its range is "Object | Link |
    xsd:dateTime | xsd:boolean" (`coercion_vs_range`): a reference given as an IRI string cannot be
    expressed in the compact form. Choice: a string value of `closed` must be a date-time.
    Narrow (context file).
11. Vocab 4 lists 62 terms, but `orderedItems`, used throughout Core 4.6 and the examples, is not a
    vocabulary term; it exists only in the context, as `as:items` with `@container: @list`
    (`no_orderedItems_term`, `ctx_special_terms`). Choice: read through the context. Narrow.
12. The context defines `IsFollowing`, `IsFollowedBy`, `IsContact`, `IsMember` (the relationship
    values the Vocabulary changelog says were removed) and about 20 terms of other specifications
    (`ctx_extra_terms`). Narrow (context file).
13. Core 4.7.2 table, fifth row: the value `<p dir=\"rtl\">HTML היא שפת סימון>/p>` has a malformed
    closing tag. Choice: kept as written; the direction comes from the `dir` attribute
    (`bidi_table`). Narrow (example).
