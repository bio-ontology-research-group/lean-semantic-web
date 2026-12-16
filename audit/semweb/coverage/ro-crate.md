# RO-Crate Metadata Specification 1.2: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RO-Crate Metadata Specification 1.2 (all pages: Introduction, Terminology, RO-Crate Structure, RO-Crate Metadata, Root Data Entity, Data Entities, Contextual Entities, The focus of an RO-Crate, Provenance of entities, Profiles, Workflows and Scripts; appendices Changelog, Handling relative URI references, Implementation notes, RO-Crate JSON-LD) | 1.2.0, published 2025-06-04 | https://www.researchobject.org/ro-crate/specification/1.2/ (permalink https://w3id.org/ro/crate/1.2) | scratch `full/ro-crate/src/*.html` (one file per page, plus the single-page `ro-crate-1.2.0.html`), fetched 2026-12-12 |
| RO-Crate JSON-LD Context 1.2 | 1.2.0 | https://w3id.org/ro/crate/1.2/context | scratch `full/ro-crate/src/context.jsonld` (2,899 keys) |

This is a community-group specification, not a W3C or IETF standard: it is published by the
researchobject.org RO-Crate community, and its page gives its status as "Recommendation".
No earlier audit of RO-Crate exists.

Lean files: `Owl2Verify/SemWeb/Full/RoCrate.lean` and `Owl2Verify/SemWeb/Full/RoCrate/`
(`Basic`, `Uri`, `Model`, `RulesCore`, `RulesEntities`, `RulesProfiles`, `Rdf`, `Algorithms`,
`Conformance`, `ExamplesData`, `Examples1`, `Examples2`). The `cs!` macro (string literals as
lists of characters, so that the kernel evaluates them quickly) copies the idea of the
`chars!` macro of the SSSOM module; nothing else is copied and no other `Full/` module is
imported.

## Summary

- **Items:** 168 items, of which 135 full, 14 simplified, 14 parameter, 0 omitted, 5 informative.
- **Lean:** 4,629 lines in 13 files (largest 521 lines); 98 theorems and 18 examples; no
  `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`.
- **Requirement table:** `requirements` in `Conformance` lists 112 checkable requirements (42
  MUST/MUST NOT, 65 SHOULD/SHOULD NOT/RECOMMENDED/NOT RECOMMENDED, 5 informal), each a Boolean
  check over parameters `Env` and a parsed document; `Conforms` holds when every MUST row
  passes (`conforms_iff`, proved).
- **Three most important limits:**
  1. JSON-LD processing is only modelled as far as RO-Crate needs it (flat compacted documents,
     string-valued term definitions, `@base`, `@vocab`-free expansion, flattening of nested
     objects); the RO-Crate context table keeps the 129 terms the specification and its
     examples use, not all 2,899 keys, and `termsDefined` also accepts compact IRIs and
     absolute IRIs as keys.
  2. Things outside JSON (HTTP retrieval, content negotiation, Signposting, ZIP and BagIt
     checksums, file-system safety of names, HTML of the RO-Crate Website) are parameters or
     omitted; the HTML requirements of the RO-Crate Website ("valid HTML 5", what
     `ro-crate-preview.html` SHOULD display) are answered by the caller (`Env.preview`), and
     "useful to users" is a prose judgment.
  3. Several requirements are judgments in prose ("SHOULD be described with as much detail
     as possible", "useful to users", "SHOULD reference ... persistent identifiers", "use the
     about property for subjects") and are translated as simplified syntactic checks; RFC 3986
     validity and ISO 8601 are reference implementations (RFC 3986 resolution exactly as
     Section 5.2; ISO 8601 only the calendar date/date-time forms the examples use).

## Coverage table

Status: full = translated as stated; simplified = translated with a narrower or syntactic
reading (note says how); parameter = delegated to an explicit parameter; omitted = not
translated (note says why).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Terminology | RO-Crate, RO-Crate Metadata Document, Metadata Descriptor, Root Data Entity | `Doc`, `findDescriptor`, `findRoot` | full | |
| Terminology | Data Entity (File or Dataset; not `#`-local) | `isDataEntity`, `data_has_type`, `not_data_of_local` | full | |
| Terminology | Web-based Data Entity | `isWebDataEntity` | full | |
| Terminology | Contextual Entity | `contextualEntities` | full | everything that is not a Data Entity, the descriptor or the root |
| Terminology | Attached / Detached RO-Crate Package; RO-Crate Root | `Mode`, `FileTree` | full | |
| Terminology | Profile, Profile Crate | `Env.isProfileCrate`, `declaredProfiles` | full | |
| Terminology | Entity identifiers: absolute URI, relative URI, `#` local id, blank node | `IdKind`, `classify` | full | |
| Structure / Metadata Document | flat compacted JSON-LD with `@context` and `@graph` | `flatCompactShape`, `parseDoc` | full | |
| Structure / Metadata Document | MUST use the RO-Crate JSON-LD Context by reference | `contextByReference` | full | strict reading; `contextByRefOrValue` is the appendix reading (Observation 1) |
| Structure / Metadata Document | `@graph` MUST describe descriptor and root | `graphDescribesCore` | full | |
| Structure / Metadata Document | referenced contextual entities SHOULD be described | `referencedDescribed` | full | |
| Structure / Metadata Document | contextual entities SHOULD be linked | `contextualLinked` | full | |
| Structure / Attached | metadata file `ro-crate-metadata.json` at the root | `attachedMetadataFile` | full | |
| Structure / Attached | root `@id` MUST be `./` or an absolute URI | `attachedRootId` | full | Observation 4 |
| Structure / Detached | data entities MUST be Web-based | `detachedWebOnly` | simplified | the root is excepted (Observation 2) |
| Structure / Detached | root `@id` SHOULD be absolute | `detachedRootAbsolute` | full | |
| Structure / Detached | detached file name `${prefix}-ro-crate-metadata.json` | `detachedFileName`, `isDetachedMetadataFileName` | full | |
| Structure / Website | `ro-crate-preview.html` in root; other resources in `ro-crate-preview_files/` | `websiteLocation`, `isWebsitePath` | full | |
| Structure / Website | website files SHOULD NOT be in `hasPart` | `previewNotInHasPart` | full | |
| Structure / Website | website MUST be valid HTML 5 | `PreviewProps.validHtml5`, `Env.preview`, requirement `website-valid-html5` | parameter | HTML is delegated: whether the website is a valid HTML 5 document is the explicit argument `Env.preview.validHtml5`, checked as a MUST row of the requirement table (Observation 3 for the detached case) |
| Structure / Website | website MUST be useful to users | - | omitted | prose judgment Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| Structure / Website | preview SHOULD display root metadata as static HTML; link referenced entities | `PreviewProps`, `Env.preview`, requirements `preview-static-root-metadata`, `preview-referenced-entities`, `preview-keys-linked`, `preview-extra-resources` | parameter | HTML is delegated: each of the four SHOULD bullets (static root metadata; links, embedded entities and external links; keys linked to their definition; extra resources in `ro-crate-preview_files/`) is one field of `Env.preview`, checked as a SHOULD row |
| Structure / Website | generating the website MUST link `sameAs` instead of the context IRI | `termLinkTarget`, `website_sameAs` | full | |
| Structure / Self-describing | metadata SHOULD be self-contained | `selfContained` | simplified | every referenced `@id` is described or absolute |
| Structure / Payload | file names SHOULD be file-system safe | `Env.fsSafe` | parameter | `refFsSafe` is a reference choice |
| Structure / Payload | data entities in the root not described MAY exist | - | full | no check needed (no requirement on undescribed files) |
| Metadata / Common principles 1 | entity MUST have `@id` | `allHaveId` | full | |
| Metadata / Common principles 2 | entity MUST have `@type` | `allHaveType` | full | |
| Metadata / Common principles 3 | `@type` SHOULD include a Schema.org type | `typeIncludesSchema`, `Env.isSchemaType` | parameter | the list of Schema.org types is a parameter |
| Metadata / Common principles 4 | entity SHOULD have a `name` | `allNamed` | full | |
| Metadata / Common principles 5 | property values follow Schema.org ranges | `Env.propertyApplicable`, `propertiesApplicable`, requirement `properties-applicable` | parameter | the text is "properties SHOULD be applicable to the @type (or superclass) according to their definitions"; the domain relation of Schema.org (with superclasses) is the parameter `Env.propertyApplicable`; every property of an entity must be applicable to at least one of its types |
| Metadata / Common principles 6 | references MUST use `{"@id"}` | `refsUseIdForm` | simplified | heuristic: a string value equal to a described `@id` (Observation 14) |
| Metadata / Common principles 7 | entities SHOULD be reachable from the root | `reachableFromRoot`, `reachableIds` | full | |
| Metadata / Differences from Schema.org | entities MUST NOT be nested | `noNestedEntities` | full | objects with `@id` and more keys are flagged |
| Metadata / Differences from Schema.org | terms differing from Schema.org (File, Path, etc.) | `differencesFromSchema` | full | |
| Metadata / Additional metadata standards | listed vocabularies mapped in the context | `listedMappings`, `listed_in_context` | full | each listed term is in the context table |
| Metadata / Recommended Identifiers | root DOI RECOMMENDED | `rootDoi` | full | |
| Metadata / Recommended Identifiers | identifiers SHOULD be ORCID, ROR, ... | `recommendedIdentifiers` | simplified | prefix list |
| Metadata / Recommended Identifiers | SHOULD use persistent URIs | `persistentUris` | simplified | prefix list of persistent schemes |
| Root / Metadata Descriptor | descriptor MUST be present with `@id` `ro-crate-metadata.json` | `descriptorPresent`, `descriptorIdExact` | full | |
| Root / Metadata Descriptor | descriptor `about` MUST reference the root | `descriptorAbout` | full | |
| Root / Metadata Descriptor | descriptor SHOULD `conformsTo` the versioned spec | `descriptorConformsTo`, `isVersionedSpecUri` | full | |
| Root / Metadata Descriptor | profiles SHOULD NOT be on the descriptor | `profilesNotOnDescriptor` | full | |
| Root / Metadata Descriptor | legacy `ro-crate-metadata.jsonld` | `legacyMetadataFileName`, `root_legacy` | full | |
| Root / Finding the Root Data Entity | the 10-step algorithm | `findRoot`, `findRoot_mem`, `root_unknown` | full | |
| Root / Finding the Root Data Entity | two-lookup shortcut | `findRootShortcut`, `intro_root` | full | |
| Root / Direct properties | root `@type` MUST include Dataset | `rootTypeDataset` | full | |
| Root / Direct properties | root MUST have name, description, datePublished, license | `rootRequiredProps` | full | presence MUST (Observation 5) |
| Root / Direct properties | datePublished MUST be ISO 8601 | `rootDatePublished`, `iso8601Date` | full | ISO 8601 reference implementation |
| Root / Direct properties | datePublished SHOULD be at least day precision | `rootDateDay`, `iso8601DayPrecision` | full | |
| Root / Direct properties | license SHOULD be a linked entity | `rootLicenseLinked` | full | |
| Root / Root Data Entity identifier | root `@id` SHOULD be `./` or absolute | `rootIdShould` | full | |
| Root / Root Data Entity identifier | `identifier` MUST have a value | `rootIdentifierValue` | full | |
| Root / Root Data Entity identifier | `identifier` SHOULD be PropertyValue with value and url, or URL | `rootIdentifierPropertyValue` | full | |
| Root / Root Data Entity identifier | `cite-as` link MUST lead to the crate as a downloadable item | `citeAsDownloadable` | parameter | over the `Web` parameter |
| Data / Referencing files and folders | data entities MUST be linked from the root via `hasPart` (directly or indirectly) | `dataEntitiesLinked` | full | |
| Data / File Data Entity | `@id` MUST be a relative or absolute URI | `fileIdKind` | full | Observation 6 for `#` |
| Data / File Data Entity | Attached: file MUST be present at the path | `attachedFilesPresent`, `idToPath`, `percentDecode` | full | |
| Data / File Data Entity | Detached: File `@id` MUST be absolute | `detachedFilesAbsolute` | full | |
| Data / File Data Entity | File SHOULD have name, encodingFormat, contentSize | `fileRecommended` | full | |
| Data / File Data Entity | web File SHOULD be directly downloadable, not a splash page | `directlyDownloadable` | parameter | over the `Web` parameter |
| Data / File Data Entity | web File SHOULD have `subjectOf`/`contentUrl` links | `webFileLinks` | full | |
| Data / File Data Entity | local file SHOULD give `localPath` | `localFileLocalPath` | full | |
| Data / File Data Entity | several `contentUrl`: try each until size matches | `checkContentUrls` | parameter | the size lookup is a parameter |
| Data / Directory Data Entity | Dataset `@id` relative or absolute; Attached: folder present | `datasetIds` | full | |
| Data / Directory Data Entity | Dataset `@id` SHOULD end with `/` | `datasetSlash` | full | |
| Data / Directory Data Entity | Dataset SHOULD have name and description | `datasetRecommended` | full | |
| Data / Directories on the web | web Dataset SHOULD have `distribution` | `webDirDistribution` | full | |
| Data / Directories on the web | web directory listing via `hasPart` RECOMMENDED | `webDirListing` | full | |
| Data / Web-based Data Entities | SHOULD have `sdDatePublished` | `webSdDatePublished` | full | |
| Data / File encodings | PRONOM ids SHOULD be described as WebPage/Standard | `pronomEntities`, `pronomPrefix` | full | |
| Data / File encodings | other format entities SHOULD be WebPage | `formatEntitiesWebPage` | full | |
| Data / Referencing other RO-Crates | referenced crate MUST conform to version-less generic profile | `referencedVersionless`, `referencedCrates` | full | |
| Data / Referencing other RO-Crates | root NOT RECOMMENDED to declare generic profile | `rootNotGeneric` | full | |
| Data / Referencing other RO-Crates | `arcp` identifiers MUST have metadata document or distribution | `referencedArcp` | full | |
| Data / Referencing another metadata document | referenced descriptor SHOULD NOT have conformsTo/about | `referencedDescriptorPlain` | full | |
| Data / Retrieving an RO-Crate | the retrieval procedure (Signposting, conneg, heuristics, archives, validation) | `retrieveCrate`, `extractMetadata`, `acceptCandidate`, `signpostTargets`, `retrieve_examples` | parameter | HTTP is the `Web` parameter |
| Data / Retrieving an RO-Crate | BagIt checksums verified | `Web.bagChecksumsOk` | parameter | |
| Data / Retrieving an RO-Crate | NOT RECOMMENDED to resolve relative root from an unexpected URL | `metadataUrlOk` | full | |
| Data / Determining entity identifier | steps 1 to 4 | `determineRefId`, `ref_ids` | full | resolvability and `cite-as` are function arguments |
| Data / Retrieving a Profile Crate | procedure | `retrieveProfileCrate` | full | over `Web` |
| Data / Encoding file paths | percent-encoding of paths, `\` to `/`, UTF-8 IRIs preferred | `windowsPathToId`, `encodePathSegment`, `idsNativeUtf8`, `path_encoding`, `path_iri` | full | |
| Contextual / Contextual vs Data entities | `@id`s MUST NOT be duplicated | `noDuplicateIds` | full | |
| Contextual / People | author/Person entities described | `referencedDescribed` | full | covered by the general SHOULD |
| Contextual / Organizations as values | affiliation SHOULD be Organization | `affiliationOrganizations` | full | |
| Contextual / Contact information | root SHOULD have contactPoint via author/publisher | `rootContactPoint` | full | |
| Contextual / Publications | citation MUST be absolute URI | `citationUrls` | full | |
| Contextual / Publications | citations SHOULD be described | `citationsDescribed` | full | |
| Contextual / Publisher | root SHOULD have publisher; publisher SHOULD be Organization | `rootPublisher`, `publisherOrganization` | full | |
| Contextual / Funding and grants | funder SHOULD be Organization | `funderOrganizations` | full | |
| Contextual / Licensing | license entities SHOULD be CreativeWork with URL id and description | `dataLicenses` | full | |
| Contextual / Metadata license | descriptor license applies to metadata, else root license | `metadataLicense`, `ctx_metadata_license` | full | |
| Contextual / Extra metadata | EXIF via PropertyValue | `exifPropertyValues` | simplified | informal |
| Contextual / Places | Place typed, geo Geometry with asWKT | `placesTyped`, `geoGeometry` | full | |
| Contextual / Subjects & keywords | subjects MUST use `about` | `subjectsUseAbout` | simplified | checks that `about` targets are references |
| Contextual / Subjects & keywords | keywords as one comma-separated string | `keywordsSingleString` | simplified | informal |
| Contextual / Thumbnails | thumbnail MUST be included | `thumbnailsIncluded` | full | |
| Focus | mainEntity / mentions usage | `mainEntitySingleton` | full | `mainEntity` is a singleton reference (at most one value, an `@id` reference); `mentions` states no constraint |
| Provenance / Equipment | equipment SHOULD be described | `equipmentDescribed` | full | |
| Provenance / Software | software SHOULD have version | `softwareVersioned` | full | |
| Provenance / Recording changes | curation action MUST have object | `curationObjects`, `Env.isCuration` | full | |
| Provenance / Recording changes | startTime/endTime MUST be ISO 8601 | `actionTimes` | full | |
| Provenance / Recording changes | action SHOULD have name, endTime, agent | `actionRecommended` | full | |
| Provenance / Recording changes | curation SHOULD have instrument | `curationInstruments` | full | |
| Provenance / Recording changes | actionStatus values (ActionStatusType) | `actionStatusValues`, `actionStatusOk` | full | |
| Provenance / Recording changes | UpdateAction SHOULD act on the whole Dataset | `updateActionsWhole` | full | |
| Provenance / Digital Library | repository collections and members | `repositoryMembers`, `pcdmTerms` | simplified | informal |
| Profiles / Declaring conformance | profiles SHOULD be on the root `conformsTo` | `profilesOnRoot` | full | |
| Profiles / Declaring conformance | profile MUST be described as contextual entity | `profilesDescribed` | full | |
| Profiles / Declaring conformance | profile entity MUST be typed Profile | `profileEntitiesTyped` | full | |
| Profiles / Declaring conformance | profile entity SHOULD have name, version | `profileEntitiesRecommended` | full | |
| Profiles / Profile URI | profile URI MUST resolve to a human-readable description | `profileUriHumanReadable` | parameter | over `Web` |
| Profiles / Profile URI | profile URI SHOULD be permalink / versioned | `profileUriPermalink`, `profileUriVersioned`, `hasMajorMinor` | simplified | syntactic permalink test |
| Profiles / Profile Crate | Profile Crate root MUST be Profile with isProfileOf | `profileCrateCore` | full | |
| Profiles / Profile Crate | Profile Crate SHOULD have description, ResourceDescriptors | `profileCrateRecommended`, `profileDescriptions`, `descriptionRoles` | full | |
| Profiles / Declaring the role | predefined roles table | `predefinedRoles`, `profile_roles` | full | |
| Profiles / Declaring the role | ResourceDescriptor artifacts SHOULD have encodingFormat | `artifactsHaveFormat` | full | |
| Profiles / Profile Schema types | schema types table | `schemaTypes`, `schemaType_roles_predefined` | full | |
| Profiles / Extension terms | DefinedTerm termCode valid | `termCodesValid` | full | |
| Profiles / Extension terms | profile terms SHOULD be mapped | `profileTermsMapped` | full | takes the profile's term list |
| Profiles / JSON-LD Context | context entity MUST be typed, `@id` retrievable as JSON-LD | `contextEntitiesOk`, `contextRetrievable` | parameter | retrievability over `Web` |
| Profiles / JSON-LD Context | context entity SHOULD have encodingFormat, version | `contextEntitiesRecommended` | full | |
| Profiles / Archiving a Profile Crate | snapshot as DataDownload | `profile_archive` | full | |
| Profiles / Multiple profiles | inherits through isProfileOf | `declaredProfiles` | simplified | example invalid JSON (Observation 17) |
| Workflows / Describing scripts | script MUST be File and SoftwareSourceCode | `scriptsOk` | full | |
| Workflows / Describing workflows | workflow MUST be File, SoftwareSourceCode, ComputationalWorkflow | `workflowsOk` | full | |
| Workflows / Runtime and Programming Language | language MUST have name, url, version | `languagesOk` | full | Observation 18 |
| Workflows / Bioschemas | ComputationalWorkflow MUST have the Bioschemas properties | `bioschemasWorkflows`, `cwProfilePrefix` | full | |
| Workflows / Bioschemas | SHOULD declare the Bioschemas profile | `workflowsDeclareProfile` | full | |
| Workflows / Inputs and outputs | FormalParameter MUST have name | `formalParametersNamed`, `fpProfilePrefix` | full | |
| Workflows / Diagram | diagram SHOULD be ImageObject with encodingFormat | `diagramFormats` | full | |
| JSON-LD / Describing entities | `@id`s SHOULD NOT climb out of the root (`../`) | `idsNoClimb` | full | |
| JSON-LD / Describing entities | non-ASCII SHOULD be native UTF-8 | `idsNativeUtf8`, `hasNonAsciiEscape` | full | |
| JSON-LD / Describing entities | local ids SHOULD start with `#` | `localIdsConvention` | full | |
| JSON-LD / Describing entities | single-element arrays SHOULD be unpacked | `singleArraysUnpacked`, `typeIsArray` | full | |
| JSON-LD / Describing entities | order of `@graph` not significant | `jsonld_overview` | full | |
| JSON-LD / RO-Crate JSON-LD Context | the term mappings | `roContextTerms`, `refCtx` | parameter | the context file is another document: its term mappings are the explicit argument `Env.ctx`; `roContextTerms` / `refCtx` is a reference instance with the 129 terms the specification and its examples use (of 2,899 keys) |
| JSON-LD / RO-Crate JSON-LD Context | clients SHOULD check conformsTo, not `@context` | `crateVersion` | full | |
| JSON-LD / Extending RO-Crate | extra terms MUST be keys of `@context` | `termsDefined`, `termMapOf`, `localTerms` | simplified | compact and absolute IRIs accepted |
| JSON-LD / Extending RO-Crate | SHOULD use the array form of `@context` | `contextArrayForm` | full | |
| JSON-LD / Add local definitions | ad hoc terms SHOULD be DefinedTerm/rdfs:Class/rdf:Property with absolute id | `adHocDefinitions` | full | |
| JSON-LD / Add local definitions | SHOULD duplicate as rdfs:label/comment | `adHocRdfsDuplicates` | full | |
| JSON-LD / Expanding | JSON-LD expansion | `expandDoc`, `jsonld_by_value_equivalent` | simplified | RO-Crate subset of JSON-LD 1.1 |
| JSON-LD / RDF | RDF triples | `toTriples`, `rel_triples_255` | simplified | no datatype coercion beyond xsd:string |
| JSON-LD / JSON | JSON syntax | `parseJson` | full | RFC 8259 incl. surrogate pairs |
| Relative URIs / Converting Attached to Detached | absolutize identifiers | `absolutize`, `rel_absolutize` | full | Observation 2 |
| Relative URIs / Converting Detached to Attached | snapshot steps | `snapshotToAttached`, `rel_snapshot` | full | |
| Relative URIs / Forking | fork steps | `forkOf`, `rel_fork` | full | |
| Relative URIs / Saving Web-based Data Entities | localize | `localize`, `localizePlan`, `rel_localize` | full | |
| Relative URIs / Base URI after redirects | base is the final URL | `baseAfterRedirects`, `rel_redirect_base` | full | |
| Relative URIs / ZIP base | arcp base URI | `rel_triples_arcp` | full | |
| Relative URIs / Flattening | flatten nested JSON | `flattenToDoc`, `rel_flatten` | full | |
| Relative URIs / Flattening | `@base: null` SHOULD NOT be in published crates | `noBaseNull` | full | |
| Relative URIs / Relativizing | relativize against root | `relativizeDoc`, `relativize`, `rel_relativize` | full | |
| Relative URIs / Finding root in RDF | SPARQL query | `sparqlRoots`, `rel_sparql_255`, `sparql_multiple` | full | |
| Relative URIs / RFC 3986 | resolution of references (Section 5.2) | `resolve`, `removeDotSegments`, `mergePaths` | full | RFC 5.4.1 examples pass |
| Relative URIs / RFC 3986 | URI reference syntax | `validUriRef`, `uriCharsOk` | parameter | RFC 3986 syntax is delegated to `UriOps.validRef`; the reference instance `validUriRef` is a character-level check |
| Implementation / Combining with other packaging | BagIt: crate in `data/`, manifest complete, bagit.txt | `Bag`, `bagDeclared`, `bagManifestComplete`, `bagHasCrate`, `bagitTxtContent`, `bagRecommended`, `bagManifestOf_complete` | full | |
| Implementation / Referencing external files | url consistent with fetch.txt RECOMMENDED | `fetchConsistent` | full | |
| Implementation / ELN | single top folder | `elnRoot` | full | |
| Implementation / Repository-specific identifiers | identifier PropertyValue | `rootIdentifierPropertyValue` | full | example invalid (Observation 22) |
| Implementation / Data entities as web resources | data entities SHOULD be described with as much detail as possible | - | omitted | prose judgment Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| Implementation / Generic tooling | tools SHOULD preserve unknown terms | - | informative | the saved text has no sentence that tools preserve unknown terms; the nearest statement ("RECOMMENDED to use JSON tooling to handle JSON syntax and escaping rules") is about the choice of tools, not about documents |
| Changelog | changes from 1.1 | - | informative | informative |
| Introduction | principles, running example | `intro_root`, `intro_conforms` | full | informative text, example checked |
| Conformance | the conformance relation | `Req`, `requirements`, `Conforms`, `conforms_iff`, `requirementCounts_eq` | full | |
| Conformance | RFC 2119 keywords | `Level` | full | |
| Metadata / Schema.org vocabulary | Schema.org as base vocabulary | - | informative | the base-standard text ("Schema.org is the base metadata standard", standard names "should be used") is a description; the checkable parts are the rows on types, differences from Schema.org and the context |

## Validation

The pages hold 131 `<pre>` blocks. 53 of them (the JSON-LD examples) are kept verbatim in
`ExamplesData` and checked in `Examples1` and `Examples2` by `decide +kernel` (no
`native_decide`); a few more are restated inline in theorems (profile declaration, Profile
Crate, BagIt layout, the redirect and Signposting examples); the rest (shell commands, HTML,
Turtle and SPARQL listings, file trees, short JSON snippets) are not checked one by one. Expected values come from the text around each
example (for example "Notice how identifiers like ro-crate-metadata.json, ./, index.html and
example/ have been translated to absolute URIs", the printed SPARQL/RDF outputs, the printed
flattened and relativized graphs, the Windows path example) or from the rule the example is
said to illustrate.

- Running example (Introduction): parses, root `./` by the algorithm and the shortcut, all 41
  MUST rows pass in its stated layout (`intro_conforms`).
- Minimal example (Root Data Entity): all MUST rows pass; it follows the identifier
  recommendations as stated (`root_minimal`).
- Expansion: the by-reference and by-value forms expand to the same JSON-LD
  (`jsonld_by_value_equivalent`); `@base: null` expansion equals the printed expanded form
  exactly (`rel_expand_base_null`).
- RDF: the six printed triples for base `http://example.com/crate255/` and the two for the
  arcp base are produced; the SPARQL query finds the root.
- Flattening and relativizing reproduce the printed graphs (after removing trailing commas
  from invalid inputs; up to order, as the specification allows).
- RFC 3986 Section 5.4.1 normal examples pass for `resolve`; JSON parser examples
  (surrogates, trailing comma rejection, leading zero) pass.
- Retrieval: modelled Webs for the Signposting example (DOI to landing page to ZIP),
  content negotiation, the heuristic fallback, and the DataCite tip (rejected).
- Referenced crate identifiers: the printed step-3 example and arcp UUID
  `b7749d0b-0e47-5fc4-999d-f154abe68065`.
- Examples that are not JSON as printed are proved not to parse where they are kept (23
  blocks fail a JSON parser; Observation 10).
- `#print axioms` (scratch file outside the repo) for 20 main theorems shows at most
  `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

- "The order of the @graph array is not significant": checked for root finding on one
  example (`jsonld_overview`), not proved for all checks.
- "The above is equivalent to the following JSON-LD using an embedded context": checked on the
  example, not as a general theorem about context by value.
- Relativizing and absolutizing are inverse: checked on one example (`rel_roundtrip`), not
  proved in general (it fails for identifiers outside the root, as the warning says).
- The SPARQL query and the algorithm "Finding the Root Data Entity" agree: not claimed in
  general by the specification; `sparql_multiple` shows where they differ.
- Flattening gives an equivalent graph ("actual order in @graph may differ"): checked on the
  example only.

## Observations

1. "The RO-Crate Metadata Document MUST contain RO-Crate JSON-LD; a valid JSON-LD 1.0 document
   in flattened and compacted form ... MUST use the RO-Crate JSON-LD Context ... by reference"
   (RO-Crate Structure) against "The @context of the RO-Crate Metadata Document may either be
   set by reference ... or by value" (APPENDIX: RO-Crate JSON-LD). Choice: the strict reading
   is the requirement row; `contextByRefOrValue` gives the other. Rating: possible defect in
   normative text.
2. "Any data entities ... MUST be Web-based Data Entities" for a Detached package (RO-Crate
   Structure) while the root, a Data Entity, "MAY be any valid URI - including ./". Also, the
   Attached-to-Detached conversion makes the descriptor `@id` absolute, after which the
   algorithm "Finding the Root Data Entity" (exact match on `ro-crate-metadata.json`) finds no
   root (`rel_absolutize_doc`). Choice: the root is excepted from the Detached rule. Rating:
   possible defect in normative text.
3. "If present in the root directory of an Attached RO-Crate Package as ro-crate-preview.html
   (or otherwise served in a Detached RO-Crate Package), the RO-Crate Website MUST" against
   "The concept of an RO-Crate Website is undefined for a Detached RO-Crate Package"
   (RO-Crate Structure). Choice: website rules apply to Attached packages only. Rating:
   possible defect in normative text.
4. "the Root Data Entity's @id MUST be either ./ or an absolute URI" (Structure, Attached)
   against "The Root Data Entity's @id SHOULD be either ./ or an absolute URI" (Root Data
   Entity). Choice: MUST for Attached, SHOULD otherwise. Rating: narrow (ambiguity).
5. "The Root Data Entity MUST have the following properties" listing name, description,
   datePublished, license, while each property's description says "SHOULD" (Root Data
   Entity). Choice: presence is MUST. Rating: narrow (ambiguity).
6. "@id MUST be either a URI Path relative to the RO-Crate Root or an absolute URI" for File
   Data Entities (Data Entities), while `#x` is a relative reference in RFC 3986 and `#`-ids
   are said not to be Data Entities. Choice: `#` ids are local, not relative. Rating: narrow
   (ambiguity).
7. The running example references `http://spdx.org/licenses/CC0-1.0` without describing it
   ("Any referenced contextual entities SHOULD also be described") and has a one-element
   `hasPart` array ("SHOULD be unpacked") (Introduction). Choice: checks report false. Rating:
   narrow (example).
8. "endTime": "2022-10-019T17:01:07+10:00" (RO-Crate Structure, website example) is not ISO
   8601 and the block is three objects without commas. Rating: narrow (example).
9. The minimal example has "datePublished": "2017" against "SHOULD be specified to at least
   the precision of a day" (Root Data Entity). Rating: narrow (example).
10. Twenty-three example blocks are not JSON as printed: trailing commas (Introduction 3, Data
    Entities "Example Attached RO-Crate Package", `#ai-files`, Contextual thumbnail, Profile
    Crate, JSON-LD extension, nested flattening input, relativizing input), objects without
    separating commas (Introduction 4, Structure 2, Focus 1, repository identifiers), a
    literal `...` (Root descriptor sketch), stray commas and braces (Workflows diagram,
    Provenance 5, Profiles 4, 7, 13, 17, Implementation notes referencing external files).
    In the Attached example `author` is a string equal to a Person `@id` (common principle
    6). Choice: proved not to parse; checks use a trailing-comma repair only where said.
    Rating: narrow (example).
11. The Web-based Data Entities example root has no name, description, datePublished or
    license (Data Entities). Rating: narrow (example).
12. "sdDatePublished": "2020-04-09T13:09:21+01:00Z" has both an offset and Z (Data Entities).
    Rating: narrow (example).
13. The thumbnail example's `thumbnail` is `files/383/...` while the described files are under
    `files/384/` ("The thumbnail MUST be included in the RO-Crate") (Contextual Entities).
    Rating: narrow (example).
14. The vocabulary example lists `mentions` as strings (The focus of an RO-Crate), against
    common principle 6. Rating: narrow (example).
15. Terms used in examples but absent from the RO-Crate context: `TestSuite`, `TestInstance`,
    `TestService`, `TestDefinition`, `runsOn`, `instance`, `definition`, `resource` (focus),
    `format` (workflows), `rights`, `originalFormat`, `rightsHolder`, `journal`,
    `isDefinedBy`, `CPMProvenanceFile`, `contentURL`, against "MUST be added as keys to the
    @context". The File section names `contentURL` while the context has `contentUrl`.
    Rating: narrow (example, context file).
16. "actionStatus": {"@id":" http://schema.org/CompletedActionStatus"} has a leading space
    (Provenance). Rating: narrow (example).
17. The "Multiple profiles" example is not JSON even after removing trailing commas (missing
    comma in `hasResource`) (Profiles). Rating: narrow (example).
18. "A contextual entity representing a ComputerLanguage and/or SoftwareApplication MUST have a
    name, url and version" while the Python example has no `url` (Workflows). Rating: narrow
    (example).
19. The complete workflow example root has only `@id`, `@type`, `hasPart`, so it is not a
    conforming crate (Workflows). Rating: narrow (example).
20. "http://example.com/crate255/other.txt would become ../create255/other.txt" (Handling
    relative URI references): relativization gives `../crate255/other.txt`. Rating: narrow
    (typo).
21. The relativizing output uses `"@context": "https://w3id.org/ro/crate/1.2"` (the spec
    permalink, not `.../1.2/context`). Rating: narrow (example).
22. The BagIt data entity example has no `@type` ("The entity MUST have a @type")
    (Implementation notes). Rating: narrow (example).
23. The Changelog says to find the root with a string filter "(see algorithm)" while the
    algorithm compares `@id` exactly. Choice: exact match (`findRoot`). Rating: narrow
    (ambiguity).
24. "the ResourceDescriptor SHOULD have identifier .../role/specification" while examples use
    `hasRole` (Profiles). Choice: `hasRole`. Rating: narrow (ambiguity).
25. "save Web-based Data entities to become part of the Detached Crate" in the
    Detached-to-Attached steps should read Attached (Handling relative URI references).
    Rating: narrow (typo).
26. The publisher example `{"@id": "University of Western Sydney"}` is a relative reference
    containing spaces (Contextual Entities). Rating: narrow (example).
