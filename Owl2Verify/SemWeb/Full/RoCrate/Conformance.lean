import Owl2Verify.SemWeb.Full.RoCrate.Algorithms
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Conformance

  The requirement table: every document-level check of `RulesCore`, `RulesEntities` and
  `RulesProfiles` with its section and RFC 2119 level ("The key words MUST, MUST NOT, ...
  are to be interpreted as described in RFC 2119"), and the resulting notions

  * `conformsMust env d`: every MUST / MUST NOT requirement holds (`Conforms` as a `Prop`);
  * `recommendationsMet env d`: every SHOULD / SHOULD NOT / RECOMMENDED / NOT RECOMMENDED
    requirement holds;
  * `failing env d`: the names of the failing requirements.

  The table also records the requirements written with a lower-case "must" (`informal`), which
  RFC 2119 does not make normative.
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-- RFC 2119 levels, plus `informal` for lower-case "must"/"should" in the text. -/
inductive Level where
  | must
  | mustNot
  | should
  | shouldNot
  | recommended
  | notRecommended
  | informal
  deriving DecidableEq, Repr

/-- The level is an absolute requirement. -/
def Level.isMust : Level → Bool
  | .must | .mustNot => true
  | _ => false

/-- The level is a recommendation. -/
def Level.isShould : Level → Bool
  | .should | .shouldNot | .recommended | .notRecommended => true
  | _ => false

/-- A document-level requirement. -/
structure Req where
  name : String
  sec : String
  level : Level
  check : Env → Doc → Bool

/-- Every document-level requirement, in document order. -/
def requirements : List Req := [
  -- RO-Crate Structure
  ⟨"flat-compact-jsonld", "Structure / Metadata Document", .must, fun _ d => flatCompactShape d⟩,
  ⟨"context-by-reference", "Structure / Metadata Document", .must, fun _ d => contextByReference d⟩,
  ⟨"graph-describes-descriptor-and-root", "Structure / Metadata Document", .must,
    fun _ d => graphDescribesCore d⟩,
  ⟨"referenced-entities-described", "Structure / Metadata Document", .should,
    fun _ d => referencedDescribed d⟩,
  ⟨"contextual-entities-linked", "Structure / Metadata Document", .should, contextualLinked⟩,
  ⟨"attached-metadata-file", "Structure / Attached", .must, attachedMetadataFile⟩,
  ⟨"attached-root-id", "Structure / Attached", .must, attachedRootId⟩,
  ⟨"website-location", "Structure / Website", .must, websiteLocation⟩,
  ⟨"preview-not-in-hasPart", "Structure / Website", .shouldNot, fun _ d => previewNotInHasPart d⟩,
  ⟨"website-valid-html5", "Structure / Website", .must, fun env _ => env.preview.validHtml5⟩,
  ⟨"preview-static-root-metadata", "Structure / Website", .should,
    fun env _ => env.preview.staticRootMetadata⟩,
  ⟨"preview-referenced-entities", "Structure / Website", .should,
    fun env _ => env.preview.referencedEntitiesShown⟩,
  ⟨"preview-keys-linked", "Structure / Website", .should,
    fun env _ => env.preview.keysLinkedToDefinition⟩,
  ⟨"preview-extra-resources", "Structure / Website", .should,
    fun env _ => env.preview.extraResourcesInFilesDir⟩,
  ⟨"self-contained", "Structure / Self-describing", .should, fun _ d => selfContained d⟩,
  ⟨"detached-file-name", "Structure / Types", .should, detachedFileName⟩,
  ⟨"detached-root-absolute", "Structure / Detached", .should, detachedRootAbsolute⟩,
  ⟨"detached-web-data-entities", "Structure / Detached", .must, detachedWebOnly⟩,
  -- RO-Crate Metadata
  ⟨"entity-has-id", "Metadata / Common principles 1", .must, fun _ d => allHaveId d⟩,
  ⟨"entity-has-type", "Metadata / Common principles 2", .must, fun _ d => allHaveType d⟩,
  ⟨"type-includes-schema", "Metadata / Common principles 3", .should, typeIncludesSchema⟩,
  ⟨"properties-applicable", "Metadata / Common principles 5", .should, propertiesApplicable⟩,
  ⟨"entity-named", "Metadata / Common principles 4", .should, fun _ d => allNamed d⟩,
  ⟨"refs-use-id-form", "Metadata / Common principles 6", .must, fun _ d => refsUseIdForm d⟩,
  ⟨"reachable-from-root", "Metadata / Common principles 7", .should, fun _ d => reachableFromRoot d⟩,
  ⟨"no-nested-entities", "Metadata / Differences from Schema.org", .must,
    fun _ d => noNestedEntities d⟩,
  ⟨"root-doi", "Metadata / Recommended Identifiers", .recommended, fun _ d => rootDoi d⟩,
  ⟨"recommended-identifiers", "Metadata / Recommended Identifiers", .should,
    fun _ d => recommendedIdentifiers d⟩,
  ⟨"persistent-uris", "Metadata / Recommended Identifiers", .should, persistentUris⟩,
  -- Root Data Entity
  ⟨"descriptor-present", "Root / Metadata Descriptor", .must, fun _ d => descriptorPresent d⟩,
  ⟨"descriptor-about-root", "Root / Metadata Descriptor", .must, fun _ d => descriptorAbout d⟩,
  ⟨"descriptor-id-exact", "Root / Metadata Descriptor (note)", .must,
    fun _ d => descriptorIdExact d⟩,
  ⟨"descriptor-conformsTo", "Root / Metadata Descriptor", .should,
    fun _ d => descriptorConformsTo d⟩,
  ⟨"root-type-dataset", "Root / Direct properties", .must, fun _ d => rootTypeDataset d⟩,
  ⟨"root-required-properties", "Root / Direct properties", .must, fun _ d => rootRequiredProps d⟩,
  ⟨"root-datePublished-iso8601", "Root / Direct properties", .must,
    fun _ d => rootDatePublished d⟩,
  ⟨"root-datePublished-day", "Root / Direct properties", .should, fun _ d => rootDateDay d⟩,
  ⟨"root-id", "Root / Root Data Entity identifier", .should, rootIdShould⟩,
  ⟨"root-license-linked", "Root / Direct properties", .should, fun _ d => rootLicenseLinked d⟩,
  ⟨"root-identifier-value", "Root / Root Data Entity identifier", .must,
    fun _ d => rootIdentifierValue d⟩,
  ⟨"root-identifier-propertyvalue", "Root / Root Data Entity identifier", .should,
    fun _ d => rootIdentifierPropertyValue d⟩,
  ⟨"profiles-not-on-descriptor", "Root / Metadata Descriptor; Profiles / Declaring", .should,
    fun _ d => profilesNotOnDescriptor d⟩,
  -- Data Entities
  ⟨"data-entities-linked", "Data / Referencing files and folders", .must, dataEntitiesLinked⟩,
  ⟨"file-id-kind", "Data / File Data Entity", .must, fileIdKind⟩,
  ⟨"attached-files-present", "Data / File Data Entity", .must, attachedFilesPresent⟩,
  ⟨"detached-files-absolute", "Data / File Data Entity", .must, detachedFilesAbsolute⟩,
  ⟨"dataset-ids", "Data / Directory Data Entity", .must, datasetIds⟩,
  ⟨"dataset-id-slash", "Data / Directory Data Entity", .should, datasetSlash⟩,
  ⟨"file-recommended", "Data / File Data Entity", .should, fileRecommended⟩,
  ⟨"web-file-links", "Data / File Data Entity", .should, webFileLinks⟩,
  ⟨"local-file-localPath", "Data / File Data Entity", .should, localFileLocalPath⟩,
  ⟨"dataset-recommended", "Data / Directory Data Entity", .should, datasetRecommended⟩,
  ⟨"web-dir-distribution", "Data / Directory Data Entity", .should, webDirDistribution⟩,
  ⟨"web-dir-listing", "Data / Directories on the web", .recommended, webDirListing⟩,
  ⟨"web-sdDatePublished", "Data / Web-based Data Entities", .should, webSdDatePublished⟩,
  ⟨"pronom-entities", "Data / File encodings", .should, fun _ d => pronomEntities d⟩,
  ⟨"format-entities-webpage", "Data / File encodings", .should,
    fun _ d => formatEntitiesWebPage d⟩,
  ⟨"referenced-crate-versionless", "Data / Referencing other RO-Crates", .must,
    fun _ d => referencedVersionless d⟩,
  ⟨"root-not-generic-profile", "Data / Referencing other RO-Crates", .notRecommended,
    fun _ d => rootNotGeneric d⟩,
  ⟨"referenced-arcp-doc-or-distribution", "Data / Determining entity identifier", .must,
    fun _ d => referencedArcp d⟩,
  ⟨"referenced-descriptor-plain", "Data / Referencing another metadata document", .shouldNot,
    fun _ d => referencedDescriptorPlain d⟩,
  -- Contextual Entities
  ⟨"no-duplicate-ids", "Contextual / Contextual vs Data entities", .mustNot,
    fun _ d => noDuplicateIds d⟩,
  ⟨"citation-urls", "Contextual / Publications", .must, citationUrls⟩,
  ⟨"citations-described", "Contextual / Publications", .should, fun _ d => citationsDescribed d⟩,
  ⟨"affiliation-organizations", "Contextual / Organizations as values", .should,
    fun _ d => affiliationOrganizations d⟩,
  ⟨"root-publisher", "Contextual / Publisher", .should, fun _ d => rootPublisher d⟩,
  ⟨"publisher-organization", "Contextual / Publisher", .should,
    fun _ d => publisherOrganization d⟩,
  ⟨"root-contact-point", "Contextual / Contact information", .should,
    fun _ d => rootContactPoint d⟩,
  ⟨"funder-organizations", "Contextual / Funding and grants", .should,
    fun _ d => funderOrganizations d⟩,
  ⟨"data-licenses", "Contextual / Licensing", .should, dataLicenses⟩,
  ⟨"exif-property-values", "Contextual / Extra metadata", .informal,
    fun _ d => exifPropertyValues d⟩,
  ⟨"places-typed", "Contextual / Places", .should, fun _ d => placesTyped d⟩,
  ⟨"geo-geometry", "Contextual / Places", .should, fun _ d => geoGeometry d⟩,
  ⟨"subjects-use-about", "Contextual / Subjects & keywords", .must, fun _ d => subjectsUseAbout d⟩,
  ⟨"keywords-single-string", "Contextual / Subjects & keywords", .informal,
    fun _ d => keywordsSingleString d⟩,
  ⟨"thumbnails-included", "Contextual / Thumbnails", .must, thumbnailsIncluded⟩,
  -- Focus
  ⟨"mainEntity-singleton", "Focus", .informal, fun _ d => mainEntitySingleton d⟩,
  -- Provenance
  ⟨"equipment-described", "Provenance / Equipment", .should, fun _ d => equipmentDescribed d⟩,
  ⟨"software-versioned", "Provenance / Software", .should, fun _ d => softwareVersioned d⟩,
  ⟨"curation-objects", "Provenance / Recording changes", .must, curationObjects⟩,
  ⟨"action-times-iso8601", "Provenance / Recording changes", .must, fun _ d => actionTimes d⟩,
  ⟨"action-recommended", "Provenance / Recording changes", .should,
    fun _ d => actionRecommended d⟩,
  ⟨"curation-instruments", "Provenance / Recording changes", .should, curationInstruments⟩,
  ⟨"action-status-values", "Provenance / Recording changes", .informal,
    fun _ d => actionStatusOk d⟩,
  ⟨"update-actions-whole", "Provenance / Recording changes", .should,
    fun _ d => updateActionsWhole d⟩,
  ⟨"repository-members", "Provenance / Digital Library", .informal,
    fun _ d => repositoryMembers d⟩,
  -- Profiles
  ⟨"profiles-on-root", "Profiles / Declaring conformance", .should, fun _ d => profilesOnRoot d⟩,
  ⟨"profiles-described", "Profiles / Declaring conformance", .must, fun _ d => profilesDescribed d⟩,
  ⟨"profile-entities-typed", "Profiles / Declaring conformance", .must,
    fun _ d => profileEntitiesTyped d⟩,
  ⟨"profile-entities-recommended", "Profiles / Declaring conformance", .should,
    profileEntitiesRecommended⟩,
  ⟨"profile-crate-core", "Profiles / Profile Crate", .must, profileCrateCore⟩,
  ⟨"profile-crate-recommended", "Profiles / Profile Crate", .should, profileCrateRecommended⟩,
  ⟨"artifacts-have-format", "Profiles / Declaring the role", .should,
    fun _ d => artifactsHaveFormat d⟩,
  ⟨"termCodes-valid", "Profiles / Extension terms", .should, fun _ d => termCodesValid d⟩,
  ⟨"context-entities", "Profiles / JSON-LD Context", .must, contextEntitiesOk⟩,
  ⟨"context-entities-recommended", "Profiles / JSON-LD Context", .should,
    fun _ d => contextEntitiesRecommended d⟩,
  -- Workflows
  ⟨"scripts", "Workflows / Describing scripts", .must, scriptsOk⟩,
  ⟨"workflows", "Workflows / Describing workflows", .must, workflowsOk⟩,
  ⟨"languages-name-url-version", "Workflows / Runtime and Programming Language", .must,
    languagesOk⟩,
  ⟨"bioschemas-workflows", "Workflows / Bioschemas", .must, fun _ d => bioschemasWorkflows d⟩,
  ⟨"formal-parameters-named", "Workflows / Inputs and outputs", .must,
    fun _ d => formalParametersNamed d⟩,
  ⟨"workflows-declare-profile", "Workflows / Bioschemas", .should, workflowsDeclareProfile⟩,
  ⟨"diagram-formats", "Workflows / Diagram", .should, fun _ d => diagramFormats d⟩,
  -- APPENDIX: RO-Crate JSON-LD
  ⟨"ids-no-climb", "JSON-LD / Describing entities", .should, idsNoClimb⟩,
  ⟨"ids-native-utf8", "JSON-LD / Describing entities", .should, fun _ d => idsNativeUtf8 d⟩,
  ⟨"local-ids-convention", "JSON-LD / Describing entities", .should, localIdsConvention⟩,
  ⟨"single-arrays-unpacked", "JSON-LD / Describing entities", .should,
    fun _ d => singleArraysUnpacked d⟩,
  ⟨"terms-defined", "JSON-LD / Extending RO-Crate", .must, termsDefined⟩,
  ⟨"context-array-form", "JSON-LD / Extending RO-Crate", .should, fun _ d => contextArrayForm d⟩,
  ⟨"adhoc-definitions", "JSON-LD / Add local definitions", .should, adHocDefinitions⟩,
  ⟨"adhoc-rdfs-duplicates", "JSON-LD / Add local definitions", .should,
    fun _ d => adHocRdfsDuplicates d⟩,
  ⟨"no-base-null", "Relative URIs / Flattening", .shouldNot, fun _ d => noBaseNull d⟩
]

/-- Every MUST / MUST NOT requirement holds. -/
def conformsMust (env : Env) (d : Doc) : Bool :=
  requirements.all fun r => !r.level.isMust || r.check env d

/-- Every recommendation holds. -/
def recommendationsMet (env : Env) (d : Doc) : Bool :=
  requirements.all fun r => !r.level.isShould || r.check env d

/-- The names of the failing requirements of a level class. -/
def failing (env : Env) (d : Doc) (sel : Level → Bool) : List String :=
  (requirements.filter fun r => sel r.level && !r.check env d).map (·.name)

/-- Conformance of a document in a packaging context ("RO-Crate Metadata Document" conforming
to RO-Crate 1.2): every absolute requirement of the table holds. -/
def Conforms (env : Env) (d : Doc) : Prop := conformsMust env d = true

instance (env : Env) (d : Doc) : Decidable (Conforms env d) :=
  inferInstanceAs (Decidable (_ = true))

/-- Numbers of requirements by level: (must, should, informal). -/
def requirementCounts : Nat × Nat × Nat :=
  ((requirements.filter (·.level.isMust)).length, (requirements.filter (·.level.isShould)).length,
   (requirements.filter (·.level == .informal)).length)

/-- The table has 112 rows: 42 absolute requirements, 65 recommendations and 5 informal ones
(a count of this translation's table, not a figure of the specification). -/
theorem requirementCounts_eq : requirementCounts = (42, 65, 5) ∧ requirements.length = 112 := by
  decide

/-- Conformance means each MUST check holds. -/
theorem conforms_iff (env : Env) (d : Doc) :
    Conforms env d ↔ ∀ r ∈ requirements, r.level.isMust = true → r.check env d = true := by
  unfold Conforms conformsMust
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h r hr hm
    rcases h r hr with h1 | h1
    · simp [h1] at hm
    · exact h1
  · intro h r hr
    by_cases hm : r.level.isMust = true
    · exact Or.inr (h r hr hm)
    · exact Or.inl (by simpa using hm)

end Owl2Verify.SemWeb.Full.RoCrate
