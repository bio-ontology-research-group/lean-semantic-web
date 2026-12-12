import Owl2Verify.SemWeb.Full.RoCrate.ExamplesData
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Examples1

  The specification's examples of the sections Introduction, RO-Crate Structure, Root Data
  Entity, Data Entities, Contextual Entities, The focus of an RO-Crate, Provenance, Profiles and
  Workflows, checked against the translation. Expected values come from what the text says
  about each example (e.g. "a minimal description of an RO-Crate that also follows the
  identifier recommendations") or from the rule the example illustrates. Where an example of
  the specification breaks one of the specification's own rules, the theorem states the
  failure and the coverage file lists it under Observations.

  Fragments (several entities without the surrounding document) are wrapped by `frag` into a
  document with the RO-Crate context; `crateOf r s` adds a Metadata Descriptor whose `about` is
  `r`. Examples that are not JSON as printed are shown not to parse; where a check needs them,
  `repairCommas` removes trailing commas (only), and the theorem says so.
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## Helpers -/

/-- Wrap entity text into a document with the RO-Crate context. -/
def frag (s : Str) : Option Doc :=
  parseDoc (cs! "{\"@context\": \"https://w3id.org/ro/crate/1.2/context\", \"@graph\": [" ++ s ++
    cs! "]}")

/-- A Metadata Descriptor about `r`, as JSON text. -/
def descriptorFor (r : Str) : Str :=
  cs! "{\"@id\": \"ro-crate-metadata.json\", \"@type\": \"CreativeWork\", \"conformsTo\": {\"@id\": \"https://w3id.org/ro/crate/1.2\"}, \"about\": {\"@id\": \"" ++
    r ++ cs! "\"}}"

/-- A document made of a descriptor about `r` and the entities `s`. -/
def crateOf (r s : Str) : Option Doc := frag (descriptorFor r ++ cs! ", " ++ s)

/-- Remove commas that are followed (after whitespace) by `}` or `]`, outside strings. -/
def repairCommas : Bool → Str → Str
  | _, [] => []
  | false, '"' :: r => '"' :: repairCommas true r
  | false, ',' :: r =>
    match skipWs r with
    | '}' :: _ => repairCommas false r
    | ']' :: _ => repairCommas false r
    | _ => ',' :: repairCommas false r
  | false, c :: r => c :: repairCommas false r
  | true, '\\' :: c :: r => '\\' :: c :: repairCommas true r
  | true, '"' :: r => '"' :: repairCommas false r
  | true, c :: r => c :: repairCommas true r

/-- `repairCommas` changes nothing in valid JSON without trailing commas. -/
example : repairCommas false (cs! "{\"a\": [1, 2], \"b\": \",]\"}") =
    cs! "{\"a\": [1, 2], \"b\": \",]\"}" := by decide +kernel

/-- The `@id`s of a document's graph. -/
def idsOf (d : Option Doc) : Option (List Str) := d.map Doc.ids

/-! ## Introduction: the running example -/

/-- The running example is read; the Root Data Entity is `./` (by the algorithm and by the
two-lookup shortcut); its Data Entities are `./` and `data.csv`. -/
theorem intro_root :
    ((parseDoc introRunning).map fun d =>
      ((findRoot d).bind Entity.id?, (findRootShortcut d).bind Entity.id?,
        (dataEntities {} d).map Entity.idOr)) =
    some (some (cs! "./"), some (cs! "./"), [cs! "./", cs! "data.csv"]) := by decide +kernel

/-- The running example conforms (every MUST of the table), as an Attached package containing
`data.csv` ("a single file data.csv is placed with the RO-Crate Metadata Document in a
directory named crate1"). -/
theorem intro_conforms :
    ((parseDoc introRunning).map fun d =>
      conformsMust { mode := .attached [cs! "ro-crate-metadata.json", cs! "data.csv"] } d) =
    some true := by decide +kernel

/-- The descriptor "is conforming to (conformsTo) the RO-Crate specification version 1.2"; a
client reads the version from it. -/
theorem intro_version : ((parseDoc introRunning).bind crateVersion) = some (cs! "1.2") := by
  decide +kernel

/-- Observation 7: the running example references the licence `http://spdx.org/licenses/CC0-1.0`
without describing it ("Any referenced contextual entities SHOULD also be described"), and
writes `hasPart` as a one-element array ("single-element arrays ... SHOULD be unpacked"). -/
theorem intro_shoulds :
    ((parseDoc introRunning).map fun d => [referencedDescribed d, singleArraysUnpacked d]) =
    some [false, false] := by decide +kernel

/-- The `data.csv` snippet is printed with a trailing comma after the object. -/
theorem intro_snippet_not_json : (parseJson introDataCsv).isNone = true := by decide +kernel

/-! ## RO-Crate Structure -/

/-- The preview metadata of "RO-Crate Website" is three objects without separating commas
(not JSON, also not as a fragment), and its `endTime` "2022-10-019T17:01:07+10:00" is not an
ISO 8601 date (Observation 8). -/
theorem struct_preview :
    (frag structPreview).isNone = true ∧
    iso8601Date (cs! "2022-10-019T17:01:07+10:00") = false := by decide +kernel

/-- The website files of an Attached package are reserved: listing `ro-crate-preview.html` in
`hasPart` breaks the SHOULD NOT. -/
theorem preview_in_hasPart :
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"hasPart\": [{\"@id\": \"ro-crate-preview.html\"}]}")).map
      previewNotInHasPart) = some false := by decide +kernel

/-- A Detached package: data entities other than the root must be absolute; the file name
should carry a prefix. -/
theorem detached_rules :
    let env : Env := { mode := .detached (some (cs! "ro-crate-metadata.json")) }
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"hasPart\": [{\"@id\": \"a.csv\"}]}, {\"@id\": \"a.csv\", \"@type\": \"File\"}")).map
      fun d => [detachedWebOnly env d, detachedFilesAbsolute env d, detachedFileName env d,
        detachedRootAbsolute env d]) = some [false, false, false, false] ∧
    isDetachedMetadataFileName refFsSafe (cs! "my-crate-ro-crate-metadata.json") = true := by
  decide +kernel

/-! ## Root Data Entity -/

/-- The descriptor sketch contains a literal `...`, so it is not JSON. -/
theorem root_sketch_not_json : (parseJson rootDescriptorSketch).isNone = true := by
  decide +kernel

/-- The minimal example conforms as an Attached package, "follows the identifier
recommendations" (DOI, PropertyValue with value and url), and its root is `./`. -/
theorem root_minimal :
    ((parseDoc rootMinimal).map fun d =>
      [conformsMust { mode := .attached [cs! "ro-crate-metadata.json"] } d, rootDoi d,
       rootIdentifierValue d, rootIdentifierPropertyValue d, rootIdShould {} d,
       descriptorConformsTo d]) = some [true, true, true, true, true, true] := by
  decide +kernel

/-- Observation 9: the minimal example's `datePublished` is "2017", which is ISO 8601 (the MUST
holds) but not "at least the precision of a day" (the SHOULD fails). -/
theorem root_minimal_date :
    ((parseDoc rootMinimal).map fun d => [rootDatePublished d, rootDateDay d]) =
    some [true, false] := by decide +kernel

/-- The alternative with the DOI as `@id`: the root is found through `about`. -/
theorem root_doi_alternative :
    ((frag rootMinimalDoi).map fun d => (rootId d, rootIdShould {} d)) =
    some (some (cs! "https://doi.org/10.4225/59/59672c09f4a4b"), true) := by decide +kernel

/-- Finding the root ignores names: a crate whose descriptor is the legacy
`ro-crate-metadata.jsonld` uses `legacyroot` (algorithm steps 4, 5, 8, 9). -/
theorem root_legacy :
    rootId { context := .str roContextUri, graph :=
      [[(cs! "@id", .str (cs! "ro-crate-metadata.jsonld")),
        (cs! "about", .obj [(cs! "@id", .str (cs! "./"))])],
       [(cs! "@id", .str (cs! "./")), (cs! "@type", .str (cs! "Dataset"))]] } =
    some (cs! "./") := by decide +kernel

/-- Algorithm step 10: no descriptor, no root ("Fail with unknown root data entity"). -/
theorem root_unknown :
    findRoot ⟨.str roContextUri, [[(cs! "@id", .str (cs! "./")),
      (cs! "@type", .str (cs! "Dataset"))]], [], true⟩ = none := by
  decide +kernel

/-! ## Data Entities -/

/-- The "Example Attached RO-Crate Package" is not JSON as printed (a trailing comma after
`"name": "Michael Lake"`; Observation 10). -/
theorem data_attached_not_json : (parseJson dataAttached).isNone = true := by decide +kernel

/-- With the trailing comma removed, in its stated file layout: the files and folders are
present and linked from the root, but `author` is a string equal to the `@id` of the Person
entity (common principle 6, MUST, Observation 10) and the licence "CC-BY" is not linked. -/
theorem data_attached_repaired :
    let env : Env := { mode := .attached [cs! "ro-crate-metadata.json", cs! "cp7glop.ai",
      cs! "lots_of_little_files/", cs! "lots_of_little_files/file1",
      cs! "lots_of_little_files/file2"] }
    ((parseDoc (repairCommas false dataAttached)).map fun d =>
      [attachedFilesPresent env d, datasetIds env d, dataEntitiesLinked env d,
       refsUseIdForm d, rootLicenseLinked d]) = some [true, true, true, false, false] := by
  decide +kernel

/-- A data entity whose file is missing from the tree breaks "a file MUST be present". -/
theorem data_file_missing :
    let env : Env := { mode := .attached [cs! "ro-crate-metadata.json"] }
    ((parseDoc (repairCommas false dataAttached)).map fun d => attachedFilesPresent env d) =
    some false := by decide +kernel

/-- The `#ai-files` example (trailing comma after the `hasPart` array removed): a Dataset with
a `#` identifier "is not considered a Data Entity" but may be linked by `hasPart`. -/
theorem data_ai_files :
    (parseJson dataAiFiles).isNone = true ∧
    ((crateOf (cs! "./") (repairCommas false dataAiFiles)).map fun d =>
      (d.graph.map (isDataEntity {}), dataEntitiesLinked {} d)) =
    some ([false, true, false], true) := by decide +kernel

/-- The Web-based example: the external file is a Web-based Data Entity; files present in the
root are found; the example has no `sdDatePublished` (SHOULD), which the next example adds. -/
theorem data_web :
    let env : Env := { mode := .attached [cs! "ro-crate-metadata.json",
      cs! "survey-responses-2019.csv"] }
    ((parseDoc dataWeb).map fun d =>
      ((d.graph.filter (isWebDataEntity env)).map Entity.idOr,
        [attachedFilesPresent env d, dataEntitiesLinked env d, webSdDatePublished env d])) =
    some ([cs! "https://zenodo.org/record/3541888/files/ro-crate-1.0.0.pdf"],
      [true, true, false]) := by decide +kernel

/-- Observation 11: the Web-based example's root has no `name`, `description`, `datePublished`
or `license`, which "The Root Data Entity MUST have". -/
theorem data_web_root : ((parseDoc dataWeb).map rootRequiredProps) = some false := by
  decide +kernel

/-- Observation 12: the `sdDatePublished` value "2020-04-09T13:09:21+01:00Z" has both an offset
and `Z`, so it is not ISO 8601. -/
theorem data_sd_date :
    ((parseJson dataLocalPath).bind fun j => (j.get? (cs! "sdDatePublished")).bind Json.getStr?).map
      iso8601Date = some false := by decide +kernel

/-- The landing-page example: a local file with `contentUrl` and `subjectOf` a WebPage. -/
theorem data_landing :
    ((frag dataSurveyLanding).map fun d =>
      (d.graph.map (isDataEntity {}), webFileLinks {} d, referencedDescribed d)) =
    some ([true, false], true, true) := by decide +kernel

/-- The downloadable dataset and the root distribution: the generic profile on a DataDownload
is version-less. -/
theorem data_downloads :
    ((frag dataDownload).map fun d => referencedVersionless d) = some true ∧
    ((frag dataRootDistribution).map fun d => (d.byId (cs! "https://workflowhub.eu/workflows/775/ro_crate?version=1")).map
      fun e => e.refs (cs! "conformsTo")) = some (some [genericProfileUri]) := by decide +kernel

/-- PRONOM: the format entity has types WebPage and Standard. -/
theorem data_pronom : ((frag dataPronom).map pronomEntities) = some true := by decide +kernel

/-- A referenced crate with a persistent identifier: version-less generic profile (MUST); a
versioned one breaks it. -/
theorem data_ref_crate :
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\"}, " ++ dataRefCrate)).map
      fun d => ((referencedCrates d).map Entity.idOr, referencedVersionless d)) =
    some ([cs! "https://pid.example.com/another-crate/"], true) ∧
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\"}, {\"@id\": \"https://pid.example.com/b/\", \"@type\": \"Dataset\", \"conformsTo\": {\"@id\": \"https://w3id.org/ro/crate/1.2\"}}")).map
      referencedVersionless) = some false := by decide +kernel

/-- Referencing another metadata document: the referenced descriptor has no `conformsTo` and no
`about` (SHOULD NOT). Profiles of referenced crates. -/
theorem data_ref_doc :
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\"}, " ++ dataRefDoc)).map
      referencedDescriptorPlain) = some true ∧
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\"}, " ++ dataRefProfiles)).map
      fun d => (referencedCrates d).length) = some 1 := by decide +kernel

/-- An `arcp` identifier for a referenced crate needs `subjectOf` or `distribution`. -/
theorem data_ref_arcp :
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\"}, {\"@id\": \"arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/\", \"@type\": \"Dataset\", \"conformsTo\": {\"@id\": \"https://w3id.org/ro/crate\"}}")).map
      referencedArcp) = some false := by decide +kernel

/-! ## Contextual Entities -/

/-- Organizations as values: publisher and affiliation are Organizations. -/
theorem ctx_affiliation :
    ((frag ctxAffiliation).map fun d => [publisherOrganization d, affiliationOrganizations d]) =
    some [true, true] := by decide +kernel

/-- Contact information through the author. -/
theorem ctx_contact :
    ((crateOf (cs! "./") ctxContact).map rootContactPoint) = some true := by decide +kernel

/-- Publications: the citation targets are absolute URIs (MUST) and described (SHOULD). -/
theorem ctx_citations :
    ((frag ctxFigure).map fun d => [citationUrls {} d, citationsDescribed d]) =
    some [true, true] ∧
    ((frag ctxArticle).map fun d => citationUrls {} d) = some true := by decide +kernel

/-- A citation given as a string breaks the MUST. -/
theorem ctx_citation_string :
    ((frag (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"citation\": \"https://doi.org/10.1109/TCYB.2014.2386282\"}")).map
      fun d => citationUrls {} d) = some false := by decide +kernel

/-- Funding: funders are Organizations. -/
theorem ctx_funding : ((frag ctxFunding).map funderOrganizations) = some true := by
  decide +kernel

/-- Licensing of a data entity: a CreativeWork with a URL as `@id` and a description. -/
theorem ctx_license : ((frag ctxLicense).map fun d => dataLicenses {} d) = some true := by
  decide +kernel

/-- Metadata license: the descriptor's licence (CC0) applies to the metadata; without it the
root's licence would. -/
theorem ctx_metadata_license :
    ((frag ctxMetadataLicense).map fun d => (metadataLicense d).map Json.refId?) =
    some [some (cs! "https://creativecommons.org/publicdomain/zero/1.0/")] := by decide +kernel

/-- Places: the Place has a geo Geometry with `asWKT`. -/
theorem ctx_place :
    ((crateOf (cs! "./") ctxPlace).map fun d => [placesTyped d, geoGeometry d]) =
    some [true, true] := by decide +kernel

/-- Observation 13: the thumbnail example is not JSON as printed (trailing comma); repaired,
its thumbnail `files/383/thumbnail_...jpg` is not among the described files, which are all
under `files/384/`, so "The thumbnail MUST be included in the RO-Crate" fails. -/
theorem ctx_thumbnail :
    (parseJson ctxThumbnail).isNone = true ∧
    ((frag (repairCommas false ctxThumbnail)).map fun d => thumbnailsIncluded {} d) =
    some false := by decide +kernel

/-! ## The focus of an RO-Crate -/

/-- Observation 14: in the vocabulary crate, `mentions` lists the classes as strings, not as
`{"@id"}` references (common principle 6), so they are not linked from the root. -/
theorem focus_vocab :
    ((parseDoc focusVocab).map fun d => [refsUseIdForm d, contextualLinked {} d,
      termsDefined {} d]) = some [false, false, true] := by decide +kernel

/-- `mainEntity` with `mentions`: a single main entity; the test-suite terms (`TestSuite`,
`TestInstance`, `runsOn`, ...) are not in the RO-Crate context and the example declares no
extension (Observation 15). -/
theorem focus_tests :
    ((crateOf (cs! "./") focusTests).map fun d => [mainEntitySingleton d, termsDefined {} d]) =
    some [true, false] := by decide +kernel

/-! ## Provenance -/

/-- Software used to create files: action times are ISO 8601; the CreateAction has an
instrument and a result. -/
theorem prov_software : ((frag provSoftware).map actionTimes) = some true := by decide +kernel

/-- Observation 16: in "Recording changes", `#history-02` has `actionStatus` `{"@id":"
http://schema.org/CompletedActionStatus"}` with a leading space, so it is not one of the
ActionStatusType values; the UpdateActions act on the Dataset as a whole. -/
theorem prov_history :
    ((crateOf (cs! "https://doi.org/10.5281/zenodo.1009240")
      (cs! "{\"@id\": \"https://doi.org/10.5281/zenodo.1009240\", \"@type\": \"Dataset\"}, " ++
        provHistory)).map fun d => [actionTimes d, actionStatusOk d, updateActionsWhole d]) =
    some [true, false, true] := by decide +kernel

/-- A curation action without an object breaks the MUST. -/
theorem prov_curation_object :
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\"}, {\"@id\": \"#u\", \"@type\": \"UpdateAction\", \"name\": \"published\"}")).map
      fun d => curationObjects {} d) = some false := by decide +kernel

/-! ## Profiles -/

/-- Declaring conformance: the profile on the root has a contextual entity typed Profile. -/
theorem profiles_declared :
    let p0 := (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"conformsTo\": {\"@id\": \"https://w3id.org/ro/wfrun/process/0.4\"}}")
    let p1 := (cs! "{\"@id\": \"https://w3id.org/ro/wfrun/process/0.4\", \"@type\": [\"CreativeWork\", \"Profile\"], \"name\": \"Process Run crate profile\", \"version\": \"0.4.0\"}")
    ((crateOf (cs! "./") (p0 ++ cs! ", " ++ p1)).map fun d =>
      [profilesDescribed d, profileEntitiesTyped d, profileEntitiesRecommended {} d,
       profilesOnRoot d]) = some [true, true, true, true] ∧
    ((crateOf (cs! "./") p0).map profilesDescribed) = some false := by decide +kernel

/-- The Profile Crate example (trailing comma after `"about": ...` removed): the root declares
Profile, lists the description `index.html` in `hasPart`, and a ResourceDescriptor gives it the
specification role. -/
theorem profile_crate :
    let s := (cs! "{\"@id\": \"ro-crate-metadata.json\", \"@type\": \"CreativeWork\", \"conformsTo\": {\"@id\": \"https://w3id.org/ro/crate/1.2\"}, \"about\": {\"@id\": \"https://w3id.org/ro/wfrun/process/0.4\"}}, {\"@id\": \"https://w3id.org/ro/wfrun/process/0.4\", \"@type\": [\"Dataset\", \"Profile\"], \"name\": \"Process Run crate profile\", \"version\": \"0.4.0\", \"isProfileOf\": [{\"@id\": \"https://w3id.org/ro/crate/1.2\"}], \"hasPart\": [{ \"@id\": \"index.html\" }], \"hasResource\": [{ \"@id\": \"#hasSpecification\" }]}, {\"@id\": \"index.html\", \"@type\": \"File\", \"name\": \"Process Run crate profile description\", \"encodingFormat\": \"text/html\", \"about\": \"https://w3id.org/ro/wfrun/process/0.4\"}, {\"@id\": \"#hasSpecification\", \"@type\": \"ResourceDescriptor\", \"hasRole\": { \"@id\": \"http://www.w3.org/ns/dx/prof/role/specification\" }, \"hasArtifact\": {\"@id\": \"index.html\"}}")
    ((frag s).map fun d => let env : Env := { isProfileCrate := true }
      [profileCrateCore env d, profileCrateRecommended env d, artifactsHaveFormat d]) =
    some [true, true, true] := by decide +kernel

/-- The predefined roles printed as entities agree with the table `predefinedRoles`. -/
theorem profile_roles :
    ((frag profRoles).map fun d => d.graph.all fun e =>
      (lookupL e.idOr predefinedRoles).map (fun (n, _) => some n == e.str? (cs! "name")) ==
        some true) = some true := by decide +kernel

/-- The JSON-LD context entity meets its MUSTs and SHOULDs. -/
theorem profile_context :
    ((frag profContext).map fun d => [contextEntitiesOk {} d, contextEntitiesRecommended d]) =
    some [true, true] := by decide +kernel

/-- Observation 17: the "Multiple profiles" example is not JSON (a trailing comma in
`isProfileOf`, a missing comma in `hasResource`), even after removing trailing commas. -/
theorem profile_multiple_not_json :
    (parseJson profMultiple).isNone = true ∧ (frag (repairCommas false profMultiple)).isNone = true := by
  decide +kernel

/-- Archiving a Profile Crate: the snapshot is a DataDownload with the version-less generic
profile. -/
theorem profile_archive :
    ((frag profArchive).map fun d => (d.byId (cs! "process-profile-0.1.zip")).map
      fun e => e.refs (cs! "conformsTo")) = some (some [genericProfileUri]) := by decide +kernel

/-! ## Workflows and Scripts -/

/-- Observation 18: the Python runtime entity has `name` and `version` but no `url`, which "A
contextual entity representing a ComputerLanguage and/or SoftwareApplication MUST have". The
script itself is well-formed. -/
theorem wf_runtime :
    ((frag wfRuntime).map fun d => [scriptsOk {} d, languagesOk {} d]) = some [true, false] := by
  decide +kernel

/-- The diagram example is not JSON (a stray `,` line between objects). -/
theorem wf_diagram_not_json : (frag wfDiagram).isNone = true := by decide +kernel

/-- The complete workflow example complies with the Bioschemas MUSTs it illustrates: the
workflow has all eight properties, the FormalParameters are named, the workflow has the
required types, the language entity has name, url and version. -/
theorem wf_complete :
    ((parseDoc wfComplete).map fun d =>
      [bioschemasWorkflows d, formalParametersNamed d, workflowsOk {} d, languagesOk {} d,
       dataEntitiesLinked {} d]) = some [true, true, true, true, true] := by decide +kernel

/-- Observation 19: the complete workflow example is still not a conforming RO-Crate: its root
has only `@id`, `@type` and `hasPart` (no `name`, `description`, `datePublished`, `license`),
and its FormalParameter uses `format`, which is not a term of the RO-Crate context. -/
theorem wf_complete_root :
    ((parseDoc wfComplete).map fun d => [rootRequiredProps d, termsDefined {} d]) =
    some [false, false] := by decide +kernel

end Owl2Verify.SemWeb.Full.RoCrate
