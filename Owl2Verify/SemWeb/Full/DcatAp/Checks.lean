import Owl2Verify.SemWeb.Full.DcatAp.Examples
import Owl2Verify.SemWeb.Full.DcatAp.ShaclNew
import Owl2Verify.SemWeb.Full.DcatAp.ShaclSplit
/-!
  Owl2Verify.SemWeb.Full.DcatAp.Checks

  The document against its SHACL shapes (section "Validation of DCAT-AP": "Each constraint in
  this specification that could be converted into a SHACL expression has been included"), and
  facts about the shapes that matter when they are used:
  * the new-design shapes agree with every property row on cardinality, and on range as far as
    they express it (`shaclNew_cards_agree`, `shaclNew_ranges_agree`, `shaclNew_doc_links`);
  * `shapes.ttl` disagrees with the tables on two cardinalities and uses a deprecated URI
    (`shapesTtl_card_diffs`, `shapesTtl_paths`);
  * five property shapes of `shapes.ttl` use `sh:shape`, which is not a SHACL term
    (`shapesTtl_ignored`);
  * merging `shapes.ttl` with `shapes_recommended.ttl` narrows the temporal datatypes
    (`merge_narrows_temporal`);
  * the deprecation shapes never report anything (`deprecated_shapes_silent`);
  * the controlled-vocabulary shapes: checksum pattern against the SPDX namespace, the Data
    Service shape that targets Distribution, the theme taxonomy `sh:hasValue`, Geonames IRIs;
  * the shapes on the examples, and the earlier audit's finding on `xsd:decimal`.
-/

namespace Owl2Verify.SemWeb.Full.DcatAp

/-! ## Shapes for a class and property -/

/-- Property shapes attached (by `sh:property`) to the node shapes that target class `c`. -/
def propShapesFor (S : ShapesGraph) (c : IRI) : List Shape :=
  (S.filter (·.targetClass.contains c)).flatMap fun ns => ns.property.flatMap (lookup S)

/-- The property shapes for class `c` with predicate path `p`. -/
def shapesForIn (ps : List Shape) (p : IRI) : List Shape := ps.filter (·.path == some (.pred p))

/-- The cardinality the shapes impose: largest `sh:minCount` (0 if none), smallest
    `sh:maxCount` (unbounded if none). -/
def cardOf (ss : List Shape) : Card :=
  ⟨ss.foldl (fun m s => Nat.max m (s.minCount.getD 0)) 0,
   ss.foldl (fun m s => match m, s.maxCount with
     | none, k => k
     | some a, some b => some (Nat.min a b)
     | some a, none => some a) none⟩

/-- Rows whose cardinality differs from the shapes: (row, document, shapes). -/
def cardDiffs (S : ShapesGraph) : List (String × Card × Card) :=
  classEntries.flatMap fun e =>
    let ps := propShapesFor S e.iri
    (rowsOf e.anchor).filterMap fun r =>
      let c := cardOf (shapesForIn ps r.prop)
      if c == r.cardinality then none else some (r.rowId, r.cardinality, c)

/-- Rows that have no property shape at all. -/
def rowsWithoutShape (S : ShapesGraph) : List String :=
  classEntries.flatMap fun e =>
    let ps := propShapesFor S e.iri
    ((rowsOf e.anchor).filter fun r => (shapesForIn ps r.prop).isEmpty).map (·.rowId)

/-- Property-shape paths for a class that are not rows of the class entry. -/
def extraPaths (S : ShapesGraph) : List (IRI × Path) :=
  classEntries.flatMap fun e =>
    let rs := rowsOf e.anchor
    ((propShapesFor S e.iri).filterMap (·.path)).eraseDups.filterMap fun p =>
      match p with
      | .pred q => if rs.any (·.prop == q) then none else some (e.iri, p)
      | .inv _ => some (e.iri, p)

/-! ## New design (`dcat-ap-SHACL.ttl`) -/

/-- Every cardinality of every row is exactly the one of the new-design shapes. -/
theorem shaclNew_cards_agree : cardDiffs shaclNew = [] := by decide +kernel

/-- No row lacks a shape and no shape adds a path. -/
theorem shaclNew_complete : rowsWithoutShape shaclNew = [] ∧ extraPaths shaclNew = [] := by
  decide +kernel

/-- What the shapes express of a range: node kind, classes, datatypes. -/
def expectedRange : RangeKind → Option NodeKind × List IRI × List IRI
  | .literal => (some .literal, [], [])
  | .temporal => (some .literal, [], [])
  | .datatype d => (some .literal, [], [d])
  | .cls c => (some .blankNodeOrIRI, [c], [])

/-- The range constraints of the shapes for a row. -/
def rangeOf (ss : List Shape) : Option NodeKind × List IRI × List IRI :=
  ((ss.filterMap (·.nodeKind)).head?, ss.flatMap (·.class_), ss.flatMap (·.datatype))

/-- Ranges: literal ranges have `sh:nodeKind sh:Literal`; datatypes add `sh:datatype`; class
    ranges have `sh:nodeKind sh:BlankNodeOrIRI` and `sh:class` (an explicit-typing reading,
    including `rdfs:Resource` for the URL properties and `dcat:Resource` for primary topic);
    Temporal Literal has only `sh:nodeKind sh:Literal`: the four admitted XSD types are not
    checked (Observation 14). -/
theorem shaclNew_ranges_agree :
    (classEntries.flatMap fun e =>
      let ps := propShapesFor shaclNew e.iri
      (rowsOf e.anchor).filter fun r =>
        rangeOf (shapesForIn ps r.prop) != expectedRange (rangeKindOf r.range)).map (·.rowId) = [] := by
  decide +kernel

/-- Every property shape links (`rdfs:seeAlso`) to a row, and that row has the shape's path. -/
theorem shaclNew_doc_links :
    (shaclNew.filter (·.path.isSome)).all (fun s =>
      propRows.any fun r => r.rowId == s.doc && s.path == some (.pred r.prop)) = true := by
  decide +kernel

/-! ## Split design (`shapes.ttl` and the others) -/

/-- `shapes.ttl` against the tables: Catalogue Record application profile has `sh:maxCount 1`
    although the change list says "Lift the max cardinality for property application profile
    for Catalogue Record" (0..*), and Identifier notation lacks the minimum of its
    cardinality 1 (Observation 15). -/
theorem shapesTtl_card_diffs :
    cardDiffs shapesTtl =
      [("CatalogueRecord.applicationprofile", ⟨0, none⟩, ⟨0, some 1⟩),
       ("Identifier.notation", ⟨1, some 1⟩, ⟨0, some 1⟩)] := by decide +kernel

/-- `shapes.ttl` has no shape for three rows, among them Dataset has version, and instead a
    shape on the deprecated `dct:hasVersion`; its inverse-path shape on Dataset Series
    implements the usage note "at least one Dataset should refer to a Dataset Series using the
    property in series" (with `sh:minCount 1`, severity warning). -/
theorem shapesTtl_paths :
    rowsWithoutShape shapesTtl = ["Catalogue.temporalcoverage", "DataService.documentation",
      "Dataset.hasversion"] ∧
    extraPaths shapesTtl = [("dcat:Dataset", .pred "dct:hasVersion"),
      ("dcat:DatasetSeries", .inv "dcat:inSeries")] ∧
    ((propShapesFor shapesTtl "dcat:DatasetSeries").filter (·.path == some (.inv "dcat:inSeries"))).map
      (fun s => (s.minCount, s.severity)) = [(some 1, .warning)] := by decide +kernel

/-- `sh:shape` (not a SHACL term) appears on five property shapes of `shapes.ttl` where the other
    shapes use `sh:node` with the temporal-datatype shape: Catalogue Record modified, Dataset
    issued and modified, Period of time end and start date.  A SHACL processor ignores it, so no
    datatype is checked on these properties (Observation 16). -/
theorem shapesTtl_ignored :
    ((shapesTtl.filter (!·.ignored.isEmpty)).map fun s => (s.path, s.ignored)) =
      [(some (.pred "dct:modified"), ["sh:shape"]), (some (.pred "dct:issued"), ["sh:shape"]),
       (some (.pred "dct:modified"), ["sh:shape"]), (some (.pred "dcat:endDate"), ["sh:shape"]),
       (some (.pred "dcat:startDate"), ["sh:shape"])] := by decide +kernel

/-- Hence a Dataset modified date that is not a temporal literal passes `shapes.ttl`, while a
    malformed release date of a catalogue record (checked with `sh:node`) is reported. -/
example : (validate basicParams shapesTtl
      [ty "d" "dcat:Dataset", tl "d" "dct:title" (ls "t" "en"), tl "d" "dct:description" (ls "d" "en"),
       tl "d" "dct:modified" (ls "yesterday" "en")]) = [] ∧
    ((validate basicParams shapesTtl
      [ty "r" "dcat:CatalogRecord", tr "r" "foaf:primaryTopic" "d", ty "d" "dcat:Dataset",
       tl "d" "dct:title" (ls "t" "en"), tl "d" "dct:description" (ls "d" "en"),
       tl "r" "dct:modified" (lt "2024-01-01" "xsd:date"), tl "r" "dct:issued" (ls "yesterday" "en")]).map
      (·.component)) = ["sh:NodeConstraintComponent"] := by decide +kernel

/-- "Class membership constraints are not present in the first file. These are collected in the
    second file": `shapes.ttl` has four `sh:class` constraints, the members of the `sh:or` of
    `:DcatResource_Shape` (Observation 17). -/
theorem shapesTtl_class_constraints :
    (shapesTtl.filter (!·.class_.isEmpty)).map (·.class_) =
      [["dcat:Catalog"], ["dcat:Dataset"], ["dcat:DataService"], ["dcat:DatasetSeries"]] := by
  decide +kernel

/-- `:DateOrDateTimeDataType_Shape` is defined in `shapes.ttl` (date, dateTime, gYear,
    gYearMonth) and again, with the same IRI, in `shapes_recommended.ttl` (date, dateTime).
    Loaded together, a shapes graph has both `sh:or` lists, so an `xsd:gYear` release date of a
    catalogue record conforms to `shapes.ttl` alone but not to both files (Observation 18). -/
theorem merge_narrows_temporal :
    let g : Graph := [ty "r" "dcat:CatalogRecord", tr "r" "foaf:primaryTopic" "d", ty "d" "dcat:Dataset",
       tl "d" "dct:title" (ls "t" "en"), tl "d" "dct:description" (ls "d" "en"),
       tl "r" "dct:modified" (lt "2024-01-01" "xsd:date"), tl "r" "dct:issued" (lt "2020" "xsd:gYear")]
    (validate basicParams shapesTtl g).length = 0 ∧
    ((violations basicParams (shapesTtl ++ recommendedTtl) g).map (·.component)).contains
      "sh:NodeConstraintComponent" = true := by decide +kernel

/-- Section "Deprecated properties and classes": "To identify these deprecations, a SHACL shape
    is provided."  The property shapes of `deprecateduris.ttl` for the replaced URIs have only a
    path, a severity and a message: no constraint, so they never produce a result
    (Observation 19).  The data below uses all three deprecated URIs. -/
theorem deprecated_shapes_silent :
    validate basicParams deprecatedTtl
      [ty "d" "dcat:Dataset", tr "d" "dct:hasVersion" "e", tr "d" "dct:isVersionOf" "f",
       tl "d" "owl:versionInfo" (lt "1.0" "xsd:string"), tr "d" "dcat:isVersionOf" "f"] = [] ∧
    (deprecatedUses
      [ty "d" "dcat:Dataset", tr "d" "dct:hasVersion" "e", tr "d" "dct:isVersionOf" "f",
       tl "d" "owl:versionInfo" (lt "1.0" "xsd:string")]).length = 3 := by decide +kernel

/-- The general reason: a property shape without constraint parameters has no results
    (`noConstraint_noResults`); here the three shapes of `:DatasetDeprecation_Shape`. -/
theorem deprecated_shapes_have_no_constraints :
    ((lookup deprecatedTtl (shapeId ":DatasetDeprecation_Shape")).flatMap (·.property)).all (fun i =>
      (lookup deprecatedTtl i).all fun s => s.minCount.isNone && s.maxCount.isNone &&
        s.nodeKind.isNone && s.datatype.isEmpty && s.class_.isEmpty && s.node.isEmpty &&
        s.or_.isEmpty && s.pattern.isEmpty && s.hasValue.isEmpty && s.property.isEmpty) = true := by
  decide +kernel

/-- Checksum algorithm: the controlled-vocabulary shape requires the pattern
    `^https://spdx.org/rdf/terms`, but the `spdx` prefix of the document is
    `http://spdx.org/rdf/terms#`, so a typed algorithm in the SPDX namespace is reported
    (Observation 20; the algorithm IRI is a constructed input). -/
theorem checksum_pattern_rejects_spdx :
    ((validate basicParams mdrTtl
      [ty "c" "spdx:Checksum", tr "c" "spdx:algorithm" "spdx:checksumAlgorithm_sha1",
       ty "spdx:checksumAlgorithm_sha1" "spdx:ChecksumAlgorithm"]).map (·.component)) =
      ["sh:NodeConstraintComponent"] ∧
    expand "spdx:checksumAlgorithm_sha1" = "http://spdx.org/rdf/terms#checksumAlgorithm_sha1" := by
  decide +kernel

/-- `:DataService_ShapeCV` (access rights of a Data Service, "Access Rights Named Authority List")
    targets `dcat:Distribution`: a Data Service with an access-rights value outside the NAL is
    not reported, a Distribution with one is (Observation 21). -/
theorem dataService_shape_targets_distribution :
    ((lookup mdrTtl (shapeId ":DataService_ShapeCV")).map (·.targetClass)) = [["dcat:Distribution"]] ∧
    validate basicParams mdrTtl [ty "s" "dcat:DataService", tr "s" "dct:accessRights" "ex:open"] = [] ∧
    ((validate basicParams mdrTtl [ty "x" "dcat:Distribution", tr "x" "dct:accessRights" "ex:open"]).map
      (·.path)) = [some (.pred "dct:accessRights")] := by decide +kernel

/-- Catalogue themes: the shape uses `sh:hasValue` on `dcat:themeTaxonomy` without `sh:minCount`;
    `sh:hasValue` also reports an empty value set, so a catalogue without the (recommended)
    property gets a warning; the document's reading (`themeTaxonomyIssues`) does not report it
    (Observation 7). -/
theorem theme_taxonomy_hasValue :
    ((validate basicParams mdrTtl [ty "c" "dcat:Catalog"]).map (fun r => (r.component, r.severity))) =
      [("sh:HasValueConstraintComponent", .warning)] ∧
    themeTaxonomyIssues [ty "c" "dcat:Catalog"] = [] := by decide +kernel

/-- Geonames: the shape accepts only IRIs starting with `https://sws.geonames.org`; the table
    links `http://sws.geonames.org/`, and Example 13 uses `https://www.geonames.org/390903`
    for the live dataset, which gets a warning (Observation 12). -/
theorem geonames_warning_ex13 :
    ((validate basicParams mdrTtl ex13).map (fun r => (r.focus, r.value, r.severity))) =
      [(.iri "example-ds:BeePopulationLive", some (.iri "https://www.geonames.org/390903"), .warning),
       (.iri "example-ds:BeePopulation2000", some (.iri "https://www.geonames.org/390903"), .warning)] := by
  decide +kernel

/-- Distribution status: `deprecateduris.ttl` defines `:Distribution_ShapeCV` again (same IRI as
    in the mdr file) with a warning unless the status is in the old ADMS status scheme
    `http://purl.org/adms/status/1.0`.  A status from the EU Distribution Status NAL, which the
    table requires ("Replaced mandatory Distribution status controlled vocabulary"), passes the
    mdr file alone but gets a warning once the deprecation file is loaded (Observation 23). -/
theorem status_new_codelist_warned :
    let g : Graph := [ty "x" "dcat:Distribution", tr "x" "adms:status" "v",
      tr "v" "skos:inScheme" (nalBase ++ "distribution-status"),
      ty (nalBase ++ "distribution-status") "skos:ConceptScheme"]
    validate basicParams mdrTtl g = [] ∧
    ((validate basicParams (mdrTtl ++ deprecatedTtl) g).map (fun r => (r.path, r.severity))) =
      [(some (.pred "adms:status"), .warning)] := by decide +kernel

/-- Dataset theme: the shape's description says "at least one concept of
    <http://publications.europa.eu/resource/authority/data-theme> should be present", but
    `sh:node` applies to every value: a dataset with one data-theme concept and one other
    concept gets a warning for the other (Observation 24). -/
theorem theme_every_value :
    ((validate basicParams mdrTtl
      [ty "d" "dcat:Dataset", tr "d" "dcat:theme" "t1", tr "t1" "skos:inScheme" (nalBase ++ "data-theme"),
       tr "d" "dcat:theme" "t2", tr "t2" "skos:inScheme" "ex:other"]).map (fun r => (r.value, r.severity))) =
      [(some (.iri "t2"), .warning)] := by decide +kernel

/-- `imports.ttl` imports the DCAT 2 vocabulary file (Observation 22). -/
theorem imports_dcat2 :
    importsTtlImports.contains "https://www.w3.org/ns/dcat2.ttl" = true ∧
    importsTtlImports.contains "https://www.w3.org/ns/dcat3.ttl" = false ∧
    importsTtlImports.contains "https://www.w3.org/ns/dcat.ttl" = false := by decide +kernel

/-- `shapes_recommended.ttl` implements the empty-catalogue check of the usage notes ("this
    property should be combined with the property service") as an `sh:or` warning. -/
example : ((validate basicParams recommendedTtl [ty "c" "dcat:Catalog"]).filter
      (·.component == "sh:OrConstraintComponent")).map (·.severity) = [.warning] ∧
    emptyCatalogues [ty "c" "dcat:Catalog"] = [.iri "c"] := by decide +kernel

/-! ## The new-design shapes on the examples -/

/-- Example 1 against the new design: the only violation is the class of the publisher
    (`foaf:Agent`), which the example does not type. -/
theorem shaclNew_ex01 :
    (validate basicParams shaclNew ex01).map (fun r => (r.path, r.component)) =
      [(some (.pred "dct:publisher"), "sh:ClassConstraintComponent")] := by decide +kernel

/-- Example 12 against the new design: the endpoint URL is not typed `rdfs:Resource`, the place
    not `dct:Location`, the series (not in this example) not `dcat:DatasetSeries`; and the
    dataset lacks its description (Observation 5). -/
theorem shaclNew_ex12 :
    ((validate basicParams shaclNew ex12).map (fun r => (r.focus, r.path, r.component))) =
      [(.iri "example-api:EA-API-Platform", some (.pred "dcat:endpointURL"), "sh:ClassConstraintComponent"),
       (.iri "example-ds:BeePopulationLive", some (.pred "dct:spatial"), "sh:ClassConstraintComponent"),
       (.iri "example-ds:BeePopulationLive", some (.pred "dcat:inSeries"), "sh:ClassConstraintComponent"),
       (.iri "example-ds:BeePopulationLive", some (.pred "dct:description"), "sh:MinCountConstraintComponent")] := by
  decide +kernel

/-! ## Earlier audit (NVOCB-28): `xsd:double` spatial resolution -/

/-- DCAT 3 accepts `xsd:double` for `dcat:spatialResolutionInMeters` in 6.8.13, but DCAT-AP's
    row and shapes say `xsd:decimal`: a JSON-LD plain number (`xsd:double`) is a violation. -/
theorem spatialResolution_double :
    let g := fun dt => [ty "d" "dcat:Dataset", tl "d" "dct:title" (ls "t" "en"),
      tl "d" "dct:description" (ls "d" "en"), tl "d" "dcat:spatialResolutionInMeters" (lt "10.5" dt)]
    ((validate basicParams shaclNew (g "xsd:double")).map (·.component)) = ["sh:DatatypeConstraintComponent"] ∧
    validate basicParams shaclNew (g "xsd:decimal") = [] ∧
    ((rowsOf "Dataset").find? (·.prop == "dcat:spatialResolutionInMeters")).map (·.range) =
      some "xsd:decimal" := by decide +kernel

end Owl2Verify.SemWeb.Full.DcatAp
