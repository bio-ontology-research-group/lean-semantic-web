import Owl2Verify.SemWeb.Full.OrgDcat.Dcat
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExData

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples
  The worked examples of "Data Catalog Vocabulary (DCAT) - Version 3" (sections 5, 6, 9, 10,
  11, 12, 15, appendix C), validated against `dcatFile` (and the document's own statements).
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

/-! ## Examples -/

private def L (s p lex dt : String) : Triple := ⟨.iri s, p, lt lex dt⟩
private def S (s p lex lang : String) : Triple := ⟨.iri s, p, ls lex lang⟩

/-- §5.3, Examples 1-4 (catalog, publisher, dataset, distribution), assembled in one graph. -/
def exBasic : Graph :=
  [ty "ex:catalog" "dcat:Catalog",
   S "ex:catalog" "dcterms:title" "Imaginary Catalog" "en",
   S "ex:catalog" "dcterms:title" "Catálogo imaginario" "es",
   tr "ex:catalog" "foaf:homepage" "http://dcat.example.org/catalog",
   tr "ex:catalog" "dcterms:publisher" "ex:transparency-office",
   tr "ex:catalog" "dcterms:language" "lang:en",
   tr "ex:catalog" "dcat:dataset" "ex:dataset-001",
   ty "ex:transparency-office" "foaf:Organization",
   ty "ex:dataset-001" "dcat:Dataset",
   S "ex:dataset-001" "dcterms:title" "Imaginary dataset" "en",
   S "ex:dataset-001" "dcat:keyword" "transparency" "en",
   tr "ex:dataset-001" "dcterms:creator" "ex:finance-employee-001",
   L "ex:dataset-001" "dcterms:issued" "2011-12-05" "xsd:date",
   L "ex:dataset-001" "dcterms:modified" "2011-12-15" "xsd:date",
   tr "ex:dataset-001" "dcat:contactPoint" "http://dcat.example.org/transparency-office/contact",
   ⟨.iri "ex:dataset-001", "dcterms:temporal", .bnode "t"⟩, ⟨.bnode "t", rdfType, .iri "dcterms:PeriodOfTime"⟩,
   ⟨.bnode "t", "dcat:startDate", lt "2011-07-01" "xsd:date"⟩,
   ⟨.bnode "t", "dcat:endDate", lt "2011-09-30" "xsd:date"⟩,
   L "ex:dataset-001" "dcat:temporalResolution" "P1D" "xsd:duration",
   tr "ex:dataset-001" "dcterms:spatial" "http://sws.geonames.org/6695072/",
   L "ex:dataset-001" "dcat:spatialResolutionInMeters" "30.0" "xsd:decimal",
   tr "ex:dataset-001" "dcterms:publisher" "ex:finance-ministry",
   tr "ex:dataset-001" "dcterms:language" "lang:en",
   tr "ex:dataset-001" "dcterms:accrualPeriodicity" "sdmx:freq-W",
   tr "ex:dataset-001" "dcat:distribution" "ex:dataset-001-csv",
   ty "ex:dataset-001-csv" "dcat:Distribution",
   tr "ex:dataset-001-csv" "dcat:downloadURL" "http://dcat.example.org/files/001.csv",
   S "ex:dataset-001-csv" "dcterms:title" "CSV distribution of imaginary dataset 001" "en",
   tr "ex:dataset-001-csv" "dcat:mediaType" "http://www.iana.org/assignments/media-types/text/csv",
   L "ex:dataset-001-csv" "dcat:byteSize" "5120" "xsd:nonNegativeInteger"]

/-- The examples' IRI-valued properties use externally typed resources; with implicit typing
    allowed for external classes, Examples 1-4 satisfy every generic check against the file plus
    the document's convenience statements. -/
theorem exBasic_clean : checkAll dcatDatatypes dcatCheckOnt exBasic = [] := by decide +kernel

/-- ... and entail the expected consequences (catalog is a dataset and a resource, the dataset is
    part of the catalog, listed in it, and relates to its distribution). -/
theorem exBasic_entails :
    (closureS dcatFile exBasic).contains (ty "ex:catalog" "dcat:Resource") = true
    ∧ (closureS dcatFile exBasic).contains (tr "ex:catalog" "dcterms:hasPart" "ex:dataset-001") = true
    ∧ (closureS dcatFile exBasic).contains (tr "ex:catalog" "dcat:resource" "ex:dataset-001") = true
    ∧ (closureS dcatFile exBasic).contains (tr "ex:dataset-001" "dcat:inCatalog" "ex:catalog") = true
    ∧ (closureS dcatFile exBasic).contains (tr "ex:dataset-001" "dcterms:relation" "ex:dataset-001-csv") = true
    ∧ (closureS dcatFile exBasic).contains (tr "ex:dataset-001-csv" "dcat:isDistributionOf" "ex:dataset-001") = true
    ∧ (closureS dcatFile exBasic).contains (tr "ex:dataset-001-csv" "dcterms:format"
        "http://www.iana.org/assignments/media-types/text/csv") = true := by
  decide +kernel

/-- §4/§7 on Examples 1-4: no inverse is used, no landing page, no cycle. -/
theorem exBasic_dcatChecks : dcatChecks [] exBasic = [] := by decide +kernel

/-- Example 4 with a byte size that is not a non-negative integer is not in the value space of the
    literal range (`rdfs:Literal`) -- the range of `dcat:byteSize` is `rdfs:Literal`, so a
    string literal is accepted ("alternative literals such as '1.5 MB' are sometimes used"). -/
theorem byteSize_accepts_strings :
    (checkDomainRange dcatDatatypes dcatCheckOnt
      [ty "d" "dcat:Distribution", L "d" "dcat:byteSize" "1.5 MB" "xsd:string"]).isEmpty = true := by
  decide +kernel

/-- §5.4 Examples 5-6 (themes). -/
def exThemes : Graph :=
  [ty "ex:catalog" "dcat:Catalog", tr "ex:catalog" "dcat:themeTaxonomy" "ex:themes",
   ty "ex:themes" "skos:ConceptScheme", tr "ex:dataset-001" "dcat:theme" "ex:accountability",
   ty "ex:dataset-001" "dcat:Dataset", ty "ex:accountability" "skos:Concept",
   tr "ex:accountability" "skos:inScheme" "ex:themes"]

theorem exThemes_ok :
    checkAll dcatDatatypes dcatCheckOnt exThemes = []
    ∧ (closureS dcatFile exThemes).contains (tr "ex:dataset-001" "dcterms:subject" "ex:accountability") = true := by
  decide +kernel

/-- §5.6 Example 9: a catalog record with its primary topic. -/
def exRecord : Graph :=
  [ty "ex:catalog" "dcat:Catalog", tr "ex:catalog" "dcat:record" "ex:record-001",
   ty "ex:record-001" "dcat:CatalogRecord", tr "ex:record-001" "foaf:primaryTopic" "ex:dataset-001",
   ty "ex:dataset-001" "dcat:Dataset", L "ex:record-001" "dcterms:issued" "2011-12-11" "xsd:date"]

theorem exRecord_ok :
    checkAll dcatDatatypes dcatCheckOnt exRecord = [] := by decide +kernel

/-- §6.5.5 vs the file: "each catalog record can have at most one primary topic" (document:
    functional) while the file states `owl:cardinality 1` (exactly one).  A record without
    primary topic violates the file but not the document's statement; two topics violate both. -/
theorem record_primaryTopic_document_vs_file :
    (recordViolations [ty "r" "dcat:CatalogRecord"]).isEmpty = false
    ∧ (checkFunctional dcatDocExternal [ty "r" "dcat:CatalogRecord"]).isEmpty = true
    ∧ (checkFunctional dcatDocExternal
        [ty "r" "dcat:CatalogRecord", tr "r" "foaf:primaryTopic" "a", tr "r" "foaf:primaryTopic" "b"]).isEmpty = false
    ∧ (recordViolations
        [ty "r" "dcat:CatalogRecord", tr "r" "foaf:primaryTopic" "a", tr "r" "foaf:primaryTopic" "b",
         ty "a" "dcat:Dataset", ty "b" "dcat:Dataset"]).isEmpty = false := by
  decide +kernel

/-- §5.7 Example 10 (landing page duplicated as access URL) satisfies the usage note; §5.8
    Example 11 (download URL known) is exempt; a landing page without any distribution does not
    satisfy it. -/
def exLanding : Graph :=
  [ty "ex:dataset-002" "dcat:Dataset", tr "ex:dataset-002" "dcat:landingPage" "page2",
   tr "ex:dataset-002" "dcat:distribution" "ex:dataset-002-csv", ty "ex:dataset-002-csv" "dcat:Distribution",
   tr "ex:dataset-002-csv" "dcat:accessURL" "page2",
   tr "ex:dataset-002-csv" "dcat:mediaType" "http://www.iana.org/assignments/media-types/text/csv",
   ty "ex:dataset-003" "dcat:Dataset", tr "ex:dataset-003" "dcat:landingPage" "page3",
   tr "ex:dataset-003" "dcat:distribution" "ex:dataset-003-csv", ty "ex:dataset-003-csv" "dcat:Distribution",
   tr "ex:dataset-003-csv" "dcat:downloadURL" "http://dcat.example.org/dataset-003.csv",
   tr "ex:dataset-003-csv" "dcat:mediaType" "http://www.iana.org/assignments/media-types/text/csv"]

theorem exLanding_ok :
    landingPageViolations exLanding = []
    ∧ checkAll dcatDatatypes dcatCheckOnt exLanding = []
    ∧ (landingPageViolations
        [ty "d" "dcat:Dataset", tr "d" "dcat:landingPage" "p"]).isEmpty = false := by
  decide +kernel

/-- §5.9 Example 12: services; the access URL equals the endpoint URL of the access service.
    Removing the explicit `dcat:accessURL` the chain axiom derives it (§6.8.9). -/
def exService : Graph :=
  [ty "ex:dataset-004" "dcat:Dataset", tr "ex:dataset-004" "dcat:distribution" "ex:dataset-004-csv",
   ty "ex:dataset-004-csv" "dcat:Distribution", tr "ex:dataset-004-csv" "dcat:accessService" "ex:table-service-005",
   tr "ex:dataset-004-csv" "dcat:mediaType" "http://www.iana.org/assignments/media-types/text/csv",
   ty "ex:table-service-005" "dcat:DataService",
   tr "ex:table-service-005" "dcterms:conformsTo" "http://dcat.example.org/apidef/table/v2.2",
   tr "ex:table-service-005" "dcat:endpointDescription" "http://dcat.example.org/api/table-005/capability",
   tr "ex:table-service-005" "dcat:endpointURL" "http://dcat.example.org/api/table-005",
   tr "ex:table-service-005" "dcat:servesDataset" "ex:dataset-004"]

theorem exService_chain :
    (closureS dcatFile exService).contains
      (tr "ex:dataset-004-csv" "dcat:accessURL" "http://dcat.example.org/api/table-005") = true
    ∧ (closureS dcatFile exService).contains (ty "ex:table-service-005" "dcat:Resource") = true
    ∧ (closureS dcatFile exService).contains (ty "ex:table-service-005" "dctype:Service") = true
    ∧ checkAll dcatDatatypes dcatCheckOnt exService = [] := by
  decide +kernel

/-- Appendix C.4, Example 61 (a dataset `ga-courts:jc` and the three data services
    `ga-courts:jc-esri`, `-wfs`, `-wms`), re-transcribed from the saved text of the document
    (`dcatEx61`, 43 triples).  CORRECTION (completion pass, after the independent review
    NVOCB-27): the first transcription gave the *dataset* the properties `dcat:endpointURL` and
    `dcat:servesDataset`; in the document these belong to the three services, and the dataset only
    has a `dcterms:Location` with `dcat:bbox` (see `exCourts_dataset_properties`). -/
def exCourts : Graph := dcatEx61

/-- The re-transcribed Example 61 is clean against the ontology file: no domain, range or
    restriction check reports anything.  This replaces the former theorem `exCourts_violates`
    (removed: it claimed that the example violates the domains of the file, which came from the
    mis-transcription). -/
theorem exCourts_clean : checkAll dcatDatatypes dcatFile exCourts = [] := by decide +kernel

/-- In Example 61 the properties `dcat:endpointURL` and `dcat:servesDataset` are used on the three
    services only, never on the dataset `ga-courts:jc`. -/
theorem exCourts_dataset_properties :
    (exCourts.filter (fun t => t.s == .iri "ga-courts:jc" &&
        (t.p == "dcat:endpointURL" || t.p == "dcat:servesDataset"))).isEmpty = true
    ∧ (exCourts.filter (fun t => t.p == "dcat:servesDataset")).map (·.s)
        = [.iri "ga-courts:jc-esri", .iri "ga-courts:jc-wfs", .iri "ga-courts:jc-wms"] := by
  decide +kernel

/-- §9 Example 19: the distribution is a blank node (the example itself, against the §5.2
    recommendation to use global identifiers). -/
def exRights : Graph :=
  [ty "ex:ds7890" "dcat:Dataset", tr "ex:ds7890" "dcterms:accessRights" "eu:PUBLIC",
   ⟨.iri "ex:ds7890", "dcterms:rights", .bnode "r"⟩, ⟨.bnode "r", rdfType, .iri "dcterms:RightsStatement"⟩,
   ⟨.bnode "r", "rdfs:label", ls "(c) 2021 ACME Inc." "en"⟩,
   ⟨.iri "ex:ds7890", "dcat:distribution", .bnode "d"⟩, ⟨.bnode "d", rdfType, .iri "dcat:Distribution"⟩,
   ⟨.bnode "d", "dcterms:license", .iri "https://creativecommons.org/licenses/by/4.0/"⟩]

theorem exRights_blank_nodes :
    (blankNodeWarnings exRights).any (fun v => v.subject == .bnode "d") = true
    ∧ checkAll dcatDatatypes dcatCheckOnt exRights = [] := by
  decide +kernel

/-- §10.1 Examples 23 and 27: closed and open temporal intervals. -/
def exTemporal : Graph :=
  [ty "ex:ds257" "dcat:Dataset", ⟨.iri "ex:ds257", "dcterms:temporal", .bnode "p"⟩,
   ⟨.bnode "p", rdfType, .iri "dcterms:PeriodOfTime"⟩,
   ⟨.bnode "p", "dcat:startDate", lt "2016-03-04" "xsd:date"⟩, ⟨.bnode "p", "dcat:endDate", lt "2018-08-05" "xsd:date"⟩,
   ty "ex:ds127" "dcat:Dataset", ⟨.iri "ex:ds127", "dcterms:temporal", .bnode "q"⟩,
   ⟨.bnode "q", rdfType, .iri "dcterms:PeriodOfTime"⟩, ⟨.bnode "q", "dcat:startDate", lt "2016-03-04" "xsd:date"⟩]

theorem exTemporal_ok :
    checkAll dcatDatatypes dcatCheckOnt exTemporal = [] ∧ periodViolations exTemporal = [] := by
  decide +kernel

/-- A start date that is not one of the four permitted ISO datatypes is a range violation. -/
theorem startDate_wrong_datatype :
    (checkDomainRange dcatDatatypes dcatCheckOnt
      [ty "p" "dcterms:PeriodOfTime", L "p" "dcat:startDate" "2016" "xsd:string"]).isEmpty = false := by
  decide +kernel

/-- §10.1 Examples 21-22: accrual periodicity and temporal resolution. -/
theorem exTemporalResolution :
    checkAll dcatDatatypes dcatCheckOnt
      [ty "ex:ds913" "dcat:Dataset", tr "ex:ds913" "dcterms:accrualPeriodicity" "freq:daily",
       L "ex:ds913" "dcat:temporalResolution" "PT15M" "xsd:duration"] = []
    ∧ (checkDomainRange dcatDatatypes dcatCheckOnt
      [ty "ex:ds913" "dcat:Dataset", L "ex:ds913" "dcat:temporalResolution" "15 min" "xsd:string"]).isEmpty = false := by
  decide +kernel

/-- §11.1.1 Example 33 (version chain and hierarchy of the MyCity bus stops). -/
def exVersions : Graph :=
  [ty "stops" "dcat:Dataset", tr "stops" "dcat:hasVersion" "s0101", tr "stops" "dcat:hasVersion" "s0505",
   tr "stops" "dcat:hasVersion" "s1207", tr "stops" "dcat:hasCurrentVersion" "s1207",
   ty "s0101" "dcat:Dataset", tr "s0101" "dcat:isVersionOf" "stops",
   ty "s0505" "dcat:Dataset", tr "s0505" "dcat:previousVersion" "s0101", tr "s0505" "dcat:isVersionOf" "stops",
   ty "s1207" "dcat:Dataset", tr "s1207" "dcat:previousVersion" "s0505", tr "s1207" "dcat:isVersionOf" "stops"]

theorem exVersions_ok :
    dcatChecks [] exVersions = [] ∧ checkAll dcatDatatypes dcatCheckOnt exVersions = []
    ∧ (closureS dcatFile exVersions).contains (tr "s1207" "prov:wasRevisionOf" "s0505") = true
    ∧ (closureS dcatFile exVersions).contains (tr "s0505" "dcat:nextVersion" "s1207") = true
    ∧ (closureS dcatFile exVersions).contains (tr "stops" "dcterms:hasVersion" "s1207") = true
    ∧ (closureS dcatFile exVersions).contains (tr "stops" "prov:generalizationOf" "s0101") = true
    ∧ (closureS dcatFile exVersions).contains (tr "stops" "pav:hasCurrentVersion" "s1207") = true := by
  decide +kernel

/-- A cyclic `dcat:previousVersion` chain is reported; an inverse used without its forward
    statement (§7) is reported. -/
theorem exVersions_negative :
    (versionChainCycles [tr "a" "dcat:previousVersion" "b", tr "b" "dcat:previousVersion" "a"]).isEmpty = false
    ∧ (inverseReplacementViolations [tr "a" "dcat:isVersionOf" "b"]).isEmpty = false
    ∧ (inverseReplacementViolations [tr "b" "dcat:hasVersion" "a", tr "a" "dcat:isVersionOf" "b"]).isEmpty = true := by
  decide +kernel

/-- §11.1.2 Example 34: replaced versions; `dcterms:replaces` is a sub-property of
    `dcterms:relation` (§6.4.27). -/
theorem exReplaces :
    (closureS dcatCheckOnt [tr "s0505" "dcterms:replaces" "s0101"]).contains
      (tr "s0505" "dcterms:relation" "s0101") = true
    ∧ (inverseReplacementViolations [tr "s0505" "dcterms:replaces" "s0101"]).isEmpty = true := by
  decide +kernel

/-- §12.1 Examples 37-38: the yearly budget series, linked with `dcat:first/last/prev/next`. -/
def exSeries : Graph :=
  [ty "ex:EUCatalogue" "dcat:Catalog", tr "ex:EUCatalogue" "dcat:dataset" "ex:budget",
   ty "ex:budget" "dcat:DatasetSeries", tr "ex:budget" "dcat:first" "b2018", tr "ex:budget" "dcat:last" "b2020",
   ty "b2018" "dcat:Dataset", tr "b2018" "dcat:inSeries" "ex:budget",
   L "b2018" "dcterms:issued" "2019-01-01" "xsd:date", tr "b2018" "dcat:next" "b2019",
   ty "b2019" "dcat:Dataset", tr "b2019" "dcat:inSeries" "ex:budget",
   L "b2019" "dcterms:issued" "2020-01-01" "xsd:date", tr "b2019" "dcat:prev" "b2018",
   tr "b2019" "dcat:next" "b2020",
   ty "b2020" "dcat:Dataset", tr "b2020" "dcat:inSeries" "ex:budget",
   L "b2020" "dcterms:issued" "2021-01-01" "xsd:date", tr "b2020" "dcat:prev" "b2019"]

theorem exSeries_ok :
    dcatChecks [] exSeries = [] ∧ checkAll dcatDatatypes dcatCheckOnt exSeries = []
    ∧ (closureS dcatFile exSeries).contains (tr "b2018" "dcterms:isPartOf" "ex:budget") = true
    ∧ (closureS dcatFile exSeries).contains (tr "ex:budget" "dcat:seriesMember" "b2019") = true
    ∧ (closureS dcatFile exSeries).contains (tr "b2019" "xhv:prev" "b2018") = true
    ∧ (closureS dcatFile exSeries).contains (tr "b2018" "dcat:prev" "b2019") = false := by
  decide +kernel

/-- Example 37 lists in the catalog only the series, not its member datasets: the
    "SHOULD be included in a catalog" of §6.4 flags the members (Observation). -/
theorem exSeries_members_not_in_catalog :
    (notInCatalog exSeries).any (fun v => v.subject == .iri "b2018") = true
    ∧ (notInCatalog exSeries).any (fun v => v.subject == .iri "ex:budget") = false := by
  decide +kernel

/-- Series metadata (§12.2, Example 40): issued = earliest child issued; modified = latest
    child issued/modified; a wrong series date is reported. -/
def exSeriesDates : Graph :=
  exSeries ++ [L "ex:budget" "dcterms:issued" "2019-01-01" "xsd:date",
               L "ex:budget" "dcterms:modified" "2021-01-01" "xsd:date"]

theorem exSeriesDates_ok :
    seriesDateViolations exSeriesDates = []
    ∧ (seriesDateViolations (exSeries ++ [L "ex:budget" "dcterms:issued" "2020-01-01" "xsd:date"])).isEmpty = false
    ∧ (seriesDateViolations (exSeries ++ [L "ex:budget" "dcterms:modified" "2020-01-01" "xsd:date"])).isEmpty = false := by
  decide +kernel

/-- A dataset series that is a member of another series is allowed (§12.1 "a dataset series can
    be hierarchical"), but `dcat:inSeries` must point at a series (document, §6.6.3: range
    `dcat:DatasetSeries`; absent from the file). -/
theorem inSeries_range_document_only :
    (checkDomainRange dcatDatatypes dcatFile
        [ty "a" "dcat:Dataset", ty "b" "dcat:Dataset", tr "a" "dcat:inSeries" "b"]).isEmpty = true
    ∧ (checkDomainRange dcatDatatypes dcatCheckOnt
        [ty "a" "dcat:Dataset", ty "b" "dcat:Dataset", tr "a" "dcat:inSeries" "b"]).isEmpty = false
    ∧ (checkDomainRange dcatDatatypes dcatCheckOnt
        [ty "a" "dcat:DatasetSeries", ty "b" "dcat:DatasetSeries", tr "a" "dcat:inSeries" "b"]).isEmpty = true := by
  decide +kernel

/-- §15.1 Example 53 (qualified attribution) and §15.2 Example 54 (qualified relation): the
    document says use of `prov:qualifiedAttribution` entails membership in `prov:Entity`
    (domain), and `dcat:qualifiedRelation ⊑ prov:qualifiedInfluence` -- the second is in the
    document only. -/
def exQualified : Graph :=
  [ty "ex:DS987" "dcat:Dataset", ⟨.iri "ex:DS987", "prov:qualifiedAttribution", .bnode "a"⟩,
   ⟨.bnode "a", rdfType, .iri "prov:Attribution"⟩, ⟨.bnode "a", "prov:agent", .iri "ala"⟩,
   ⟨.bnode "a", "dcat:hadRole", .iri "urn:distributor"⟩, ty "urn:distributor" "dcat:Role",
   ty "ex:Test987" "dcat:Dataset", ⟨.iri "ex:Test987", "dcat:qualifiedRelation", .bnode "r"⟩,
   ⟨.bnode "r", rdfType, .iri "dcat:Relationship"⟩, ⟨.bnode "r", "dcterms:relation", .iri "orig"⟩,
   ⟨.bnode "r", "dcat:hadRole", .iri "iana:original"⟩, ty "iana:original" "dcat:Role"]

theorem exQualified_ok :
    checkAll dcatDatatypes dcatCheckOnt exQualified = []
    ∧ (closureS dcatCheckOnt exQualified).contains (ty "ex:DS987" "prov:Entity") = true
    ∧ (closureS dcatCheckOnt exQualified).contains
        ⟨.iri "ex:Test987", "prov:qualifiedInfluence", .bnode "r"⟩ = true
    ∧ (closureS dcatFile exQualified).contains
        ⟨.iri "ex:Test987", "prov:qualifiedInfluence", .bnode "r"⟩ = false := by
  decide +kernel

/-- §C.5 Examples 62-64: compressed and packaged distributions. -/
def exPackaged : Graph :=
  [ty "dist" "dcat:Distribution", tr "dist" "dcat:downloadURL" "data.tar.gz",
   tr "dist" "dcterms:license" "licence", tr "dist" "dcterms:conformsTo" "schema",
   tr "dist" "dcterms:format" "eu:CSV",
   tr "dist" "dcat:mediaType" "iana:text/csv", tr "dist" "dcat:packageFormat" "eu:TAR",
   tr "dist" "dcat:compressFormat" "iana:application/gzip"]

theorem exPackaged_ok :
    checkAll dcatDatatypes dcatCheckOnt exPackaged = []
    ∧ (closureS dcatFile exPackaged).contains (tr "dist" "dcterms:format" "iana:application/gzip") = true := by
  decide +kernel

/-- §6.17: checksum value and algorithm (PARAMETER `algs`). -/
theorem checksum_checks :
    checksumViolations ["spdx:sha256"]
      [⟨.iri "c", "spdx:checksumValue", lt "ab01ff" "xsd:hexBinary"⟩, tr "c" "spdx:algorithm" "spdx:sha256"] = []
    ∧ (checksumViolations ["spdx:sha256"]
      [⟨.iri "c", "spdx:checksumValue", lt "AB01FF" "xsd:hexBinary"⟩]).isEmpty = false
    ∧ (checksumViolations ["spdx:sha256"]
      [⟨.iri "c", "spdx:checksumValue", lt "abc" "xsd:hexBinary"⟩]).isEmpty = false
    ∧ (checksumViolations ["spdx:sha256"] [tr "c" "spdx:algorithm" "spdx:md5"]).isEmpty = false := by
  decide +kernel

/-- §6.3.1 foaf:homepage inverse functional: two catalogs with the same homepage. -/
theorem homepage_ifp :
    (ifpFunctionalViolations [tr "c1" "foaf:homepage" "h", tr "c2" "foaf:homepage" "h"]).isEmpty = false
    ∧ (ifpFunctionalViolations [tr "c1" "foaf:homepage" "h", tr "c2" "foaf:homepage" "h2"]).isEmpty = true := by
  decide +kernel

/-- §6.8.9: the distribution of `dcat:spatialResolutionInMeters`: an `xsd:double` value is
    allowed by §6.8.13 on a Distribution but not by the file's global range `xsd:decimal`. -/
theorem spatialResolution_double :
    (checkDomainRange dcatDatatypes (dcatFile ++ [docDistributionSpatialRange])
      [ty "d" "dcat:Distribution", L "d" "dcat:spatialResolutionInMeters" "30.0e0" "xsd:double"]).isEmpty = false
    ∧ (checkDomainRange dcatDatatypes [docDistributionSpatialRange]
      [ty "d" "dcat:Distribution", L "d" "dcat:spatialResolutionInMeters" "30.0e0" "xsd:double"]).isEmpty = true
    ∧ (checkDomainRange dcatDatatypes dcatFile
      [ty "d" "dcat:Dataset", L "d" "dcat:spatialResolutionInMeters" "30" "xsd:integer"]).isEmpty = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
