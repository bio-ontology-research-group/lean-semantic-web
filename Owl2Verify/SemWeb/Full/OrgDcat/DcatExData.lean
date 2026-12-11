import Owl2Verify.SemWeb.Full.OrgDcat.Dcat

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.DcatExData
  GENERATED (completion pass, December 2026) by a Turtle-subset parser from the saved text of
  "Data Catalog Vocabulary (DCAT) - Version 3" (src/dcat3.txt): the RDF examples of the document
  as graphs, one definition per example (`dcatEx<N>`).  Prefixed names are kept as written
  (`ex:dataset-001`), `<...>` IRIs as their full string, blank nodes get the labels `e<N>_<k>`,
  a literal without datatype or language tag is `xsd:string`, `a` is `rdf:type`, `( ... )`
  becomes an `rdf:first`/`rdf:rest` list.  Lines consisting only of `...` (elisions) are dropped.
  The patches applied to the printed text are listed in the docstring of the example concerned.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

private def i : String → Term := Term.iri
private def b : String → Term := Term.bnode
private def tl : String → String → Term := lt
private def sl : String → String → Term := ls

/-- Example 1 (section 5.3), transcribed from the saved text, lines 423-433. -/
def dcatEx1 : Graph :=
  [⟨i "ex:catalog", "rdf:type", i "dcat:Catalog"⟩,
   ⟨i "ex:catalog", "dcterms:title", sl "Imaginary Catalog" "en"⟩,
   ⟨i "ex:catalog", "dcterms:title", sl "Catálogo imaginario" "es"⟩,
   ⟨i "ex:catalog", "rdfs:label", sl "Imaginary Catalog" "en"⟩,
   ⟨i "ex:catalog", "rdfs:label", sl "Catálogo imaginario" "es"⟩,
   ⟨i "ex:catalog", "foaf:homepage", i "http://dcat.example.org/catalog"⟩,
   ⟨i "ex:catalog", "dcterms:publisher", i "ex:transparency-office"⟩,
   ⟨i "ex:catalog", "dcterms:language", i "http://id.loc.gov/vocabulary/iso639-1/en"⟩,
   ⟨i "ex:catalog", "dcat:dataset", i "ex:dataset-001"⟩,
   ⟨i "ex:catalog", "dcat:dataset", i "ex:dataset-002"⟩,
   ⟨i "ex:catalog", "dcat:dataset", i "ex:dataset-003"⟩]

/-- Example 2 (section 5.3), transcribed from the saved text, lines 436-440. -/
def dcatEx2 : Graph :=
  [⟨i "ex:transparency-office", "rdf:type", i "foaf:Organization"⟩,
   ⟨i "ex:transparency-office", "rdfs:label", sl "Transparency Office" "en"⟩,
   ⟨i "ex:transparency-office", "rdfs:label", sl "Oficina de Transparencia" "es"⟩]

/-- Example 3 (section 5.3), transcribed from the saved text, lines 443-464. -/
def dcatEx3 : Graph :=
  [⟨i "ex:dataset-001", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-001", "dcterms:title", sl "Imaginary dataset" "en"⟩,
   ⟨i "ex:dataset-001", "dcterms:title", sl "Conjunto de datos imaginario" "es"⟩,
   ⟨i "ex:dataset-001", "dcat:keyword", sl "accountability" "en"⟩,
   ⟨i "ex:dataset-001", "dcat:keyword", sl "transparency" "en"⟩,
   ⟨i "ex:dataset-001", "dcat:keyword", sl "payments" "en"⟩,
   ⟨i "ex:dataset-001", "dcat:keyword", sl "responsabilidad" "es"⟩,
   ⟨i "ex:dataset-001", "dcat:keyword", sl "transparencia" "es"⟩,
   ⟨i "ex:dataset-001", "dcat:keyword", sl "pagos" "es"⟩,
   ⟨i "ex:dataset-001", "dcterms:creator", i "ex:finance-employee-001"⟩,
   ⟨i "ex:dataset-001", "dcterms:issued", tl "2011-12-05" "xsd:date"⟩,
   ⟨i "ex:dataset-001", "dcterms:modified", tl "2011-12-15" "xsd:date"⟩,
   ⟨i "ex:dataset-001", "dcat:contactPoint", i "http://dcat.example.org/transparency-office/contact"⟩,
   ⟨b "e3_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e3_1", "dcat:startDate", tl "2011-07-01" "xsd:date"⟩,
   ⟨b "e3_1", "dcat:endDate", tl "2011-09-30" "xsd:date"⟩,
   ⟨i "ex:dataset-001", "dcterms:temporal", b "e3_1"⟩,
   ⟨i "ex:dataset-001", "dcat:temporalResolution", tl "P1D" "xsd:duration"⟩,
   ⟨i "ex:dataset-001", "dcterms:spatial", i "http://sws.geonames.org/6695072/"⟩,
   ⟨i "ex:dataset-001", "dcat:spatialResolutionInMeters", tl "30.0" "xsd:decimal"⟩,
   ⟨i "ex:dataset-001", "dcterms:publisher", i "ex:finance-ministry"⟩,
   ⟨i "ex:dataset-001", "dcterms:language", i "http://id.loc.gov/vocabulary/iso639-1/en"⟩,
   ⟨i "ex:dataset-001", "dcterms:accrualPeriodicity", i "http://purl.org/linked-data/sdmx/2009/code#freq-W"⟩,
   ⟨i "ex:dataset-001", "dcat:distribution", i "ex:dataset-001-csv"⟩]

/-- Example 4 (section 5.3), transcribed from the saved text, lines 477-484. -/
def dcatEx4 : Graph :=
  [⟨i "ex:dataset-001-csv", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:dataset-001-csv", "dcat:downloadURL", i "http://dcat.example.org/files/001.csv"⟩,
   ⟨i "ex:dataset-001-csv", "dcterms:title", sl "CSV distribution of imaginary dataset 001" "en"⟩,
   ⟨i "ex:dataset-001-csv", "dcterms:title", sl "distribución en CSV del conjunto de datos imaginario 001" "es"⟩,
   ⟨i "ex:dataset-001-csv", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩,
   ⟨i "ex:dataset-001-csv", "dcat:byteSize", tl "5120" "xsd:nonNegativeInteger"⟩]

/-- Example 5 (section 5.4), transcribed from the saved text, lines 488-493. -/
def dcatEx5 : Graph :=
  [⟨i "ex:catalog", "dcat:themeTaxonomy", i "ex:themes"⟩,
   ⟨i "ex:themes", "rdf:type", i "skos:ConceptScheme"⟩,
   ⟨i "ex:themes", "skos:prefLabel", sl "A set of domains to classify documents" "en"⟩,
   ⟨i "ex:dataset-001", "dcat:theme", i "ex:accountability"⟩]

/-- Example 6 (section 5.4), transcribed from the saved text, lines 497-501. -/
def dcatEx6 : Graph :=
  [⟨i "ex:accountability", "rdf:type", i "skos:Concept"⟩,
   ⟨i "ex:accountability", "skos:inScheme", i "ex:themes"⟩,
   ⟨i "ex:accountability", "skos:prefLabel", sl "Accountability" "en"⟩]

/-- Example 7 (section 5.5), transcribed from the saved text, lines 512-519. -/
def dcatEx7 : Graph :=
  [⟨i "ex:dataset-001", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-001", "dcterms:type", i "http://purl.org/dc/dcmitype/Dataset"⟩,
   ⟨i "ex:dataset-001", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-001", "dcterms:type", i "http://id.loc.gov/vocabulary/marcgt/dtb"⟩]

/-- Example 8 (section 5.5), transcribed from the saved text, lines 522-536. -/
def dcatEx8 : Graph :=
  [⟨i "ex:dataset-001", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-001", "dcterms:type", i "http://purl.org/dc/dcmitype/Dataset"⟩,
   ⟨i "ex:dataset-001", "dcterms:type", i "http://id.loc.gov/vocabulary/marcgt/dtb"⟩,
   ⟨i "ex:dataset-001", "dcterms:type", i "urn:example:datacite/resourceType/Dataset"⟩,
   ⟨i "ex:dataset-001", "dcterms:type", i "urn:example:re3data/contentType/database"⟩,
   ⟨i "urn:example:datacite/resourceType/Dataset", "rdfs:label", sl "Dataset" "en"⟩,
   ⟨b "e8_1", "rdfs:label", sl "DataCite resource types" "en"⟩,
   ⟨i "urn:example:datacite/resourceType/Dataset", "dcterms:source", b "e8_1"⟩,
   ⟨i "urn:example:re3data/contentType/database", "rdfs:label", sl "Database" "en"⟩,
   ⟨b "e8_2", "rdfs:label", sl "Re3data content types" "en"⟩,
   ⟨i "urn:example:re3data/contentType/database", "dcterms:source", b "e8_2"⟩]

/-- Example 9 (section 5.6), transcribed from the saved text, lines 543-548. -/
def dcatEx9 : Graph :=
  [⟨i "ex:catalog", "dcat:record", i "ex:record-001"⟩,
   ⟨i "ex:record-001", "rdf:type", i "dcat:CatalogRecord"⟩,
   ⟨i "ex:record-001", "foaf:primaryTopic", i "ex:dataset-001"⟩,
   ⟨i "ex:record-001", "dcterms:issued", tl "2011-12-11" "xsd:date"⟩]

/-- Example 10 (section 5.7), transcribed from the saved text, lines 554-563. -/
def dcatEx10 : Graph :=
  [⟨i "ex:dataset-002", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-002", "dcat:landingPage", i "http://dcat.example.org/dataset-002.html"⟩,
   ⟨i "ex:dataset-002", "dcat:distribution", i "ex:dataset-002-csv"⟩,
   ⟨i "ex:dataset-002-csv", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:dataset-002-csv", "dcat:accessURL", i "http://dcat.example.org/dataset-002.html"⟩,
   ⟨i "ex:dataset-002-csv", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩]

/-- Example 11 (section 5.8), transcribed from the saved text, lines 568-577. -/
def dcatEx11 : Graph :=
  [⟨i "ex:dataset-003", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-003", "dcat:landingPage", i "http://dcat.example.org/dataset-003.html"⟩,
   ⟨i "ex:dataset-003", "dcat:distribution", i "ex:dataset-003-csv"⟩,
   ⟨i "ex:dataset-003-csv", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:dataset-003-csv", "dcat:downloadURL", i "http://dcat.example.org/dataset-003.csv"⟩,
   ⟨i "ex:dataset-003-csv", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩]

/-- Example 12 (section 5.9), transcribed from the saved text, lines 587-619. -/
def dcatEx12 : Graph :=
  [⟨i "ex:dataset-004", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:dataset-004", "dcat:distribution", i "ex:dataset-004-csv"⟩,
   ⟨i "ex:dataset-004", "dcat:distribution", i "ex:dataset-004-png"⟩,
   ⟨i "ex:dataset-004-csv", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:dataset-004-csv", "dcat:accessService", i "ex:table-service-005"⟩,
   ⟨i "ex:dataset-004-csv", "dcat:accessURL", i "http://dcat.example.org/api/table-005"⟩,
   ⟨i "ex:dataset-004-csv", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩,
   ⟨i "ex:dataset-004-png", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:dataset-004-png", "dcat:accessService", i "ex:figure-service-006"⟩,
   ⟨i "ex:dataset-004-png", "dcat:accessURL", i "http://dcat.example.org/api/figure-006"⟩,
   ⟨i "ex:dataset-004-png", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/image/png"⟩,
   ⟨i "ex:figure-service-006", "rdf:type", i "dcat:DataService"⟩,
   ⟨i "ex:figure-service-006", "dcterms:conformsTo", i "http://dcat.example.org/apidef/figure/v1.0"⟩,
   ⟨i "ex:figure-service-006", "dcterms:type", i "https://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/view"⟩,
   ⟨i "ex:figure-service-006", "dcat:endpointDescription", i "http://dcat.example.org/api/figure-006/params"⟩,
   ⟨i "ex:figure-service-006", "dcat:endpointURL", i "http://dcat.example.org/api/figure-006"⟩,
   ⟨i "ex:figure-service-006", "dcat:servesDataset", i "ex:dataset-004"⟩,
   ⟨i "ex:table-service-005", "rdf:type", i "dcat:DataService"⟩,
   ⟨i "ex:table-service-005", "dcterms:conformsTo", i "http://dcat.example.org/apidef/table/v2.2"⟩,
   ⟨i "ex:table-service-005", "dcterms:type", i "https://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/download"⟩,
   ⟨i "ex:table-service-005", "dcat:endpointDescription", i "http://dcat.example.org/api/table-005/capability"⟩,
   ⟨i "ex:table-service-005", "dcat:endpointURL", i "http://dcat.example.org/api/table-005"⟩,
   ⟨i "ex:table-service-005", "dcat:servesDataset", i "ex:dataset-003"⟩,
   ⟨i "ex:table-service-005", "dcat:servesDataset", i "ex:dataset-004"⟩]

/-- Example 13 (section 8), transcribed from the saved text, lines 2044-2046. -/
def dcatEx13 : Graph :=
  [⟨i "https://dcat.example.org/id", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "https://dcat.example.org/id", "dcterms:identifier", tl "https://dcat.example.org/id" "xsd:anyURI"⟩]

/-- Example 14 (section 8), transcribed from the saved text, lines 2049-2051. -/
def dcatEx14 : Graph :=
  [⟨i "https://dcat.example.org/proxyid", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "https://dcat.example.org/proxyid", "dcterms:identifier", tl "id" "xsd:string"⟩]

/-- Example 15 (section 8), transcribed from the saved text, lines 2055-2079. -/
def dcatEx15 : Graph :=
  [⟨i "https://dcat.example.org/id", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "https://dcat.example.org/id", "adms:identifier", i "https://dcat.example.org/iddoi"⟩,
   ⟨i "https://dcat.example.org/id", "dcterms:publisher", i "https://dcat.example.org/PoelenJorritH"⟩,
   ⟨i "https://dcat.example.org/iddoi", "rdf:type", i "adms:Identifier"⟩,
   ⟨i "https://dcat.example.org/iddoi", "skos:notation", tl "https://doi.org/10.5281/zenodo.1486279" "xsd:anyURI"⟩,
   ⟨i "https://dcat.example.org/iddoi", "adms:schemaAgency", tl "International DOI Foundation" "xsd:string"⟩,
   ⟨i "https://dcat.example.org/iddoi", "dcterms:creator", i "ex:InternationalDOIFundation"⟩,
   ⟨i "ex:InternationalDOIFundation", "rdf:type", i "foaf:Organization"⟩,
   ⟨i "ex:InternationalDOIFundation", "rdfs:label", tl "International DOI Foundation" "xsd:string"⟩,
   ⟨i "ex:InternationalDOIFundation", "foaf:homepage", i "https://www.doi.org/"⟩,
   ⟨i "https://dcat.example.org/PoelenJorritH", "rdf:type", i "foaf:Person"⟩,
   ⟨i "https://dcat.example.org/PoelenJorritH", "foaf:name", tl "Jorrit H. Poelen" "xsd:string"⟩,
   ⟨i "https://dcat.example.org/PoelenJorritH", "adms:identifier", i "https://dcat.example.org/PoelenJorritHID"⟩,
   ⟨i "https://dcat.example.org/PoelenJorritHID", "rdf:type", i "adms:Identifier"⟩,
   ⟨i "https://dcat.example.org/PoelenJorritHID", "skos:notation", tl "https://orcid.org/0000-0003-3138-4118" "xsd:anyURI"⟩,
   ⟨i "https://dcat.example.org/PoelenJorritHID", "adms:schemaAgency", tl "ORCID" "xsd:string"⟩]

/-- Example 16 (section 8), transcribed from the saved text, lines 2083-2086. -/
def dcatEx16 : Graph :=
  [⟨i "https://dcat.example.org/id3", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "https://dcat.example.org/id3", "owl:sameAs", i "https://doi.org/10.5281/zenodo.1486279"⟩]

/-- Example 17 (section 8.1), transcribed from the saved text, lines 2095-2104. -/
def dcatEx17 : Graph :=
  [⟨i "https://dcat.example.org/id4", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "https://dcat.example.org/id4", "adms:identifier", i "https://dcat.example.org/sid"⟩,
   ⟨i "https://dcat.example.org/sid5", "rdf:type", i "adms:Identifier"⟩,
   ⟨i "https://dcat.example.org/sid5", "skos:notation", tl "PA 1-060-815" "ex:type"⟩,
   ⟨i "https://dcat.example.org/sid5", "adms:schemaAgency", tl "US Copyright Office" "xsd:string"⟩,
   ⟨i "https://dcat.example.org/sid5", "dcterms:issued", tl "2001-09-12" "xsd:date"⟩]

/-- Example 18 (section 8.1), transcribed from the saved text, lines 2107-2109. -/
def dcatEx18 : Graph :=
  [⟨i "https://dcat.example.org/sid6", "rdf:type", i "adms:Identifier"⟩,
   ⟨i "https://dcat.example.org/sid6", "skos:notation", tl "info:doi/10.1109/5.771073" "xsd:anyURI"⟩]

/-- Example 19 (section 9), transcribed from the saved text, lines 2133-2144. -/
def dcatEx19 : Graph :=
  [⟨i "ex:ds7890", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:ds7890", "dcterms:accessRights", i "http://publications.europa.eu/resource/authority/access-right/PUBLIC"⟩,
   ⟨b "e19_1", "rdf:type", i "dcterms:RightsStatement"⟩,
   ⟨b "e19_1", "rdfs:label", sl "© 2021 ACME Inc." "en"⟩,
   ⟨i "ex:ds7890", "dcterms:rights", b "e19_1"⟩,
   ⟨b "e19_2", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e19_2", "dcterms:license", i "https://creativecommons.org/licenses/by/4.0/"⟩,
   ⟨i "ex:ds7890", "dcat:distribution", b "e19_2"⟩]

/-- Example 20 (section 9), transcribed from the saved text, lines 2150-2169. -/
def dcatEx20 : Graph :=
  [⟨i "ex:ds4242", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e20_1", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e20_2", "rdf:type", i "odrl:Policy"⟩,
   ⟨b "e20_3", "rdf:type", i "odrl:Permission"⟩,
   ⟨b "e20_4", "rdf:first", i "http://www.w3.org/ns/odrl/2/read"⟩,
   ⟨b "e20_4", "rdf:rest", b "e20_5"⟩,
   ⟨b "e20_5", "rdf:first", i "http://www.w3.org/ns/odrl/2/derive"⟩,
   ⟨b "e20_5", "rdf:rest", i "rdf:nil"⟩,
   ⟨b "e20_3", "odrl:action", b "e20_4"⟩,
   ⟨b "e20_2", "odrl:permission", b "e20_3"⟩,
   ⟨b "e20_6", "rdf:type", i "odrl:Prohibition"⟩,
   ⟨b "e20_6", "odrl:action", i "http://creativecommons.org/ns#CommercialUse"⟩,
   ⟨b "e20_2", "odrl:prohibition", b "e20_6"⟩,
   ⟨b "e20_7", "rdf:type", i "odrl:Duty"⟩,
   ⟨b "e20_7", "odrl:action", i "https://schema.org/RegisterAction"⟩,
   ⟨b "e20_2", "odrl:obligation", b "e20_7"⟩,
   ⟨b "e20_1", "odrl:hasPolicy", b "e20_2"⟩,
   ⟨i "ex:ds4242", "dcat:distribution", b "e20_1"⟩]

/-- Example 21 (section 10.1), transcribed from the saved text, lines 2189-2193. -/
def dcatEx21 : Graph :=
  [⟨i "ex:ds913", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:ds913", "dcterms:accrualPeriodicity", i "http://purl.org/cld/freq/daily"⟩,
   ⟨i "ex:ds913", "dcat:temporalResolution", tl "PT15M" "xsd:duration"⟩]

/-- Example 22 (section 10.1), transcribed from the saved text, lines 2195-2199. -/
def dcatEx22 : Graph :=
  [⟨i "ex:ds782", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:ds782", "dcterms:accrualPeriodicity", i "http://purl.org/cld/freq/continuous"⟩,
   ⟨i "ex:ds782", "dcat:temporalResolution", tl "PT1H" "xsd:duration"⟩]

/-- Example 23 (section 10.1), transcribed from the saved text, lines 2201-2205. -/
def dcatEx23 : Graph :=
  [⟨i "ex:ds257", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e23_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e23_1", "dcat:startDate", tl "2016-03-04" "xsd:date"⟩,
   ⟨b "e23_1", "dcat:endDate", tl "2018-08-05" "xsd:date"⟩,
   ⟨i "ex:ds257", "dcterms:temporal", b "e23_1"⟩]

/-- Example 24 (section 10.1), transcribed from the saved text, lines 2208-2216. -/
def dcatEx24 : Graph :=
  [⟨i "ex:ds348", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e24_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e24_1", "rdf:type", i "time:ProperInterval"⟩,
   ⟨b "e24_2", "rdf:type", i "time:Instant"⟩,
   ⟨b "e24_2", "time:inXSDDate", tl "2016-03-04" "xsd:date"⟩,
   ⟨b "e24_1", "time:hasBeginning", b "e24_2"⟩,
   ⟨b "e24_3", "rdf:type", i "time:Instant"⟩,
   ⟨b "e24_3", "time:inXSDDate", tl "2018-08-05" "xsd:date"⟩,
   ⟨b "e24_1", "time:hasEnd", b "e24_3"⟩,
   ⟨i "ex:ds348", "dcterms:temporal", b "e24_1"⟩]

/-- Example 25 (section 10.1), transcribed from the saved text, lines 2218-2226. -/
def dcatEx25 : Graph :=
  [⟨i "ex:ds429", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e25_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e25_1", "rdf:type", i "time:ProperInterval"⟩,
   ⟨b "e25_2", "rdf:type", i "time:Instant"⟩,
   ⟨b "e25_2", "time:inXSDgYear", tl "1914" "xsd:gYear"⟩,
   ⟨b "e25_1", "time:hasBeginning", b "e25_2"⟩,
   ⟨b "e25_3", "rdf:type", i "time:Instant"⟩,
   ⟨b "e25_3", "time:inXSDgYear", tl "1939" "xsd:gYear"⟩,
   ⟨b "e25_1", "time:hasEnd", b "e25_3"⟩,
   ⟨i "ex:ds429", "dcterms:temporal", b "e25_1"⟩]

/-- Example 26 (section 10.1), transcribed from the saved text, lines 2228-2242. -/
def dcatEx26 : Graph :=
  [⟨i "ex:ds850", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e26_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e26_1", "rdf:type", i "time:ProperInterval"⟩,
   ⟨b "e26_2", "rdf:type", i "time:Instant"⟩,
   ⟨b "e26_3", "rdf:type", i "time:TimePosition"⟩,
   ⟨b "e26_3", "time:hasTRS", i "http://resource.geosciml.org/classifier/cgi/geologicage/ma"⟩,
   ⟨b "e26_3", "time:numericPosition", tl "541.0" "xsd:decimal"⟩,
   ⟨b "e26_2", "time:inTimePosition", b "e26_3"⟩,
   ⟨b "e26_1", "time:hasBeginning", b "e26_2"⟩,
   ⟨b "e26_4", "rdf:type", i "time:Instant"⟩,
   ⟨b "e26_5", "rdf:type", i "time:TimePosition"⟩,
   ⟨b "e26_5", "time:hasTRS", i "http://resource.geosciml.org/classifier/cgi/geologicage/ma"⟩,
   ⟨b "e26_5", "time:numericPosition", tl "251.902" "xsd:decimal"⟩,
   ⟨b "e26_4", "time:inTimePosition", b "e26_5"⟩,
   ⟨b "e26_1", "time:hasEnd", b "e26_4"⟩,
   ⟨i "ex:ds850", "dcterms:temporal", b "e26_1"⟩]

/-- Example 27 (section 10.1), transcribed from the saved text, lines 2244-2247. -/
def dcatEx27 : Graph :=
  [⟨i "ex:ds127", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e27_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e27_1", "dcat:startDate", tl "2016-03-04" "xsd:date"⟩,
   ⟨i "ex:ds127", "dcterms:temporal", b "e27_1"⟩]

/-- Example 28 (section 10.1), transcribed from the saved text, lines 2249-2252. -/
def dcatEx28 : Graph :=
  [⟨i "ex:ds586", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e28_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e28_1", "rdf:type", i "time:ProperInterval"⟩,
   ⟨b "e28_2", "time:inXSDDate", tl "2018-08-05" "xsd:date"⟩,
   ⟨b "e28_1", "time:hasEnd", b "e28_2"⟩,
   ⟨i "ex:ds586", "dcterms:temporal", b "e28_1"⟩]

/-- Example 29 (section 10.2), transcribed from the saved text, lines 2270-2283. -/
def dcatEx29 : Graph :=
  [⟨i "AnneFrank_0", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e29_1", "rdf:type", i "dcterms:Location"⟩,
   ⟨b "e29_1", "locn:geometry", tl "POLYGON ((\n 4.8842353 52.375108 , 4.884276 52.375153 ,\n 4.8842567 52.375159 , 4.883981 52.375254 ,\n 4.8838502 52.375109 , 4.883819 52.375075 ,\n 4.8841037 52.374979 , 4.884143 52.374965 ,\n 4.8842069 52.375035 , 4.884263 52.375016 ,\n 4.8843200 52.374996 , 4.884255 52.374926 ,\n 4.8843289 52.374901 , 4.884451 52.375034 ,\n 4.8842353 52.375108\n ))" "geosparql:wktLiteral"⟩,
   ⟨i "AnneFrank_0", "dcterms:spatial", b "e29_1"⟩]

/-- Example 30 (section 10.2), transcribed from the saved text, lines 2287-2300. -/
def dcatEx30 : Graph :=
  [⟨i "AnneFrank_1", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e30_1", "rdf:type", i "dcterms:Location"⟩,
   ⟨b "e30_1", "locn:geometry", tl "<http://www.opengis.net/def/crs/EPSG/0/28992> POLYGON ((\n 120749.725 487589.422 , 120752.55 487594.375 ,\n 120751.227 487595.129 , 120732.539 487605.788 ,\n 120723.505 487589.745 , 120721.387 487585.939 ,\n 120740.668 487575.07 , 120743.316 487573.589 ,\n 120747.735 487581.337 , 120751.564 487579.154 ,\n 120755.411 487576.96 , 120750.935 487569.172 ,\n 120755.941 487566.288 , 120764.369 487581.066 ,\n 120749.725 487589.422\n ))" "geosparql:wktLiteral"⟩,
   ⟨i "AnneFrank_1", "dcterms:spatial", b "e30_1"⟩]

/-- Example 31 (section 10.2), transcribed from the saved text, lines 2303-2307. -/
def dcatEx31 : Graph :=
  [⟨i "AnneFrank_2", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e31_1", "rdf:type", i "dcterms:Location"⟩,
   ⟨b "e31_1", "dcat:centroid", tl "POINT(4.88412 52.37509)" "geosparql:wktLiteral"⟩,
   ⟨i "AnneFrank_2", "dcterms:spatial", b "e31_1"⟩]

/-- Example 32 (section 10.2), transcribed from the saved text, lines 2311-2326. -/
def dcatEx32 : Graph :=
  [⟨i "ex:Dutch-postal", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:Dutch-postal", "dcterms:title", sl "Adressen" "nl"⟩,
   ⟨i "ex:Dutch-postal", "dcterms:title", sl "Addresses" "en"⟩,
   ⟨i "ex:Dutch-postal", "dcterms:description", sl "INSPIRE Adressen afkomstig uit de basisregistratie Adressen,\n beschikbaar voor heel Nederland" "nl"⟩,
   ⟨i "ex:Dutch-postal", "dcterms:description", sl "INSPIRE addresses derived from the Addresses base registry,\n available for the Netherlands" "en"⟩,
   ⟨i "ex:Dutch-postal", "dcat:theme", i "http://inspire.ec.europa.eu/theme/ad"⟩,
   ⟨b "e32_1", "rdf:type", i "dcterms:Location"⟩,
   ⟨b "e32_1", "dcat:bbox", tl "POLYGON((\n 3.053 47.975 , 7.24 47.975 ,\n 7.24 53.504 , 3.053 53.504 ,\n 3.053 47.975\n ))" "geosparql:wktLiteral"⟩,
   ⟨i "ex:Dutch-postal", "dcterms:spatial", b "e32_1"⟩]

/-- Example 33 (section 11.1.1), transcribed from the saved text, lines 2358-2378. -/
def dcatEx33 : Graph :=
  [⟨i "mycity-bus:stops", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops", "dcat:hasVersion", i "mycity-bus:stops-2015-01-01"⟩,
   ⟨i "mycity-bus:stops", "dcat:hasVersion", i "mycity-bus:stops-2015-05-05"⟩,
   ⟨i "mycity-bus:stops", "dcat:hasVersion", i "mycity-bus:stops-2015-12-07"⟩,
   ⟨i "mycity-bus:stops", "dcat:hasCurrentVersion", i "mycity-bus:stops-2015-12-07"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "dcat:isVersionOf", i "mycity-bus:stops"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "dcat:previousVersion", i "mycity-bus:stops-2015-01-01"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "dcat:isVersionOf", i "mycity-bus:stops"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "dcat:previousVersion", i "mycity-bus:stops-2015-05-05"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "dcat:isVersionOf", i "mycity-bus:stops"⟩]

/-- Example 34 (section 11.1.2), transcribed from the saved text, lines 2384-2399. -/
def dcatEx34 : Graph :=
  [⟨i "mycity-bus:stops-2015-01-01", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "dcat:isVersionOf", i "mycity-bus:stops"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "dcat:previousVersion", i "mycity-bus:stops-2015-01-01"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "dcat:isVersionOf", i "mycity-bus:stops"⟩,
   ⟨i "mycity-bus:stops-2015-05-05", "dcterms:replaces", i "mycity-bus:stops-2015-01-01"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "dcat:previousVersion", i "mycity-bus:stops-2015-05-05"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "dcat:isVersionOf", i "mycity-bus:stops"⟩,
   ⟨i "mycity-bus:stops-2015-12-07", "dcterms:replaces", i "mycity-bus:stops-2015-05-05"⟩]

/-- Example 35 (section 11.2), transcribed from the saved text, lines 2410-2418. -/
def dcatEx35 : Graph :=
  [⟨i "mycity-bus:stops-2015-01-01", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "dcterms:title", tl "Bus stops of MyCity" "xsd:string"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "dcterms:issued", tl "2015-01-01" "xsd:date"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "dcat:version", tl "1.0" "xsd:string"⟩,
   ⟨i "mycity-bus:stops-2015-01-01", "adms:versionNotes", sl "First version of the bus stop dataset." "en"⟩]

/-- Example 36 (section 11.4), transcribed from the saved text, lines 2462-2472. -/
def dcatEx36 : Graph :=
  [⟨i "http://www.w3.org/ns/dcat", "rdf:type", i "owl:Ontology"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "owl:versionInfo", tl "3" "xsd:string"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "dcat:version", tl "3" "xsd:string"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "owl:versionIRI", i "http://www.w3.org/ns/dcat3"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "dcat:hasCurrentVersion", i "http://www.w3.org/ns/dcat3"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "owl:priorVersion", i "http://www.w3.org/ns/dcat2"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "dcat:previousVersion", i "http://www.w3.org/ns/dcat2"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "dcat:hasVersion", i "http://www.w3.org/ns/dcat2014"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "dcat:hasVersion", i "http://www.w3.org/ns/dcat2"⟩,
   ⟨i "http://www.w3.org/ns/dcat", "dcat:hasVersion", i "http://www.w3.org/ns/dcat3"⟩]

/-- Example 37 (section 12.1), transcribed from the saved text, lines 2487-2505. -/
def dcatEx37 : Graph :=
  [⟨i "ex:EUCatalogue", "rdf:type", i "dcat:Catalog"⟩,
   ⟨i "ex:EUCatalogue", "dcterms:title", sl "European Data Catalogue" "en"⟩,
   ⟨i "ex:EUCatalogue", "dcat:dataset", i "ex:budget"⟩,
   ⟨i "ex:EUCatalogue", "dcat:dataset", i "ex:employment"⟩,
   ⟨i "ex:EUCatalogue", "dcat:dataset", i "ex:finance"⟩,
   ⟨i "ex:budget", "rdf:type", i "dcat:DatasetSeries"⟩,
   ⟨i "ex:budget", "dcterms:title", sl "Budget data" "en"⟩,
   ⟨i "ex:budget-2018", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2018", "dcterms:title", sl "Budget data for year 2018" "en"⟩,
   ⟨i "ex:budget-2018", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2019", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2019", "dcterms:title", sl "Budget data for year 2019" "en"⟩,
   ⟨i "ex:budget-2019", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2020", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2020", "dcterms:title", sl "Budget data for year 2020" "en"⟩,
   ⟨i "ex:budget-2020", "dcat:inSeries", i "ex:budget"⟩]

/-- Example 38 (section 12.1), transcribed from the saved text, lines 2509-2532. -/
def dcatEx38 : Graph :=
  [⟨i "ex:budget", "rdf:type", i "dcat:DatasetSeries"⟩,
   ⟨i "ex:budget", "dcterms:title", sl "Budget data" "en"⟩,
   ⟨i "ex:budget", "dcat:first", i "ex:budget-2018"⟩,
   ⟨i "ex:budget", "dcat:last", i "ex:budget-2020"⟩,
   ⟨i "ex:budget-2018", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2018", "dcterms:title", sl "Budget data for year 2018" "en"⟩,
   ⟨i "ex:budget-2018", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2018", "dcterms:issued", tl "2019-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2018", "dcat:next", i "ex:budget-2019"⟩,
   ⟨i "ex:budget-2019", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2019", "dcterms:title", sl "Budget data for year 2019" "en"⟩,
   ⟨i "ex:budget-2019", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2019", "dcterms:issued", tl "2020-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2019", "dcat:prev", i "ex:budget-2018"⟩,
   ⟨i "ex:budget-2019", "dcat:next", i "ex:budget-2020"⟩,
   ⟨i "ex:budget-2020", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2020", "dcterms:title", sl "Budget data for year 2020" "en"⟩,
   ⟨i "ex:budget-2020", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2020", "dcterms:issued", tl "2021-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2020", "dcat:prev", i "ex:budget-2019"⟩]

/-- Example 39 (section 12.1), transcribed from the saved text, lines 2538-2576. -/
def dcatEx39 : Graph :=
  [⟨i "ex:budget", "rdf:type", i "dcat:DatasetSeries"⟩,
   ⟨i "ex:budget", "dcterms:title", sl "Budget data" "en"⟩,
   ⟨i "ex:budget", "dcat:first", i "ex:budget-2018"⟩,
   ⟨i "ex:budget", "dcat:last", i "ex:budget-2020"⟩,
   ⟨i "ex:budget-2018", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2018", "dcterms:title", sl "Budget data for year 2018" "en"⟩,
   ⟨i "ex:budget-2018", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2018", "dcterms:issued", tl "2019-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2018", "dcat:next", i "ex:budget-2019"⟩,
   ⟨i "ex:budget-2019", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2019", "dcterms:title", sl "Budget data for year 2019" "en"⟩,
   ⟨i "ex:budget-2019", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2019", "dcat:hasVersion", i "ex:budget-2019-rev0"⟩,
   ⟨i "ex:budget-2019", "dcat:hasVersion", i "ex:budget-2019-rev1"⟩,
   ⟨i "ex:budget-2019", "dcat:hasCurrentVersion", i "ex:budget-2019-rev1"⟩,
   ⟨i "ex:budget-2019", "dcterms:issued", tl "2020-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2019", "dcat:prev", i "ex:budget-2018"⟩,
   ⟨i "ex:budget-2019", "dcat:next", i "ex:budget-2020"⟩,
   ⟨i "ex:budget-2019-rev0", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2019-rev0", "dcterms:title", sl "Budget data for year 2019" "en"⟩,
   ⟨i "ex:budget-2019-rev0", "dcat:version", tl "rev0" "xsd:string"⟩,
   ⟨i "ex:budget-2019-rev0", "dcat:isVersionOf", i "ex:budget-2019"⟩,
   ⟨i "ex:budget-2019-rev0", "dcterms:issued", tl "2020-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2019-rev1", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2019-rev1", "dcterms:title", sl "Budget data for year 2019" "en"⟩,
   ⟨i "ex:budget-2019-rev1", "dcat:version", tl "rev1" "xsd:string"⟩,
   ⟨i "ex:budget-2019-rev1", "dcat:isVersionOf", i "ex:budget-2019"⟩,
   ⟨i "ex:budget-2019-rev1", "dcat:previousVersion", i "ex:budget-2019-rev0"⟩,
   ⟨i "ex:budget-2019-rev1", "dcterms:issued", tl "2020-05-10" "xsd:date"⟩,
   ⟨i "ex:budget-2020", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2020", "dcterms:title", sl "Budget data for year 2020" "en"⟩,
   ⟨i "ex:budget-2020", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2020", "dcterms:issued", tl "2021-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2020", "dcat:prev", i "ex:budget-2019"⟩]

/-- Example 40 (section 12.2), transcribed from the saved text, lines 2593-2649. Patches applied to the printed text: 'ITA> ,\n ... ;' -> 'ITA> ;'; 'xsd:date ,\n dcterms:modified' -> 'xsd:date ;\n dcterms:modified'. -/
def dcatEx40 : Graph :=
  [⟨i "ex:budget", "rdf:type", i "dcat:DatasetSeries"⟩,
   ⟨i "ex:budget", "dcterms:title", sl "Budget data" "en"⟩,
   ⟨i "ex:budget", "dcterms:issued", tl "2019-01-01" "xsd:date"⟩,
   ⟨i "ex:budget", "dcterms:modified", tl "2021-01-01" "xsd:date"⟩,
   ⟨i "ex:budget", "dcterms:accrualPeriodicity", i "http://purl.org/cld/freq/annual"⟩,
   ⟨i "ex:budget", "dcat:temporalResolution", tl "P1Y" "xsd:duration"⟩,
   ⟨b "e40_1", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e40_1", "dcat:startDate", tl "2018-01-01" "xsd:date"⟩,
   ⟨b "e40_1", "dcat:endDate", tl "2020-12-31" "xsd:date"⟩,
   ⟨i "ex:budget", "dcterms:temporal", b "e40_1"⟩,
   ⟨i "ex:budget", "dcterms:spatial", i "http://publications.europa.eu/resource/dataset/country/BEL"⟩,
   ⟨i "ex:budget", "dcterms:spatial", i "http://publications.europa.eu/resource/dataset/country/FRA"⟩,
   ⟨i "ex:budget", "dcterms:spatial", i "http://publications.europa.eu/resource/dataset/country/ITA"⟩,
   ⟨i "ex:budget-2018-be", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2018-be", "dcterms:title", sl "Belgium budget data for year 2018" "en"⟩,
   ⟨i "ex:budget-2018-be", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2018-be", "dcterms:issued", tl "2019-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2018-be", "dcat:next", i "ex:budget-2019-be"⟩,
   ⟨i "ex:budget-2018-be", "dcterms:accrualPeriodicity", i "http://purl.org/cld/freq/annual"⟩,
   ⟨i "ex:budget-2018-be", "dcat:temporalResolution", tl "P1Y" "xsd:duration"⟩,
   ⟨b "e40_2", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e40_2", "dcat:startDate", tl "2018-01-01" "xsd:date"⟩,
   ⟨b "e40_2", "dcat:endDate", tl "2018-12-31" "xsd:date"⟩,
   ⟨i "ex:budget-2018-be", "dcterms:temporal", b "e40_2"⟩,
   ⟨i "ex:budget-2018-be", "dcterms:spatial", i "http://publications.europa.eu/resource/dataset/country/BEL"⟩,
   ⟨i "ex:budget-2018-fr", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2018-fr", "dcterms:title", sl "France budget data for year 2018" "en"⟩,
   ⟨i "ex:budget-2018-fr", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2018-fr", "dcterms:issued", tl "2019-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2018-fr", "dcat:next", i "ex:budget-2019-fr"⟩,
   ⟨i "ex:budget-2018-fr", "dcterms:accrualPeriodicity", i "http://purl.org/cld/freq/annual"⟩,
   ⟨i "ex:budget-2018-fr", "dcat:temporalResolution", tl "P1Y" "xsd:duration"⟩,
   ⟨b "e40_3", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e40_3", "dcat:startDate", tl "2018-01-01" "xsd:date"⟩,
   ⟨b "e40_3", "dcat:endDate", tl "2018-12-31" "xsd:date"⟩,
   ⟨i "ex:budget-2018-fr", "dcterms:temporal", b "e40_3"⟩,
   ⟨i "ex:budget-2018-fr", "dcterms:spatial", i "http://publications.europa.eu/resource/dataset/country/FRA"⟩,
   ⟨i "ex:budget-2018-it", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:budget-2018-it", "dcterms:title", sl "Italy budget data for year 2018" "en"⟩,
   ⟨i "ex:budget-2018-it", "dcat:inSeries", i "ex:budget"⟩,
   ⟨i "ex:budget-2018-it", "dcterms:issued", tl "2019-01-01" "xsd:date"⟩,
   ⟨i "ex:budget-2018-it", "dcat:next", i "ex:budget-2019-it"⟩,
   ⟨i "ex:budget-2018-it", "dcterms:accrualPeriodicity", i "http://purl.org/cld/freq/annual"⟩,
   ⟨i "ex:budget-2018-it", "dcat:temporalResolution", tl "P1Y" "xsd:duration"⟩,
   ⟨b "e40_4", "rdf:type", i "dcterms:PeriodOfTime"⟩,
   ⟨b "e40_4", "dcat:startDate", tl "2018-01-01" "xsd:date"⟩,
   ⟨b "e40_4", "dcat:endDate", tl "2018-12-31" "xsd:date"⟩,
   ⟨i "ex:budget-2018-it", "dcterms:temporal", b "e40_4"⟩,
   ⟨i "ex:budget-2018-it", "dcterms:spatial", i "http://publications.europa.eu/resource/dataset/country/ITA"⟩]

/-- Example 41 (section 14.1), transcribed from the saved text, lines 2703-2717. -/
def dcatEx41 : Graph :=
  [⟨i "ex:genoaBusStopsDataset", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:genoaBusStopsDataset", "dqv:hasQualityAnnotation", i "ex:genoaBusStopsDatasetCompletenessNote"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "rdf:type", i "dqv:UserQualityFeedback"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "oa:hasTarget", i "ex:genoaBusStopsDataset"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "oa:hasBody", i "ex:textBody"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "oa:motivatedBy", i "dqv:qualityAssessment"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "prov:wasAttributedTo", i "ex:consumer1"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "prov:generatedAtTime", tl "2018-05-27T02:52:02Z" "xsd:dateTime"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessNote", "dqv:inDimension", i "ldqd:completeness"⟩,
   ⟨i "ex:textBody", "rdf:type", i "oa:TextualBody"⟩,
   ⟨i "ex:textBody", "rdf:value", tl "Incomplete dataset: it contains only 20500 out of 30000 existing bus stops" "xsd:string"⟩,
   ⟨i "ex:textBody", "dc:language", tl "en" "xsd:string"⟩,
   ⟨i "ex:textBody", "dc:format", tl "text/plain" "xsd:string"⟩]

/-- Example 42 (section 14.1), transcribed from the saved text, lines 2723-2750. -/
def dcatEx42 : Graph :=
  [⟨i "ex:genoaBusStopsDataset", "dqv:hasQualityMeasurement", i "ex:genoaBusStopsDatasetCompletenessMeasurement"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "rdf:type", i "dqv:QualityMeasurement"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "dqv:computedOn", i "ex:genoaBusStopsDataset"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "dqv:isMeasurementOf", i "ex:completenessWRTExpectedNumberOfEntities"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "dqv:value", tl "0.6833333" "xsd:decimal"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "prov:wasAttributedTo", i "ex:myQualityChecker"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "prov:generatedAtTime", tl "2018-05-27T02:52:02Z" "xsd:dateTime"⟩,
   ⟨i "ex:genoaBusStopsDatasetCompletenessMeasurement", "prov:wasGeneratedBy", i "ex:myQualityChecking"⟩,
   ⟨i "ex:completenessWRTExpectedNumberOfEntities", "rdf:type", i "dqv:Metric"⟩,
   ⟨i "ex:completenessWRTExpectedNumberOfEntities", "skos:definition", sl "The degree of completeness as ratio between the actual number of entities included in the dataset and the declared expected number of entities." "en"⟩,
   ⟨i "ex:completenessWRTExpectedNumberOfEntities", "dqv:expectedDataType", i "xsd:decimal"⟩,
   ⟨i "ex:completenessWRTExpectedNumberOfEntities", "dqv:inDimension", i "ldqd:completeness"⟩,
   ⟨i "ex:myQualityChecker", "rdf:type", i "prov:SoftwareAgent"⟩,
   ⟨i "ex:myQualityChecker", "rdfs:label", sl "A quality assessment service" "en"⟩,
   ⟨i "ex:myQualityChecking", "rdf:type", i "prov:Activity"⟩,
   ⟨i "ex:myQualityChecking", "rdfs:label", sl "The checking of genoaBusStopsDataset's quality" "en"⟩,
   ⟨i "ex:myQualityChecking", "prov:wasAssociatedWith", i "ex:myQualityChecker"⟩,
   ⟨i "ex:myQualityChecking", "prov:used", i "ex:genoaBusStopsDataset"⟩,
   ⟨i "ex:myQualityChecking", "prov:generated", i "ex:genoaBusStopsDatasetCompletenessMeasurement"⟩,
   ⟨i "ex:myQualityChecking", "prov:endedAtTime", tl "2018-05-27T02:52:02Z" "xsd:dateTime"⟩,
   ⟨i "ex:myQualityChecking", "prov:startedAtTime", tl "2018-05-27T00:52:02Z" "xsd:dateTime"⟩]

/-- Example 43 (section 14.2.1), transcribed from the saved text, lines 2763-2768. -/
def dcatEx43 : Graph :=
  [⟨i "ex:Dataset-1", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:Dataset-1", "dcterms:conformsTo", i "http://data.europa.eu/eli/reg/2014/1312/oj"⟩,
   ⟨i "http://data.europa.eu/eli/reg/2014/1312/oj", "rdf:type", i "dcterms:Standard"⟩,
   ⟨i "http://data.europa.eu/eli/reg/2014/1312/oj", "dcterms:title", sl "Commission Regulation (EU) No 1089/2010 of 23 November 2010 implementing Directive 2007/2/EC of the European Parliament and of the Council as regards interoperability of spatial data sets and services" "en"⟩,
   ⟨i "http://data.europa.eu/eli/reg/2014/1312/oj", "dcterms:issued", tl "2010-11-23" "xsd:date"⟩]

/-- Example 44 (section 14.2.1), transcribed from the saved text, lines 2771-2772. -/
def dcatEx44 : Graph :=
  [⟨i "ex:Dataset-2", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:Dataset-2", "dcterms:conformsTo", i "http://www.opengis.net/def/crs/EPSG/0/28992"⟩]

/-- Example 45 (section 14.2.1), transcribed from the saved text, lines 2783-2789. -/
def dcatEx45 : Graph :=
  [⟨i "ex:catalog", "dcat:record", i "ex:record-001"⟩,
   ⟨i "ex:record-001", "rdf:type", i "dcat:CatalogRecord"⟩,
   ⟨i "ex:record-001", "foaf:primaryTopic", i "ex:dataset-001"⟩,
   ⟨i "ex:record-001", "dcterms:issued", tl "2011-12-11" "xsd:date"⟩,
   ⟨i "ex:record-001", "dcterms:conformsTo", i "https://www.w3.org/TR/vocab-dcat/"⟩]

/-- Example 47 (section 14.2.2), transcribed from the saved text, lines 2819-2837. Patches applied to the printed text: 'prov:agent <http://validator.example.org/>\n' -> 'prov:agent <http://validator.example.org/> ;\n'. -/
def dcatEx47 : Graph :=
  [⟨i "ex:Dataset-3", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:Dataset-3", "prov:wasUsedBy", i "ex:testingActivity"⟩,
   ⟨i "ex:testingActivity", "rdf:type", i "prov:Activity"⟩,
   ⟨i "ex:testingActivity", "prov:generated", i "ex:testResult"⟩,
   ⟨b "e47_1", "rdf:type", i "prov:Association"⟩,
   ⟨b "e47_1", "prov:agent", i "http://validator.example.org/"⟩,
   ⟨b "e47_1", "prov:hadPlan", i "ex:conformanceTest"⟩,
   ⟨i "ex:testingActivity", "prov:qualifiedAssociation", b "e47_1"⟩,
   ⟨i "ex:testResult", "rdf:type", i "prov:Entity"⟩,
   ⟨i "ex:testResult", "prov:wasGeneratedBy", i "ex:testingActivity"⟩,
   ⟨i "ex:testResult", "dcterms:type", i "ex:notConformant"⟩,
   ⟨i "ex:conformanceTest", "rdf:type", i "prov:Plan"⟩,
   ⟨i "ex:conformanceTest", "prov:wasDerivedFrom", i "https://www.w3.org/TR/dwbp/"⟩]

/-- Example 48 (section 14.2.2), transcribed from the saved text, lines 2840-2849. -/
def dcatEx48 : Graph :=
  [⟨i "ex:levelOfComplianceToDWBP", "rdf:type", i "dqv:Metric"⟩,
   ⟨i "ex:levelOfComplianceToDWBP", "skos:definition", sl "The degree of compliance to DWBP defined as the percentage of passed compliance tests." "en"⟩,
   ⟨i "ex:levelOfComplianceToDWBP", "dqv:expectedDataType", i "xsd:double"⟩,
   ⟨i "ex:levelOfComplianceToDWBP", "dqv:inDimension", i "iso:compliance"⟩,
   ⟨i "iso:compliance", "rdf:type", i "dqv:Dimension"⟩,
   ⟨i "iso:compliance", "skos:prefLabel", sl "Compliance" "en"⟩,
   ⟨i "iso:compliance", "skos:definition", sl "The degree to which data has attributes that adhere to standards, conventions or regulations in force and similar rules relating to data quality in a specific context of use." "en"⟩,
   ⟨i "iso:compliance", "dqv:inCategory", i "iso:inherentAndSystemDependentDataQuality"⟩,
   ⟨i "iso:inherentAndSystemDependentDataQuality", "rdf:type", i "dqv:Category"⟩,
   ⟨i "iso:inherentAndSystemDependentDataQuality", "skos:prefLabel", sl "Inherent and System-Dependent Data Quality" "en"⟩]

/-- Example 49 (section 14.2.2), transcribed from the saved text, lines 2852-2857. -/
def dcatEx49 : Graph :=
  [⟨i "ex:measurement_complianceToDWBP", "rdf:type", i "dqv:QualityMeasurement"⟩,
   ⟨i "ex:measurement_complianceToDWBP", "dqv:computedOn", i "ex:Dataset"⟩,
   ⟨i "ex:measurement_complianceToDWBP", "dqv:value", tl "50" "xsd:double"⟩,
   ⟨i "ex:measurement_complianceToDWBP", "sdmx-attribute:unitMeasure", i "http://www.wurvoc.org/vocabularies/om-1.8/Percentage"⟩,
   ⟨i "ex:measurement_complianceToDWBP", "dcterms:date", tl "2018-01-10" "xsd:date"⟩,
   ⟨i "ex:measurement_complianceToDWBP", "dqv:isMeasurementOf", i "ex:levelOfComplianceToDWBP"⟩]

/-- Example 50 (section 14.2.3), transcribed from the saved text, lines 2866-2894. Patches applied to the printed text: 'ex:testBP2, ..., ex:testBP35' -> 'ex:testBP2, ex:testBP35'. -/
def dcatEx50 : Graph :=
  [⟨i "ex:assertion", "rdf:type", i "earl:Assertion"⟩,
   ⟨i "ex:assertion", "earl:subject", i "ex:Dataset"⟩,
   ⟨i "ex:assertion", "earl:test", i "ex:conformanceTest"⟩,
   ⟨i "ex:assertion", "earl:result", i "ex:testResult"⟩,
   ⟨i "ex:assertion", "earl:mode", i "earl:automatic"⟩,
   ⟨i "ex:assertion", "earl:assertedBy", i "http://validator.example.org/"⟩,
   ⟨i "ex:assertion", "prov:wasAttributedTo", i "http://validator.example.org/"⟩,
   ⟨i "ex:conformanceTest", "rdf:type", i "earl:TestRequirement"⟩,
   ⟨i "ex:conformanceTest", "rdf:type", i "prov:Plan"⟩,
   ⟨i "ex:conformanceTest", "dcterms:title", sl "Set of conformance test derived from the W3C Data on the Web Best Practices" "en"⟩,
   ⟨i "ex:conformanceTest", "dcterms:hasPart", i "ex:testBP1"⟩,
   ⟨i "ex:conformanceTest", "dcterms:hasPart", i "ex:testBP2"⟩,
   ⟨i "ex:conformanceTest", "dcterms:hasPart", i "ex:testBP35"⟩,
   ⟨i "ex:conformanceTest", "prov:wasDerivedFrom", i "https://www.w3.org/TR/dwbp/"⟩,
   ⟨i "ex:testResult", "rdf:type", i "earl:TestResult"⟩,
   ⟨i "ex:testResult", "dcterms:type", i "ex:conformant"⟩,
   ⟨i "ex:testResult", "prov:wasGeneratedBy", i "ex:testingActivity"⟩,
   ⟨i "ex:testResult", "earl:outcome", i "earl:passed"⟩,
   ⟨i "http://validator.example.org/", "rdf:type", i "earl:Assertor"⟩,
   ⟨i "http://validator.example.org/", "rdf:type", i "prov:Agent"⟩,
   ⟨i "http://validator.example.org/", "dcterms:description", sl "A test execution service that runs conformance test suites." "en"⟩,
   ⟨i "http://validator.example.org/", "dcterms:title", sl "Validator" "en"⟩,
   ⟨i "ex:testingActivity", "rdf:type", i "prov:Activity"⟩,
   ⟨i "ex:testingActivity", "prov:generated", i "ex:assertion"⟩,
   ⟨i "ex:testingActivity", "prov:generated", i "ex:testResult"⟩,
   ⟨i "ex:testingActivity", "prov:use", i "ex:Dataset"⟩,
   ⟨i "ex:testingActivity", "prov:wasAssociatedWith", i "http://validator.example.org/"⟩]

/-- Example 51 (section 14.2.3), transcribed from the saved text, lines 2897-2924. Patches applied to the printed text: 'earl:outcome earl:fail .' -> 'earl:outcome earl:fail'. -/
def dcatEx51 : Graph :=
  [⟨i "ex:assertion1", "rdf:type", i "earl:Assertion"⟩,
   ⟨i "ex:assertion1", "earl:subject", i "ex:Dataset"⟩,
   ⟨i "ex:assertion1", "earl:test", i "ex:testq1"⟩,
   ⟨b "e51_1", "rdf:type", i "earl:TestResult"⟩,
   ⟨b "e51_1", "dcterms:type", i "ex:nonConformant"⟩,
   ⟨b "e51_1", "dcterms:date", tl "2015-09-29T11:50:00+00:00" "xsd:dateTime"⟩,
   ⟨b "e51_1", "dcterms:description", tl "\n <ul xmlns=\"http://www.w3.org/1999/xhtml\">\n <li> test 1 has failed. Some description of the errors found</li>\n </ul>" "rdf:HTML"⟩,
   ⟨b "e51_1", "earl:info", tl "\n <test-method duration-ms=\"47\" finished-at=\"2015-09-29T11:50:00Z\"\n name=\"validate\" signature=\"validate()\" started-at=\"2015-09-29T11:50:00Z\"\n status=\"FAIL\">\n <exception class=\"java.lang.AssertionError\">\n <message>\n Total validation errors found: 2\n </message>\n </exception>\n </test-method>" "rdf:XMLLiteral"⟩,
   ⟨b "e51_1", "earl:outcome", i "earl:fail"⟩,
   ⟨i "ex:assertion1", "earl:result", b "e51_1"⟩,
   ⟨i "ex:assertion1", "earl:mode", i "earl:automatic"⟩]

/-- Example 52 (section 14.2.3), transcribed from the saved text, lines 2927-2957. -/
def dcatEx52 : Graph :=
  [⟨i "ex:errors", "rdf:type", i "dqv:QualityAnnotation"⟩,
   ⟨i "ex:errors", "prov:wasGeneratedBy", i "ex:testingActivity"⟩,
   ⟨i "ex:errors", "oa:hasTarget", i "ex:Dataset"⟩,
   ⟨b "e52_1", "rdf:type", i "oa:TextualBody"⟩,
   ⟨b "e52_1", "rdf:value", tl "\n <test-method duration-ms=\"47\" finished-at=\"2015-09-29T11:50:00Z\"\n name=\"validate\" signature=\"validate()\" started-at=\"2015-09-29T11:50:00Z\"\n status=\"FAIL\">\n <exception class=\"java.lang.AssertionError\">\n <message>\n Total validation errors found: 2\n </message>\n </exception>\n </test-method>" "rdf:XMLLiteral"⟩,
   ⟨b "e52_1", "dc:format", tl "application/xml" "xsd:string"⟩,
   ⟨i "ex:errors", "oa:hasBody", b "e52_1"⟩,
   ⟨i "ex:errors", "oa:motivatedBy", i "dqv:qualityAssessment"⟩,
   ⟨i "ex:errors", "oa:motivatedBy", i "oa:assessing"⟩,
   ⟨i "ex:errors", "dqv:inDimension", i "iso:compliance"⟩,
   ⟨i "ex:testResult", "rdf:type", i "dqv:QualityMetadata"⟩,
   ⟨i "ex:testResult", "dcterms:type", i "http://inspire.ec.europa.eu/metadata-codelist/DegreeOfConformity/conformant"⟩,
   ⟨i "ex:testResult", "prov:wasAttributedTo", i "http://validator.example.org/"⟩,
   ⟨i "ex:testResult", "prov:generatedAtTime", tl "2018-05-27T02:52:02Z" "xsd:dateTime"⟩,
   ⟨i "ex:testResult", "prov:wasGeneratedBy", i "ex:testingActivity"⟩]

/-- Example 53 (section 15.1), transcribed from the saved text, lines 2990-3002. -/
def dcatEx53 : Graph :=
  [⟨i "ex:DS987", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e53_1", "rdf:type", i "prov:Attribution"⟩,
   ⟨b "e53_1", "prov:agent", i "https://www.ala.org.au/"⟩,
   ⟨b "e53_1", "dcat:hadRole", i "urn:example:isotc211/CI_RoleCode/distributor"⟩,
   ⟨i "ex:DS987", "prov:qualifiedAttribution", b "e53_1"⟩,
   ⟨b "e53_2", "rdf:type", i "prov:Attribution"⟩,
   ⟨b "e53_2", "prov:agent", i "https://www.education.gov.au/"⟩,
   ⟨b "e53_2", "dcat:hadRole", i "urn:example:isotc211/CI_RoleCode/funder"⟩,
   ⟨i "ex:DS987", "prov:qualifiedAttribution", b "e53_2"⟩]

/-- Example 54 (section 15.2), transcribed from the saved text, lines 3021-3036. -/
def dcatEx54 : Graph :=
  [⟨i "ex:Test987", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e54_1", "rdf:type", i "dcat:Relationship"⟩,
   ⟨b "e54_1", "dcterms:relation", i "http://dcat.example.org/Original987"⟩,
   ⟨b "e54_1", "dcat:hadRole", i "http://www.iana.org/assignments/relation/original"⟩,
   ⟨i "ex:Test987", "dcat:qualifiedRelation", b "e54_1"⟩,
   ⟨i "ex:Test543L", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e54_2", "rdf:type", i "dcat:Relationship"⟩,
   ⟨b "e54_2", "dcterms:relation", i "http://dcat.example.org/Test543R"⟩,
   ⟨b "e54_2", "dcat:hadRole", i "urn:example:isotc211/DS_AssociationTypeCode/stereoMate"⟩,
   ⟨i "ex:Test543L", "dcat:qualifiedRelation", b "e54_2"⟩]

/-- Example 55 (section C.1), transcribed from the saved text, lines 3244-3255. -/
def dcatEx55 : Graph :=
  [⟨i "ex:d33937", "dcterms:description", sl "A set of RDF graphs representing the International [Chrono]stratigraphic Chart, ..." "en"⟩,
   ⟨i "ex:d33937", "dcterms:identifier", tl "https://doi.org/10.25919/5b4d2b83cbf2d" "xsd:anyURI"⟩,
   ⟨i "ex:d33937", "dcterms:creator", i "https://orcid.org/0000-0002-3884-3420"⟩,
   ⟨i "ex:d33937", "dcterms:relation", i "ex:ChronostratChart2017-02.pdf"⟩,
   ⟨i "ex:d33937", "dcterms:relation", i "ex:ChronostratChart2017-02.jpg"⟩,
   ⟨i "ex:d33937", "dcterms:hasPart", i "ex:timescale.zip"⟩,
   ⟨i "ex:d33937", "dcterms:hasPart", i "ex:d33937-jsonld"⟩,
   ⟨i "ex:d33937", "dcterms:hasPart", i "ex:d33937-nt"⟩,
   ⟨i "ex:d33937", "dcterms:hasPart", i "ex:d33937-rdf"⟩,
   ⟨i "ex:d33937", "dcterms:hasPart", i "ex:d33937-ttl"⟩]

/-- Example 56 (section C.1), transcribed from the saved text, lines 3258-3289. -/
def dcatEx56 : Graph :=
  [⟨i "ex:d33937", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ex:d33937", "dcterms:description", sl "A set of RDF graphs representing the International [Chrono]stratigraphic Chart, ..." "en"⟩,
   ⟨i "ex:d33937", "dcterms:identifier", tl "https://doi.org/10.25919/5b4d2b83cbf2d" "xsd:anyURI"⟩,
   ⟨i "ex:d33937", "dcterms:hasFormat", i "ex:ChronostratChart2017-02.pdf"⟩,
   ⟨i "ex:d33937", "dcterms:hasFormat", i "ex:ChronostratChart2017-02.jpg"⟩,
   ⟨i "ex:d33937", "dcat:distribution", i "ex:timescale.zip"⟩,
   ⟨i "ex:d33937", "dcat:distribution", i "ex:d33937-jsonld"⟩,
   ⟨i "ex:d33937", "dcat:distribution", i "ex:d33937-nt"⟩,
   ⟨i "ex:d33937", "dcat:distribution", i "ex:d33937-rdf"⟩,
   ⟨i "ex:d33937", "dcat:distribution", i "ex:d33937-ttl"⟩,
   ⟨i "ex:d33937-jsonld", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:d33937-jsonld", "dcat:downloadURL", i "ex:isc2017.jsonld"⟩,
   ⟨i "ex:d33937-jsonld", "dcat:byteSize", tl "698039" "xsd:nonNegativeInteger"⟩,
   ⟨i "ex:d33937-jsonld", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/ld+json"⟩,
   ⟨i "ex:d33937-nt", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:d33937-nt", "dcat:downloadURL", i "ex:isc2017.nt"⟩,
   ⟨i "ex:d33937-nt", "dcat:byteSize", tl "2047874" "xsd:nonNegativeInteger"⟩,
   ⟨i "ex:d33937-nt", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/n-triples"⟩,
   ⟨i "ex:d33937-rdf", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:d33937-rdf", "dcat:downloadURL", i "ex:isc2017.rdf"⟩,
   ⟨i "ex:d33937-rdf", "dcat:byteSize", tl "1600569" "xsd:nonNegativeInteger"⟩,
   ⟨i "ex:d33937-rdf", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/rdf+xml"⟩,
   ⟨i "ex:d33937-ttl", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "ex:d33937-ttl", "dcat:downloadURL", i "ex:isc2017.ttl"⟩,
   ⟨i "ex:d33937-ttl", "dcat:byteSize", tl "531703" "xsd:nonNegativeInteger"⟩,
   ⟨i "ex:d33937-ttl", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/turtle"⟩]

/-- Example 57 (section C.1), transcribed from the saved text, lines 3293-3387. -/
def dcatEx57 : Graph :=
  [⟨i "dap:d33937", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "dap:d33937", "dcterms:title", sl "The data" "en"⟩,
   ⟨i "dap:d33937", "dcterms:conformsTo", i "http://resource.geosciml.org/ontology/timescale/gts"⟩,
   ⟨i "dap:d33937", "dcterms:description", sl "A set of RDF graphs representing the International [Chrono]stratigraphic Chart [...]" "en"⟩,
   ⟨i "dap:d33937", "dcterms:identifier", tl "https://doi.org/10.25919/5b4d2b83cbf2d" "xsd:string"⟩,
   ⟨i "dap:d33937", "dcterms:issued", tl "2018-07-07" "xsd:date"⟩,
   ⟨i "dap:d33937", "dcterms:license", i "https://creativecommons.org/licenses/by/4.0/"⟩,
   ⟨i "dap:d33937", "dcterms:publisher", i "http://www.csiro.au"⟩,
   ⟨i "dap:d33937", "dcterms:hasPart", i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg"⟩,
   ⟨i "dap:d33937", "dcterms:hasPart", i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf"⟩,
   ⟨b "e57_1", "rdf:type", i "dcat:Dataset"⟩,
   ⟨b "e57_1", "dcterms:conformsTo", i "https://www.w3.org/TR/owl2-overview/"⟩,
   ⟨b "e57_1", "dcterms:title", sl "The ontology used for the data" "en"⟩,
   ⟨b "e57_1", "dcterms:description", sl "This is an RDF/OWL representation of the GeoSciML Geologic Timescale model ..." "en"⟩,
   ⟨b "e57_1", "dcterms:issued", tl "2011-01-01" "xsd:date"⟩,
   ⟨b "e57_1", "dcterms:modified", tl "2017-04-28" "xsd:date"⟩,
   ⟨b "e57_1", "dcterms:title", tl "Geologic Timescale model" "xsd:string"⟩,
   ⟨b "e57_1", "dcterms:type", i "http://purl.org/adms/assettype/DomainModel"⟩,
   ⟨b "e57_2", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_2", "dcterms:title", sl "RDF/XML representation of the ontology used for the data" "en"⟩,
   ⟨b "e57_2", "dcat:downloadURL", i "http://resource.geosciml.org/ontology/timescale/gts.rdf"⟩,
   ⟨b "e57_2", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/rdf+xml"⟩,
   ⟨b "e57_1", "dcat:distribution", b "e57_2"⟩,
   ⟨b "e57_3", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_3", "dcterms:title", sl "TTL representation of the ontology used for the data" "en"⟩,
   ⟨b "e57_3", "dcat:downloadURL", i "http://resource.geosciml.org/ontology/timescale/gts.ttl"⟩,
   ⟨b "e57_3", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/turtle"⟩,
   ⟨b "e57_1", "dcat:distribution", b "e57_3"⟩,
   ⟨b "e57_4", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_4", "dcterms:title", sl "Webpage describing the ontology used for the data" "en"⟩,
   ⟨b "e57_4", "dcat:downloadURL", i "http://resource.geosciml.org/ontology/timescale/gts.html"⟩,
   ⟨b "e57_4", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/html"⟩,
   ⟨b "e57_1", "dcat:distribution", b "e57_4"⟩,
   ⟨b "e57_1", "dcat:landingPage", i "http://resource.geosciml.org/ontology/timescale/gts"⟩,
   ⟨i "dap:d33937", "dcterms:hasPart", b "e57_1"⟩,
   ⟨b "e57_5", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_5", "dcterms:conformsTo", i "https://www.w3.org/TR/rdf-schema/"⟩,
   ⟨b "e57_5", "dcterms:title", sl "RDF representation of the data" "en"⟩,
   ⟨b "e57_6", "rdf:type", i "dcat:DataService"⟩,
   ⟨b "e57_6", "dcterms:conformsTo", i "https://www.w3.org/TR/sparql11-protocol/"⟩,
   ⟨b "e57_6", "dcterms:title", sl "International Chronostratigraphic Chart hosted at Research Vocabularies Australia" "en"⟩,
   ⟨b "e57_6", "dcterms:description", sl "Service that supports queries to obtain RDF representations of subsets of the data" "en"⟩,
   ⟨b "e57_6", "dcat:endpointURL", i "http://vocabs.ands.org.au/repository/api/sparql/csiro_international-chronostratigraphic-chart_2017"⟩,
   ⟨b "e57_6", "dcat:landingPage", i "https://vocabs.ands.org.au/viewById/196"⟩,
   ⟨b "e57_5", "dcat:accessService", b "e57_6"⟩,
   ⟨i "dap:d33937", "dcat:distribution", b "e57_5"⟩,
   ⟨b "e57_7", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_7", "dcterms:identifier", tl "isc2017.jsonld" "xsd:string"⟩,
   ⟨b "e57_7", "dcterms:title", sl "JSON-LD serialization of the RDF representation of the entire dataset" "en"⟩,
   ⟨b "e57_7", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/ld+json"⟩,
   ⟨i "dap:d33937", "dcat:distribution", b "e57_7"⟩,
   ⟨b "e57_8", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_8", "dcterms:identifier", tl "isc2017.nt" "xsd:string"⟩,
   ⟨b "e57_8", "dcterms:title", sl "N-Triples serialization of the RDF representation of the entire dataset" "en"⟩,
   ⟨b "e57_8", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/n-triples"⟩,
   ⟨i "dap:d33937", "dcat:distribution", b "e57_8"⟩,
   ⟨b "e57_9", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_9", "dcterms:identifier", tl "isc2017.rdf" "xsd:string"⟩,
   ⟨b "e57_9", "dcterms:title", sl "RDF/XML serialization of the RDF representation of the entire dataset" "en"⟩,
   ⟨b "e57_9", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/application/rdf+xml"⟩,
   ⟨i "dap:d33937", "dcat:distribution", b "e57_9"⟩,
   ⟨b "e57_10", "rdf:type", i "dcat:Distribution"⟩,
   ⟨b "e57_10", "dcterms:identifier", tl "isc2017.ttl" "xsd:string"⟩,
   ⟨b "e57_10", "dcterms:title", sl "TTL serialization of the RDF representation of the entire dataset" "en"⟩,
   ⟨b "e57_10", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/turtle"⟩,
   ⟨i "dap:d33937", "dcat:distribution", b "e57_10"⟩,
   ⟨i "dap:d33937", "dcat:landingPage", i "https://data.csiro.au/dap/landingpage?pid=csiro:33937"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg", "rdf:type", i "foaf:Document"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg", "dcterms:type", i "http://purl.org/dc/dcmitype/Image"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg", "dcterms:format", i "http://www.iana.org/assignments/media-types/img/jpeg"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg", "dcterms:description", sl "Coloured image representation of the International Chronostratigraphic Chart" "en"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg", "dcterms:issued", tl "2017-02-01" "xsd:date"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.jpg", "dcterms:title", sl "International Chronostratigraphic Chart" "en"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf", "rdf:type", i "foaf:Document"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf", "dcterms:type", i "http://purl.org/dc/dcmitype/Image"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf", "dcterms:format", i "http://www.iana.org/assignments/media-types/application/pdf"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf", "dcterms:description", sl "Coloured image representation of the International Chronostratigraphic Chart" "en"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf", "dcterms:issued", tl "2017-02-01" "xsd:date"⟩,
   ⟨i "http://stratigraphy.org/ICSchart/ChronostratChart2017-02.pdf", "dcterms:title", sl "International Chronostratigraphic Chart" "en"⟩]

/-- Example 58 (section C.2), transcribed from the saved text, lines 3393-3408. -/
def dcatEx58 : Graph :=
  [⟨i "dap:atnf-P366-2003SEPT", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "dap:atnf-P366-2003SEPT", "dcterms:bibliographicCitation", tl "Burgay, M; McLaughlin, M; Kramer, M; Lyne, A; Joshi, B; Pearce, G; D'Amico, N; Possenti, A; Manchester, R; Camilo, F (2017): Parkes observations for project P366 semester 2003SEPT. v1. CSIRO. Data Collection. https://doi.org/10.4225/08/598dc08d07bb7" "xsd:string"⟩,
   ⟨i "dap:atnf-P366-2003SEPT", "dcterms:title", sl "Parkes observations for project P366 semester 2003SEPT" "en"⟩,
   ⟨i "dap:atnf-P366-2003SEPT", "dcat:landingPage", i "https://data.csiro.au/dap/landingpage?pid=csiro:P366-2003SEPT"⟩,
   ⟨i "dap:atnf-P366-2003SEPT", "prov:wasGeneratedBy", i "dap:P366"⟩,
   ⟨i "dap:P366", "rdf:type", i "prov:Activity"⟩,
   ⟨i "dap:P366", "dcterms:type", i "http://dbpedia.org/resource/Observation"⟩,
   ⟨i "dap:P366", "prov:startedAtTime", tl "2000-11-01" "xsd:date"⟩,
   ⟨i "dap:P366", "prov:used", i "dap:Parkes-radio-telescope"⟩,
   ⟨i "dap:P366", "prov:wasInformedBy", i "dap:ATNF"⟩,
   ⟨i "dap:P366", "rdfs:label", sl "P366 - Parkes multibeam high-latitude pulsar survey" "en"⟩,
   ⟨i "dap:P366", "rdfs:seeAlso", i "https://doi.org/10.1111/j.1365-2966.2006.10100.x"⟩]

/-- Example 59 (section C.3), transcribed from the saved text, lines 3421-3428. -/
def dcatEx59 : Graph :=
  [⟨i "ex:globtherm", "dcterms:title", sl "Data from: GlobTherm, a global database on thermal tolerances for aquatic and terrestrial organisms" "en"⟩,
   ⟨i "ex:globtherm", "dcterms:description", sl "How climate affects species distributions is a longstanding question receiving renewed interest owing to the need to predict the impacts of global warming on biodiversity. Is climate change forcing species to live near their critical thermal limits? Are these limits likely to change through natural selection? These and other important questions can be addressed with models relating geographical distributions of species with climate data, but inferences made with these models are highly contingent on non-climatic factors such as biotic interactions. Improved understanding of climate change effects on species will require extensive analysis of thermal physiological traits, but such data are scarce and scattered. To overcome current limitations, we created the GlobTherm database. The database contains experimentally derived species’ thermal tolerance data currently comprising over 2,000 species of terrestrial, freshwater, intertidal and marine multicellular algae, plants, fungi, and animals. The GlobTherm database will be maintained and curated by iDiv with the aim of expanding it, and enable further investigations on the effects of climate on the distribution of life on Earth." "en"⟩,
   ⟨i "ex:globtherm", "dcterms:identifier", tl "https://doi.org/10.5061/dryad.1cv08" "xsd:anyURI"⟩,
   ⟨i "ex:globtherm", "dcterms:creator", i "https://orcid.org/0000-0002-7883-3577"⟩,
   ⟨i "ex:globtherm", "dcterms:relation", i "https://doi.org/10.5061/dryad.1cv08/6"⟩,
   ⟨i "ex:globtherm", "dcterms:relation", i "https://doi.org/10.5061/dryad.1cv08/7"⟩,
   ⟨i "ex:globtherm", "dcterms:isReferencedBy", i "https://doi.org/10.1038/sdata.2018.22"⟩]

/-- Example 60 (section C.4), transcribed from the saved text, lines 3437-3463. -/
def dcatEx60 : Graph :=
  [⟨i "ex:EEA-CSW-Endpoint", "rdf:type", i "dcat:DataService"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:type", i "http://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceCategory/infoCatalogueService"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:accessRights", i "http://publications.europa.eu/resource/authority/access-right/PUBLIC"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:conformsTo", i "http://www.opengis.net/def/serviceType/ogc/csw"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:description", sl "The EEA public catalogue of spatial datasets references\n the spatial datasets used by the European Environment Agency as well as\n the spatial datasets produced by or for the EEA. In the latter case,\n when datasets are publicly available, a link to the location from where\n they can be downloaded is included in the dataset's metadata. The\n catalogue has been initially populated with the most important spatial\n datasets already available on the data&maps section of the EEA website\n and is currently updated with any newly published spatial dataset." "en"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:identifier", tl "eea-sdi-public-catalogue" "xsd:string"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:issued", tl "2012-01-01" "xsd:date"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:license", i "https://creativecommons.org/licenses/by/2.5/dk/"⟩,
   ⟨b "e60_1", "rdf:type", i "dcterms:Location"⟩,
   ⟨b "e60_1", "dcat:bbox", tl "POLYGON((-180 90,180 90,180 -90,-180 -90,-180 90))" "gsp:wktLiteral"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:spatial", b "e60_1"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:title", sl "European Environment Agency's public catalogue of spatial datasets." "en"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:type", i "http://inspire.ec.europa.eu/metadata-codelist/ResourceType/service"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcterms:type", i "http://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/discovery"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcat:contactPoint", i "ex:EEA"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcat:endpointDescription", i "https://sdi.eea.europa.eu/catalogue/srv/eng/csw?service=CSW&request=GetCapabilities"⟩,
   ⟨i "ex:EEA-CSW-Endpoint", "dcat:endpointURL", i "http://sdi.eea.europa.eu/catalogue/srv/eng/csw"⟩]

/-- Example 61 (section C.4), transcribed from the saved text, lines 3468-3523. -/
def dcatEx61 : Graph :=
  [⟨i "ga-courts:jc", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "ga-courts:jc", "dcterms:description", sl "The dataset contains spatial locations, in point format, of the Australian High Court, Australian Federal Courts and the Australian Magistrates Courts." "en"⟩,
   ⟨b "e61_1", "rdf:type", i "dcterms:Location"⟩,
   ⟨b "e61_1", "dcat:bbox", tl "<http://www.opengis.net/def/crs/EPSG/0/4283> POLYGON((\n -42.885989 115.864566 , -12.460578 115.864566 ,\n -12.460578 153.276835 , -42.885989 153.276835 ,\n -42.885989 115.864566 \n ))" "geosparql:wktLiteral"⟩,
   ⟨i "ga-courts:jc", "dcterms:spatial", b "e61_1"⟩,
   ⟨i "ga-courts:jc", "dcterms:title", sl "Judicial Courts" "en"⟩,
   ⟨i "ga-courts:jc", "dcterms:type", i "http://purl.org/dc/dcmitype/Dataset"⟩,
   ⟨i "ga-courts:jc", "dcat:landingPage", i "https://ecat.ga.gov.au/geonetwork/srv/eng/catalog.search#/metadata/cc365600-294a-597d-e044-00144fdd4fa6"⟩,
   ⟨i "ga-courts:jc-esri", "rdf:type", i "dcat:DataService"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:conformsTo", i "https://developers.arcgis.com/rest/"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:description", sl "This web service provides access to the National Judicial Courts dataset and presents the spatial locations of all the known Australian High Courts, Australian Federal Courts and the Australian Federal Circuit Courts located within Australia, all complemented with feature attribution." "en"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:identifier", tl "2b8540c8-4a43-144d-e053-12a3070a3ff7" "xsd:string"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:title", sl "National Judicial Courts MapServer" "en"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:type", i "http://purl.org/dc/dcmitype/Service"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:type", i "https://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/download"⟩,
   ⟨i "ga-courts:jc-esri", "dcterms:type", i "https://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/view"⟩,
   ⟨i "ga-courts:jc-esri", "dcat:endpointURL", i "http://services.ga.gov.au/gis/rest/services/Judicial_Courts/MapServer"⟩,
   ⟨i "ga-courts:jc-esri", "dcat:landingPage", i "https://ecat.ga.gov.au/geonetwork/srv/eng/catalog.search#/metadata/2b8540c8-4a43-144d-e053-12a3070a3ff7"⟩,
   ⟨i "ga-courts:jc-esri", "dcat:servesDataset", i "ga-courts:jc"⟩,
   ⟨i "ga-courts:jc-wfs", "rdf:type", i "dcat:DataService"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:conformsTo", i "http://www.opengis.net/def/serviceType/ogc/wfs/2.0.0"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:conformsTo", i "http://www.opengis.net/def/serviceType/ogc/wfs/1.1.0"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:conformsTo", i "http://www.opengis.net/def/serviceType/ogc/wfs/1.0.0"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:description", sl "This web service provides access to the National Judicial Courts dataset and presents the spatial locations of all the known Australian High Courts, Australian Federal Courts and the Australian Federal Circuit Courts located within Australia, all complemented with feature attribution." "en"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:identifier", tl "2b8540c8-4a42-144d-e053-12a3070a3ff7" "xsd:string"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:title", sl "National Judicial Courts WFS" "en"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:type", i "http://purl.org/dc/dcmitype/Service"⟩,
   ⟨i "ga-courts:jc-wfs", "dcterms:type", i "https://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/download"⟩,
   ⟨i "ga-courts:jc-wfs", "dcat:endpointDescription", i "http://services.ga.gov.au/gis/services/Judicial_Courts/MapServer/WFSServer?request=GetCapabilities&service=WFS"⟩,
   ⟨i "ga-courts:jc-wfs", "dcat:endpointURL", i "http://services.ga.gov.au/gis/services/Judicial_Courts/MapServer/WFSServer"⟩,
   ⟨i "ga-courts:jc-wfs", "dcat:landingPage", i "https://ecat.ga.gov.au/geonetwork/srv/eng/catalog.search#/metadata/2b8540c8-4a42-144d-e053-12a3070a3ff7"⟩,
   ⟨i "ga-courts:jc-wfs", "dcat:servesDataset", i "ga-courts:jc"⟩,
   ⟨i "ga-courts:jc-wms", "rdf:type", i "dcat:DataService"⟩,
   ⟨i "ga-courts:jc-wms", "dcterms:conformsTo", i "http://www.opengis.net/def/serviceType/ogc/wms/1.3"⟩,
   ⟨i "ga-courts:jc-wms", "dcterms:description", sl "This web service provides access to the National Judicial Courts dataset and presents the spatial locations of all the known Australian High Courts, Australian Federal Courts and the Australian Federal Circuit Courts located within Australia, all complemented with feature attribution." "en"⟩,
   ⟨i "ga-courts:jc-wms", "dcterms:identifier", tl "2b8540c8-4a41-144d-e053-12a3070a3ff7" "xsd:string"⟩,
   ⟨i "ga-courts:jc-wms", "dcterms:title", sl "National Judicial Courts WMS" "en"⟩,
   ⟨i "ga-courts:jc-wms", "dcterms:type", i "http://purl.org/dc/dcmitype/Service"⟩,
   ⟨i "ga-courts:jc-wms", "dcterms:type", i "https://inspire.ec.europa.eu/metadata-codelist/SpatialDataServiceType/view"⟩,
   ⟨i "ga-courts:jc-wms", "dcat:endpointDescription", i "http://services.ga.gov.au/gis/services/Judicial_Courts/MapServer/WMSServer?request=GetCapabilities&service=WMS"⟩,
   ⟨i "ga-courts:jc-wms", "dcat:endpointURL", i "http://services.ga.gov.au/gis/services/Judicial_Courts/MapServer/WMSServer"⟩,
   ⟨i "ga-courts:jc-wms", "dcat:landingPage", i "https://ecat.ga.gov.au/geonetwork/srv/eng/catalog.search#/metadata/2b8540c8-4a41-144d-e053-12a3070a3ff7"⟩,
   ⟨i "ga-courts:jc-wms", "dcat:servesDataset", i "ga-courts:jc"⟩]

/-- Example 62 (section C.5), transcribed from the saved text, lines 3529-3536. -/
def dcatEx62 : Graph :=
  [⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:downloadURL", i "https://mvcr1.opendata.cz/czechpoint/2007.csv.gz"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:license", i "https://data.gov.cz/podmínky-užití/volný-přístup/"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:conformsTo", i "https://mvcr1.opendata.cz/czechpoint/2007.json"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:format", i "http://publications.europa.eu/resource/authority/file-type/CSV"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:compressFormat", i "http://www.iana.org/assignments/media-types/application/gzip"⟩]

/-- Example 63 (section C.5), transcribed from the saved text, lines 3541-3548. -/
def dcatEx63 : Graph :=
  [⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:downloadURL", i "https://mvcr1.opendata.cz/czechpoint/data.tar"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:license", i "https://data.gov.cz/podmínky-užití/volný-přístup/"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:conformsTo", i "https://mvcr1.opendata.cz/czechpoint/2007.json"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:format", i "http://publications.europa.eu/resource/authority/file-type/CSV"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:packageFormat", i "http://publications.europa.eu/resource/authority/file-type/TAR"⟩]

/-- Example 64 (section C.5), transcribed from the saved text, lines 3553-3561. -/
def dcatEx64 : Graph :=
  [⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "rdf:type", i "dcat:Distribution"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:downloadURL", i "https://mvcr1.opendata.cz/czechpoint/data.tar.gz"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:conformsTo", i "https://mvcr1.opendata.cz/czechpoint/2007.json"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:license", i "https://data.gov.cz/podmínky-užití/volný-přístup/"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcterms:format", i "http://publications.europa.eu/resource/authority/file-type/CSV"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:mediaType", i "http://www.iana.org/assignments/media-types/text/csv"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:packageFormat", i "http://publications.europa.eu/resource/authority/file-type/TAR"⟩,
   ⟨i "https://data.gov.cz/zdroj/datová-sada/247025684/22", "dcat:compressFormat", i "http://www.iana.org/assignments/media-types/application/gzip"⟩]

/-- Example 52, the TriG block `ex:testResult { ... }` (lines 2961-2963): the printed block has no subject for its three statements; the subject `urn:missing-subject` is a placeholder. -/
def dcatEx52Block : Graph :=
  [⟨i "urn:missing-subject", "rdf:type", i "dcat:Dataset"⟩,
   ⟨i "urn:missing-subject", "dqv:hasQualityMeasurement", i "ex:measurement_complianceToDWBP"⟩,
   ⟨i "urn:missing-subject", "dqv:hasQualityAnnotation", i "ex:errors"⟩]

/-- Example 52, the final statement about `ex:testingActivity` (lines 2966-2970). -/
def dcatEx52Tail : Graph :=
  [⟨i "ex:testingActivity", "rdf:type", i "prov:Activity"⟩,
   ⟨i "ex:testingActivity", "prov:generated", i "ex:testResult"⟩,
   ⟨i "ex:testingActivity", "prov:use", i "ex:Dataset"⟩,
   ⟨i "ex:testingActivity", "prov:wasAssociatedWith", i "http://validator.example.org/"⟩]

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
