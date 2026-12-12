import Owl2Verify.SemWeb.Full.OrgDcat.Check

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.Dcat
  Complete Lean translation of "Data Catalog Vocabulary (DCAT) - Version 3" (W3C Recommendation
  22 August 2024, https://www.w3.org/TR/vocab-dcat-3/) together with the ontology file
  http://www.w3.org/ns/dcat (Turtle).  The DCAT 3 errata page lists no open erratum on version 3
  (it only lists DCAT 2 headings with no entries).

  Layout, in document order
  * §3   namespace tables
  * §4   conformance and profiles (generic definitions in `Check`, instantiated here)
  * §6   `dcatDocDcat` (tables of §6.3-6.17 for DCAT-namespace terms), `dcatDocExternal` (the
         convenience statements about external terms; "MUST NOT be considered normative", §6.2.2),
         `dcatFile` (every axiom of the Turtle file), comparison document/file
  * §6.8.9 property chain axiom `accessService / endpointURL ⊑ accessURL`
  * §7   inverse-property table and the rule "MAY be used only in addition ... MUST NOT replace"
  * §5.2, 6.3.1, 6.4, 6.5, 6.8.9, 6.6, 11, 12, 6.17 usage constraints as checks over graphs
  * examples of §5, §10, §11, §12, §15, §C
  Non-normative sections (1, 2, 5 prose, 8, 9, 10, 13, 14, 16, 18, appendices A-B) are mirrored
  only where they state formal content (examples, recommendations phrased with RFC 2119 words).
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

/-- §3.1 Normative namespaces. -/
def dcatPrefixes : List (String × String) :=
  [("adms", "http://www.w3.org/ns/adms#"), ("dc", "http://purl.org/dc/elements/1.1/"),
   ("dcat", "http://www.w3.org/ns/dcat#"), ("dcterms", "http://purl.org/dc/terms/"),
   ("dctype", "http://purl.org/dc/dcmitype/"), ("foaf", "http://xmlns.com/foaf/0.1/"),
   ("locn", "http://www.w3.org/ns/locn#"), ("odrl", "http://www.w3.org/ns/odrl/2/"),
   ("owl", "http://www.w3.org/2002/07/owl#"), ("prov", "http://www.w3.org/ns/prov#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"), ("spdx", "http://spdx.org/rdf/terms#"),
   ("time", "http://www.w3.org/2006/time#"), ("vcard", "http://www.w3.org/2006/vcard/ns#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#")]

/-- §3.2 Non-normative namespaces (used in examples and guidelines only). -/
def dcatPrefixesNonNormative : List (String × String) :=
  [("dqv", "http://www.w3.org/ns/dqv#"), ("earl", "http://www.w3.org/ns/earl#"),
   ("geosparql", "http://www.opengis.net/ont/geosparql#"), ("oa", "http://www.w3.org/ns/oa#"),
   ("pav", "http://purl.org/pav/"),
   ("sdmx-attribute", "http://purl.org/linked-data/sdmx/2009/attribute#"),
   ("sdo", "https://schema.org/"), ("xhv", "http://www.w3.org/1999/xhtml/vocab#")]

private abbrev N := ClassExpr.named
private def dom (p c : IRI) : Axiom := .domain p (N c)
private def rng (p c : IRI) : Axiom := .range p (N c)
private def sub (c d : IRI) : Axiom := .subClassOf c (N d)
private def subP (p q : IRI) : Axiom := .subPropertyOf p q
private def inv (p q : IRI) : Axiom := .inverseOf p q

/-- §6.4.7 etc.: "rdfs:Literal encoded using ... ISO 8601 ... and typed using the appropriate XML
    Schema datatype (xsd:gYear, xsd:gYearMonth, xsd:date, or xsd:dateTime)". -/
def dateRange : ClassExpr :=
  .union (.union (N "xsd:gYear") (N "xsd:gYearMonth")) (.union (N "xsd:date") (N "xsd:dateTime"))

/-- §5.1 / §6: the nine classes defined in the DCAT namespace. -/
def dcatClasses : List IRI :=
  ["dcat:Catalog", "dcat:Resource", "dcat:CatalogRecord", "dcat:Dataset", "dcat:DatasetSeries",
   "dcat:Distribution", "dcat:DataService", "dcat:Relationship", "dcat:Role"]

/-- §6: the 37 properties of the DCAT namespace that have a section of their own. -/
def dcatProperties : List IRI :=
  ["dcat:themeTaxonomy", "dcat:resource", "dcat:dataset", "dcat:service", "dcat:catalog",
   "dcat:record", "dcat:contactPoint", "dcat:theme", "dcat:qualifiedRelation", "dcat:keyword",
   "dcat:landingPage", "dcat:previousVersion", "dcat:hasVersion", "dcat:hasCurrentVersion",
   "dcat:version", "dcat:first", "dcat:last", "dcat:prev", "dcat:distribution", "dcat:inSeries",
   "dcat:spatialResolutionInMeters", "dcat:temporalResolution", "dcat:accessURL",
   "dcat:accessService", "dcat:downloadURL", "dcat:byteSize", "dcat:mediaType",
   "dcat:compressFormat", "dcat:packageFormat", "dcat:endpointURL", "dcat:endpointDescription",
   "dcat:servesDataset", "dcat:hadRole", "dcat:startDate", "dcat:endDate", "dcat:bbox",
   "dcat:centroid"]

/-- §7: the inverse properties supported in DCAT, as (property of §6, inverse). -/
def inverseTable : List (IRI × IRI) :=
  [("dcat:prev", "dcat:next"), ("dcat:previousVersion", "dcat:nextVersion"),
   ("dcat:distribution", "dcat:isDistributionOf"), ("dcterms:hasPart", "dcterms:isPartOf"),
   ("dcat:resource", "dcat:inCatalog"), ("dcterms:replaces", "dcterms:isReplacedBy"),
   ("dcterms:isReferencedBy", "dcterms:references"), ("dcat:hasVersion", "dcat:isVersionOf"),
   ("dcat:inSeries", "dcat:seriesMember"), ("foaf:primaryTopic", "foaf:isPrimaryTopicOf"),
   ("prov:wasGeneratedBy", "prov:generated")]

/-- §7 table as inverse axioms. -/
def inverseTableAxioms : Ontology := inverseTable.map fun pq => .inverseOf pq.1 pq.2

/-- §6.8.9: "dcat:accessURL matches the property-chain dcat:accessService/dcat:endpointURL.
    In the RDF representation of DCAT this is axiomatized as an OWL property-chain axiom." -/
def accessURLChain : Axiom := .chain ["dcat:accessService", "dcat:endpointURL"] "dcat:accessURL"

/-! ## §6 as published: DCAT-namespace terms -/

/-- §6.3 Class Catalog and §6.3.1-6.3.7 properties. -/
def docCatalog : Ontology :=
  [.declClass "dcat:Catalog", sub "dcat:Catalog" "dcat:Dataset",
   .declProp "dcat:themeTaxonomy" .rdfProperty, dom "dcat:themeTaxonomy" "dcat:Catalog",
   rng "dcat:themeTaxonomy" "rdfs:Resource",
   .declProp "dcat:resource" .rdfProperty, subP "dcat:resource" "dcterms:hasPart",
   dom "dcat:resource" "dcat:Catalog", rng "dcat:resource" "dcat:Resource",
   .declProp "dcat:dataset" .rdfProperty, subP "dcat:dataset" "dcat:resource",
   dom "dcat:dataset" "dcat:Catalog", rng "dcat:dataset" "dcat:Dataset",
   .declProp "dcat:service" .rdfProperty, subP "dcat:service" "dcat:resource",
   dom "dcat:service" "dcat:Catalog", rng "dcat:service" "dcat:DataService",
   .declProp "dcat:catalog" .rdfProperty, subP "dcat:catalog" "dcat:resource",
   dom "dcat:catalog" "dcat:Catalog", rng "dcat:catalog" "dcat:Catalog",
   .declProp "dcat:record" .rdfProperty, dom "dcat:record" "dcat:Catalog",
   rng "dcat:record" "dcat:CatalogRecord"]

/-- §6.4 Class Resource and the DCAT-namespace properties of §6.4.3, 6.4.12, 6.4.15, 6.4.16,
    6.4.17, 6.4.24-6.4.28, 6.4.31-6.4.33.  `dcat:theme` is "owl:ObjectProperty" with no range
    ("drops its range"). -/
def docResource : Ontology :=
  [.declClass "dcat:Resource",
   .declProp "dcat:contactPoint" .rdfProperty, rng "dcat:contactPoint" "vcard:Kind",
   .declProp "dcat:theme" .object, subP "dcat:theme" "dcterms:subject",
   .declProp "dcat:qualifiedRelation" .rdfProperty, subP "dcat:qualifiedRelation" "prov:qualifiedInfluence",
   dom "dcat:qualifiedRelation" "dcat:Resource", rng "dcat:qualifiedRelation" "dcat:Relationship",
   .declProp "dcat:keyword" .rdfProperty, rng "dcat:keyword" "rdfs:Literal",
   .declProp "dcat:landingPage" .rdfProperty, subP "dcat:landingPage" "foaf:page",
   rng "dcat:landingPage" "foaf:Document",
   .declProp "dcat:previousVersion" .rdfProperty, .equivProp "dcat:previousVersion" "pav:previousVersion",
   subP "dcat:previousVersion" "prov:wasRevisionOf",
   .declProp "dcat:hasVersion" .rdfProperty, .equivProp "dcat:hasVersion" "pav:hasVersion",
   subP "dcat:hasVersion" "dcterms:hasVersion", subP "dcat:hasVersion" "prov:generalizationOf",
   .declProp "dcat:hasCurrentVersion" .rdfProperty,
   .equivProp "dcat:hasCurrentVersion" "pav:hasCurrentVersion",
   subP "dcat:hasCurrentVersion" "pav:hasVersion",
   .declProp "dcat:version" .rdfProperty, .equivProp "dcat:version" "pav:version",
   rng "dcat:version" "rdfs:Literal",
   .declProp "dcat:first" .rdfProperty, subP "dcat:first" "xhv:first",
   .declProp "dcat:last" .rdfProperty, subP "dcat:last" "xhv:last",
   .declProp "dcat:prev" .rdfProperty, subP "dcat:prev" "xhv:prev"]

/-- §6.5 CatalogRecord (the prose states: "foaf:primaryTopic property is functional: each
    catalog record can have at most one primary topic"; the functional axiom is in
    `dcatDocExternal`), §6.6 Dataset and properties, §6.7 DatasetSeries.
    `dcat:spatialResolutionInMeters`/`temporalResolution`: ranges of §6.6.5 and 6.6.7. -/
def docDataset : Ontology :=
  [.declClass "dcat:CatalogRecord", .declClass "dcat:Dataset", sub "dcat:Dataset" "dcat:Resource",
   .declProp "dcat:distribution" .rdfProperty, subP "dcat:distribution" "dcterms:relation",
   dom "dcat:distribution" "dcat:Dataset", rng "dcat:distribution" "dcat:Distribution",
   .declProp "dcat:inSeries" .rdfProperty, rng "dcat:inSeries" "dcat:DatasetSeries",
   subP "dcat:inSeries" "dcterms:isPartOf",
   .declProp "dcat:spatialResolutionInMeters" .rdfProperty,
   rng "dcat:spatialResolutionInMeters" "xsd:decimal",
   .declProp "dcat:temporalResolution" .rdfProperty, rng "dcat:temporalResolution" "xsd:duration",
   .declClass "dcat:DatasetSeries", sub "dcat:DatasetSeries" "dcat:Dataset"]

/-- §6.8 Distribution and properties (§6.8.9-6.8.19), §6.9 DataService and its properties. -/
def docDistribution : Ontology :=
  [.declClass "dcat:Distribution",
   .declProp "dcat:accessURL" .rdfProperty, dom "dcat:accessURL" "dcat:Distribution",
   rng "dcat:accessURL" "rdfs:Resource", accessURLChain,
   .declProp "dcat:accessService" .rdfProperty, rng "dcat:accessService" "dcat:DataService",
   .declProp "dcat:downloadURL" .rdfProperty, dom "dcat:downloadURL" "dcat:Distribution",
   rng "dcat:downloadURL" "rdfs:Resource",
   .declProp "dcat:byteSize" .rdfProperty, dom "dcat:byteSize" "dcat:Distribution",
   rng "dcat:byteSize" "rdfs:Literal",
   .declProp "dcat:mediaType" .rdfProperty, subP "dcat:mediaType" "dcterms:format",
   dom "dcat:mediaType" "dcat:Distribution", rng "dcat:mediaType" "dcterms:MediaType",
   .declProp "dcat:compressFormat" .rdfProperty, rng "dcat:compressFormat" "dcterms:MediaType",
   .declProp "dcat:packageFormat" .rdfProperty, rng "dcat:packageFormat" "dcterms:MediaType",
   .declClass "dcat:DataService", sub "dcat:DataService" "dcat:Resource",
   sub "dcat:DataService" "dctype:Service",
   .declProp "dcat:endpointURL" .rdfProperty, dom "dcat:endpointURL" "dcat:DataService",
   rng "dcat:endpointURL" "rdfs:Resource",
   .declProp "dcat:endpointDescription" .rdfProperty,
   dom "dcat:endpointDescription" "dcat:DataService", rng "dcat:endpointDescription" "rdfs:Resource",
   .declProp "dcat:servesDataset" .rdfProperty, rng "dcat:servesDataset" "dcat:Dataset"]

/-- §6.13 Relationship, hadRole, §6.14 Role, §6.15 startDate/endDate, §6.16 bbox/centroid.
    `endDate` has "Range: rdfs:Literal encoded using ... ISO 8601" (the document's list of
    datatypes is cut short there: see Observations); `dateRange` is used for both. -/
def docOther : Ontology :=
  [.declClass "dcat:Relationship", sub "dcat:Relationship" "prov:EntityInfluence",
   .declProp "dcat:hadRole" .rdfProperty,
   .domain "dcat:hadRole" (.union (N "prov:Attribution") (N "dcat:Relationship")),
   rng "dcat:hadRole" "dcat:Role",
   .declClass "dcat:Role", sub "dcat:Role" "skos:Concept",
   .declProp "dcat:startDate" .rdfProperty, dom "dcat:startDate" "dcterms:PeriodOfTime",
   .range "dcat:startDate" dateRange,
   .declProp "dcat:endDate" .rdfProperty, dom "dcat:endDate" "dcterms:PeriodOfTime",
   .range "dcat:endDate" dateRange,
   .declProp "dcat:bbox" .rdfProperty, rng "dcat:bbox" "rdfs:Literal",
   .declProp "dcat:centroid" .rdfProperty, rng "dcat:centroid" "rdfs:Literal"]

/-- All DCAT-namespace statements of §6. -/
def dcatDocDcat : Ontology :=
  docCatalog ++ docResource ++ docDataset ++ docDistribution ++ docOther

/-- §6.8.13: for a Distribution `dcat:spatialResolutionInMeters` has "Range: xsd:decimal or
    xsd:double" (a context-dependent range, kept apart from `dcatDocDcat`; see Observations). -/
def docDistributionSpatialRange : Axiom :=
  .range "dcat:spatialResolutionInMeters" (.union (N "xsd:decimal") (N "xsd:double"))

/-- §6.2.2 and §6: statements about terms outside the DCAT namespace.  "MUST NOT be considered
    normative" (§6.2.2): mirrored for completeness and used for validation only. -/
def dcatDocExternal : Ontology :=
  [-- §6.3.1, §6.5.5
   rng "foaf:homepage" "foaf:Document", .inverseFunctional "foaf:homepage",
   .functional "foaf:primaryTopic",
   -- §6.4: terms of dcterms / prov / odrl / adms
   rng "dcterms:accessRights" "dcterms:RightsStatement", rng "dcterms:conformsTo" "dcterms:Standard",
   rng "dcterms:creator" "foaf:Agent", rng "dcterms:description" "rdfs:Literal",
   rng "dcterms:title" "rdfs:Literal", .range "dcterms:issued" dateRange,
   .range "dcterms:modified" dateRange, rng "dcterms:language" "dcterms:LinguisticSystem",
   rng "dcterms:identifier" "rdfs:Literal", subP "dcterms:type" "dc:type", rng "dcterms:type" "rdfs:Class",
   rng "dcterms:license" "dcterms:LicenseDocument", rng "dcterms:rights" "dcterms:RightsStatement",
   rng "odrl:hasPolicy" "odrl:Policy", subP "dcterms:replaces" "dcterms:relation",
   subP "prov:qualifiedAttribution" "prov:qualifiedInfluence",
   dom "prov:qualifiedAttribution" "prov:Entity", rng "prov:qualifiedAttribution" "prov:Attribution",
   rng "adms:versionNotes" "rdfs:Literal", rng "adms:status" "skos:Concept",
   -- §6.6
   rng "dcterms:accrualPeriodicity" "dcterms:Frequency", rng "dcterms:spatial" "dcterms:Location",
   rng "dcterms:temporal" "dcterms:PeriodOfTime", dom "prov:wasGeneratedBy" "prov:Entity",
   rng "prov:wasGeneratedBy" "prov:Activity",
   -- §6.8
   rng "dcterms:format" "dcterms:MediaTypeOrExtent", rng "spdx:checksum" "spdx:Checksum",
   -- §6.12
   sub "foaf:Person" "foaf:Agent", sub "foaf:Organization" "foaf:Agent",
   -- §6.15-6.17
   rng "time:hasBeginning" "time:Instant", rng "time:hasEnd" "time:Instant",
   rng "locn:geometry" "locn:Geometry",
   dom "spdx:algorithm" "spdx:Checksum", rng "spdx:algorithm" "spdx:ChecksumAlgorithm",
   dom "spdx:checksumValue" "spdx:Checksum", rng "spdx:checksumValue" "xsd:hexBinary"]

/-- Everything §6 states (DCAT terms and the convenience statements). -/
def dcatDoc : Ontology := dcatDocDcat ++ dcatDocExternal

/-! ## The ontology file http://www.w3.org/ns/dcat -/

/-- All axioms of the Turtle file for the DCAT namespace (annotations -- labels, comments,
    definitions, `rdfs:isDefinedBy`, ontology metadata -- are not modelled).  The six inverse
    properties are NOT declared in the file (they appear only in `owl:inverseOf` statements);
    `foaf:homepage` and `foaf:primaryTopic` are declared object properties "so that Protege loads
    DCAT 3 without errors". -/
def dcatFile : Ontology :=
  [-- classes
   .declClass "dcat:Catalog", sub "dcat:Catalog" "dcat:Dataset",
   .declClass "dcat:CatalogRecord",
   .subClassOf "dcat:CatalogRecord" (.allValuesFrom "foaf:primaryTopic" (N "dcat:Resource")),
   .subClassOf "dcat:CatalogRecord" (.card "foaf:primaryTopic" 1),
   .declClass "dcat:DataService", sub "dcat:DataService" "dctype:Service",
   sub "dcat:DataService" "dcat:Resource",
   .declClass "dcat:Dataset", sub "dcat:Dataset" "dcat:Resource",
   .declClass "dcat:DatasetSeries", sub "dcat:DatasetSeries" "dcat:Dataset",
   .declClass "dcat:Distribution", .declClass "dcat:Relationship", .declClass "dcat:Resource",
   .declClass "dcat:Role", sub "dcat:Role" "skos:Concept",
   -- properties
   .declProp "dcat:accessService" .object, rng "dcat:accessService" "dcat:DataService",
   .declProp "dcat:accessURL" .object, accessURLChain, dom "dcat:accessURL" "dcat:Distribution",
   rng "dcat:accessURL" "rdfs:Resource",
   .declProp "dcat:bbox" .datatype, dom "dcat:bbox" "dcterms:Location", rng "dcat:bbox" "rdfs:Literal",
   .declProp "dcat:byteSize" .datatype, dom "dcat:byteSize" "dcat:Distribution",
   rng "dcat:byteSize" "rdfs:Literal",
   .declProp "dcat:catalog" .object, dom "dcat:catalog" "dcat:Catalog", rng "dcat:catalog" "dcat:Catalog",
   subP "dcat:catalog" "dcat:resource",
   .declProp "dcat:centroid" .datatype, dom "dcat:centroid" "dcterms:Location",
   rng "dcat:centroid" "rdfs:Literal",
   .declProp "dcat:compressFormat" .object, dom "dcat:compressFormat" "dcat:Distribution",
   rng "dcat:compressFormat" "dcterms:MediaType", subP "dcat:compressFormat" "dcterms:format",
   .declProp "dcat:contactPoint" .object, rng "dcat:contactPoint" "vcard:Kind",
   .declProp "dcat:dataset" .object, dom "dcat:dataset" "dcat:Catalog", rng "dcat:dataset" "dcat:Dataset",
   subP "dcat:dataset" "dcat:resource",
   .declProp "dcat:distribution" .object, dom "dcat:distribution" "dcat:Dataset",
   rng "dcat:distribution" "dcat:Distribution", subP "dcat:distribution" "dcterms:relation",
   .declProp "dcat:downloadURL" .object, dom "dcat:downloadURL" "dcat:Distribution",
   rng "dcat:downloadURL" "rdfs:Resource",
   .declProp "dcat:endDate" .datatype, dom "dcat:endDate" "dcterms:PeriodOfTime",
   rng "dcat:endDate" "rdfs:Literal",
   .declProp "dcat:endpointDescription" .object, dom "dcat:endpointDescription" "dcat:DataService",
   .declProp "dcat:endpointURL" .object, dom "dcat:endpointURL" "dcat:DataService",
   rng "dcat:endpointURL" "rdfs:Resource",
   .declProp "dcat:first" .object, subP "dcat:first" "xhv:first",
   .declProp "dcat:hasCurrentVersion" .object, .equivProp "dcat:hasCurrentVersion" "pav:hasCurrentVersion",
   subP "dcat:hasCurrentVersion" "pav:hasVersion",
   .declProp "dcat:hasVersion" .object, .equivProp "dcat:hasVersion" "pav:hasVersion",
   subP "dcat:hasVersion" "dcterms:hasVersion", subP "dcat:hasVersion" "prov:generalizationOf",
   .declProp "dcat:hadRole" .object,
   .domain "dcat:hadRole" (.union (N "prov:Attribution") (N "dcat:Relationship")),
   rng "dcat:hadRole" "dcat:Role",
   inv "dcat:isDistributionOf" "dcat:distribution", inv "dcat:isVersionOf" "dcat:hasVersion",
   inv "dcat:inCatalog" "dcat:resource",
   .declProp "dcat:inSeries" .object, subP "dcat:inSeries" "dcterms:isPartOf",
   .declProp "dcat:keyword" .datatype, rng "dcat:keyword" "rdfs:Literal",
   .declProp "dcat:landingPage" .object, rng "dcat:landingPage" "foaf:Document",
   subP "dcat:landingPage" "foaf:page",
   .declProp "dcat:last" .object, subP "dcat:last" "xhv:last",
   .declProp "dcat:mediaType" .object, dom "dcat:mediaType" "dcat:Distribution",
   rng "dcat:mediaType" "dcterms:MediaType", subP "dcat:mediaType" "dcterms:format",
   inv "dcat:next" "dcat:prev", inv "dcat:nextVersion" "dcat:previousVersion",
   .declProp "dcat:packageFormat" .object, dom "dcat:packageFormat" "dcat:Distribution",
   rng "dcat:packageFormat" "dcterms:MediaType", subP "dcat:packageFormat" "dcterms:format",
   .declProp "dcat:prev" .object, subP "dcat:prev" "xhv:prev",
   .declProp "dcat:previousVersion" .object, .equivProp "dcat:previousVersion" "pav:previousVersion",
   subP "dcat:previousVersion" "prov:wasRevisionOf",
   .declProp "dcat:qualifiedRelation" .object, dom "dcat:qualifiedRelation" "dcat:Resource",
   rng "dcat:qualifiedRelation" "dcat:Relationship",
   .declProp "dcat:record" .object, dom "dcat:record" "dcat:Catalog",
   rng "dcat:record" "dcat:CatalogRecord",
   .declProp "dcat:resource" .object, dom "dcat:resource" "dcat:Catalog",
   rng "dcat:resource" "dcat:Resource", subP "dcat:resource" "dcterms:hasPart",
   inv "dcat:seriesMember" "dcat:inSeries",
   .declProp "dcat:servesDataset" .object, dom "dcat:servesDataset" "dcat:DataService",
   rng "dcat:servesDataset" "dcat:Dataset",
   .declProp "dcat:service" .object, dom "dcat:service" "dcat:Catalog",
   rng "dcat:service" "dcat:DataService", subP "dcat:service" "dcat:resource",
   .declProp "dcat:spatialResolutionInMeters" .datatype, rng "dcat:spatialResolutionInMeters" "xsd:decimal",
   .declProp "dcat:startDate" .datatype, dom "dcat:startDate" "dcterms:PeriodOfTime",
   rng "dcat:startDate" "rdfs:Literal",
   .declProp "dcat:temporalResolution" .datatype, rng "dcat:temporalResolution" "xsd:duration",
   .declProp "dcat:theme" .object, subP "dcat:theme" "dcterms:subject",
   .declProp "dcat:themeTaxonomy" .object, dom "dcat:themeTaxonomy" "dcat:Catalog",
   rng "dcat:themeTaxonomy" "rdfs:Resource",
   .declProp "dcat:version" .datatype, .equivProp "dcat:version" "pav:version",
   .declProp "foaf:homepage" .object, .declProp "foaf:primaryTopic" .object]

/-- Statements added so that the examples can be validated against the document's own
    constraints: the document statements that the file lacks (see `docNotInFile`). -/
def dcatCheckOnt : Ontology := dcatFile ++ dcatDocExternal ++ dcatDocDcat

/-- Datatype oracle for DCAT validation: external classes (`foaf:*`, `dcterms:*`, `vcard:*`,
    ...) need not be explicitly typed, DCAT's own classes must.  The class `locn:Geometry` admits
    literal members: 6.16.1 usage note "The range of this property (locn:Geometry) allows for any
    type of geometry specification. E.g., the geometry could be encoded by a literal, as WKT"
    (and the change log: "it can be used with either geometry literals or classes"); so a literal
    value of `locn:geometry` satisfies the range (second correction pass, XVOC-18). -/
def dcatDatatypes : Datatypes :=
  { basicDatatypes with
    implicitOk := fun c => !(c.startsWith "dcat:")
    literalOk := fun c l => c == "locn:Geometry" && l.isLit }

/-! ## Document versus file -/

/-- Symmetry-insensitive membership (the file states some inverses reversed). -/
def axEquiv (a b : Axiom) : Bool :=
  a == b || (match a, b with
    | .inverseOf p q, .inverseOf p' q' => p == q' && q == p'
    | _, _ => false)

def stated (o : Ontology) (ax : Axiom) : Bool := o.any (axEquiv ax)

/-- Non-declaration axioms about DCAT-namespace terms stated by §6 and absent from the file. -/
def docNotInFile : Ontology :=
  dcatDocDcat.filter fun ax => !(stated dcatFile ax) && (match ax with
    | .declClass _ => false | .declProp _ _ => false | _ => true)

/-- Non-declaration axioms of the file absent from §6. -/
def fileNotInDoc : Ontology :=
  dcatFile.filter fun ax => !(stated dcatDocDcat ax) && (match ax with
    | .declClass _ => false | .declProp _ _ => false | _ => true)

/-- Document statements missing from the file (computed): `qualifiedRelation ⊑
    prov:qualifiedInfluence`, the range `rdfs:Literal` of `version`, the range
    `dcat:DatasetSeries` of `inSeries`, the (trivial) range `rdfs:Resource` of
    `endpointDescription`, `Relationship ⊑ prov:EntityInfluence`, and the date-datatype ranges of
    `startDate`/`endDate` (the file says only `rdfs:Literal`). -/
theorem docNotInFile_eq : docNotInFile =
    [subP "dcat:qualifiedRelation" "prov:qualifiedInfluence",
     rng "dcat:version" "rdfs:Literal",
     rng "dcat:inSeries" "dcat:DatasetSeries", rng "dcat:endpointDescription" "rdfs:Resource",
     sub "dcat:Relationship" "prov:EntityInfluence",
     .range "dcat:startDate" dateRange, .range "dcat:endDate" dateRange] := by
  decide +kernel

/-- Statements of the file absent from §6 (computed): the restrictions on `CatalogRecord`, the
    domains of `bbox`, `centroid`, `compressFormat`, `packageFormat`, `servesDataset`, the
    sub-properties of `dcterms:format`, the Literal ranges of `startDate`/`endDate`, and the six
    inverse axioms of §7. -/
theorem fileNotInDoc_length : fileNotInDoc.length = 17 := by decide +kernel

/-- §6: every DCAT class and property of the document is declared in the file; the file declares
    nothing in the DCAT namespace beyond the document's terms and the six inverses (which it
    mentions without declaring). -/
theorem terms_declared :
    dcatClasses.all (fun c => dcatFile.contains (.declClass c) && dcatDocDcat.contains (.declClass c)) = true
    ∧ dcatProperties.all (fun p => dcatFile.any (fun ax => match ax with
        | .declProp q _ => q == p | _ => false)
        && dcatDocDcat.any (fun ax => match ax with | .declProp q _ => q == p | _ => false)) = true := by
  decide +kernel

theorem file_declares_only_document_terms :
    dcatFile.all (fun ax => match ax with
      | .declClass c => dcatClasses.contains c
      | .declProp p _ => dcatProperties.contains p || p == "foaf:homepage" || p == "foaf:primaryTopic"
      | _ => true) = true := by
  decide +kernel

theorem term_counts : dcatClasses.length = 9 ∧ dcatProperties.length = 37 := by decide +kernel

/-- §7: the inverse axioms of the file are among the rows of the table (up to symmetry), and all
    rows whose both terms are in the DCAT namespace appear in the file. -/
theorem inverse_table_vs_file :
    (dcatFile.all fun ax => match ax with
      | .inverseOf p q => inverseTableAxioms.any (axEquiv (.inverseOf p q))
      | _ => true) = true
    ∧ (inverseTable.all fun pq => !(pq.1.startsWith "dcat:") || stated dcatFile (.inverseOf pq.1 pq.2)) = true := by
  decide +kernel

/-- §7 table has 11 rows, 6 of which the file states; the other 5 (dcterms, foaf, prov) concern
    external vocabularies. -/
theorem inverse_table_sizes :
    inverseTable.length = 11
    ∧ (inverseTable.filter fun pq => stated dcatFile (.inverseOf pq.1 pq.2)).length = 6 := by
  decide +kernel

/-- §7: the six inverse properties are used in `owl:inverseOf` statements of the file but never
    declared there (no `declProp`). -/
theorem inverses_undeclared :
    ["dcat:next", "dcat:nextVersion", "dcat:isDistributionOf", "dcat:isVersionOf", "dcat:inCatalog",
     "dcat:seriesMember"].all (fun p => !(dcatFile.any fun ax => match ax with
        | .declProp q _ => q == p | _ => false)) = true := by
  decide +kernel

/-! ## Semantic consequences of the file stated in the prose -/

private theorem sub_trans {α : Type} (I : Interp α) (a b c : IRI)
    (h1 : (Axiom.subClassOf a (.named b)).Sat I) (h2 : (Axiom.subClassOf b (.named c)).Sat I) :
    (Axiom.subClassOf a (.named c)).Sat I := fun x hx => h2 x (h1 x hx)

/-- §5.1: "dcat:Resource ... is the parent class of dcat:Dataset, dcat:DataService and
    dcat:Catalog": `Catalog ⊑ Resource` follows from `Catalog ⊑ Dataset ⊑ Resource`. -/
theorem catalog_subclass_resource : OntEntails dcatFile (sub "dcat:Catalog" "dcat:Resource") := by
  intro α I hm
  exact sub_trans I _ "dcat:Dataset" _ (hm _ (by decide +kernel)) (hm _ (by decide +kernel))

/-- §12.1: "a dataset series ... defined as a subclass of dcat:Dataset" hence of Resource. -/
theorem series_subclass_resource : OntEntails dcatFile (sub "dcat:DatasetSeries" "dcat:Resource") := by
  intro α I hm
  exact sub_trans I _ "dcat:Dataset" _ (hm _ (by decide +kernel)) (hm _ (by decide +kernel))

/-- §11.1.1: `dcat:hasCurrentVersion` is a "subproperty of dcat:hasVersion": via
    `pav:hasVersion ≡ dcat:hasVersion`. -/
theorem currentVersion_sub_hasVersion :
    OntEntails dcatFile (subP "dcat:hasCurrentVersion" "dcat:hasVersion") := by
  intro α I hm x y h
  have h1 := hm (subP "dcat:hasCurrentVersion" "pav:hasVersion") (by decide +kernel) x y h
  exact (hm (.equivProp "dcat:hasVersion" "pav:hasVersion") (by decide +kernel) x y).2 h1

/-- §6.3.3: `dcat:dataset ⊑ dcterms:hasPart` (through `dcat:resource`). -/
theorem dataset_sub_hasPart : OntEntails dcatFile (subP "dcat:dataset" "dcterms:hasPart") := by
  intro α I hm x y h
  exact hm (subP "dcat:resource" "dcterms:hasPart") (by decide +kernel) x y
    (hm (subP "dcat:dataset" "dcat:resource") (by decide +kernel) x y h)

/-- §6.4.14: `dcat:distribution`, `dcat:resource`... are sub-properties of `dcterms:relation`
    (the document lists `dcat:distribution`; `hasPart` etc. are `dcterms` statements). -/
theorem distribution_sub_relation :
    OntEntails dcatFile (subP "dcat:distribution" "dcterms:relation") := fun _ _ hm => hm _ (by decide +kernel)

/-! ## §4 Conformance -/

/-- §4: "All classes and properties defined in DCAT are used in a way consistent with the
    semantics declared in this specification" (the other clauses of "A data catalog conforms to
    DCAT if" are organisational: access organised into datasets..., an RDF description
    "is available", fields "expressed using the appropriate classes and properties" -- not
    formalised). -/
def DcatConformant (g : Graph) : Prop := Conformant dcatFile g

/-- §4 "A data catalog that conforms to the profile also conforms to DCAT". -/
theorem dcatProfile_conforms_dcat (P : Profile) (g : Graph) :
    P.Conforms dcatFile g → DcatConformant g := Profile.conforms_base P dcatFile g

/-! ## Usage constraints stated in prose, as checks over graphs -/

/-- Local helpers. -/
private def mk (k : String) (s : Term) (d : String) : Violation := ⟨k, s, d⟩

/-- §7: "[inverses] MAY be used only in addition to those described in 6. Vocabulary
    specification, and ... MUST NOT be used to replace them": every use of an inverse needs the
    corresponding forward statement in the data. -/
def inverseReplacementViolations (g : Graph) : List Violation :=
  inverseTable.flatMap fun pq => (g.filter (·.p == pq.2)).filterMap fun t =>
    if g.has t.o pq.1 t.s then none else some (mk "inverse-without-forward" t.s pq.2)

/-- §6.3.1: `foaf:homepage` "MUST be unique and precisely identify the Web-page" (inverse
    functional): two distinct subjects with the same homepage are reported.  §6.5.5: at most one
    `foaf:primaryTopic` per record.  Both through the generic checks over `dcatDocExternal`. -/
def ifpFunctionalViolations (g : Graph) : List Violation :=
  checkInverseFunctional dcatDocExternal g ++ checkFunctional dcatDocExternal g

/-- §6.5, §5.1 (file): a catalog record has exactly one primary topic, a `dcat:Resource`
    (restrictions of the file on `dcat:CatalogRecord`). -/
def recordViolations (g : Graph) : List Violation :=
  checkClassRestrictions dcatDatatypes dcatFile g

/-- §6.8.9 (usage note): "If the distribution(s) are accessible only through a landing page
    (i.e., direct download URLs are not known), then the landing page link SHOULD be duplicated
    as dcat:accessURL on a distribution."  A dataset with a landing page whose distributions have
    no download URL needs a distribution with that access URL. -/
def landingPageViolations (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  (cl.filter (·.p == "dcat:landingPage")).filterMap fun t =>
    let ds := cl.objs t.s "dcat:distribution"
    if ds.any (fun d => !(cl.objs d "dcat:downloadURL").isEmpty) then none
    else if ds.any (fun d => cl.has d "dcat:accessURL" t.o) then none
    else some (mk "landing-page-not-duplicated" t.s "dcat:accessURL")

/-- §6.6 / §6.8.5 / §6.8.7: "Providing license or rights information for a Dataset that is
    different from information provided for a Distribution of that Dataset SHOULD be avoided". -/
def licenseConflicts (g : Graph) : List Violation :=
  ["dcterms:license", "dcterms:rights"].flatMap fun p =>
    (g.filter (·.p == "dcat:distribution")).flatMap fun t =>
      (g.objs t.s p).flatMap fun l1 => (g.objs t.o p).filterMap fun l2 =>
        if l1 == l2 then none else some (mk "license-conflict" t.s p)

/-- §5.2: "it is recommended that instances of the DCAT main classes have a global identifier,
    and use of blank nodes is generally discouraged". -/
def blankNodeWarnings (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  ["dcat:Catalog", "dcat:Dataset", "dcat:DataService", "dcat:Distribution", "dcat:CatalogRecord",
   "dcat:DatasetSeries", "dcat:Resource"].flatMap fun c =>
    (cl.subjs rdfType (.iri c)).filterMap fun x =>
      if x.isBnode then some (mk "blank-node-instance" x c) else none

/-- §6.4 (Resource usage note): "The instances of this class SHOULD be included in a catalog".
    Catalogs themselves are exempt (reading: a top-level catalog is not listed in another). -/
def notInCatalog (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  (dedup (cl.subjs rdfType (.iri "dcat:Resource"))).filterMap fun x =>
    if cl.isA x "dcat:Catalog" then none
    else if (cl.subjs "dcat:resource" x).isEmpty then some (mk "not-in-catalog" x "dcat:resource")
    else none

/-- §6.4.31-6.4.33 and §12.1: reading of `dcat:first`/`dcat:last` as in Example 38 (the
    subject is the series, the object a member via `dcat:inSeries`; the prose definition is
    differently worded, see Observations), and `dcat:prev`: both resources are members of one
    series. -/
def seriesLinkViolations (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  (["dcat:first", "dcat:last"].flatMap fun p => (cl.filter (·.p == p)).filterMap fun t =>
      if cl.isA t.s "dcat:DatasetSeries" && cl.has t.o "dcat:inSeries" t.s then none
      else some (mk "first-last" t.s p))
  ++ ((cl.filter (·.p == "dcat:prev")).filterMap fun t =>
      if (cl.objs t.s "dcat:inSeries").any (fun s => cl.has t.o "dcat:inSeries" s) then none
      else some (mk "prev-not-in-same-series" t.s "dcat:prev"))

/-- Nodes reachable by one or more `p` steps (fuel-bounded depth-first expansion; modelling
    note: fuel 20 steps). -/
def reachN (g : Graph) (p : IRI) : Nat → List Term → List Term
  | 0, acc => acc
  | n + 1, acc =>
      let next := acc.flatMap fun x => g.objs x p
      let acc' := dedup (acc ++ next)
      if acc'.length = acc.length then acc else reachN g p n acc'

/-- §11.1.1: "dcat:previousVersion is used to build a version chain that can be navigated
    backward from a given version to the first one": a version that is its own ancestor makes
    this impossible; cycles of `dcat:previousVersion` are reported (a reading of "chain"; the
    document does not state acyclicity as a numbered rule). -/
def versionChainCycles (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  (dedup ((cl.filter (·.p == "dcat:previousVersion")).map (·.s))).filterMap fun x =>
    if (reachN cl "dcat:previousVersion" 20 (cl.objs x "dcat:previousVersion")).contains x
    then some (mk "version-cycle" x "dcat:previousVersion") else none

/-- Lexical value of a date-like literal. -/
def litLex : Term → Option String
  | .lit l _ _ => some l
  | _ => none

/-- Minimum / maximum of ISO 8601 date strings of the same format (lexicographic order; modelling
    note: dates are compared as strings, correct for equal-precision `xsd:date` values). -/
def minStr : List String → Option String
  | [] => none
  | x :: xs => some (xs.foldl (fun a b => if b < a then b else a) x)
def maxStr : List String → Option String
  | [] => none
  | x :: xs => some (xs.foldl (fun a b => if a < b then b else a) x)

/-- §12.2: "The publication date (dcterms:issued) of the dataset series should correspond to the
    earliest publication date of the child datasets. The update date (dcterms:modified) of the
    dataset series should correspond to the latest publication or update date of the child
    datasets.  The creation date (dcterms:created) ... earliest creation date." -/
def seriesDateViolations (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  (cl.subjs rdfType (.iri "dcat:DatasetSeries")).flatMap fun s =>
    let kids := cl.subjs "dcat:inSeries" s
    let lexs (p : IRI) : List String := (kids.flatMap fun k => cl.objs k p).filterMap litLex
    let own (p : IRI) : List String := (cl.objs s p).filterMap litLex
    (match minStr (lexs "dcterms:issued"), own "dcterms:issued" with
      | some m, [o] => if o == m then [] else [mk "series-issued" s m]
      | _, _ => [])
    ++ (match minStr (lexs "dcterms:created"), own "dcterms:created" with
      | some m, [o] => if o == m then [] else [mk "series-created" s m]
      | _, _ => [])
    ++ (match maxStr (lexs "dcterms:issued" ++ lexs "dcterms:modified"), own "dcterms:modified" with
      | some m, [o] => if o == m then [] else [mk "series-modified" s m]
      | _, _ => [])

/-- §6.17.2: "a lowercase hexadecimal encoded digest value" (`xsd:hexBinary`); §6.17.1:
    `spdx:algorithm` ranges over "the set of individuals of class spdx:ChecksumAlgorithm" --
    PARAMETER `algs`, the individuals defined by SPDX (version 2.2 defines MD2, MD4, MD5, MD6, SHA-1,
    SHA-224, SHA-256, SHA-384, SHA-512; their IRIs are delegated to SPDX). -/
def checksumViolations (algs : List IRI) (g : Graph) : List Violation :=
  ((g.filter (·.p == "spdx:checksumValue")).filterMap fun t => match t.o with
    | .lit lex dt _ => if dt == "xsd:hexBinary" && isLowerHex lex then none
        else some (mk "checksum-value" t.s lex)
    | _ => some (mk "checksum-value" t.s "not a literal"))
  ++ ((g.filter (·.p == "spdx:algorithm")).filterMap fun t => match t.o with
    | .iri a => if algs.contains a then none else some (mk "checksum-algorithm" t.s a)
    | _ => some (mk "checksum-algorithm" t.s "not an IRI"))

/-- §6.15.1-6.15.4 / §10.1: a `dcterms:PeriodOfTime` may be "open"; its start/end "SHOULD be
    given by using dcat:startDate or time:hasBeginning, and dcat:endDate or time:hasEnd".  A
    period using both a DCAT and a Time property for the same end is reported as redundant
    (reading; not stated as a rule). -/
def periodViolations (g : Graph) : List Violation :=
  (g.subjs rdfType (.iri "dcterms:PeriodOfTime")).filterMap fun x =>
    if !(g.objs x "dcat:startDate").isEmpty && !(g.objs x "time:hasBeginning").isEmpty
    then some (mk "period-double-start" x "dcat:startDate/time:hasBeginning")
    else if !(g.objs x "dcat:endDate").isEmpty && !(g.objs x "time:hasEnd").isEmpty
    then some (mk "period-double-end" x "dcat:endDate/time:hasEnd") else none

/-- All DCAT-specific checks (not including the generic domain/range checks). -/
def dcatChecks (algs : List IRI) (g : Graph) : List Violation :=
  inverseReplacementViolations g ++ ifpFunctionalViolations g ++ landingPageViolations g
  ++ seriesLinkViolations g ++ versionChainCycles g ++ seriesDateViolations g
  ++ checksumViolations algs g ++ periodViolations g ++ licenseConflicts g

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
