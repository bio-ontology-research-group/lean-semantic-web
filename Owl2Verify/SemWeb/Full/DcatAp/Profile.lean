import Owl2Verify.SemWeb.Full.DcatAp.Core
/-!
  Owl2Verify.SemWeb.Full.DcatAp.Profile

  The application profile of DCAT-AP 3.0 as data: the class entries of "Main Entities" and
  "Supporting Entities", their property tables, the "Datatypes" table, the appendix "Quick
  Reference of Classes and Properties", the reuse codes, and the meaning of the property types
  (mandatory, recommended, optional, deprecated).  The tables are GENERATED from the saved HTML
  (`scripts/extract_doc.py`, `scripts/gen_doc.py`): the strings are those of the document
  (cardinalities as printed, e.g. `1..*`, `1..n`, `1`); IRIs are abbreviated with the prefixes
  of "Used Prefixes".  Definitions and usage notes are prose and are not kept here; the usage
  notes with formal content are translated in `Conformance`.
-/

namespace Owl2Verify.SemWeb.Full.DcatAp

/-! ## Types -/

/-- The two groups of class entries. -/
inductive Group where
  | main | supporting
  deriving DecidableEq, Repr

/-- A class entry (one subsection of "Main Entities" or "Supporting Entities"). -/
structure ClassEntry where
  /-- HTML anchor of the subsection. -/
  anchor : String
  label : String
  iri : IRI
  group : Group
  /-- The entry has a "Reference in DCAT" link. -/
  dcatRef : Bool
  /-- The entry says "Subclass of Catalogued Resource". -/
  subOfResource : Bool
  deriving DecidableEq, Repr

/-- "Main Entities": reuse qualification of a property w.r.t. DCAT.
    A: "reused as-is defined and expressed in DCAT"; E: "reused with additional usage notes or
    additional restrictions compared to DCAT"; P: "DCAT-AP profile specific extension where
    DCAT had no requirements earlier on specified". -/
inductive Reuse where
  | A | E | P
  deriving DecidableEq, Repr

/-- A row of a property table. -/
structure PropRow where
  /-- Anchor of the class entry. -/
  cls : String
  /-- Anchor of the row (`Class.property`). -/
  rowId : String
  label : String
  prop : IRI
  /-- Anchor of the range entry (a class entry or a "Datatypes" row). -/
  range : String
  /-- Cardinality as printed. -/
  card : String
  reuse : Reuse
  /-- The "DCAT" column has a link. -/
  dcatLink : Bool
  deriving DecidableEq, Repr

/-- Property types of the Quick Reference. -/
inductive Level where
  | mandatory | recommended | optional | deprecated
  deriving DecidableEq, Repr

/-- A row of the Quick Reference. -/
structure QuickRow where
  cls : String
  clsIri : IRI
  level : Option Level
  label : String
  prop : Option IRI
  deriving DecidableEq, Repr

/-- A cardinality `min..max`; `max = none` is unbounded. -/
structure Card where
  min : Nat
  max : Option Nat
  deriving DecidableEq, Repr

/-- A number of values satisfies the cardinality. -/
def Card.sat (c : Card) (n : Nat) : Bool :=
  c.min ≤ n && (match c.max with | none => true | some m => n ≤ m)

/-- Parse a decimal numeral. -/
def parseNat? (cs : List Char) : Option Nat :=
  if allDigits cs then some (cs.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0) else none

/-- Split at the first `..`. -/
def splitDots : List Char → Option (List Char × List Char)
  | [] => none
  | '.' :: '.' :: rest => some ([], rest)
  | c :: rest => (splitDots rest).map fun (a, b) => (c :: a, b)

/-- Parse a printed cardinality: `m..n`, `m..*`, `m..n` with the letter `n` (unbounded, as
    used in the tables of Relationship, Concept and Concept Scheme), or a single number `m`
    (exactly `m`).  Modelling note: reading the letter `n` as unbounded is my choice
    (Observation 4). -/
def parseCard (s : String) : Option Card :=
  match splitDots s.toList with
  | some (a, b) =>
      match parseNat? a with
      | some m =>
          if b == ['*'] || b == ['n'] then some ⟨m, none⟩
          else (parseNat? b).map fun k => ⟨m, some k⟩
      | none => none
  | none => (parseNat? s.toList).map fun m => ⟨m, some m⟩

example : parseCard "1..*" = some ⟨1, none⟩ := by decide
example : parseCard "0..1" = some ⟨0, some 1⟩ := by decide
example : parseCard "1" = some ⟨1, some 1⟩ := by decide
example : parseCard "1..n" = some ⟨1, none⟩ := by decide

/-- The cardinality of a row (`⟨0, none⟩` if it did not parse; it always does:
    `propRows_cards_parse`). -/
def PropRow.cardinality (r : PropRow) : Card := (parseCard r.card).getD ⟨0, none⟩

/-- A row is mandatory in the sense of the tables: minimum cardinality at least one. -/
def PropRow.isMandatory (r : PropRow) : Bool := r.cardinality.min ≥ 1

/-! ## Quick Reference: meaning of the property types -/

/-- Obligation keywords (RFC 2119). -/
inductive Obligation where
  | must | should | may | shouldNot
  deriving DecidableEq, Repr

/-- Quick Reference: "a sender MUST provide the information for that property" (mandatory),
    "SHOULD provide ... if it is available" (recommended), "MAY provide" (optional),
    "SHOULD NOT provide" (deprecated). -/
def senderObligation : Level → Obligation
  | .mandatory => .must
  | .recommended => .should
  | .optional => .may
  | .deprecated => .shouldNot

/-- Quick Reference: "a receiver MUST be able to process the information for that property"
    (mandatory, recommended, optional); "SHOULD be able to process" (deprecated). -/
def receiverObligation : Level → Obligation
  | .deprecated => .should
  | _ => .must

/-- The recommended-property obligation is conditional on availability ("if it is
    available"): availability is a parameter of the sender. -/
def senderMustProvide (avail : Bool) : Level → Bool
  | .mandatory => true
  | .recommended => avail   -- SHOULD, read as the strongest reading for checks
  | _ => false

/-! ## Datatypes table -/

/-- Section "Datatypes": anchor, label, IRI, and (for Temporal Literal) the admitted XSD types:
    "typed using the appropriate XML Schema datatype (xsd:gYear, xsd:gYearMonth, xsd:date, or
    xsd:dateTime)". -/
structure DatatypeEntry where
  anchor : String
  label : String
  iri : IRI
  deriving DecidableEq, Repr

def datatypeEntries : List DatatypeEntry :=
  [⟨"TemporalLiteral", "Temporal Literal", "rdfs:Literal"⟩,
   ⟨"Timeinstant", "Time instant", "time:Instant"⟩,
   ⟨"xsd:dateTime", "xsd:dateTime", "xsd:dateTime"⟩,
   ⟨"xsd:decimal", "xsd:decimal", "xsd:decimal"⟩,
   ⟨"xsd:duration", "xsd:duration", "xsd:duration"⟩,
   ⟨"xsd:hexBinary", "xsd:hexBinary", "xsd:hexBinary"⟩,
   ⟨"xsd:nonNegativeInteger", "xsd:nonNegativeInteger", "xsd:nonNegativeInteger"⟩]

/-- The datatypes of a Temporal Literal. -/
def temporalDatatypes : List IRI := ["xsd:gYear", "xsd:gYearMonth", "xsd:date", "xsd:dateTime"]

/-! ## Generated tables -/

/-- Sections "Main Entities" and "Supporting Entities": the 35 class entries, in document order
    (anchor, heading, class IRI, group, has a "Reference in DCAT" link, "Subclass of Catalogued Resource"). -/
def classEntries : List ClassEntry := [
  ⟨"Agent", "Agent", "foaf:Agent", .main, true, false⟩,
  ⟨"Catalogue", "Catalogue", "dcat:Catalog", .main, true, false⟩,
  ⟨"CatalogueRecord", "Catalogue Record", "dcat:CatalogRecord", .main, true, false⟩,
  ⟨"CataloguedResource", "Catalogued Resource", "dcat:Resource", .main, true, false⟩,
  ⟨"Checksum", "Checksum", "spdx:Checksum", .main, true, false⟩,
  ⟨"DataService", "Data Service", "dcat:DataService", .main, true, true⟩,
  ⟨"Dataset", "Dataset", "dcat:Dataset", .main, true, true⟩,
  ⟨"DatasetSeries", "Dataset Series", "dcat:DatasetSeries", .main, true, true⟩,
  ⟨"Distribution", "Distribution", "dcat:Distribution", .main, true, false⟩,
  ⟨"Kind", "Kind", "vcard:Kind", .main, false, false⟩,
  ⟨"LicenceDocument", "Licence Document", "dct:LicenseDocument", .main, false, false⟩,
  ⟨"Location", "Location", "dct:Location", .main, true, false⟩,
  ⟨"Relationship", "Relationship", "dcat:Relationship", .main, true, false⟩,
  ⟨"Activity", "Activity", "prov:Activity", .supporting, false, false⟩,
  ⟨"Attribution", "Attribution", "prov:Attribution", .supporting, false, false⟩,
  ⟨"ChecksumAlgorithm", "Checksum Algorithm", "spdx:ChecksumAlgorithm", .supporting, false, false⟩,
  ⟨"Concept", "Concept", "skos:Concept", .supporting, false, false⟩,
  ⟨"ConceptScheme", "Concept Scheme", "skos:ConceptScheme", .supporting, false, false⟩,
  ⟨"Document", "Document", "foaf:Document", .supporting, false, false⟩,
  ⟨"Frequency", "Frequency", "dct:Frequency", .supporting, false, false⟩,
  ⟨"Geometry", "Geometry", "locn:Geometry", .supporting, false, false⟩,
  ⟨"Identifier", "Identifier", "adms:Identifier", .supporting, false, false⟩,
  ⟨"LegalResource", "Legal Resource", "http://data.europa.eu/eli/ontology#LegalResource", .supporting, false, false⟩,
  ⟨"Linguisticsystem", "Linguistic system", "dct:LinguisticSystem", .supporting, false, false⟩,
  ⟨"Literal", "Literal", "rdfs:Literal", .supporting, false, false⟩,
  ⟨"Mediatype", "Media type", "dct:MediaType", .supporting, false, false⟩,
  ⟨"MediaType", "Media Type", "dct:MediaType", .supporting, false, false⟩,
  ⟨"MediaTypeorExtent", "Media Type or Extent", "dct:MediaTypeOrExtent", .supporting, false, false⟩,
  ⟨"Periodoftime", "Period of time", "dct:PeriodOfTime", .supporting, true, false⟩,
  ⟨"Policy", "Policy", "odrl:Policy", .supporting, false, false⟩,
  ⟨"ProvenanceStatement", "Provenance Statement", "dct:ProvenanceStatement", .supporting, false, false⟩,
  ⟨"Resource", "Resource", "rdfs:Resource", .supporting, false, false⟩,
  ⟨"Rightsstatement", "Rights statement", "dct:RightsStatement", .supporting, false, false⟩,
  ⟨"Role", "Role", "dcat:Role", .supporting, true, false⟩,
  ⟨"Standard", "Standard", "dct:Standard", .supporting, false, false⟩]

private def propRows_0 : List PropRow := [
  ⟨"Agent", "Agent.name", "name", "foaf:name", "Literal", "1..*", .P, false⟩,
  ⟨"Agent", "Agent.type", "type", "dct:type", "Concept", "0..1", .P, false⟩,
  ⟨"Catalogue", "Catalogue.applicablelegislation", "applicable legislation", "dcatap:applicableLegislation", "LegalResource", "0..*", .P, false⟩,
  ⟨"Catalogue", "Catalogue.catalogue", "catalogue", "dcat:catalog", "Catalogue", "0..*", .A, true⟩,
  ⟨"Catalogue", "Catalogue.creator", "creator", "dct:creator", "Agent", "0..1", .A, true⟩,
  ⟨"Catalogue", "Catalogue.dataset", "dataset", "dcat:dataset", "Dataset", "0..*", .A, true⟩,
  ⟨"Catalogue", "Catalogue.description", "description", "dct:description", "Literal", "1..*", .E, true⟩,
  ⟨"Catalogue", "Catalogue.geographicalcoverage", "geographical coverage", "dct:spatial", "Location", "0..*", .E, true⟩,
  ⟨"Catalogue", "Catalogue.haspart", "has part", "dct:hasPart", "Catalogue", "0..*", .E, true⟩,
  ⟨"Catalogue", "Catalogue.homepage", "homepage", "foaf:homepage", "Document", "0..1", .E, true⟩,
  ⟨"Catalogue", "Catalogue.language", "language", "dct:language", "Linguisticsystem", "0..*", .E, true⟩,
  ⟨"Catalogue", "Catalogue.licence", "licence", "dct:license", "LicenceDocument", "0..1", .E, true⟩,
  ⟨"Catalogue", "Catalogue.modificationdate", "modification date", "dct:modified", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Catalogue", "Catalogue.publisher", "publisher", "dct:publisher", "Agent", "1", .E, true⟩,
  ⟨"Catalogue", "Catalogue.record", "record", "dcat:record", "CatalogueRecord", "0..*", .A, true⟩,
  ⟨"Catalogue", "Catalogue.releasedate", "release date", "dct:issued", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Catalogue", "Catalogue.rights", "rights", "dct:rights", "Rightsstatement", "0..1", .E, true⟩,
  ⟨"Catalogue", "Catalogue.service", "service", "dcat:service", "DataService", "0..*", .A, true⟩,
  ⟨"Catalogue", "Catalogue.temporalcoverage", "temporal coverage", "dct:temporal", "Periodoftime", "0..*", .A, true⟩,
  ⟨"Catalogue", "Catalogue.themes", "themes", "dcat:themeTaxonomy", "ConceptScheme", "0..*", .E, true⟩,
  ⟨"Catalogue", "Catalogue.title", "title", "dct:title", "Literal", "1..*", .E, true⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.applicationprofile", "application profile", "dct:conformsTo", "Standard", "0..*", .E, true⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.changetype", "change type", "adms:status", "Concept", "0..1", .P, false⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.description", "description", "dct:description", "Literal", "0..*", .E, true⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.language", "language", "dct:language", "Linguisticsystem", "0..*", .P, false⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.listingdate", "listing date", "dct:issued", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.modificationdate", "modification date", "dct:modified", "TemporalLiteral", "1", .E, true⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.primarytopic", "primary topic", "foaf:primaryTopic", "CataloguedResource", "1", .E, true⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.sourcemetadata", "source metadata", "dct:source", "CatalogueRecord", "0..1", .P, false⟩,
  ⟨"CatalogueRecord", "CatalogueRecord.title", "title", "dct:title", "Literal", "0..*", .E, true⟩,
  ⟨"Checksum", "Checksum.algorithm", "algorithm", "spdx:algorithm", "ChecksumAlgorithm", "1", .E, true⟩,
  ⟨"Checksum", "Checksum.checksumvalue", "checksum value", "spdx:checksumValue", "xsd:hexBinary", "1", .E, true⟩,
  ⟨"DataService", "DataService.accessrights", "access rights", "dct:accessRights", "Rightsstatement", "0..1", .E, true⟩,
  ⟨"DataService", "DataService.applicablelegislation", "applicable legislation", "dcatap:applicableLegislation", "LegalResource", "0..*", .P, false⟩,
  ⟨"DataService", "DataService.conformsto", "conforms to", "dct:conformsTo", "Standard", "0..*", .E, true⟩,
  ⟨"DataService", "DataService.contactpoint", "contact point", "dcat:contactPoint", "Kind", "0..*", .A, true⟩,
  ⟨"DataService", "DataService.description", "description", "dct:description", "Literal", "0..*", .E, true⟩,
  ⟨"DataService", "DataService.documentation", "documentation", "foaf:page", "Document", "0..*", .P, false⟩,
  ⟨"DataService", "DataService.endpointdescription", "endpoint description", "dcat:endpointDescription", "Resource", "0..*", .A, true⟩,
  ⟨"DataService", "DataService.endpointURL", "endpoint URL", "dcat:endpointURL", "Resource", "1..*", .E, true⟩,
  ⟨"DataService", "DataService.format", "format", "dct:format", "MediaTypeorExtent", "0..*", .P, false⟩,
  ⟨"DataService", "DataService.keyword", "keyword", "dcat:keyword", "Literal", "0..*", .A, true⟩,
  ⟨"DataService", "DataService.landingpage", "landing page", "dcat:landingPage", "Document", "0..*", .E, true⟩,
  ⟨"DataService", "DataService.licence", "licence", "dct:license", "LicenceDocument", "0..1", .E, true⟩,
  ⟨"DataService", "DataService.publisher", "publisher", "dct:publisher", "Agent", "0..1", .E, true⟩]

private def propRows_1 : List PropRow := [
  ⟨"DataService", "DataService.servesdataset", "serves dataset", "dcat:servesDataset", "Dataset", "0..*", .A, true⟩,
  ⟨"DataService", "DataService.theme", "theme", "dcat:theme", "Concept", "0..*", .E, true⟩,
  ⟨"DataService", "DataService.title", "title", "dct:title", "Literal", "1..*", .E, true⟩,
  ⟨"Dataset", "Dataset.accessrights", "access rights", "dct:accessRights", "Rightsstatement", "0..1", .E, true⟩,
  ⟨"Dataset", "Dataset.applicablelegislation", "applicable legislation", "dcatap:applicableLegislation", "LegalResource", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.conformsto", "conforms to", "dct:conformsTo", "Standard", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.contactpoint", "contact point", "dcat:contactPoint", "Kind", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.creator", "creator", "dct:creator", "Agent", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.datasetdistribution", "dataset distribution", "dcat:distribution", "Distribution", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.description", "description", "dct:description", "Literal", "1..*", .E, true⟩,
  ⟨"Dataset", "Dataset.documentation", "documentation", "foaf:page", "Document", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.frequency", "frequency", "dct:accrualPeriodicity", "Frequency", "0..1", .E, true⟩,
  ⟨"Dataset", "Dataset.geographicalcoverage", "geographical coverage", "dct:spatial", "Location", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.hasversion", "has version", "dcat:hasVersion", "Dataset", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.identifier", "identifier", "dct:identifier", "Literal", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.inseries", "in series", "dcat:inSeries", "DatasetSeries", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.isreferencedby", "is referenced by", "dct:isReferencedBy", "Resource", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.keyword", "keyword", "dcat:keyword", "Literal", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.landingpage", "landing page", "dcat:landingPage", "Document", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.language", "language", "dct:language", "Linguisticsystem", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.modificationdate", "modification date", "dct:modified", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Dataset", "Dataset.otheridentifier", "other identifier", "adms:identifier", "Identifier", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.provenance", "provenance", "dct:provenance", "ProvenanceStatement", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.publisher", "publisher", "dct:publisher", "Agent", "0..1", .E, true⟩,
  ⟨"Dataset", "Dataset.qualifiedattribution", "qualified attribution", "prov:qualifiedAttribution", "Attribution", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.qualifiedrelation", "qualified relation", "dcat:qualifiedRelation", "Relationship", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.relatedresource", "related resource", "dct:relation", "Resource", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.releasedate", "release date", "dct:issued", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Dataset", "Dataset.sample", "sample", "adms:sample", "Distribution", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.source", "source", "dct:source", "Dataset", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.spatialresolution", "spatial resolution", "dcat:spatialResolutionInMeters", "xsd:decimal", "0..1", .A, true⟩,
  ⟨"Dataset", "Dataset.temporalcoverage", "temporal coverage", "dct:temporal", "Periodoftime", "0..*", .A, true⟩,
  ⟨"Dataset", "Dataset.temporalresolution", "temporal resolution", "dcat:temporalResolution", "xsd:duration", "0..1", .A, true⟩,
  ⟨"Dataset", "Dataset.theme", "theme", "dcat:theme", "Concept", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.title", "title", "dct:title", "Literal", "1..*", .E, true⟩,
  ⟨"Dataset", "Dataset.type", "type", "dct:type", "Concept", "0..*", .E, true⟩,
  ⟨"Dataset", "Dataset.version", "version", "dcat:version", "Literal", "0..1", .A, true⟩,
  ⟨"Dataset", "Dataset.versionnotes", "version notes", "adms:versionNotes", "Literal", "0..*", .P, false⟩,
  ⟨"Dataset", "Dataset.wasgeneratedby", "was generated by", "prov:wasGeneratedBy", "Activity", "0..*", .A, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.applicablelegislation", "applicable legislation", "dcatap:applicableLegislation", "LegalResource", "0..*", .P, false⟩,
  ⟨"DatasetSeries", "DatasetSeries.contactpoint", "contact point", "dcat:contactPoint", "Kind", "0..*", .A, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.description", "description", "dct:description", "Literal", "1..*", .E, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.frequency", "frequency", "dct:accrualPeriodicity", "Frequency", "0..1", .E, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.geographicalcoverage", "geographical coverage", "dct:spatial", "Location", "0..*", .A, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.modificationdate", "modification date", "dct:modified", "TemporalLiteral", "0..1", .E, true⟩]

private def propRows_2 : List PropRow := [
  ⟨"DatasetSeries", "DatasetSeries.publisher", "publisher", "dct:publisher", "Agent", "0..1", .E, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.releasedate", "release date", "dct:issued", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.temporalcoverage", "temporal coverage", "dct:temporal", "Periodoftime", "0..*", .A, true⟩,
  ⟨"DatasetSeries", "DatasetSeries.title", "title", "dct:title", "Literal", "1..*", .E, true⟩,
  ⟨"Distribution", "Distribution.accessservice", "access service", "dcat:accessService", "DataService", "0..*", .A, true⟩,
  ⟨"Distribution", "Distribution.accessURL", "access URL", "dcat:accessURL", "Resource", "1..*", .E, true⟩,
  ⟨"Distribution", "Distribution.applicablelegislation", "applicable legislation", "dcatap:applicableLegislation", "LegalResource", "0..*", .P, false⟩,
  ⟨"Distribution", "Distribution.availability", "availability", "dcatap:availability", "Concept", "0..1", .P, false⟩,
  ⟨"Distribution", "Distribution.bytesize", "byte size", "dcat:byteSize", "xsd:nonNegativeInteger", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.checksum", "checksum", "spdx:checksum", "Checksum", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.compressionformat", "compression format", "dcat:compressFormat", "MediaType", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.description", "description", "dct:description", "Literal", "0..*", .E, true⟩,
  ⟨"Distribution", "Distribution.documentation", "documentation", "foaf:page", "Document", "0..*", .P, false⟩,
  ⟨"Distribution", "Distribution.downloadURL", "download URL", "dcat:downloadURL", "Resource", "0..*", .E, true⟩,
  ⟨"Distribution", "Distribution.format", "format", "dct:format", "MediaTypeorExtent", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.haspolicy", "has policy", "odrl:hasPolicy", "Policy", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.language", "language", "dct:language", "Linguisticsystem", "0..*", .P, false⟩,
  ⟨"Distribution", "Distribution.licence", "licence", "dct:license", "LicenceDocument", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.linkedschemas", "linked schemas", "dct:conformsTo", "Standard", "0..*", .E, true⟩,
  ⟨"Distribution", "Distribution.mediatype", "media type", "dcat:mediaType", "MediaType", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.modificationdate", "modification date", "dct:modified", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.packagingformat", "packaging format", "dcat:packageFormat", "MediaType", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.releasedate", "release date", "dct:issued", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.rights", "rights", "dct:rights", "Rightsstatement", "0..1", .E, true⟩,
  ⟨"Distribution", "Distribution.spatialresolution", "spatial resolution", "dcat:spatialResolutionInMeters", "xsd:decimal", "0..1", .A, true⟩,
  ⟨"Distribution", "Distribution.status", "status", "adms:status", "Concept", "0..1", .P, false⟩,
  ⟨"Distribution", "Distribution.temporalresolution", "temporal resolution", "dcat:temporalResolution", "xsd:duration", "0..1", .A, true⟩,
  ⟨"Distribution", "Distribution.title", "title", "dct:title", "Literal", "0..*", .E, true⟩,
  ⟨"LicenceDocument", "LicenceDocument.type", "type", "dct:type", "Concept", "0..*", .P, false⟩,
  ⟨"Location", "Location.bbox", "bbox", "dcat:bbox", "Literal", "0..1", .E, true⟩,
  ⟨"Location", "Location.centroid", "centroid", "dcat:centroid", "Literal", "0..1", .E, true⟩,
  ⟨"Location", "Location.geometry", "geometry", "locn:geometry", "Geometry", "0..1", .E, true⟩,
  ⟨"Relationship", "Relationship.hadrole", "had role", "dcat:hadRole", "Role", "1..n", .E, true⟩,
  ⟨"Relationship", "Relationship.relation", "relation", "dct:relation", "Resource", "1..n", .E, true⟩,
  ⟨"Concept", "Concept.preferredlabel", "preferred label", "skos:prefLabel", "Literal", "1..n", .P, false⟩,
  ⟨"ConceptScheme", "ConceptScheme.title", "title", "dct:title", "Literal", "1..n", .P, false⟩,
  ⟨"Identifier", "Identifier.notation", "notation", "skos:notation", "Literal", "1", .P, false⟩,
  ⟨"Periodoftime", "Periodoftime.beginning", "beginning", "time:hasBeginning", "Timeinstant", "0..1", .E, true⟩,
  ⟨"Periodoftime", "Periodoftime.end", "end", "time:hasEnd", "Timeinstant", "0..1", .E, true⟩,
  ⟨"Periodoftime", "Periodoftime.enddate", "end date", "dcat:endDate", "TemporalLiteral", "0..1", .E, true⟩,
  ⟨"Periodoftime", "Periodoftime.startdate", "start date", "dcat:startDate", "TemporalLiteral", "0..1", .E, true⟩]

/-- The property tables of the class entries: one row per property (class anchor, row anchor,
    label, property IRI, range anchor, cardinality as printed, reuse code), in document order. -/
def propRows : List PropRow := propRows_0 ++ propRows_1 ++ propRows_2

private def quickRef_0 : List QuickRow := [
  ⟨"Activity", "prov:Activity", none, "", none⟩,
  ⟨"Agent", "foaf:Agent", some .mandatory, "name", some "foaf:name"⟩,
  ⟨"Agent", "foaf:Agent", some .recommended, "type", some "dct:type"⟩,
  ⟨"Attribution", "prov:Attribution", none, "", none⟩,
  ⟨"Catalogue", "dcat:Catalog", some .mandatory, "description", some "dct:description"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .mandatory, "publisher", some "dct:publisher"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .mandatory, "title", some "dct:title"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "dataset", some "dcat:dataset"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "geographical coverage", some "dct:spatial"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "homepage", some "foaf:homepage"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "language", some "dct:language"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "licence", some "dct:license"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "modification date", some "dct:modified"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "release date", some "dct:issued"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "service", some "dcat:service"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .recommended, "themes", some "dcat:themeTaxonomy"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "applicable legislation", some "dcatap:applicableLegislation"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "catalogue", some "dcat:catalog"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "creator", some "dct:creator"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "has part", some "dct:hasPart"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "record", some "dcat:record"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "rights", some "dct:rights"⟩,
  ⟨"Catalogue", "dcat:Catalog", some .optional, "temporal coverage", some "dct:temporal"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .mandatory, "modification date", some "dct:modified"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .mandatory, "primary topic", some "foaf:primaryTopic"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .recommended, "application profile", some "dct:conformsTo"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .recommended, "change type", some "adms:status"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .recommended, "listing date", some "dct:issued"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .optional, "description", some "dct:description"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .optional, "language", some "dct:language"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .optional, "source metadata", some "dct:source"⟩,
  ⟨"Catalogue Record", "dcat:CatalogRecord", some .optional, "title", some "dct:title"⟩,
  ⟨"Catalogued Resource", "dcat:Resource", none, "", none⟩,
  ⟨"Checksum", "spdx:Checksum", some .mandatory, "algorithm", some "spdx:algorithm"⟩,
  ⟨"Checksum", "spdx:Checksum", some .mandatory, "checksum value", some "spdx:checksumValue"⟩,
  ⟨"Checksum Algorithm", "spdx:ChecksumAlgorithm", none, "", none⟩,
  ⟨"Concept", "skos:Concept", some .mandatory, "preferred label", some "skos:prefLabel"⟩,
  ⟨"Concept Scheme", "skos:ConceptScheme", some .mandatory, "title", some "dct:title"⟩,
  ⟨"Data Service", "dcat:DataService", some .mandatory, "endpoint URL", some "dcat:endpointURL"⟩,
  ⟨"Data Service", "dcat:DataService", some .mandatory, "title", some "dct:title"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "conforms to", some "dct:conformsTo"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "contact point", some "dcat:contactPoint"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "endpoint description", some "dcat:endpointDescription"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "keyword", some "dcat:keyword"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "publisher", some "dct:publisher"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "serves dataset", some "dcat:servesDataset"⟩,
  ⟨"Data Service", "dcat:DataService", some .recommended, "theme", some "dcat:theme"⟩,
  ⟨"Data Service", "dcat:DataService", some .optional, "access rights", some "dct:accessRights"⟩,
  ⟨"Data Service", "dcat:DataService", some .optional, "applicable legislation", some "dcatap:applicableLegislation"⟩,
  ⟨"Data Service", "dcat:DataService", some .optional, "description", some "dct:description"⟩]

private def quickRef_1 : List QuickRow := [
  ⟨"Data Service", "dcat:DataService", some .optional, "documentation", some "foaf:page"⟩,
  ⟨"Data Service", "dcat:DataService", some .optional, "format", some "dct:format"⟩,
  ⟨"Data Service", "dcat:DataService", some .optional, "landing page", some "dcat:landingPage"⟩,
  ⟨"Data Service", "dcat:DataService", some .optional, "licence", some "dct:license"⟩,
  ⟨"Dataset", "dcat:Dataset", some .mandatory, "description", some "dct:description"⟩,
  ⟨"Dataset", "dcat:Dataset", some .mandatory, "title", some "dct:title"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "contact point", some "dcat:contactPoint"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "dataset distribution", some "dcat:distribution"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "geographical coverage", some "dct:spatial"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "keyword", some "dcat:keyword"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "publisher", some "dct:publisher"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "temporal coverage", some "dct:temporal"⟩,
  ⟨"Dataset", "dcat:Dataset", some .recommended, "theme", some "dcat:theme"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "access rights", some "dct:accessRights"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "applicable legislation", some "dcatap:applicableLegislation"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "conforms to", some "dct:conformsTo"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "creator", some "dct:creator"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "documentation", some "foaf:page"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "frequency", some "dct:accrualPeriodicity"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "has version", some "dcat:hasVersion"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "identifier", some "dct:identifier"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "in series", some "dcat:inSeries"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "is referenced by", some "dct:isReferencedBy"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "landing page", some "dcat:landingPage"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "language", some "dct:language"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "modification date", some "dct:modified"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "other identifier", some "adms:identifier"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "provenance", some "dct:provenance"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "qualified attribution", some "prov:qualifiedAttribution"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "qualified relation", some "dcat:qualifiedRelation"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "related resource", some "dct:relation"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "release date", some "dct:issued"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "sample", some "adms:sample"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "source", some "dct:source"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "spatial resolution", some "dcat:spatialResolutionInMeters"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "temporal resolution", some "dcat:temporalResolution"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "type", some "dct:type"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "version", some "dcat:version"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "version notes", some "adms:versionNotes"⟩,
  ⟨"Dataset", "dcat:Dataset", some .optional, "was generated by", some "prov:wasGeneratedBy"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .mandatory, "description", some "dct:description"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .mandatory, "title", some "dct:title"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .recommended, "contact point", some "dcat:contactPoint"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .recommended, "geographical coverage", some "dct:spatial"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .recommended, "publisher", some "dct:publisher"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .optional, "applicable legislation", some "dcatap:applicableLegislation"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .optional, "frequency", some "dct:accrualPeriodicity"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .optional, "modification date", some "dct:modified"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .optional, "release date", some "dct:issued"⟩,
  ⟨"Dataset Series", "dcat:DatasetSeries", some .optional, "temporal coverage", some "dct:temporal"⟩]

private def quickRef_2 : List QuickRow := [
  ⟨"Distribution", "dcat:Distribution", some .mandatory, "access URL", some "dcat:accessURL"⟩,
  ⟨"Distribution", "dcat:Distribution", some .recommended, "availability", some "dcatap:availability"⟩,
  ⟨"Distribution", "dcat:Distribution", some .recommended, "description", some "dct:description"⟩,
  ⟨"Distribution", "dcat:Distribution", some .recommended, "format", some "dct:format"⟩,
  ⟨"Distribution", "dcat:Distribution", some .recommended, "licence", some "dct:license"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "access service", some "dcat:accessService"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "applicable legislation", some "dcatap:applicableLegislation"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "byte size", some "dcat:byteSize"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "checksum", some "spdx:checksum"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "compression format", some "dcat:compressFormat"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "documentation", some "foaf:page"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "download URL", some "dcat:downloadURL"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "has policy", some "odrl:hasPolicy"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "language", some "dct:language"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "linked schemas", some "dct:conformsTo"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "media type", some "dcat:mediaType"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "modification date", some "dct:modified"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "packaging format", some "dcat:packageFormat"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "release date", some "dct:issued"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "rights", some "dct:rights"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "spatial resolution", some "dcat:spatialResolutionInMeters"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "status", some "adms:status"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "temporal resolution", some "dcat:temporalResolution"⟩,
  ⟨"Distribution", "dcat:Distribution", some .optional, "title", some "dct:title"⟩,
  ⟨"Document", "foaf:Document", none, "", none⟩,
  ⟨"Frequency", "dct:Frequency", none, "", none⟩,
  ⟨"Geometry", "locn:Geometry", none, "", none⟩,
  ⟨"Identifier", "adms:Identifier", some .mandatory, "notation", some "skos:notation"⟩,
  ⟨"Kind", "vcard:Kind", none, "", none⟩,
  ⟨"Legal Resource", "http://data.europa.eu/eli/ontology#LegalResource", none, "", none⟩,
  ⟨"Licence Document", "dct:LicenseDocument", some .recommended, "type", some "dct:type"⟩,
  ⟨"Linguistic system", "dct:LinguisticSystem", none, "", none⟩,
  ⟨"Literal", "rdfs:Literal", none, "", none⟩,
  ⟨"Location", "dct:Location", some .recommended, "bbox", some "dcat:bbox"⟩,
  ⟨"Location", "dct:Location", some .recommended, "centroid", some "dcat:centroid"⟩,
  ⟨"Location", "dct:Location", some .optional, "geometry", some "locn:geometry"⟩,
  ⟨"Media type", "dct:MediaType", none, "", none⟩,
  ⟨"Media Type", "dct:MediaType", none, "", none⟩,
  ⟨"Media Type or Extent", "dct:MediaTypeOrExtent", none, "", none⟩,
  ⟨"Period of time", "dct:PeriodOfTime", some .recommended, "end date", some "dcat:endDate"⟩,
  ⟨"Period of time", "dct:PeriodOfTime", some .recommended, "start date", some "dcat:startDate"⟩,
  ⟨"Period of time", "dct:PeriodOfTime", some .optional, "beginning", some "time:hasBeginning"⟩,
  ⟨"Period of time", "dct:PeriodOfTime", some .optional, "end", some "time:hasEnd"⟩,
  ⟨"Policy", "odrl:Policy", none, "", none⟩,
  ⟨"Provenance Statement", "dct:ProvenanceStatement", none, "", none⟩,
  ⟨"Relationship", "dcat:Relationship", some .mandatory, "had role", some "dcat:hadRole"⟩,
  ⟨"Relationship", "dcat:Relationship", some .mandatory, "relation", some "dct:relation"⟩,
  ⟨"Resource", "rdfs:Resource", none, "", none⟩,
  ⟨"Rights statement", "dct:RightsStatement", none, "", none⟩,
  ⟨"Role", "dcat:Role", none, "", none⟩]

private def quickRef_3 : List QuickRow := [
  ⟨"Standard", "dct:Standard", none, "", none⟩]

/-- Appendix "Quick Reference of Classes and Properties": every row (class label, class IRI,
    property type, property label, property IRI); classes without properties have one row
    with empty property cells. -/
def quickRef : List QuickRow := quickRef_0 ++ quickRef_1 ++ quickRef_2 ++ quickRef_3

/-! ## Lists of the section "Application profile diagram" (transcribed) -/

/-- "This document describes the usage of the following main entities". -/
def diagramMain : List String :=
  ["Agent", "Catalogue", "Catalogue Record", "Catalogued Resource", "Checksum", "Data Service",
   "Dataset", "Dataset Series", "Distribution", "Kind", "Licence Document", "Location",
   "Relationship"]

/-- "The main entities are supported by". -/
def diagramSupporting : List String :=
  ["Activity", "Attribution", "Checksum Algorithm", "Concept", "Concept Scheme", "Document",
   "Frequency", "Geometry", "Identifier", "Legal Resource", "Linguistic system", "Literal",
   "Media type", "Media Type", "Media Type or Extent", "Period of time", "Policy",
   "Provenance Statement", "Resource", "Rights statement", "Role", "Standard"]

/-- "And supported by these datatypes". -/
def diagramDatatypes : List String :=
  ["Temporal Literal", "Time instant", "xsd:dateTime", "xsd:decimal", "xsd:duration",
   "xsd:hexBinary", "xsd:nonNegativeInteger"]

/-! ## Derived functions -/

/-- The class entry with an anchor. -/
def classByAnchor (a : String) : Option ClassEntry := classEntries.find? (·.anchor == a)

/-- The rows of a class entry. -/
def rowsOf (a : String) : List PropRow := propRows.filter (·.cls == a)

/-- The mandatory rows of a class entry. -/
def mandatoryRowsOf (a : String) : List PropRow := (rowsOf a).filter (·.isMandatory)

/-- The property type given by the Quick Reference for a class IRI and property IRI. -/
def levelOf (c : IRI) (p : IRI) : Option Level :=
  (quickRef.find? fun q => q.clsIri == c && q.prop == some p).bind (·.level)

/-- The class IRI of a row. -/
def PropRow.classIri (r : PropRow) : IRI := ((classByAnchor r.cls).map (·.iri)).getD ""

/-! ## Facts about the tables -/

theorem classEntries_count : classEntries.length = 35 := by decide +kernel
theorem propRows_count : propRows.length = 131 := by decide +kernel
theorem quickRef_count : quickRef.length = 151 := by decide +kernel

/-- Every printed cardinality parses. -/
theorem propRows_cards_parse : propRows.all (fun r => (parseCard r.card).isSome) = true := by
  decide +kernel

/-- Every row belongs to a class entry, and its range anchor is a class entry or a datatype. -/
theorem propRows_anchors_resolve :
    propRows.all (fun r => (classByAnchor r.cls).isSome &&
      ((classByAnchor r.range).isSome || datatypeEntries.any (·.anchor == r.range))) = true := by
  decide +kernel

/-- Reuse codes: the rows with code P are exactly those without a DCAT link. -/
theorem reuse_P_iff_no_dcat_link :
    propRows.all (fun r => (r.reuse == .P) == !r.dcatLink) = true := by decide +kernel

/-- The diagram lists agree with the class entries (labels, in order) and the datatypes. -/
theorem diagram_lists_agree :
    (classEntries.filter (·.group == .main)).map (·.label) = diagramMain ∧
    (classEntries.filter (·.group == .supporting)).map (·.label) = diagramSupporting ∧
    datatypeEntries.map (·.label) = diagramDatatypes := by decide +kernel

/-- Quick Reference and tables agree: every row has a Quick Reference row for the same class
    IRI and property IRI, whose type is "Mandatory" exactly when the minimum cardinality is at
    least one; and every Quick Reference row with a property comes from a table row. -/
theorem quickRef_agrees_with_tables :
    propRows.all (fun r => match levelOf r.classIri r.prop with
      | some l => (l == .mandatory) == r.isMandatory
      | none => false) = true ∧
    (quickRef.filter (·.prop.isSome)).length = propRows.length := by decide +kernel

/-- No property is marked "Deprecated" in the Quick Reference (the deprecated URIs are in the
    section "Deprecated properties and classes" only). -/
theorem quickRef_no_deprecated : quickRef.all (·.level != some .deprecated) = true := by
  decide +kernel

/-- Two class entries share the IRI `dct:MediaType` ("Media type" and "Media Type");
    no other IRI is repeated (Observation 3). -/
theorem duplicate_class_iri :
    (classEntries.filter (·.iri == "dct:MediaType")).map (·.label) = ["Media type", "Media Type"] ∧
    (classEntries.map (·.iri)).eraseDups.length = 34 := by decide +kernel

end Owl2Verify.SemWeb.Full.DcatAp
