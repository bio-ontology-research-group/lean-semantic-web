import Owl2Verify.SemWeb.Full.DcatAp.Profile
/-!
  Owl2Verify.SemWeb.Full.DcatAp.Conformance

  The normative prose of DCAT-AP 3.0 over RDF graphs:
  * section "Overview": the profile as a filter (`profileView`, `view_ignores_unlisted`);
  * the property tables read as constraints (cardinalities and ranges, `classIssues`), with two
    readings of class ranges (`RangeReading`);
  * "Conformance Statement": provider requirements (`providerIssues`, `ProviderConforms`) and
    receiver requirements (`ReceiverConforms`);
  * "Controlled Vocabularies": the requirements on vocabularies (`CvCriteria`), the two tables
    (`cvTable`), and their use (`cvIssues`), with vocabulary membership as a parameter;
  * the formal content of the usage notes, "Legal information", "Agent Roles",
    "Accessibility and Multilingual Aspects", "Usage guide on Dataset Series", "Inverse
    properties" and "Deprecated properties and classes".

  Modelling notes
  * Everything is closed-world over the given graph; class membership is explicit `rdf:type`
    (no inference), except where stated.
  * Parameters (`Vocab`): membership of a term in a controlled vocabulary, whether an agent is a
    European institution, whether a place is inside another, the status label of a concept, and
    IANA media types.  The document delegates all of these to external registries.
-/

namespace Owl2Verify.SemWeb.Full.DcatAp

/-! ## Overview: the profile as a filter -/

/-- Every property IRI listed in a property table. -/
def listedProps : List IRI := (propRows.map (·.prop)).eraseDups

/-- Overview: "Properties that are not explicitly listed in this specification have no
    conformance expectation. From that perspective these are ignored. DCAT-AP acts in this way
    as a filter for all the possibilities DCAT offers."  The view keeps `rdf:type` and the listed
    properties. -/
def profileView (g : Graph) : Graph :=
  g.filter fun t => t.p == rdfType || listedProps.contains t.p

/-- Adding triples whose predicate is neither listed nor `rdf:type` does not change the view;
    hence no check defined on the view can see them. -/
theorem view_ignores_unlisted (g extra : Graph)
    (h : ∀ t ∈ extra, t.p ≠ rdfType ∧ listedProps.contains t.p = false) :
    profileView (g ++ extra) = profileView g := by
  unfold profileView
  rw [List.filter_append]
  have : extra.filter (fun t => t.p == rdfType || listedProps.contains t.p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    have ⟨h1, h2⟩ := h t ht
    have h1' : (t.p == rdfType) = false := by simpa using h1
    simp only [h1', h2, Bool.or_self]
    decide
  rw [this, List.append_nil]

/-! ## The property tables as constraints -/

/-- What a range anchor denotes. -/
inductive RangeKind where
  | literal
  | temporal
  | datatype (d : IRI)
  | cls (c : IRI)
  deriving DecidableEq, Repr

/-- Range anchors: `Literal` (rdfs:Literal), `TemporalLiteral` ("Datatypes": typed with
    xsd:gYear, xsd:gYearMonth, xsd:date or xsd:dateTime), the XSD datatypes, `Timeinstant`
    (class `time:Instant`), and class entries. -/
def rangeKindOf (a : String) : RangeKind :=
  if a == "Literal" then .literal
  else if a == "TemporalLiteral" then .temporal
  else if a == "Timeinstant" then .cls "time:Instant"
  else match datatypeEntries.find? (·.anchor == a) with
    | some d => .datatype d.iri
    | none => .cls (((classByAnchor a).map (·.iri)).getD "")

/-- Two readings of a class range: `explicit` requires the value to be a SHACL instance of the
    class in the graph (the reading of the published shapes); `open_` only requires an IRI or
    blank node (the class may be known from elsewhere).  The document does not say which;
    Observation 5. -/
inductive RangeReading where
  | explicit | open_
  deriving DecidableEq, Repr

/-- Catalogued Resource is abstract ("only subclasses should be used"; usage note of primary
    topic: "it is not the intend with this range to require the explicit use of the class"):
    an instance of a class entry marked "Subclass of Catalogued Resource" counts. -/
def resourceSubclasses : List IRI :=
  (classEntries.filter (·.subOfResource)).map (·.iri)

/-- A value satisfies a range. -/
def rangeOK (P : Params) (rd : RangeReading) (g : Graph) : RangeKind → Term → Bool
  | .literal, v => v.isLit
  | .temporal, v => temporalDatatypes.any fun d => datatypeOK P d v
  | .datatype d, v => datatypeOK P d v
  | .cls c, v => !v.isLit && (rd == .open_ || isInstance g v c ||
      (c == "dcat:Resource" && resourceSubclasses.any (isInstance g v)))

/-- A problem found by a check: node, rule (row anchor or rule name), kind. -/
structure Issue where
  node : Term
  rule : String
  kind : String
  deriving DecidableEq, Repr

/-- Cardinality and range of one row on one node. -/
def rowIssues (P : Params) (rd : RangeReading) (g : Graph) (n : Term) (r : PropRow) : List Issue :=
  let vs := (g.objs n r.prop).eraseDups
  (if r.cardinality.sat vs.length then [] else [⟨n, r.rowId, "cardinality"⟩]) ++
  ((vs.filter fun v => !rangeOK P rd g (rangeKindOf r.range) v).map fun _ => ⟨n, r.rowId, "range"⟩)

/-- All rows of a class entry on one node. -/
def classIssues (P : Params) (rd : RangeReading) (g : Graph) (a : String) (n : Term) : List Issue :=
  (rowsOf a).flatMap (rowIssues P rd g n)

/-- The tables as constraints on every explicitly typed instance of every class entry, on the
    profile view.  (Entries sharing an IRI, "Media type"/"Media Type", have no rows.) -/
def tableIssues (P : Params) (rd : RangeReading) (g : Graph) : List Issue :=
  let v := profileView g
  classEntries.flatMap fun e => (v.instancesOf e.iri).flatMap (classIssues P rd v e.anchor)

/-- Missing mandatory properties (minimum cardinality ≥ 1) of a node for a class entry. -/
def mandatoryIssues (g : Graph) (a : String) (n : Term) : List Issue :=
  (mandatoryRowsOf a).filterMap fun r =>
    if (g.objs n r.prop).isEmpty then some ⟨n, r.rowId, "mandatory missing"⟩ else none

/-- Missing recommended properties (Quick Reference type "Recommended"). -/
def recommendedIssues (g : Graph) (a : String) (n : Term) : List Issue :=
  ((rowsOf a).filter fun r => levelOf r.classIri r.prop == some .recommended).filterMap fun r =>
    if (g.objs n r.prop).isEmpty then some ⟨n, r.rowId, "recommended missing"⟩ else none

/-! ## Controlled vocabularies -/

/-- "Requirements for controlled vocabularies": controlled vocabularies SHOULD be published
    under an open licence; be maintained by an EU institution, a recognised standards
    organisation or another trusted organisation; be properly documented; have labels in
    multiple languages; contain a relatively small number of terms (e.g. 10-25); have terms
    identified by URIs that resolve to documentation; have persistence and versioning
    policies.  These are judgements about a vocabulary: recorded as fields. -/
structure CvCriteria where
  openLicence : Bool
  trustedMaintainer : Bool
  documented : Bool
  multilingual : Bool
  termCount : Nat
  resolvableUris : Bool
  persistencePolicy : Bool

/-- The criteria hold ("relatively small number of terms (e.g. 10-25)": read as at most 25,
    the example's upper bound; a modelling choice). -/
def CvCriteria.ok (c : CvCriteria) : Bool :=
  c.openLicence && c.trustedMaintainer && c.documented && c.multilingual && c.termCount ≤ 25 &&
    c.resolvableUris && c.persistencePolicy

/-- A row of the tables "Controlled vocabularies to be used": property, classes (anchors, as
    linked), vocabularies (as linked), MUST (first table) or MAY (second table). -/
structure CvRow where
  prop : IRI
  classes : List String
  vocabs : List IRI
  must : Bool
  deriving DecidableEq, Repr

def nalBase : String := "http://publications.europa.eu/resource/authority/"

/-- The two tables, transcribed (links as in the document). -/
def cvTable : List CvRow :=
  [⟨"dcat:mediaType", ["Distribution"], ["http://www.iana.org/assignments/media-types/media-types.xhtml"], true⟩,
   ⟨"dcat:theme", ["Dataset", "DataService", "Catalogue"], [nalBase ++ "data-theme"], true⟩,
   ⟨"dct:accrualPeriodicity", ["Dataset", "DatasetSeries"], [nalBase ++ "frequency"], true⟩,
   ⟨"dct:format", ["Distribution", "DataService"], [nalBase ++ "file-type"], true⟩,
   ⟨"dct:language", ["Catalogue", "Dataset", "CatalogueRecord", "Distribution"], [nalBase ++ "language"], true⟩,
   ⟨"dct:publisher", ["Catalogue", "Dataset", "DatasetSeries", "DataService"], [nalBase ++ "corporate-body"], true⟩,
   ⟨"dct:spatial", ["Catalogue", "Dataset", "DatasetSeries"],
     [nalBase ++ "continent/", nalBase ++ "country", nalBase ++ "place/", "http://sws.geonames.org/"], true⟩,
   ⟨"adms:status", ["Distribution"], [nalBase ++ "distribution-status"], true⟩,
   ⟨"dct:type", ["Agent"], ["http://purl.org/adms/publishertype/1.0"], true⟩,
   ⟨"dct:type", ["LicenceDocument"], ["http://purl.org/adms/licencetype/1.0"], true⟩,
   ⟨"dcatap:availability", ["Distribution"], [nalBase ++ "planned-availability"], true⟩,
   ⟨"spdx:algorithm", ["Checksum"], ["https://spdx.org/rdf/terms/#d4e2129"], true⟩,
   ⟨"dct:accessRights", ["Dataset", "DataService"], [nalBase ++ "access-right"], true⟩,
   ⟨"dct:type", ["Dataset"], [nalBase ++ "dataset-type"], false⟩]

theorem cvTable_counts : (cvTable.filter (·.must)).length = 13 ∧ (cvTable.filter (!·.must)).length = 1 := by
  decide

/-- The external registries the document relies on (parameters). -/
structure Vocab where
  /-- The term is a concept of the vocabulary identified by the IRI. -/
  inVocab : IRI → Term → Bool
  /-- The agent is a European institution or one of the "small set of international
      organisations" covered by the Corporate bodies NAL. -/
  euInstitution : Term → Bool
  /-- The location is in one of the EU Named Authority Lists (continents, countries, places). -/
  inNal : Term → Bool
  /-- Spatial containment of places (for the Dataset Series coverage guidelines). -/
  within : Term → Term → Bool
  /-- Label of a distribution-status concept. -/
  statusLabel : Term → Option String

/-- Use of the controlled vocabularies (provider requirement 7 and the tables).  Special rows:
    `dct:publisher` — "The Corporate bodies NAL must be used for European institutions and a
    small set of international organisations"; `dct:spatial` — "The EU Vocabularies Name
    Authority Lists must be used for continents, countries and places that are in those lists;
    if a particular location is not in one of the mentioned Named Authority Lists, Geonames URIs
    must be used". -/
def cvValueOK (V : Vocab) (r : CvRow) (v : Term) : Bool :=
  if r.prop == "dct:publisher" then !V.euInstitution v || V.inVocab (nalBase ++ "corporate-body") v
  else if r.prop == "dct:spatial" then
    if V.inNal v then (r.vocabs.take 3).any (V.inVocab · v)
    else V.inVocab "http://sws.geonames.org/" v
  else r.vocabs.any (V.inVocab · v)

/-- Values of the MUST-vocabulary properties that are not in the vocabulary. -/
def cvIssues (V : Vocab) (g : Graph) : List Issue :=
  (cvTable.filter (·.must)).flatMap fun r =>
    r.classes.flatMap fun a =>
      match classByAnchor a with
      | none => []
      | some e => (g.instancesOf e.iri).flatMap fun n =>
          ((g.objs n r.prop).filter fun v => !cvValueOK V r v).map fun _ => ⟨n, r.prop, "controlled vocabulary"⟩

/-! ## Conformance Statement -/

/-- Datasets "in the Catalogue": objects of `dcat:dataset` of a catalogue. -/
def datasetsInCatalogue (g : Graph) : List Term :=
  ((g.instancesOf "dcat:Catalog").flatMap fun c => g.objs c "dcat:dataset").eraseDups

/-- Distributions of the datasets in the catalogue. -/
def distributionsInCatalogue (g : Graph) : List Term :=
  ((datasetsInCatalogue g).flatMap fun d => g.objs d "dcat:distribution").eraseDups

/-- Data Services "of Datasets in the Catalogue".  Reading (Observation 6): the services listed
    by a catalogue (`dcat:service`), the services that serve a dataset of the catalogue
    (`dcat:servesDataset`), and the access services of its distributions. -/
def dataServicesInCatalogue (g : Graph) : List Term :=
  let ds := datasetsInCatalogue g
  (((g.instancesOf "dcat:Catalog").flatMap fun c => g.objs c "dcat:service") ++
   ((g.instancesOf "dcat:DataService").filter fun s => (g.objs s "dcat:servesDataset").any ds.contains) ++
   ((distributionsInCatalogue g).flatMap fun d => g.objs d "dcat:accessService")).eraseDups

/-- "organisations involved in the descriptions of Catalogue and Datasets": values of the rows of
    Catalogue and Dataset whose range is Agent (publisher, creator). -/
def agentsInvolved (g : Graph) : List Term :=
  let agentRows := fun a => (rowsOf a).filter (·.range == "Agent")
  (((g.instancesOf "dcat:Catalog").flatMap fun c => (agentRows "Catalogue").flatMap fun r => g.objs c r.prop) ++
   ((datasetsInCatalogue g).flatMap fun d => (agentRows "Dataset").flatMap fun r => g.objs d r.prop)).eraseDups

/-- Provider requirements 1-6 ("Provide a description of the Catalogue, including at least the
    mandatory properties specified for the class Catalogue", records "if descriptions of
    Catalogue Records are provided", datasets in the catalogue, their distributions and data
    services "if any", and the agents involved), on the profile view.  Requirement 1 also needs
    a catalogue: `["catalogue missing"]` when there is none. -/
def providerIssues (g : Graph) : List Issue :=
  let v := profileView g
  (if (v.instancesOf "dcat:Catalog").isEmpty then [⟨.iri "", "Conformance 1", "catalogue missing"⟩] else []) ++
  ((v.instancesOf "dcat:Catalog").flatMap (mandatoryIssues v "Catalogue")) ++
  ((v.instancesOf "dcat:CatalogRecord").flatMap (mandatoryIssues v "CatalogueRecord")) ++
  ((datasetsInCatalogue v).flatMap (mandatoryIssues v "Dataset")) ++
  ((distributionsInCatalogue v).flatMap (mandatoryIssues v "Distribution")) ++
  ((dataServicesInCatalogue v).flatMap (mandatoryIssues v "DataService")) ++
  ((agentsInvolved v).flatMap (mandatoryIssues v "Agent"))

/-- Provider conformance: requirements 1-6 and requirement 7 / the MUST vocabularies ("For the
    properties listed in the table ..., the associated controlled vocabularies MUST be used").
    The recommended and optional properties "MAY be provided": no condition. -/
def ProviderConforms (V : Vocab) (g : Graph) : Prop :=
  providerIssues g = [] ∧ cvIssues V (profileView g) = []

/-- Provider conformance only looks at the profile view. -/
theorem providerIssues_view (g : Graph) : providerIssues (profileView g) = providerIssues g := by
  have : profileView (profileView g) = profileView g := by
    unfold profileView; rw [List.filter_filter]; congr 1; funext t; simp
  simp only [providerIssues, this]

/-- Unlisted properties never affect provider conformance (Overview + Conformance). -/
theorem provider_ignores_unlisted (V : Vocab) (g extra : Graph)
    (h : ∀ t ∈ extra, t.p ≠ rdfType ∧ listedProps.contains t.p = false) :
    ProviderConforms V (g ++ extra) ↔ ProviderConforms V g := by
  unfold ProviderConforms
  rw [show providerIssues (g ++ extra) = providerIssues g by
        rw [← providerIssues_view (g ++ extra), view_ignores_unlisted g extra h, providerIssues_view],
      view_ignores_unlisted g extra h]

/-- A graph uses only the classes and properties of the profile (Quick Reference). -/
def usesOnlyProfile (g : Graph) : Bool :=
  g.all fun t => (t.p == rdfType && classEntries.any (fun e => t.o == .iri e.iri)) || listedProps.contains t.p

/-- A receiving application, as a function from received graphs to the data it provides to
    applications and services (`none`: rejected). -/
structure Receiver where
  process : Graph → Option Graph

/-- Receiver requirements: "Process information for all classes and properties specified in
    section Quick Reference" and "for all controlled vocabularies"; "'Processing' means that
    receivers must accept incoming data and transparently provide these data to applications
    and services".  Read as: every graph using only profile terms is accepted, and every triple
    of it is provided.  What applications do with the data is not prescribed. -/
def ReceiverConforms (R : Receiver) : Prop :=
  ∀ g, usesOnlyProfile g = true → ∃ g', R.process g = some g' ∧ ∀ t ∈ g, t ∈ g'

/-- The identity receiver conforms. -/
theorem identity_receiver_conforms : ReceiverConforms ⟨some⟩ := by
  intro g _; exact ⟨g, rfl, fun _ h => h⟩

/-- A receiver that drops a profile triple does not conform. -/
theorem dropping_receiver_not_conforms :
    ¬ ReceiverConforms ⟨fun _ => some []⟩ := by
  intro h
  have ⟨g', hg, hall⟩ := h [ty "a" "dcat:Dataset"] (by decide)
  cases hg
  exact absurd (hall _ (List.mem_singleton.mpr rfl)) (by simp)

/-! ## Usage notes with formal content -/

/-- Catalogue `dataset`/`service`: "As empty Catalogues are usually indications of problems,
    this property should be combined with the property service to implement an empty Catalogue
    check." -/
def emptyCatalogues (g : Graph) : List Term :=
  (g.instancesOf "dcat:Catalog").filter fun c =>
    (g.objs c "dcat:dataset").isEmpty && (g.objs c "dcat:service").isEmpty

/-- Catalogue `themes`: "It must have at least the value NAL:data-theme as this is the manatory
    controlled vocabulary for dcat:theme."  Reading (Observation 7): when the property is used,
    one value is the data-theme NAL. -/
def themeTaxonomyIssues (g : Graph) : List Term :=
  (g.instancesOf "dcat:Catalog").filter fun c =>
    let vs := g.objs c "dcat:themeTaxonomy"
    !vs.isEmpty && !vs.contains (.iri (nalBase ++ "data-theme"))

/-- Catalogued Resource: "an abstract class for DCAT-AP. Therefore only subclasses should be
    used in a data exchange." -/
def abstractResourceUses (g : Graph) : List Term :=
  (g.instancesOf "dcat:Resource").filter fun n => !resourceSubclasses.any (g.isA n)

/-- Distribution `status`: "It MUST take one of the values Completed, Deprecated, Under
    Development, Withdrawn." (labels; the concept IRIs are a parameter). -/
def statusLabels : List String := ["Completed", "Deprecated", "Under Development", "Withdrawn"]

def statusIssues (V : Vocab) (g : Graph) : List Term :=
  (g.instancesOf "dcat:Distribution").filter fun d =>
    (g.objs d "adms:status").any fun v =>
      match V.statusLabel v with
      | some l => !statusLabels.contains l
      | none => true

/-- Access rights: "Use one of the following values (:PUBLIC, :RESTRICTED, :NON_PUBLIC)" of the
    Access Rights NAL; the concept IRIs are read as the NAL IRI, `/`, and the code
    (Observation 8). -/
def accessRightValues : List IRI :=
  ["PUBLIC", "RESTRICTED", "NON_PUBLIC"].map fun c => nalBase ++ "access-right/" ++ c

def accessRightIssues (g : Graph) : List Term :=
  ((g.instancesOf "dcat:Dataset") ++ (g.instancesOf "dcat:DataService")).filter fun n =>
    (g.objs n "dct:accessRights").any fun v => !accessRightValues.any (fun a => v == .iri a)

/-- Compression and packaging format: "It SHOULD be expressed using a media type as defined in
    the official register of media types managed by IANA." (IANA membership is a parameter.) -/
def mediaTypeIssues (isIana : Term → Bool) (g : Graph) : List Issue :=
  (g.instancesOf "dcat:Distribution").flatMap fun d =>
    (["dcat:compressFormat", "dcat:packageFormat"].flatMap fun p =>
      ((g.objs d p).filter (!isIana ·)).map fun _ => ⟨d, p, "not an IANA media type"⟩)

/-- "Usage guide on Datasets, Distributions and Data Services": "A distribution cannot exist
    without its dataset. It is a specific representation of a dataset"; "a data service is an
    entity in its own right".  Distributions that are no dataset's `dcat:distribution`. -/
def orphanDistributions (g : Graph) : List Term :=
  (g.instancesOf "dcat:Distribution").filter fun d => (g.subjs "dcat:distribution" d).isEmpty

/-! ## Accessibility and Multilingual Aspects -/

/-- "For free text, e.g. in the cases of titles, descriptions and keywords, the language tag is
    mandatory."  The free-text properties are read as the three named (Observation 10). -/
def freeTextProps : List IRI := ["dct:title", "dct:description", "dcat:keyword"]

def missingLanguageTags (g : Graph) : List Triple :=
  g.filter fun t => freeTextProps.contains t.p && t.o.isLit && t.o.lang == ""

/-- "All the occurrences of the property dct:language ... MUST have a URI [[rfc3986]] as their
    object, not a literal string from the ISO 639 code list." -/
def languageNotUri (g : Graph) : List Triple :=
  g.filter fun t => t.p == "dct:language" && !t.o.isIri

/-- Split a character list at `-`. -/
def splitHyphen : List Char → List (List Char)
  | [] => [[]]
  | '-' :: rest => [] :: splitHyphen rest
  | c :: rest => match splitHyphen rest with
    | w :: ws => (c :: w) :: ws
    | [] => [[c]]

/-- Split a language tag into subtags. -/
def subtags (tag : String) : List String := (splitHyphen tag.toList).map String.ofList

/-- BCP47 with RFC 6497: a tag with the "t" extension whose field "t0" marks a machine
    translation.  (Full BCP47 well-formedness is delegated.) -/
def machineTranslated (tag : String) : Bool :=
  match (subtags tag).dropWhile (· != "t") with
  | _ :: rest => rest.contains "t0"
  | [] => false

/-- The document's example: "en-t-es-t0-abcd" — English, translated from Spanish by machine
    translation. -/
example : machineTranslated "en-t-es-t0-abcd" = true ∧ (subtags "en-t-es-t0-abcd").head? = some "en"
    ∧ machineTranslated "en" = false := by decide

/-! ## Usage guide on Dataset Series -/

/-- Members of a series (datasets with `dcat:inSeries` to it). -/
def seriesMembers (g : Graph) (s : Term) : List Term := (g.subjs "dcat:inSeries" s).eraseDups

/-- Guidelines (each a SHOULD; reported as warnings):
    1. "Dataset Series with a single dataset in the collection should be avoided."
    2. "Dataset Series without a dataset in the collection should be avoided" (also the usage
       note: "at least one Dataset should refer to a Dataset Series using the property in
       series").
    3. "it is recommended not to associate distributions with a Dataset Series."
    4. "Complex nesting such as Dataset Series being a member of Dataset Series, or Dataset
       belonging to multiple Dataset Series are to be handled with care."
    5. A Dataset Series served by a Data Service "should also be considered as a DCAT-AP
       Dataset": the mandatory Dataset properties are checked on it. -/
def seriesWarnings (g : Graph) : List Issue :=
  let series := g.instancesOf "dcat:DatasetSeries"
  (series.flatMap fun s =>
    let m := (seriesMembers g s).length
    (if m == 1 then [⟨s, "series guideline 1", "single dataset"⟩] else []) ++
    (if m == 0 then [⟨s, "series guideline 2", "no dataset"⟩] else []) ++
    (if (g.objs s "dcat:distribution").isEmpty then [] else [⟨s, "series guideline 3", "has distributions"⟩]) ++
    (if (g.objs s "dcat:inSeries").isEmpty then [] else [⟨s, "series guideline 4", "series in series"⟩]) ++
    (if (g.subjs "dcat:servesDataset" s).isEmpty then [] else mandatoryIssues g "Dataset" s)) ++
  ((g.instancesOf "dcat:Dataset").filter fun d => (g.objs d "dcat:inSeries").eraseDups.length > 1).map
    fun d => ⟨d, "series guideline 4", "dataset in several series"⟩

/-- Usage notes of Dataset Series geographical / temporal coverage: "When spatial coverage is a
    dimension in the dataset series then the spatial coverage of each dataset in the collection
    should be part of the spatial coverage" (and the same for temporal coverage).  Whether the
    coverage is a dimension is a parameter (`isDim`); "part of" is `V.within`. -/
def coverageIssues (V : Vocab) (isDim : Bool) (p : IRI) (g : Graph) : List Issue :=
  if !isDim then [] else
  (g.instancesOf "dcat:DatasetSeries").flatMap fun s =>
    let sc := g.objs s p
    (seriesMembers g s).flatMap fun d =>
      ((g.objs d p).filter fun v => !sc.any (V.within v)).map fun _ => ⟨d, p, "coverage not within series"⟩

/-! ## Inverse properties -/

/-- DCAT 3, section 7: the inverse properties, as (property, inverse).  COPIED from
    `Owl2Verify.SemWeb.Full.OrgDcat.Dcat.inverseTable` (not imported, by the rules of this
    translation), with `dcterms:` written `dct:`. -/
def dcatInverseTable : List (IRI × IRI) :=
  [("dcat:prev", "dcat:next"), ("dcat:previousVersion", "dcat:nextVersion"),
   ("dcat:distribution", "dcat:isDistributionOf"), ("dct:hasPart", "dct:isPartOf"),
   ("dcat:resource", "dcat:inCatalog"), ("dct:replaces", "dct:isReplacedBy"),
   ("dct:isReferencedBy", "dct:references"), ("dcat:hasVersion", "dcat:isVersionOf"),
   ("dcat:inSeries", "dcat:seriesMember"), ("foaf:primaryTopic", "foaf:isPrimaryTopicOf"),
   ("prov:wasGeneratedBy", "prov:generated")]

/-- "When a property is subject to this W3C guideline then DCAT-AP will include only the use of
    this property and not the inverse": no listed property is the inverse of a DCAT pair. -/
theorem no_inverse_listed :
    dcatInverseTable.all (fun pq => !listedProps.contains pq.2) = true := by decide +kernel

/-- ... and the forward properties of the pairs that DCAT-AP lists. -/
theorem forward_listed :
    dcatInverseTable.filter (fun pq => listedProps.contains pq.1) =
      [("dcat:distribution", "dcat:isDistributionOf"), ("dct:hasPart", "dct:isPartOf"),
       ("dct:isReferencedBy", "dct:references"), ("dcat:hasVersion", "dcat:isVersionOf"),
       ("dcat:inSeries", "dcat:seriesMember"), ("foaf:primaryTopic", "foaf:isPrimaryTopicOf"),
       ("prov:wasGeneratedBy", "prov:generated")] := by decide +kernel

/-- Uses of an inverse property in a graph ("Implementers are still free to use the inverse":
    informative, not an issue). -/
def inverseUses (g : Graph) : List Triple :=
  g.filter fun t => dcatInverseTable.any (·.2 == t.p)

/-! ## Deprecated properties and classes -/

/-- "dct:hasVersion is replaced by dcat:hasVersion. dct:isVersionOf is replaced by
    dcat:isVersionOf. owl:versionInfo is replaced by dcat:version." -/
def deprecatedUris : List (IRI × IRI) :=
  [("dct:hasVersion", "dcat:hasVersion"), ("dct:isVersionOf", "dcat:isVersionOf"),
   ("owl:versionInfo", "dcat:version")]

/-- Uses of deprecated URIs (a sender "SHOULD NOT provide"), with the replacement. -/
def deprecatedUses (g : Graph) : List (Triple × IRI) :=
  g.filterMap fun t => (deprecatedUris.lookup t.p).map fun n => (t, n)

/-- The URI that replaces a deprecated one (itself if not deprecated). -/
def newUri (p : IRI) : IRI := (deprecatedUris.lookup p).getD p

/-- Replacing deprecated URIs. -/
def replaceDeprecated (g : Graph) : Graph := g.map fun t => { t with p := newUri t.p }

theorem lookup_newUri (p : IRI) : deprecatedUris.lookup (newUri p) = none := by
  unfold newUri
  cases h : deprecatedUris.lookup p with
  | none => simpa using h
  | some n =>
    simp only [deprecatedUris, List.lookup] at h
    split at h
    · injection h with h; subst h; simp only [Option.getD_some]; decide
    · split at h
      · injection h with h; subst h; simp only [Option.getD_some]; decide
      · split at h
        · injection h with h; subst h; simp only [Option.getD_some]; decide
        · cases h

theorem replaceDeprecated_clean (g : Graph) : deprecatedUses (replaceDeprecated g) = [] := by
  unfold deprecatedUses replaceDeprecated
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  rw [List.mem_map] at ht
  obtain ⟨u, _, rfl⟩ := ht
  simp [lookup_newUri]

/-- The new URIs are listed properties of the profile, the deprecated ones are not, except
    `dcat:isVersionOf`, which DCAT-AP does not list either (it is an inverse). -/
theorem deprecated_replacements_listed :
    deprecatedUris.map (fun pq => (listedProps.contains pq.1, listedProps.contains pq.2)) =
      [(false, true), (false, false), (false, true)] := by decide +kernel

/-! ## Legal information and Agent roles (facts about the tables) -/

/-- "DCAT-AP has adopted ... the strategy to only express legal information at the most
    concrete level of sharing, i.e. Distribution or Data Service": Dataset and Dataset Series
    have no licence and no rights row; Distribution and Data Service have a licence row.
    (Access rights is on Dataset and Data Service; the Catalogue's own licence and rights
    concern the catalogue.) -/
theorem legal_information_level :
    ((rowsOf "Dataset") ++ rowsOf "DatasetSeries").all
      (fun r => r.prop != "dct:license" && r.prop != "dct:rights") = true ∧
    (rowsOf "Distribution").any (·.prop == "dct:license") = true ∧
    (rowsOf "DataService").any (·.prop == "dct:license") = true := by decide +kernel

/-- "To encourage publishers to provide legal information DCAT-AP recommends to provide licence
    information": licence is Recommended for Distribution (Optional for Data Service). -/
theorem licence_recommended :
    levelOf "dcat:Distribution" "dct:license" = some .recommended ∧
    levelOf "dcat:DataService" "dct:license" = some .optional := by decide +kernel

/-- Agent roles: "the provision of information using dct:publisher for the Catalogue is still
    mandatory ..., while the provision of information using dct:publisher is strongly
    recommended for Dataset." -/
theorem publisher_levels :
    levelOf "dcat:Catalog" "dct:publisher" = some .mandatory ∧
    levelOf "dcat:Dataset" "dct:publisher" = some .recommended := by decide +kernel

/-- "Notes on alignment with DCAT 3": the change list, checked against the tables. -/
theorem alignment_changes :
    -- "Added class Dataset Series"
    classEntries.any (·.iri == "dcat:DatasetSeries") = true ∧
    -- "Replaced the URI mapping for the Dataset properties hasVersion, isVersionOf and version"
    (rowsOf "Dataset").any (·.prop == "dcat:hasVersion") = true ∧
    (rowsOf "Dataset").any (·.prop == "dcat:version") = true ∧
    (rowsOf "Dataset").any (·.prop == "dcat:isVersionOf") = false ∧
    -- "Fixed the range for Distribution bytesize"
    ((rowsOf "Distribution").find? (·.prop == "dcat:byteSize")).map (·.range) = some "xsd:nonNegativeInteger" ∧
    -- "Changed the range for Location geometry"
    ((rowsOf "Location").find? (·.prop == "locn:geometry")).map (·.range) = some "Geometry" ∧
    -- "Add the properties publisher and format to Data Service"
    (rowsOf "DataService").any (·.prop == "dct:publisher") = true ∧
    (rowsOf "DataService").any (·.prop == "dct:format") = true ∧
    -- "Lift the max cardinality for property application profile for Catalogue Record"
    ((rowsOf "CatalogueRecord").find? (·.label == "application profile")).map (·.cardinality)
      = some ⟨0, none⟩ ∧
    -- "Add new property applicable legislation"
    (propRows.filter (·.prop == "dcatap:applicableLegislation")).map (·.cls) =
      ["Catalogue", "DataService", "Dataset", "DatasetSeries", "Distribution"] := by
  decide +kernel

/-- Controlled-vocabulary table against the property tables: every (property, class) pair of
    the tables has a row, except `dcat:theme` on Catalogue, which has no `dcat:theme` row
    (Observation 11). -/
theorem cv_pairs_in_tables :
    (cvTable.flatMap fun r => r.classes.filterMap fun a =>
      if (rowsOf a).any (·.prop == r.prop) then none else some (r.prop, a)) =
      [("dcat:theme", "Catalogue")] := by decide +kernel

/-- Legal Resource usage note: "In this data specification the use is restricted to instances of
    this class that follow the (ELI) URI guidelines."  The guidelines are another document (the
    European Legislation Identifier), so the test is an argument `eli`; an instance of
    `eli:LegalResource` that is not an IRI accepted by `eli` is reported. -/
def legalResourceIssues (eli : IRI → Bool) (g : Graph) : List Term :=
  (g.instancesOf "http://data.europa.eu/eli/ontology#LegalResource").filter fun n =>
    match n with
    | .iri u => !eli u
    | _ => true

/-- With the test "starts with the ELI base `http://data.europa.eu/eli/`" an instance of a
    legal resource under that base is accepted, a blank node and an IRI elsewhere are not. -/
example :
    let g : Graph := [⟨.iri "http://data.europa.eu/eli/dir/2019/1024/oj", rdfType, .iri "http://data.europa.eu/eli/ontology#LegalResource"⟩,
                      ⟨.iri "http://example.org/law", rdfType, .iri "http://data.europa.eu/eli/ontology#LegalResource"⟩,
                      ⟨.bnode "b", rdfType, .iri "http://data.europa.eu/eli/ontology#LegalResource"⟩]
    legalResourceIssues (fun u => u.startsWith "http://data.europa.eu/eli/") g =
      [.iri "http://example.org/law", .bnode "b"] := by decide +kernel

end Owl2Verify.SemWeb.Full.DcatAp
