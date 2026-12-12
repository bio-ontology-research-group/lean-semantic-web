import Owl2Verify.SemWeb.Full.OrgDcat.Dcat
import Owl2Verify.SemWeb.Full.OrgDcat.Conformance

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.DcatMore
  Completion pass (December 2026) for "Data Catalog Vocabulary (DCAT) - Version 3": the formal
  content of the usage notes, the PROV / ODRL / time / spatial notes, the section 4 conformance
  clauses, the section 11.4 and Appendix B tables, the section 14.2.1 recommendations on the IRIs of
  standards, and a recogniser for the well-known-text (WKT) geometry literals of the examples.

  Everything here is added on top of `Dcat`; no earlier declaration is changed.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

private abbrev N := ClassExpr.named
private def dom (p c : IRI) : Axiom := .domain p (N c)
private def rng (p c : IRI) : Axiom := .range p (N c)
private def sub (c d : IRI) : Axiom := .subClassOf c (N d)
private def subP (p q : IRI) : Axiom := .subPropertyOf p q
private def inv (p q : IRI) : Axiom := .inverseOf p q
private def mkV (k : String) (s : Term) (d : String) : Violation := ⟨k, s, d⟩

/-! ## Statements of the usage notes and of the sources the notes rely on -/

/-- The statements of the notes of section 6 that were not in `dcatDocExternal`:

    * 9 and 6.8.7: "use dcterms:rights, and its sub-properties dcterms:license and
      dcterms:accessRights";
    * 6.4.14 (see also of `dcterms:relation`): the properties listed there are sub-properties of
      `dcterms:relation` (`dcat:distribution` is stated in the table of 6.6.1; `dcterms:hasPart`
      has the sub-properties `dcat:resource`, `dcat:catalog`, `dcat:dataset`, `dcat:service`);
    * 6.15.3, 6.15.4: use of `time:hasBeginning` / `time:hasEnd` "entails that value of the
      dcterms:temporal property is a member of the time:TemporalEntity class" (OWL-Time: domain
      `time:TemporalEntity`; `time:Instant` and `time:Interval` are sub-classes of
      `time:TemporalEntity`, `time:ProperInterval` of `time:Interval`: the saved OWL-Time file);
    * 6.16.1: the range `locn:Geometry` of `locn:geometry`, "the geometry could be encoded by a
      literal, as WKT (geosparql:wktLiteral)": the stated range already admits WKT literals
      (`dcatDatatypes.literalOk`); the union of the class and the datatype written here is
      implied by the stated range and adds nothing (kept for `dcatGeoOnt`; second correction
      pass, XVOC-18: it is not a widening the text requires);
    * 6.4.15, 6.4.18, 15: the PROV-O axioms the notes rely on (saved PROV-O file: domain of
      `prov:qualifiedInfluence` is `unionOf(Activity, Agent, Entity)`, range `prov:Influence`;
      `prov:EntityInfluence`, `prov:AgentInfluence` sub-classes of `prov:Influence`,
      `prov:Attribution` of `prov:AgentInfluence`), and 11.4: `prov:generalizationOf` is the
      inverse of `prov:specializationOf` (PROV-O inverses module). -/
def dcatExternalMore : Ontology :=
  [subP "dcterms:license" "dcterms:rights", subP "dcterms:accessRights" "dcterms:rights",
   subP "dcterms:hasPart" "dcterms:relation", subP "dcterms:isPartOf" "dcterms:relation",
   subP "dcterms:conformsTo" "dcterms:relation", subP "dcterms:isFormatOf" "dcterms:relation",
   subP "dcterms:hasFormat" "dcterms:relation", subP "dcterms:isVersionOf" "dcterms:relation",
   subP "dcterms:hasVersion" "dcterms:relation", subP "dcterms:replaces" "dcterms:relation",
   subP "dcterms:isReplacedBy" "dcterms:relation", subP "dcterms:references" "dcterms:relation",
   subP "dcterms:isReferencedBy" "dcterms:relation", subP "dcterms:requires" "dcterms:relation",
   subP "dcterms:isRequiredBy" "dcterms:relation",
   dom "time:hasBeginning" "time:TemporalEntity", dom "time:hasEnd" "time:TemporalEntity",
   sub "time:Instant" "time:TemporalEntity", sub "time:Interval" "time:TemporalEntity",
   sub "time:ProperInterval" "time:Interval",
   .range "locn:geometry" (.union (N "locn:Geometry") (N "geosparql:wktLiteral")),
   .domain "prov:qualifiedInfluence" (.union (N "prov:Activity") (.union (N "prov:Agent") (N "prov:Entity"))),
   rng "prov:qualifiedInfluence" "prov:Influence",
   sub "prov:EntityInfluence" "prov:Influence", sub "prov:AgentInfluence" "prov:Influence",
   sub "prov:Attribution" "prov:AgentInfluence",
   inv "prov:specializationOf" "prov:generalizationOf"]

/-- §6.15.3/6.15.4 usage note, second sentence: "In this context this could be taken to imply that
    dcterms:PeriodOfTime is equivalent to the sub-class time:ProperInterval".  Kept apart from
    `dcatExternalMore`: the text says only "could be taken to imply". -/
def periodProperIntervalReading : Axiom := .equivClass "dcterms:PeriodOfTime" (N "time:ProperInterval")

/-- The ontology used for the examples of the completion pass: the file, the statements of the
    document and the statements of the notes. -/
def dcatFullOnt : Ontology := dcatCheckOnt ++ dcatExternalMore

/-! ## Usage-note entailments about `prov:Entity` (6.4.15, 6.4.18, 6.6.8, 15) -/

/-- Premises of the argument of the Note in 6.4.15: `dcat:qualifiedRelation` is a sub-property of
    `prov:qualifiedInfluence`, whose domain in PROV-O is `unionOf(Activity, Agent, Entity)`. -/
def noteOnt : Ontology :=
  [subP "dcat:qualifiedRelation" "prov:qualifiedInfluence",
   .domain "prov:qualifiedInfluence" (.union (N "prov:Activity") (.union (N "prov:Agent") (N "prov:Entity")))]

/-- The graph of the Note: one use of `dcat:qualifiedRelation`. -/
def noteGraph : Graph := [⟨.iri "x", "dcat:qualifiedRelation", .bnode "r"⟩]

/-- 6.4.15 Note: "Since this property is a sub-property of prov:qualifiedInfluence, use of this
    property on an individual entails that the context resource is a member of the class
    prov:Entity [PROV-O]" -- and 15: "Because of the global domain constraints on
    prov:qualifiedAttribution and the super-property of dcat:qualifiedRelation, use of the
    qualified forms entail that the context resource is a member of the class prov:Entity".
    The sentence about the *super-property* does not hold: the statements the Note relies on do
    not entail `x a prov:Entity` (countermodel).  The sentence about `prov:qualifiedAttribution`
    holds (`entity_from_qualifiedAttribution`).  Confirmed by the independent review (NVOCB-23). -/
theorem note_entity_not_entailed :
    ¬ GraphEntails noteOnt noteGraph (ty "x" "prov:Entity") := by
  intro h
  let val : Term → Nat := fun t => match t with
    | .iri "prov:Entity" => 1
    | .iri "prov:Activity" => 2
    | .iri "prov:Agent" => 3
    | .bnode _ => 4
    | _ => 0
  let I : Interp Nat :=
    { val := val
      prop := fun p a b => (p = "dcat:qualifiedRelation" ∧ a = 0 ∧ b = 4)
        ∨ (p = "prov:qualifiedInfluence" ∧ a = 0 ∧ b = 4) ∨ (p = rdfType ∧ a = 0 ∧ b = 2)
      named := fun _ => True }
  have hm : Models noteOnt I := by
    intro ax hax
    simp only [noteOnt, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl
    · intro x y hxy
      rcases hxy with ⟨_, h1, h2⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact Or.inr (Or.inl ⟨by decide, h1, h2⟩)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    · intro x y hxy
      rcases hxy with ⟨h0, _⟩ | ⟨_, h1, _⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · subst h1
        exact Or.inl (Or.inr (Or.inr ⟨by decide, rfl, by decide⟩))
      · exact absurd h0 (by decide)
  have hg : SatGraph I noteGraph := by
    intro t ht
    simp only [noteGraph, List.mem_singleton] at ht
    subst ht
    exact Or.inl ⟨rfl, rfl, rfl⟩
  have := h Nat I hm hg
  rcases this with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h2⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h2 (by decide)

/-- The Note about `prov:qualifiedAttribution` (6.4.18: "Use of this property on an individual
    entails that the context resource is a member of the class prov:Entity") does hold, from the
    domain axiom `prov:qualifiedAttribution` of the document. -/
theorem entity_from_qualifiedAttribution :
    GraphEntails dcatDocExternal [⟨.iri "x", "prov:qualifiedAttribution", .bnode "a"⟩]
      (ty "x" "prov:Entity") := by
  intro α I hm hg
  have h1 := hg _ (List.mem_singleton_self _)
  exact hm (dom "prov:qualifiedAttribution" "prov:Entity") (by decide +kernel) _ _ h1

/-- 6.6.8 Note: use of `prov:wasGeneratedBy` entails that the context resource is a `prov:Entity`
    (the domain axiom of the table). -/
theorem entity_from_wasGeneratedBy :
    GraphEntails dcatDocExternal [⟨.iri "x", "prov:wasGeneratedBy", .iri "a"⟩] (ty "x" "prov:Entity") := by
  intro α I hm hg
  have h1 := hg _ (List.mem_singleton_self _)
  exact hm (dom "prov:wasGeneratedBy" "prov:Entity") (by decide +kernel) _ _ h1

/-- 6.15.3 / 6.15.4 Notes: use of `time:hasBeginning` or `time:hasEnd` on a value of
    `dcterms:temporal` entails that this value is a `time:TemporalEntity`. -/
theorem temporalEntity_entailed :
    GraphEntails dcatExternalMore [⟨.iri "p", "time:hasBeginning", .iri "i"⟩] (ty "p" "time:TemporalEntity")
    ∧ GraphEntails dcatExternalMore [⟨.iri "p", "time:hasEnd", .iri "i"⟩] (ty "p" "time:TemporalEntity") := by
  constructor
  · intro α I hm hg
    exact hm (dom "time:hasBeginning" "time:TemporalEntity") (by decide +kernel) _ _ (hg _ (List.mem_singleton_self _))
  · intro α I hm hg
    exact hm (dom "time:hasEnd" "time:TemporalEntity") (by decide +kernel) _ _ (hg _ (List.mem_singleton_self _))

/-- With the reading "dcterms:PeriodOfTime is equivalent to time:ProperInterval" a period that is
    only typed `dcterms:PeriodOfTime` is a `time:ProperInterval`, and conversely. -/
theorem period_reading :
    GraphEntails [periodProperIntervalReading] [ty "p" "dcterms:PeriodOfTime"] (ty "p" "time:ProperInterval") := by
  intro α I hm hg
  exact ((hm periodProperIntervalReading (List.mem_singleton_self _)) _).1 (hg _ (List.mem_singleton_self _))

/-- 11.4: "prov:generalizationOf and prov:specializationOf are semantically broader than their
    sub-properties dcat:hasVersion and dcat:isVersionOf, respectively": `dcat:isVersionOf` is a
    sub-property of `prov:specializationOf`, from the statements of the file (inverse of
    `dcat:hasVersion`, `hasVersion ⊑ prov:generalizationOf`) and the inverse axiom of PROV-O. -/
theorem isVersionOf_sub_specializationOf :
    OntEntails (dcatFile ++ dcatExternalMore) (subP "dcat:isVersionOf" "prov:specializationOf") := by
  intro α I hm x y h
  have h1 := (hm (inv "dcat:isVersionOf" "dcat:hasVersion") (by decide +kernel) x y).1 h
  have h2 := hm (subP "dcat:hasVersion" "prov:generalizationOf") (by decide +kernel) y x h1
  exact (hm (inv "prov:specializationOf" "prov:generalizationOf") (by decide +kernel) x y).2 h2

/-- 6.4.14: the properties of the "see also" list are sub-properties of `dcterms:relation`,
    including `dcat:distribution` (6.6.1) and the four sub-properties of `dcterms:hasPart`
    (6.3.3-6.3.6) and `dcat:hasVersion`. -/
theorem relation_subproperties :
    ["dcat:distribution", "dcat:resource", "dcat:catalog", "dcat:dataset", "dcat:service",
     "dcat:hasVersion", "dcterms:hasPart", "dcterms:isPartOf", "dcterms:conformsTo",
     "dcterms:isFormatOf", "dcterms:hasFormat", "dcterms:isVersionOf", "dcterms:hasVersion",
     "dcterms:replaces", "dcterms:isReplacedBy", "dcterms:references", "dcterms:isReferencedBy",
     "dcterms:requires", "dcterms:isRequiredBy"].all (fun p =>
       (closureS (dcatFile ++ dcatExternalMore) [⟨.iri "a", p, .iri "b"⟩]).contains
         ⟨.iri "a", "dcterms:relation", .iri "b"⟩) = true := by
  decide +kernel

/-- 9: license and access rights are sub-properties of `dcterms:rights`. -/
theorem rights_subproperties :
    OntEntails dcatExternalMore (subP "dcterms:license" "dcterms:rights")
    ∧ OntEntails dcatExternalMore (subP "dcterms:accessRights" "dcterms:rights") :=
  ⟨fun _ _ hm => hm _ (by decide +kernel), fun _ _ hm => hm _ (by decide +kernel)⟩

/-! ## Usage notes as checks over graphs (all reported as warnings: SHOULD / MAY / "recommended") -/

/-- 6.4.9 `dcterms:language`: "Resources defined by the Library of Congress (ISO 639-1, ISO 639-2)
    SHOULD be used.  If a ISO 639-1 (two-letter) code is defined for language, then its
    corresponding IRI SHOULD be used; if no ISO 639-1 code is defined, then IRI corresponding to the
    ISO 639-2 (three-letter) code SHOULD be used."  PARAMETER `iso1Of`: the correspondence of an
    ISO 639-2 IRI to the ISO 639-1 IRI of the same language, if there is one (library data, not
    part of the document). -/
def languageViolations (iso1Of : IRI → Option IRI) (g : Graph) : List Violation :=
  (g.filter (·.p == "dcterms:language")).filterMap fun t => match t.o with
    | .iri l =>
        if l.startsWith "http://id.loc.gov/vocabulary/iso639-1/" then none
        else if l.startsWith "http://id.loc.gov/vocabulary/iso639-2/" then
          (match iso1Of l with
           | some l1 => some (mkV "language-use-639-1" t.s l1)
           | none => none)
        else some (mkV "language-not-LoC" t.s l)
    | _ => some (mkV "language-not-an-IRI" t.s "literal")

/-- 6.4.9 usage note: "The value(s) provided for members of a catalog (i.e., dataset or service)
    override the value(s) provided for the catalog if they conflict."  Reading: the effective
    languages of a resource are its own; if it has none, those of the catalogs listing it. -/
def effectiveLanguages (g : Graph) (x : Term) : List Term :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  let own := cl.objs x "dcterms:language"
  if own.isEmpty then (cl.subjs "dcat:resource" x).flatMap fun c => cl.objs c "dcterms:language" else own

/-- 6.6 / 6.8.5 / 6.8.7: "Information about licenses and rights SHOULD be provided on the level of
    Distribution": a distribution with neither `dcterms:license` nor `dcterms:rights`. -/
def distributionRightsWarnings (g : Graph) : List Violation :=
  (dedup (g.subjs rdfType (.iri "dcat:Distribution"))).filterMap fun d =>
    if (g.objs d "dcterms:license" ++ g.objs d "dcterms:rights").isEmpty
    then some (mkV "no-rights-on-distribution" d "dcterms:license") else none

/-- 6.6 / 6.8.5 / 6.8.7: "Information about licenses and rights MAY be provided for a Dataset in
    addition to but not instead of the information provided for the Distributions of that
    Dataset": a dataset that states a license or rights while one of its distributions states
    neither. -/
def rightsInsteadOfDistribution (g : Graph) : List Violation :=
  (g.filter (·.p == "dcat:distribution")).filterMap fun t =>
    if !((g.objs t.s "dcterms:license" ++ g.objs t.s "dcterms:rights").isEmpty)
       && (g.objs t.o "dcterms:license" ++ g.objs t.o "dcterms:rights").isEmpty
    then some (mkV "rights-only-on-dataset" t.s "dcat:distribution") else none

/-- 6.8.16 / 6.8.17: "dcat:mediaType SHOULD be used if the type of the distribution is defined by
    IANA" -- an IANA media type given as `dcterms:format` only. -/
def formatShouldBeMediaType (g : Graph) : List Violation :=
  (g.filter (·.p == "dcterms:format")).filterMap fun t => match t.o with
    | .iri f =>
        if f.startsWith "http://www.iana.org/assignments/media-types/" && !(g.has t.s "dcat:mediaType" t.o)
        then some (mkV "iana-type-as-format" t.s f) else none
    | _ => none

/-- 6.8.16 "dcat:mediaType ... media type of the distribution as defined by IANA": a value of
    `dcat:mediaType` that is not an IANA media type IRI. -/
def mediaTypeNotIana (g : Graph) : List Violation :=
  (g.filter (·.p == "dcat:mediaType")).filterMap fun t => match t.o with
    | .iri f => if f.startsWith "http://www.iana.org/assignments/media-types/" then none
        else some (mkV "mediatype-not-iana" t.s f)
    | _ => some (mkV "mediatype-not-iana" t.s "literal")

/-- 6.3.2: "It is recommended that the taxonomy is organized in a skos:ConceptScheme,
    skos:Collection, owl:Ontology or similar". -/
def themeTaxonomyWarnings (g : Graph) : List Violation :=
  (g.filter (·.p == "dcat:themeTaxonomy")).filterMap fun t =>
    if ["skos:ConceptScheme", "skos:Collection", "owl:Ontology"].any (fun c => g.isA t.o c) then none
    else some (mkV "theme-taxonomy-not-a-KOS" t.o "dcat:themeTaxonomy")

/-- 6.11: "It is recommended to use either skos:inScheme or skos:topConceptOf on every skos:Concept
    used to classify datasets": a `dcat:theme` value typed `skos:Concept` with neither. -/
def conceptSchemeWarnings (g : Graph) : List Violation :=
  (g.filter (·.p == "dcat:theme")).filterMap fun t =>
    if g.isA t.o "skos:Concept" && (g.objs t.o "skos:inScheme").isEmpty
       && (g.objs t.o "skos:topConceptOf").isEmpty
    then some (mkV "concept-without-scheme" t.o "skos:inScheme") else none

/-- 6.4.4, 6.4.10: "Resources of type foaf:Agent are recommended as values for this property"
    (`dcterms:creator`, `dcterms:publisher`): a value not typed `foaf:Agent` (after the sub-class
    statements of §6.12). -/
def agentValueWarnings (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatDocExternal) g
  (["dcterms:creator", "dcterms:publisher"].flatMap fun p =>
    (g.filter (·.p == p)).filterMap fun t =>
      if cl.isA t.o "foaf:Agent" then none else some (mkV "value-not-an-agent" t.o p))

/-- 6.15 usage note: the start and the end of a period "SHOULD be given by using properties
    dcat:startDate or time:hasBeginning, and dcat:endDate or time:hasEnd"; "the interval can also
    be open - i.e., it can have just a start or just an end".  A period without any of the four
    properties. -/
def periodBoundsViolations (g : Graph) : List Violation :=
  (g.subjs rdfType (.iri "dcterms:PeriodOfTime")).filterMap fun x =>
    if (g.objs x "dcat:startDate" ++ g.objs x "time:hasBeginning" ++ g.objs x "dcat:endDate"
        ++ g.objs x "time:hasEnd").isEmpty
    then some (mkV "period-without-bounds" x "dcat:startDate/dcat:endDate") else none

/-- 6.8.20: "The checksum is related to the download URL": a distribution with a checksum and no
    `dcat:downloadURL` (reading). -/
def checksumDownloadWarnings (g : Graph) : List Violation :=
  (g.filter (·.p == "spdx:checksum")).filterMap fun t =>
    if (g.objs t.s "dcat:downloadURL").isEmpty then some (mkV "checksum-without-downloadURL" t.s "spdx:checksum")
    else none

/-- 6.5: "If a catalog is represented as an RDF Dataset with named graphs, ... place the
    description of each dataset (...) into a separate named graph.  The name of that graph SHOULD
    be the IRI of the catalog record."  A named-graph dataset is a list of (name, graph). -/
abbrev NamedGraphs := List (IRI × Graph)

def recordGraphViolations (ds : NamedGraphs) : List Violation :=
  ds.flatMap fun ng => (ng.2.subjs rdfType (.iri "dcat:CatalogRecord")).filterMap fun r =>
    if r == .iri ng.1 then none else some (mkV "graph-name-not-the-record" r ng.1)

/-- 14.2.1: "Use the IRI of the standard / specification, and not the namespace IRI": a
    `dcterms:conformsTo` value that is one of the namespace IRIs of the tables of section 3. -/
def conformsToNamespaceViolations (g : Graph) : List Violation :=
  (g.filter (·.p == "dcterms:conformsTo")).filterMap fun t => match t.o with
    | .iri o => if (dcatPrefixes ++ dcatPrefixesNonNormative).any (·.2 == o)
        then some (mkV "conformsTo-namespace-iri" t.s o) else none
    | _ => none

/-- 14.2.1: "Use the non-versioned IRI.  If you need to express conformance with a specific version
    of the standard / specification, use both the un-versioned and the versioned IRI."  PARAMETER
    `versions`: pairs (versioned IRI, un-versioned IRI) of the standards in use. -/
def conformsToVersionViolations (versions : List (IRI × IRI)) (g : Graph) : List Violation :=
  versions.flatMap fun vp => (g.subjs "dcterms:conformsTo" (.iri vp.1)).filterMap fun s =>
    if g.has s "dcterms:conformsTo" (.iri vp.2) then none else some (mkV "versioned-without-unversioned" s vp.1)

/-- 12.2: "the dataset series takes as value the union of those specified in child datasets": for
    `dcterms:spatial`, every value of a child is a value of the series when the series states any
    (reading of "typically"). -/
def seriesSpatialViolations (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  (cl.subjs rdfType (.iri "dcat:DatasetSeries")).flatMap fun s =>
    if (cl.objs s "dcterms:spatial").isEmpty then [] else
    (cl.subjs "dcat:inSeries" s).flatMap fun k => (cl.objs k "dcterms:spatial").filterMap fun v =>
      if cl.has s "dcterms:spatial" v then none else some (mkV "series-spatial" s "dcterms:spatial")

/-- 12.2: "If the temporal coverage of child datasets is a different year, e.g., 2018, 2019, 2020,
    the temporal coverage of the series will be the time period between years 2018 and 2020":
    the period of the series contains the period of every child (dates compared as strings of the
    same format; reading). -/
def seriesTemporalViolations (g : Graph) : List Violation :=
  let cl := closureNoDR (schemaOnly dcatFile) g
  let bound (x : Term) (p : IRI) : List String :=
    ((cl.objs x "dcterms:temporal").flatMap fun per => cl.objs per p).filterMap litLex
  (cl.subjs rdfType (.iri "dcat:DatasetSeries")).flatMap fun s =>
    (cl.subjs "dcat:inSeries" s).flatMap fun k =>
      ((bound k "dcat:startDate").filterMap fun st => match minStr (bound s "dcat:startDate") with
        | some m => if m ≤ st then none else some (mkV "series-start-after-child" s st)
        | none => none)
      ++ ((bound k "dcat:endDate").filterMap fun en => match maxStr (bound s "dcat:endDate") with
        | some m => if en ≤ m then none else some (mkV "series-end-before-child" s en)
        | none => none)

/-- All warnings of the completion pass (graph-only ones; parameters supplied by the caller). -/
def dcatWarnings (iso1Of : IRI → Option IRI) (g : Graph) : List Violation :=
  languageViolations iso1Of g ++ distributionRightsWarnings g ++ rightsInsteadOfDistribution g
  ++ formatShouldBeMediaType g ++ mediaTypeNotIana g ++ themeTaxonomyWarnings g
  ++ conceptSchemeWarnings g ++ agentValueWarnings g ++ periodBoundsViolations g
  ++ checksumDownloadWarnings g ++ conformsToNamespaceViolations g ++ seriesSpatialViolations g
  ++ seriesTemporalViolations g

/-! ## Section 4 conformance: the clauses that were only prose -/

/-- 4, clause 3: "The contents of all metadata fields that are held in the catalog and that
    contain data about the catalog itself, the corresponding cataloged resources, and distributions
    are included in this RDF description and are expressed using the appropriate classes and
    properties from DCAT, except where no such class or property exists."  The fields held in the
    catalog are PARAMETER `held` (a graph of what the catalog stores, in terms of DCAT where
    possible); `noDcatTerm` says that no DCAT class or property exists for a term of the
    other vocabularies (PARAMETER, the judgement "where no such class or property exists"). -/
def CatalogDescribed (held : Graph) (noDcatTerm : IRI → Prop) (g : Graph) : Prop :=
  (∀ t ∈ held, t ∈ g) ∧ (∀ t ∈ g, t ∈ held → ¬ (t.p.startsWith "dcat:") → noDcatTerm t.p)

/-- 4, clause 1: "Access to data is organized into datasets, distributions, data services and
    dataset series": formal reading: the graph describes at least one of `dcat:Dataset`,
    `dcat:Distribution`, `dcat:DataService`, `dcat:DatasetSeries` and every distribution belongs to
    a dataset or is the object of nothing else (each `dcat:Distribution` is the value of
    `dcat:distribution`).  Reading; the document states the clause as a practice. -/
def AccessOrganised (g : Graph) : Prop :=
  (∃ c ∈ ["dcat:Dataset", "dcat:Distribution", "dcat:DataService", "dcat:DatasetSeries"],
      ∃ t ∈ g, t.p = rdfType ∧ t.o = .iri c)
  ∧ ∀ t ∈ g, t.p = rdfType → t.o = .iri "dcat:Distribution" → ∃ u ∈ g, u.p = "dcat:distribution" ∧ u.o = t.s

/-- 4: "DCAT-compliant catalogs MAY include additional non-DCAT metadata fields and additional RDF
    data in the catalog's RDF description": triples whose predicate occurs in no axiom of the file
    can be added without losing conformance (`consistent_extend`). -/
theorem dcat_extra_metadata_allowed (g e : Graph) (h : FreshFor dcatFile e = true) :
    DcatConformant g → DcatConformant (g ++ e) :=
  consistent_extend dcatFile g e (freshFor_sound dcatFile e h)

/-- A concrete additional field (`ex:internalCode` for the catalog) is such a triple. -/
theorem extra_field_fresh : FreshFor dcatFile [⟨.iri "ex:dataset-001", "ex:internalCode", .iri "ex:c1"⟩] = true := by
  decide +kernel

/-- An extended DCAT profile (4): cardinality constraint "a dataset has at least one title" (a
    "minimum set of required metadata fields"), required terms, and controlled values. -/
def exampleProfile : ProfileX where
  extraAxioms := []
  requiredTerms := ["dcterms:title"]
  allowedValues := fun _ => none
  cardReqs := [⟨"dcat:Dataset", "dcterms:title", 1, none⟩]
  access := fun _ => True

theorem exampleProfile_conforms_dcat (g : Graph) : exampleProfile.Conforms dcatFile g → DcatConformant g :=
  ProfileX.conforms_base exampleProfile dcatFile g

/-! ## Section 11.4 and Appendix B tables, section 14.2.1 table -/

/-- 11.4: "Similar (but not equivalent) versioning properties in DCAT, OWL, DCTERMS, and PROV-O":
    rows (DCAT property, OWL, DCTERMS, PROV-O), with the empty cells as `none`. -/
def versionCorrespondence : List (IRI × Option IRI × Option IRI × Option IRI) :=
  [("dcat:hasVersion", none, some "dcterms:hasVersion", some "prov:generalizationOf"),
   ("dcat:isVersionOf", none, some "dcterms:isVersionOf", some "prov:specializationOf"),
   ("dcat:hasCurrentVersion", some "owl:versionIRI", none, none),
   ("dcat:previousVersion", some "owl:priorVersion", none, some "prov:wasRevisionOf"),
   ("dcat:version", some "owl:versionInfo", none, none)]

/-- Those correspondences of the table that are sub-property statements of the file: `hasVersion`
    to both columns, `previousVersion` to `prov:wasRevisionOf`; the document says the DCAT
    properties are the more specific ones for `hasVersion`/`isVersionOf`. -/
theorem versionCorrespondence_subproperty :
    OntEntails (dcatFile ++ dcatExternalMore) (subP "dcat:hasVersion" "dcterms:hasVersion")
    ∧ OntEntails (dcatFile ++ dcatExternalMore) (subP "dcat:hasVersion" "prov:generalizationOf")
    ∧ OntEntails (dcatFile ++ dcatExternalMore) (subP "dcat:previousVersion" "prov:wasRevisionOf") :=
  ⟨fun _ _ hm => hm _ (by decide +kernel), fun _ _ hm => hm _ (by decide +kernel),
   fun _ _ hm => hm _ (by decide +kernel)⟩

/-- Appendix B (non-normative): "Alignment with Schema.org", the table of correspondences DCAT
    element -> schema.org target element(s) (`sdo`; the table's note on `dcat:keyword`: "dcat:keyword
    is singular, sdo:keywords is plural").  The relation (`rdfs:subClassOf`, `owl:equivalentClass`,
    `skos:closeMatch`, ...) is in the RDF file of the alignment and is not given by the table. -/
def schemaOrgAlignment : List (String × List String) :=
  [("dcat:Resource", ["sdo:Thing"]), ("dcterms:title", ["sdo:name"]),
   ("dcterms:description", ["sdo:description"]), ("dcat:keyword", ["sdo:keywords"]),
   ("dcat:theme", ["sdo:about"]), ("dcterms:identifier", ["sdo:identifier"]),
   ("dcterms:type", ["sdo:additionalType"]), ("dcterms:issued", ["sdo:datePublished"]),
   ("dcterms:modified", ["sdo:dateModified"]), ("dcterms:language", ["sdo:inLanguage"]),
   ("dcterms:relation", ["sdo:isRelatedTo"]), ("dcat:landingPage", ["sdo:url"]),
   ("dcterms:publisher", ["sdo:publisher"]), ("dcat:contactPoint", ["sdo:contactPoint"]),
   ("dcat:version", ["sdo:version"]), ("dcat:Catalog", ["sdo:DataCatalog"]),
   ("dcterms:hasPart", ["sdo:hasPart"]), ("dcat:dataset", ["sdo:dataset"]),
   ("dcat:distribution", ["sdo:distribution"]), ("dcat:Dataset", ["sdo:Dataset"]),
   ("dcat:Dataset with dcterms:accrualPeriodicity fixed to <http://purl.org/cld/freq/continuous>",
     ["sdo:DataFeed"]),
   ("dcterms:spatial", ["sdo:spatialCoverage"]), ("dcterms:temporal", ["sdo:temporalCoverage"]),
   ("dcterms:accrualPeriodicity", ["sdo:repeatFrequency"]),
   ("prov:wasGeneratedBy", ["[ owl:inverseOf sdo:result ]"]), ("dcat:inSeries", ["sdo:isPartOf"]),
   ("dcat:DatasetSeries", ["sdo:CreativeWorkSeries"]), ("dcat:Distribution", ["sdo:DataDownload"]),
   ("dcterms:format", ["sdo:encodingFormat"]), ("dcat:mediaType", ["sdo:encodingFormat"]),
   ("dcat:byteSize", ["sdo:contentSize"]), ("dcat:accessURL", ["sdo:contentUrl"]),
   ("dcat:downloadURL", ["sdo:contentUrl"]), ("dcterms:license", ["sdo:license"]),
   ("dcat:DataService", ["sdo:WebAPI"]), ("dcat:endpointURL", ["sdo:url"]),
   ("dcat:endpointDescription", ["sdo:documentation", "sdo:hasOfferCatalog"]),
   ("dcterms:type in the context of a dcat:DataService", ["sdo:serviceType"]),
   ("dcat:servesDataset", ["sdo:serviceOutput"]), ("dcat:Relationship", ["sdo:Role"])]

theorem schemaOrgAlignment_size : schemaOrgAlignment.length = 40 := by decide +kernel

/-- 14.2.1 Example 46: "IRIs for standards": the table of IRIs of some of the standards used in the
    examples. -/
def standardIRIs : List (IRI × String) :=
  [("https://www.w3.org/TR/owl2-overview/", "[OWL2-OVERVIEW]"),
   ("https://www.w3.org/TR/rdf-schema/", "[RDF-SCHEMA]"),
   ("https://www.w3.org/TR/sparql11-protocol/", "[SPARQL11-PROTOCOL]"),
   ("http://www.opengis.net/def/serviceType/ogc/csw/", "[CSW]"),
   ("http://www.opengis.net/def/serviceType/ogc/wfs/", "[WFS]"),
   ("http://www.opengis.net/def/serviceType/ogc/wms/", "[WMS]")]

/-- None of the standards of Example 46 is a namespace IRI of the tables of section 3: the rule
    "not the namespace IRI" is respected by the table itself. -/
theorem standardIRIs_not_namespaces :
    standardIRIs.all (fun r => !((dcatPrefixes ++ dcatPrefixesNonNormative).any (·.2 == r.1))) = true := by
  decide +kernel

/-! ## Well-known-text (WKT) geometry literals of the spatial examples -/

/-- Tokens of the WKT subset. -/
inductive WTok where
  | word (s : String)
  | num (s : String)
  | lp
  | rp
  | comma
  | iriref (s : String)
  deriving DecidableEq, Repr

private def isNumChar (c : Char) : Bool :=
  c.isDigit || c == '.' || c == '-' || c == '+' || c == 'e' || c == 'E'

/-- Tokenizer (fuel: one step per token). -/
def wktTokens : Nat → List Char → List WTok → Option (List WTok)
  | 0, cs, acc => if cs.isEmpty then some acc.reverse else none
  | _ + 1, [], acc => some acc.reverse
  | n + 1, c :: cs, acc =>
    if c.isWhitespace then wktTokens n cs acc
    else if c == '(' then wktTokens n cs (.lp :: acc)
    else if c == ')' then wktTokens n cs (.rp :: acc)
    else if c == ',' then wktTokens n cs (.comma :: acc)
    else if c == '<' then
      match cs.span (fun d => d != '>') with
      | (body, '>' :: rest) => wktTokens n rest (.iriref (String.ofList body) :: acc)
      | _ => none
    else if c.isAlpha then
      match (c :: cs).span Char.isAlpha with
      | (w, rest) => wktTokens n rest (.word (String.ofList w) :: acc)
    else if isNumChar c then
      match (c :: cs).span isNumChar with
      | (w, rest) => wktTokens n rest (.num (String.ofList w) :: acc)
    else none

/-- A well-formed decimal number token (sign, digits, optional fraction, optional exponent). -/
def wktNumOk (s : String) : Bool :=
  let cs := s.toList
  let cs := match cs with | '-' :: r => r | '+' :: r => r | r => r
  let sp := cs.span Char.isDigit
  let afterFrac := match sp.2 with
    | '.' :: r => some (r.span Char.isDigit)
    | r => some ([], r)
  match afterFrac with
  | none => false
  | some fr =>
    (!sp.1.isEmpty || !fr.1.isEmpty) &&
      (match fr.2 with
       | [] => true
       | e :: r => (e == 'e' || e == 'E') &&
           (let r := match r with | '-' :: r' => r' | '+' :: r' => r' | r' => r'
            !r.isEmpty && r.all Char.isDigit))

/-- Coordinate list `x y , x y , ...` (two numbers per position). -/
def wktCoords : List WTok → Option (List (String × String) × List WTok)
  | .num x :: .num y :: .comma :: rest =>
      match wktCoords rest with
      | some (cs, r) => some ((x, y) :: cs, r)
      | none => none
  | .num x :: .num y :: rest => some ([(x, y)], rest)
  | _ => none

/-- Rings `( coords ) , ( coords ) ...` (fuel: number of tokens). -/
def wktRings : Nat → List WTok → Option (List (List (String × String)) × List WTok)
  | 0, _ => none
  | n + 1, .lp :: rest =>
      match wktCoords rest with
      | some (cs, .rp :: .comma :: r2) =>
          match wktRings n r2 with
          | some (rs, r3) => some (cs :: rs, r3)
          | none => none
      | some (cs, .rp :: r2) => some ([cs], r2)
      | _ => none
  | _, _ => none

/-- A closed linear ring: at least four positions, first = last. -/
def ringClosed (r : List (String × String)) : Bool :=
  r.length ≥ 4 && r.head? == r.getLast?

/-- A lexical recogniser for the WKT subset of the spatial examples (Examples 29-32, 60, 61):
    an optional `<crs IRI>` prefix, then `POINT (x y)` or `POLYGON ((x y, ...), ...)` with closed
    rings and decimal numbers.  SIMPLIFIED: GeoSPARQL's full WKT grammar (other geometry types,
    `Z`/`M` coordinates, empty geometries) is the delegated part. -/
def wktValid (s : String) : Bool :=
  match wktTokens (s.length + 1) s.toList [] with
  | none => false
  | some toks =>
    let toks := match toks with | .iriref _ :: r => r | r => r
    let numsOk (cs : List (String × String)) : Bool := cs.all fun c => wktNumOk c.1 && wktNumOk c.2
    match toks with
    | .word w :: .lp :: r =>
        if w.toUpper == "POINT" then
          (match wktCoords r with
           | some ([c], [.rp]) => numsOk [c]
           | _ => false)
        else if w.toUpper == "POLYGON" then
          (match wktRings (r.length + 1) r with
           | some (rs, [.rp]) => rs.all fun ring => ringClosed ring && numsOk ring
           | _ => false)
        else false
    | _ => false

/-- The datatype oracle of the spatial examples: `dcatDatatypes` plus the datatype
    `geosparql:wktLiteral` (also written `gsp:wktLiteral`, Example 60) whose value space is
    recognised by `wktValid` (PARAMETER of the document: the datatype belongs to GeoSPARQL). -/
def dcatGeoDatatypes : Datatypes :=
  { dcatDatatypes with
    isDatatype := fun c => dcatDatatypes.isDatatype c || c == "geosparql:wktLiteral" || c == "gsp:wktLiteral"
    inSpace := fun l c =>
      if c == "geosparql:wktLiteral" || c == "gsp:wktLiteral" then
        (match l with
         | .lit lex dt _ => (dt == "geosparql:wktLiteral" || dt == "gsp:wktLiteral") && wktValid lex
         | _ => false)
      else dcatDatatypes.inSpace l c }

/-- A closed polygon, a point with a CRS prefix, and the failure cases. -/
theorem wkt_checks :
    wktValid "POLYGON((3.053 47.975 , 7.24 47.975 , 7.24 53.504 , 3.053 53.504 , 3.053 47.975))" = true
    ∧ wktValid "POINT(4.88412 52.37509)" = true
    ∧ wktValid "<http://www.opengis.net/def/crs/EPSG/0/4283> POLYGON((1 1 , 2 1 , 2 2 , 1 1))" = true
    ∧ wktValid "POLYGON((1 1 , 2 1 , 2 2 , 1 2))" = false
    ∧ wktValid "POINT(1)" = false
    ∧ wktValid "LINESTRING(1 1 , 2 2)" = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
