/-!
  Owl2Verify.SemWeb.Full.ProvDc.Vocab

  Dublin Core to PROV Mapping (PROV-DC), W3C Working Group Note 30 April 2013
  (http://www.w3.org/TR/2013/NOTE-prov-dc-20130430/), Sections 1.1, 2.1, 2.2, 3.1, 3.2 and 3.5,
  plus the two mapping files the Note references, [PROV-DC-DIRECT-MAPPINGS]
  (https://www.w3.org/ns/prov-dc-directmappings.ttl) and [PROV-DC-REFINEMENTS]
  (https://www.w3.org/ns/prov-dc-refinements.ttl), as data.

  Modelling notes.
  * The DCMI Terms vocabulary (55 properties and 22 classes of the 2012 version the Note cites)
    and the PROV terms the Note uses are enumerations; IRIs that are neither (misspellings found
    in the mapping file, `ex:` names) are kept as `Iri.other` / `Iri.ex` strings.
  * The prose rationale column of Tables 4-10 is not transcribed (it carries no formal content).
  * Text inside HTML comments of the saved document (for example a commented-out
    `dct:isVersionOf owl:equivalentProperty prov:wasRevisionOf` row) is not part of the Note and is
    not transcribed.
-/

namespace Owl2Verify.SemWeb.Full.ProvDc

/-! ## DCMI Terms used by the Note -/

/-- The 55 properties of DCMI Metadata Terms ([DCTERMS], 14 June 2012), which Section 2.1 says
the vocabulary "currently consists of" ("a total of 25 out of 55 terms"). -/
inductive DctProp where
  | abstract | accessRights | accrualMethod | accrualPeriodicity | accrualPolicy | alternative
  | audience | available | bibliographicCitation | conformsTo | contributor | coverage
  | created | creator | date | dateAccepted | dateCopyrighted | dateSubmitted | description
  | educationLevel | extent | format | hasFormat | hasPart | hasVersion | identifier
  | instructionalMethod | isFormatOf | isPartOf | isReferencedBy | isReplacedBy | isRequiredBy
  | issued | isVersionOf | language | license | mediator | medium | modified | provenance
  | publisher | references | relation | replaces | requires | rights | rightsHolder | source
  | spatial | subject | tableOfContents | temporal | title | type | valid
deriving DecidableEq, Repr

/-- All DC Terms properties, in alphabetical order. -/
def DctProp.all : List DctProp :=
  [.abstract, .accessRights, .accrualMethod, .accrualPeriodicity, .accrualPolicy, .alternative,
   .audience, .available, .bibliographicCitation, .conformsTo, .contributor, .coverage,
   .created, .creator, .date, .dateAccepted, .dateCopyrighted, .dateSubmitted, .description,
   .educationLevel, .extent, .format, .hasFormat, .hasPart, .hasVersion, .identifier,
   .instructionalMethod, .isFormatOf, .isPartOf, .isReferencedBy, .isReplacedBy, .isRequiredBy,
   .issued, .isVersionOf, .language, .license, .mediator, .medium, .modified, .provenance,
   .publisher, .references, .relation, .replaces, .requires, .rights, .rightsHolder, .source,
   .spatial, .subject, .tableOfContents, .temporal, .title, .type, .valid]

theorem DctProp.all_length : DctProp.all.length = 55 := by decide

theorem DctProp.mem_all (p : DctProp) : p ∈ DctProp.all := by cases p <;> decide

/-- The 22 classes of DCMI Metadata Terms (Table 3 lists all of them). -/
inductive DctClass where
  | Agent | AgentClass | BibliographicResource | FileFormat | Frequency | Jurisdiction
  | LicenseDocument | LinguisticSystem | Location | LocationPeriodOrJurisdiction | MediaType
  | MediaTypeOrExtent | MethodOfAccrual | MethodOfInstruction | PeriodOfTime | PhysicalMedium
  | PhysicalResource | Policy | ProvenanceStatement | RightsStatement | SizeOrDuration | Standard
deriving DecidableEq, Repr

def DctClass.all : List DctClass :=
  [.Agent, .AgentClass, .BibliographicResource, .FileFormat, .Frequency, .Jurisdiction,
   .LicenseDocument, .LinguisticSystem, .Location, .LocationPeriodOrJurisdiction, .MediaType,
   .MediaTypeOrExtent, .MethodOfAccrual, .MethodOfInstruction, .PeriodOfTime, .PhysicalMedium,
   .PhysicalResource, .Policy, .ProvenanceStatement, .RightsStatement, .SizeOrDuration, .Standard]

theorem DctClass.all_length : DctClass.all.length = 22 := by decide

theorem DctClass.mem_all (c : DctClass) : c ∈ DctClass.all := by cases c <;> decide

/-! ## PROV terms used by the Note -/

/-- Every term in the `prov:` namespace that the Note uses: PROV-O terms, the inverse names of
Table 8, `prov:has_provenance` of PROV-AQ, the refinements of Section 3.2, the term
`prov:hadLocation` named in Table 9, and the term `prov:wasGeneratedAtTime` printed in the
queries of Sections 3.3.2 and 3.4. -/
inductive ProvTerm where
  -- classes
  | Entity | Activity | Agent | Plan | Location | Bundle | Role | Association | Generation
  | InstantaneousEvent
  -- properties
  | generatedAtTime | wasAttributedTo | alternateOf | wasDerivedFrom | hadPrimarySource
  | wasRevisionOf | hadDerivation | hadRevision | has_provenance | specializationOf
  | wasGeneratedBy | used | wasAssociatedWith | qualifiedAssociation | agent | hadRole
  | qualifiedGeneration | atTime | activity | hadLocation | wasGeneratedAtTime
  -- Section 3.2 refinements
  | Publish | Contribute | Create | RightsAssignment | Modify | Accept | Copyright | Submit
  | Replace | Publisher | Contributor | Creator | RightsHolder
deriving DecidableEq, Repr

/-- Where a `prov:` term is defined. This is data read from the PROV namespace files
(prov-o.ttl, prov-aq.ttl, and the prov-o-inverses and prov-dc parts of prov.ttl, saved
2026-12-12), not from the Note; `undefined` means no PROV file declares the term. -/
inductive ProvSource where
  | provO | provOInverses | provAQ | provDC | undefined
deriving DecidableEq, Repr

def ProvTerm.source : ProvTerm → ProvSource
  | .hadDerivation | .hadRevision => .provOInverses
  | .has_provenance => .provAQ
  | .wasGeneratedAtTime => .undefined
  | .Publish | .Contribute | .Create | .RightsAssignment | .Modify | .Accept | .Copyright
  | .Submit | .Replace | .Publisher | .Contributor | .Creator | .RightsHolder => .provDC
  | _ => .provO

/-! ## IRIs -/

/-- IRIs occurring in the Note and its two mapping files. -/
inductive Iri where
  | dctP (p : DctProp)
  | dctC (c : DctClass)
  | prov (t : ProvTerm)
  | rdfType
  | rdfsSubPropertyOf | rdfsSubClassOf | rdfsLiteral
  | owlEquivalentClass | owlEquivalentProperty
  | xsdDateTime
  /-- `ex:` names (namespace `<http://example.org>`, Table 1). -/
  | ex (name : String)
  /-- Any other IRI, as namespace and local name exactly as printed. -/
  | other (ns name : String)
deriving DecidableEq, Repr

/-! ## Section 1.1, Table 1 -/

/-- Table 1: Namespaces URIs used in the document (prefix, namespace IRI, used for). -/
def table1 : List (String × String × String) :=
  [("owl", "http://www.w3.org/2002/07/owl#", "The OWL vocabulary [OWL2-OVERVIEW]."),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#", "The RDFS vocabulary[RDFS]."),
   ("prov", "http://www.w3.org/ns/prov#", "The PROV vocabulary [PROV-DM]."),
   ("dct", "http://purl.org/dc/terms/", "The DCMI /terms/ vocabulary [DCTERMS]."),
   ("ex", "http://example.org",
     "Application-dependent URIs. Used in the examples of the document.")]

/-- Namespace of an IRI (expansion of the prefixes of Table 1; `rdf:` and `xsd:` are used by the
Note without being listed). -/
def Iri.namespace : Iri → String
  | .dctP _ | .dctC _ => "http://purl.org/dc/terms/"
  | .prov _ => "http://www.w3.org/ns/prov#"
  | .rdfType => "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
  | .rdfsSubPropertyOf | .rdfsSubClassOf | .rdfsLiteral => "http://www.w3.org/2000/01/rdf-schema#"
  | .owlEquivalentClass | .owlEquivalentProperty => "http://www.w3.org/2002/07/owl#"
  | .xsdDateTime => "http://www.w3.org/2001/XMLSchema#"
  | .ex _ => "http://example.org"
  | .other ns _ => ns

/-- Each prefix of Table 1 is distinct. -/
theorem table1_prefixes_distinct : (table1.map (·.1)) = ["owl", "rdfs", "prov", "dct", "ex"] := by
  decide

/-! ## Section 2.1, Tables 2 and 3 -/

/-- Table 2 categories: Descriptive metadata (What), Provenance (Who / When / How). -/
inductive Cat where
  | what | who | when | how
deriving DecidableEq, Repr

/-- Table 2: Categorization of the DC Terms (properties), terms in document order. -/
def table2 : List (Cat × List DctProp) :=
  [(.what, [.abstract, .accrualMethod, .accrualPeriodicity, .accrualPolicy, .alternative,
      .audience, .bibliographicCitation, .conformsTo, .coverage, .description, .educationLevel,
      .extent, .format, .hasPart, .isPartOf, .identifier, .instructionalMethod, .isRequiredBy,
      .language, .mediator, .medium, .relation, .requires, .spatial, .subject, .tableOfContents,
      .temporal, .title, .type]),
   (.who, [.contributor, .creator, .publisher, .rightsHolder]),
   (.when, [.available, .created, .date, .dateAccepted, .dateCopyrighted, .dateSubmitted,
      .issued, .modified, .valid]),
   (.how, [.accessRights, .hasFormat, .hasVersion, .isFormatOf, .isVersionOf, .license,
      .isReferencedBy, .isReplacedBy, .references, .replaces, .rights, .source])]

/-- Section 2.1: "This leaves one very special term: provenance. ... so it is not included in any
of the aforementioned categories." -/
def specialTerm : DctProp := .provenance

/-- The category Table 2 assigns to a property (`none` for `dct:provenance`). -/
def table2Cat (p : DctProp) : Option Cat :=
  (table2.find? (fun r => p ∈ r.2)).map (·.1)

/-- Category sizes of Table 2: 29 descriptive, 4 who, 9 when, 12 how. -/
theorem table2_sizes : table2.map (fun r => r.2.length) = [29, 4, 9, 12] := by decide

/-- Table 2 plus `dct:provenance` partitions the 55 properties: every property except
`dct:provenance` is in exactly one category, and `dct:provenance` is in none. -/
theorem table2_partition :
    ∀ p ∈ DctProp.all, (table2.filter (fun r => p ∈ r.2)).length = (if p = specialTerm then 0 else 1) := by
  decide

/-- Section 2.1 says the descriptive category has "a total of 25 out of 55 terms"; Table 2 lists
29 descriptive terms (Observation 1). -/
theorem descriptive_count_vs_text :
    (DctProp.all.filter (fun p => table2Cat p == some .what)).length = 29 := by decide

/-- Table 3 categories of the classes. -/
inductive Cat3 where
  | descriptive | who
deriving DecidableEq, Repr

/-- Table 3: Categorization of the DC Terms (Classes). -/
def table3 : List (Cat3 × List DctClass) :=
  [(.descriptive, [.AgentClass, .BibliographicResource, .FileFormat, .Frequency, .Jurisdiction,
      .LicenseDocument, .LinguisticSystem, .Location, .LocationPeriodOrJurisdiction, .MediaType,
      .MediaTypeOrExtent, .MethodOfAccrual, .MethodOfInstruction, .PeriodOfTime, .PhysicalMedium,
      .PhysicalResource, .Policy, .ProvenanceStatement, .RightsStatement, .SizeOrDuration,
      .Standard]),
   (.who, [.Agent])]

/-- Table 3 partitions the 22 classes. -/
theorem table3_partition :
    ∀ c ∈ DctClass.all, (table3.filter (fun r => c ∈ r.2)).length = 1 := by decide

/-- Section 2.1, Agency Terms: "All properties have dct:Agent as range". The ranges are defined by
[DCTERMS], not by this Note, so they are a parameter; this is the claim stated against them. -/
def AgencyRangeClaim (range : DctProp → Option Iri) : Prop :=
  ∀ p, table2Cat p = some .who → range p = some (.dctC .Agent)

/-- Section 3.3.2: "the range for DC date properties is rdfs:Literal" (stated against a range
parameter, as above). -/
def DateRangeClaim (range : DctProp → Option Iri) : Prop :=
  ∀ p, table2Cat p = some .when → range p = some .rdfsLiteral

/-! ## Mapping axioms (Tables 4-8, Section 3.2) -/

/-- The relations used in the mapping tables. -/
inductive Rel where
  | subPropertyOf | subClassOf | equivalentClass | equivalentProperty
  /-- A relation IRI that is none of the above (as found in a mapping file). -/
  | otherRel (ns name : String)
deriving DecidableEq, Repr

/-- One mapping statement `s r o`. -/
structure Axiom where
  s : Iri
  r : Rel
  o : Iri
deriving DecidableEq, Repr

/-- Short names for writing the tables: `dP` a DC property, `dC` a DC class, `pv` a PROV term. -/
abbrev dP (p : DctProp) : Iri := .dctP p
abbrev dC (c : DctClass) : Iri := .dctC c
abbrev pv (t : ProvTerm) : Iri := .prov t

/-- Table 4: Direct mappings (Properties), 15 rows in document order. -/
def table4 : List Axiom :=
  [⟨dP .created, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .creator, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .contributor, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .dateAccepted, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .dateCopyrighted, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .dateSubmitted, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .hasFormat, .subPropertyOf, pv .alternateOf⟩,
   ⟨dP .isFormatOf, .subPropertyOf, pv .alternateOf⟩,
   ⟨dP .isFormatOf, .subPropertyOf, pv .wasDerivedFrom⟩,
   ⟨dP .issued, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .modified, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .publisher, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .references, .subPropertyOf, pv .wasDerivedFrom⟩,
   ⟨dP .rightsHolder, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .source, .subPropertyOf, pv .wasDerivedFrom⟩]

/-- Table 5: Direct mappings (Classes), 11 rows. -/
def table5 : List Axiom :=
  [⟨dC .Agent, .equivalentClass, pv .Agent⟩,
   ⟨dC .BibliographicResource, .subClassOf, pv .Entity⟩,
   ⟨dC .LicenseDocument, .subClassOf, pv .Entity⟩,
   ⟨dC .LinguisticSystem, .subClassOf, pv .Plan⟩,
   ⟨dC .Location, .equivalentClass, pv .Location⟩,
   ⟨dC .MethodOfAccrual, .subClassOf, pv .Plan⟩,
   ⟨dC .MethodOfInstruction, .subClassOf, pv .Plan⟩,
   ⟨dC .RightsStatement, .subClassOf, pv .Entity⟩,
   ⟨dC .PhysicalResource, .subClassOf, pv .Entity⟩,
   ⟨dC .Policy, .subClassOf, pv .Plan⟩,
   ⟨dC .ProvenanceStatement, .subClassOf, pv .Bundle⟩]

/-- Table 6: Direct mappings (Properties generalizing PROV terms). -/
def table6 : List Axiom :=
  [⟨pv .hadPrimarySource, .subPropertyOf, dP .source⟩,
   ⟨pv .wasRevisionOf, .subPropertyOf, dP .isVersionOf⟩]

/-- Table 7: Direct mappings (Classes generalizing PROV terms). -/
def table7 : List Axiom :=
  [⟨pv .Location, .subClassOf, dC .LocationPeriodOrJurisdiction⟩]

/-- Table 8: Direct mappings to the PROV terms not included in the core. -/
def table8 : List Axiom :=
  [⟨dP .hasFormat, .subPropertyOf, pv .hadDerivation⟩,
   ⟨dP .hasVersion, .subPropertyOf, pv .hadRevision⟩,
   ⟨dP .isReferencedBy, .subPropertyOf, pv .hadDerivation⟩,
   ⟨dP .provenance, .subPropertyOf, pv .has_provenance⟩]

/-- All direct mappings of Section 3.1 (Tables 4-8). -/
def directMappings : List Axiom := table4 ++ table5 ++ table6 ++ table7 ++ table8

theorem directMappings_length : directMappings.length = 33 := by decide

/-- Section 3.2: the PROV refinements, 13 lines giving 15 subclass statements. -/
def refinements : List Axiom :=
  [⟨pv .Publish, .subClassOf, pv .Activity⟩,
   ⟨pv .Contribute, .subClassOf, pv .Activity⟩,
   ⟨pv .Create, .subClassOf, pv .Activity⟩,
   ⟨pv .Create, .subClassOf, pv .Contribute⟩,
   ⟨pv .RightsAssignment, .subClassOf, pv .Activity⟩,
   ⟨pv .Modify, .subClassOf, pv .Activity⟩,
   ⟨pv .Accept, .subClassOf, pv .Activity⟩,
   ⟨pv .Copyright, .subClassOf, pv .Activity⟩,
   ⟨pv .Submit, .subClassOf, pv .Activity⟩,
   ⟨pv .Replace, .subClassOf, pv .Activity⟩,
   ⟨pv .Publisher, .subClassOf, pv .Role⟩,
   ⟨pv .Contributor, .subClassOf, pv .Role⟩,
   ⟨pv .Creator, .subClassOf, pv .Role⟩,
   ⟨pv .Creator, .subClassOf, pv .Contributor⟩,
   ⟨pv .RightsHolder, .subClassOf, pv .Role⟩]

/-- Table 8 title: these PROV terms are "not included in the core" of PROV; checked against the
source data: none of them is defined in PROV-O itself. -/
theorem table8_targets_not_core :
    table8.all (fun a => match a.o with
      | .prov t => t.source != .provO
      | _ => false) = true := by decide

/-- Tables 4, 5 and 8 have DC terms as subject and PROV terms as object; Tables 6 and 7 the
reverse. -/
def Iri.isDct : Iri → Bool
  | .dctP _ | .dctC _ => true
  | _ => false

def Iri.isProv : Iri → Bool
  | .prov _ => true
  | _ => false

theorem tables_direction :
    (table4 ++ table5 ++ table8).all (fun a => a.s.isDct && a.o.isProv) = true ∧
    (table6 ++ table7).all (fun a => a.s.isProv && a.o.isDct) = true := by decide

/-! ## Section 3.5, Tables 9 and 10 -/

/-- Table 9: List of properties excluded from the mapping (term, category column), 34 rows. -/
def table9 : List (DctProp × Cat) :=
  [(.abstract, .what), (.accessRights, .how), (.accrualMethod, .what),
   (.accrualPeriodicity, .what), (.accrualPolicy, .what), (.alternative, .what),
   (.audience, .what), (.available, .when), (.bibliographicCitation, .what),
   (.conformsTo, .what), (.coverage, .what), (.description, .what), (.educationLevel, .what),
   (.extent, .what), (.format, .what), (.hasPart, .what), (.identifier, .what),
   (.instructionalMethod, .what), (.isPartOf, .what), (.isRequiredBy, .what),
   (.language, .what), (.license, .how), (.mediator, .what), (.medium, .what),
   (.rights, .how), (.relation, .what), (.requires, .what), (.spatial, .what),
   (.subject, .what), (.tableOfContents, .what), (.temporal, .what), (.title, .what),
   (.type, .what), (.valid, .when)]

theorem table9_length : table9.length = 34 := by decide

/-- The category column of Table 9 agrees with Table 2 for every row. -/
theorem table9_categories_agree : table9.all (fun r => table2Cat r.1 == some r.2) = true := by
  decide

/-- Table 10: List of classes excluded from the mapping (all "Descriptive metadata"). -/
def table10 : List DctClass :=
  [.AgentClass, .FileFormat, .Frequency, .Jurisdiction, .MediaType, .MediaTypeOrExtent,
   .PeriodOfTime, .PhysicalMedium, .SizeOrDuration, .Standard]

/-- Every DC class is either mapped (in Tables 5 or 7) or excluded (Table 10), never both. -/
theorem classes_accounted :
    ∀ c ∈ DctClass.all,
      ((directMappings.any (fun a => a.s == .dctC c || a.o == .dctC c)) != (c ∈ table10)) = true := by
  decide

/-! ## Section 2.2, Example 1 -/

/-- Example 1 (a simple metadata record in Turtle), as statements subject / DC property / object;
`.inl` is an `ex:` resource, `.inr` a plain literal (the dates carry no datatype as printed). -/
def example1 : List (String × DctProp × (String ⊕ String)) :=
  [("prov-dc-20130312", .title, .inr "A mapping from Dublin Core..."),
   ("prov-dc-20130312", .creator, .inl "kai"),
   ("prov-dc-20130312", .creator, .inl "daniel"),
   ("prov-dc-20130312", .creator, .inl "simon"),
   ("prov-dc-20130312", .creator, .inl "michael"),
   ("prov-dc-20130312", .created, .inr "2012-02-28"),
   ("prov-dc-20130312", .publisher, .inl "w3c"),
   ("prov-dc-20130312", .issued, .inr "2012-02-29"),
   ("prov-dc-20130312", .subject, .inl "dublincore"),
   ("prov-dc-20130312", .replaces, .inl "prov-dc-20121211"),
   ("prov-dc-20130312", .format, .inr "HTML")]

/-- Section 2.2: "dct:title, dct:subject and dct:format are descriptions of the resource" -- the
three are in the descriptive category of Table 2, and every other statement of Example 1 uses a
provenance term. -/
theorem example1_descriptive :
    (example1.filter (fun st => table2Cat st.2.1 == some .what)).map (·.2.1)
      = [.title, .subject, .format] := by decide

/-! ## The mapping files [PROV-DC-DIRECT-MAPPINGS] and [PROV-DC-REFINEMENTS] -/

/-- The axioms of prov-dc-directmappings.ttl (version 2013-04-30), in file order, with every IRI
exactly as printed. The ontology header (label, versionInfo, versionIRI, seeAlso,
frbr:complementOf) is not transcribed. -/
def directMappingsTtl : List Axiom :=
  [⟨dP .created, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .creator, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .contributor, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .dateAccepted, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨.other "http://purl.org/dc/terms/" "dateCopyRighted", .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .dateSubmitted, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .hasFormat, .subPropertyOf, pv .alternateOf⟩,
   ⟨dP .isFormatOf, .subPropertyOf, pv .alternateOf⟩,
   ⟨dP .isFormatOf, .subPropertyOf, pv .wasDerivedFrom⟩,
   ⟨dP .issued, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .modified, .subPropertyOf, pv .generatedAtTime⟩,
   ⟨dP .publisher, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .rightsHolder, .subPropertyOf, pv .wasAttributedTo⟩,
   ⟨dP .source, .subPropertyOf, pv .wasDerivedFrom⟩,
   ⟨dC .Agent, .equivalentClass, pv .Agent⟩,
   ⟨dC .BibliographicResource, .subClassOf, pv .Entity⟩,
   ⟨dC .LicenseDocument, .subClassOf, pv .Entity⟩,
   ⟨dC .LinguisticSystem, .subClassOf, pv .Plan⟩,
   ⟨dC .Location, .equivalentClass, pv .Location⟩,
   ⟨dC .MethodOfAccrual, .subClassOf, pv .Plan⟩,
   ⟨dC .MethodOfInstruction, .subClassOf, pv .Plan⟩,
   ⟨dC .RightsStatement, .subClassOf, pv .Entity⟩,
   ⟨dC .PhysicalResource, .subClassOf, pv .Entity⟩,
   ⟨dC .Policy, .subClassOf, pv .Plan⟩,
   ⟨dC .ProvenanceStatement, .subClassOf, pv .Bundle⟩,
   ⟨pv .hadPrimarySource, .subPropertyOf, dP .source⟩,
   ⟨pv .wasRevisionOf, .subPropertyOf, dP .isVersionOf⟩,
   ⟨pv .Location, .otherRel "http://www.w3.org/2002/07/owl#" "subClassOf",
     dC .LocationPeriodOrJurisdiction⟩,
   ⟨dP .hasFormat, .subPropertyOf, pv .hadDerivation⟩,
   ⟨dP .hasVersion, .subPropertyOf, pv .hadRevision⟩,
   ⟨dP .isReferencedBy, .subPropertyOf, pv .hadDerivation⟩,
   ⟨dP .provenance, .subPropertyOf, pv .has_provenance⟩]

/-- The axioms of prov-dc-refinements.ttl (version 2013-04-30), in file order (header not
transcribed). -/
def refinementsTtl : List Axiom :=
  [⟨pv .Publish, .subClassOf, pv .Activity⟩,
   ⟨pv .Contribute, .subClassOf, pv .Activity⟩,
   ⟨pv .Create, .subClassOf, pv .Activity⟩,
   ⟨pv .Create, .subClassOf, pv .Contribute⟩,
   ⟨pv .RightsAssignment, .subClassOf, pv .Activity⟩,
   ⟨pv .Modify, .subClassOf, pv .Activity⟩,
   ⟨pv .Accept, .subClassOf, pv .Activity⟩,
   ⟨pv .Copyright, .subClassOf, pv .Activity⟩,
   ⟨pv .Submit, .subClassOf, pv .Activity⟩,
   ⟨pv .Replace, .subClassOf, pv .Activity⟩,
   ⟨pv .Publisher, .subClassOf, pv .Role⟩,
   ⟨pv .Contributor, .subClassOf, pv .Role⟩,
   ⟨pv .Creator, .subClassOf, pv .Role⟩,
   ⟨pv .Creator, .subClassOf, pv .Contributor⟩,
   ⟨pv .RightsHolder, .subClassOf, pv .Role⟩]

/-- The refinements file agrees exactly with Section 3.2. -/
theorem refinements_file_agrees : refinementsTtl = refinements := by decide

/-- Rows of Tables 4-8 missing from the mapping file (Observations 2-4). -/
theorem tables_minus_file :
    directMappings.filter (· ∉ directMappingsTtl) =
      [⟨dP .dateCopyrighted, .subPropertyOf, pv .generatedAtTime⟩,
       ⟨dP .references, .subPropertyOf, pv .wasDerivedFrom⟩,
       ⟨pv .Location, .subClassOf, dC .LocationPeriodOrJurisdiction⟩] := by decide

/-- Statements of the mapping file not in Tables 4-8: the misspelt `dct:dateCopyRighted` and the
non-existent relation `owl:subClassOf`. -/
theorem file_minus_tables :
    directMappingsTtl.filter (· ∉ directMappings) =
      [⟨.other "http://purl.org/dc/terms/" "dateCopyRighted", .subPropertyOf,
         pv .generatedAtTime⟩,
       ⟨pv .Location, .otherRel "http://www.w3.org/2002/07/owl#" "subClassOf",
         dC .LocationPeriodOrJurisdiction⟩] := by decide

end Owl2Verify.SemWeb.Full.ProvDc
