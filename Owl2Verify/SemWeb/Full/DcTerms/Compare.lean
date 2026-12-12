import Owl2Verify.SemWeb.Full.DcTerms.HtmlProps
import Owl2Verify.SemWeb.Full.DcTerms.HtmlOther
import Owl2Verify.SemWeb.Full.DcTerms.SchemaTerms1
import Owl2Verify.SemWeb.Full.DcTerms.SchemaTerms2
import Owl2Verify.SemWeb.Full.DcTerms.SchemaOther

/-!
  Owl2Verify.SemWeb.Full.DcTerms.Compare
  DCMI Metadata Terms (2020-01-20): the whole term list, the rules of Section 1 that have
  formal content (namespaces, term URIs, types of term), and the slot-by-slot comparison of
  the HTML document with the four RDF schemas of the same release.

  Slot-to-predicate map (`Slot.pred`).  The HTML attribute names of Section 1 are mapped to
  the predicates the schemas use: Label = `rdfs:label`, Definition = `rdfs:comment`,
  Comment = `dcterms:description`, See = `rdfs:seeAlso`, Note = `skos:note`,
  Type of Term and Instance Of = `rdf:type`, Subproperty Of = `rdfs:subPropertyOf`,
  Superclass Of = inverse `rdfs:subClassOf` (unused), Subclass Of = `rdfs:subClassOf`,
  Domain = `rdfs:domain`, Domain Includes = `dcam:domainIncludes`, Range = `rdfs:range`,
  Range Includes = `dcam:rangeIncludes`, Member Of = `dcam:memberOf`,
  Equivalent Property = `owl:equivalentProperty`.  The map is not printed in the document;
  it is fixed by the Abstract Model, Table 1, for the four RDFS relations, and by the term
  definitions of Section 8 for the /dcam/ ones; the text slots were matched by inspection
  (every value agrees, see `text_slots_agree_normalised`).
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-! ## The term list (Index of Terms, Sections 2-8) -/

/-- All 129 terms of the document, in document order. -/
def htmlTerms : List TermRecord :=
  section2Terms ++ section3Terms ++ section4Terms ++ section5Terms ++ section6Terms ++
  section7Terms ++ section8Terms

/-- The number of terms per section, as listed in the Index of Terms: 55 properties in
    /terms/, 15 in /elements/1.1/, 9 vocabulary encoding schemes, 12 syntax encoding schemes,
    22 classes, 12 DCMI types, 4 terms for vocabulary description. -/
theorem section_counts :
    section2Terms.length = 55 ∧ section3Terms.length = 15 ∧ section4Terms.length = 9 ∧
    section5Terms.length = 12 ∧ section6Terms.length = 22 ∧ section7Terms.length = 12 ∧
    section8Terms.length = 4 ∧ htmlTerms.length = 129 := by decide +kernel

/-- Section 1: "The four DCMI namespaces" and which section's terms live in each. -/
def secPrefix : Nat → String
  | 3 => "dc"
  | 7 => "dcmitype"
  | 8 => "dcam"
  | _ => "dcterms"

/-- The namespace URI of a section. -/
def secNamespace (n : Nat) : String := (lookupPrefix (secPrefix n)).getD ""

/-- Section 1, "Name: A token appended to the URI of a DCMI namespace to create the URI of
    the term": for every term, the printed URI is the namespace URI followed by the Name, and
    the IRI number of the record is the prefixed name. -/
theorem html_uris_expand :
    htmlTerms.all (fun r => secNamespace r.sec ++ r.name == r.uri) = true ∧
    htmlTerms.all (fun r => iriName r.iri == secPrefix r.sec ++ ":" ++ r.name) = true := by
  decide +kernel

/-- Term URIs are unique. -/
theorem html_iris_nodup : (htmlTerms.map (·.iri)).Nodup := by decide +kernel

/-- Section 1: the type of term by section: Sections 2, 3 and the three /dcam/ properties are
    properties; Section 4 vocabulary encoding schemes; Section 5 datatypes; Sections 6, 7 and
    `dcam:VocabularyEncodingScheme` classes. -/
theorem types_by_section :
    (section2Terms ++ section3Terms).all (·.typeOfTerm == .property) = true ∧
    section4Terms.all (·.typeOfTerm == .ves) = true ∧
    section5Terms.all (·.typeOfTerm == .datatype) = true ∧
    (section6Terms ++ section7Terms).all (·.typeOfTerm == .cls) = true ∧
    section8Terms.map (·.typeOfTerm) = [.property, .property, .property, .cls] := by
  decide +kernel

/-- "Superclass Of" (Section 1) is defined but used by no term. -/
theorem superClassOf_unused : htmlTerms.all (·.superClassOf.isEmpty) = true := by decide +kernel

/-! ## The schemas of the release -/

/-- The four schemas of 2020-01-20 (terms, elements, type, dcam), as one graph. -/
def schema2020 : Graph := termsTtlA ++ termsTtlB ++ elementsTtl ++ typeTtl ++ dcamTtl

/-- Triple counts of the four files: 619 (/terms/), 107 (/elements/1.1/), 89 (/dcmitype/),
    26 (/dcam/). -/
theorem schema_counts :
    (termsTtlA ++ termsTtlB).length = 619 ∧ elementsTtl.length = 107 ∧ typeTtl.length = 89 ∧
    dcamTtl.length = 26 := by decide +kernel

/-- The schemas as currently published: the 2020-01-20 graph plus the `rdfs:subPropertyOf`
    triples of the current /terms/ file (its only other change, a new `rdfs:seeAlso` URL for
    `dcterms:ISO3166`, is not modelled). -/
def schemaCurrent : Graph := schema2020 ++ currentTermsSubPropertyOf

/-! ## Slots -/

/-- The attributes of Section 1 that have a value in the schemas. -/
inductive Slot where
  | label | definition | comment | see | note | type | subPropertyOf | subClassOf
  | domain | domainIncludes | range | rangeIncludes | memberOf | equivalentProperty
  deriving DecidableEq, Repr

/-- All slots. -/
def Slot.all : List Slot :=
  [.label, .definition, .comment, .see, .note, .type, .subPropertyOf, .subClassOf, .domain,
   .domainIncludes, .range, .rangeIncludes, .memberOf, .equivalentProperty]

/-- The schema predicate of a slot. -/
def Slot.pred : Slot → Iri
  | .label => rdfs_label
  | .definition => rdfs_comment
  | .comment => dcterms_description
  | .see => rdfs_seeAlso
  | .note => skos_note
  | .type => rdf_type
  | .subPropertyOf => rdfs_subPropertyOf
  | .subClassOf => rdfs_subClassOf
  | .domain => rdfs_domain
  | .domainIncludes => dcam_domainIncludes
  | .range => rdfs_range
  | .rangeIncludes => dcam_rangeIncludes
  | .memberOf => dcam_memberOf
  | .equivalentProperty => owl_equivalentProperty

/-- Is the slot a text slot (compared as text, not as a set of IRIs)? -/
def Slot.isText : Slot → Bool
  | .label | .definition | .comment | .note => true
  | _ => false

/-- The text values of a text slot in the HTML record. -/
def TermRecord.textSlot (r : TermRecord) : Slot → List String
  | .label => [r.label]
  | .definition => [r.definition]
  | .comment => r.comment.toList
  | .note => r.note.toList
  | _ => []

/-- The IRI values of an IRI slot in the HTML record ("See" URLs are kept in full, other IRIs
    as prefixed names, like the schema data).  Type of Term and Instance Of together give the
    `rdf:type` values. -/
def TermRecord.iriSlot (r : TermRecord) : Slot → List Iri
  | .see => r.see
  | .type => r.typeOfTerm.rdfClass :: r.instanceOf
  | .subPropertyOf => r.subPropertyOf
  | .subClassOf => r.subClassOf
  | .domain => r.hasDomain
  | .domainIncludes => r.domainIncludes
  | .range => r.hasRange
  | .rangeIncludes => r.rangeIncludes
  | .memberOf => r.memberOf
  | .equivalentProperty => r.equivalentProperty
  | _ => []

/-- Agreement of one IRI slot of one term between the HTML record and a schema graph (the
    part `gr` of the graph about the term): same set of IRIs, and no literal values. -/
def iriSlotAgrees (gr : Graph) (r : TermRecord) (s : Slot) : Bool :=
  sameSet (gr.iriObjs r.iri s.pred) (r.iriSlot s) &&
    (gr.objs r.iri s.pred).all (fun o => match o with | .iri _ => true | _ => false)

/-- The IRI slots. -/
def Slot.iriSlots : List Slot := Slot.all.filter (!·.isText)

/-- All (term, IRI slot) pairs where the HTML page and a graph disagree. -/
def iriDisagreements (g : Graph) (terms : List TermRecord) : List (Iri × Slot) :=
  terms.flatMap fun r =>
    let gr := g.filter (·.s == r.iri)
    (Slot.iriSlots.filter fun s => !iriSlotAgrees gr r s).map fun s => (r.iri, s)

/-- The text values of a text slot in a schema graph: lexical forms, with their language
    tags. -/
def schemaText (g : Graph) (r : TermRecord) (s : Slot) : List (String × String) :=
  (g.objs r.iri s.pred).filterMap fun o => match o with
    | .lit l la _ => some (l, la)
    | _ => none

/-- The text values of a text slot in the HTML record, tagged `en` (every literal of the
    schemas is tagged `@en`). -/
def htmlText (r : TermRecord) (s : Slot) : List (String × String) :=
  (r.textSlot s).map (·, "en")

/-- The text slots. -/
def Slot.textSlots : List Slot := [.label, .definition, .comment, .note]

/-- Exact agreement of a text slot (byte-for-byte, same language tag). -/
def textSlotAgreesExact (gr : Graph) (r : TermRecord) (s : Slot) : Bool :=
  sameSet ((schemaText gr r s).map fun (l, la) => (bytes l, la))
    ((htmlText r s).map fun (l, la) => (bytes l, la))

/-- Agreement of a text slot up to `normText` (Markdown links, white space). -/
def textSlotAgreesNorm (gr : Graph) (r : TermRecord) (s : Slot) : Bool :=
  sameSet ((schemaText gr r s).map fun (l, la) => (normText l, la))
    ((htmlText r s).map fun (l, la) => (normText l, la))

/-- All (term, text slot) pairs that disagree, exactly or up to normalisation. -/
def textDisagreements (exact : Bool) (g : Graph) (terms : List TermRecord) : List (Iri × Slot) :=
  terms.flatMap fun r =>
    let gr := g.filter (·.s == r.iri)
    (Slot.textSlots.filter fun s =>
      !(if exact then textSlotAgreesExact gr r s else textSlotAgreesNorm gr r s)).map
        fun s => (r.iri, s)

end Owl2Verify.SemWeb.Full.DcTerms
