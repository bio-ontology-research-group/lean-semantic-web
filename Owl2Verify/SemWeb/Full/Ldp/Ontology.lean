import Owl2Verify.SemWeb.Full.Ldp.Core
/-!
  Owl2Verify.SemWeb.Full.Ldp.Ontology

  The LDP vocabulary file (`http://www.w3.org/ns/ldp`, Turtle, fetched 11 Dec 2026) as data,
  every class, property and individual with its label, comment, status, `rdfs:subClassOf`,
  `rdfs:domain`, `rdfs:range`, `owl:equivalentProperty`, `rdfs:seeAlso` and
  `rdfs:isDefinedBy`, and its comparison with the document: the class hierarchy of Fig. 2 and
  Fig. 3 (prose reading in `LdpClass.parent`), the terms the document uses, the Prefer URIs of
  7.2.2.4.  The data between the markers was generated mechanically from the Turtle file
  by a script and then checked by `#eval`-free `decide` theorems below.
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-- What the vocabulary declares a term to be (`rdfs:Class`, `rdf:Property`,
`owl:Individual`). -/
inductive Kind where
  | cls | prop | individual
  deriving DecidableEq, Repr

/-- One term of the vocabulary file. -/
structure Entity where
  iri : String
  kind : Kind
  label : String
  comment : String
  /-- `vs:term_status`: stable, testing or archaic. -/
  status : String
  subClassOf : List String
  domain : List String
  range : List String
  equivalent : List String
  seeAlso : List String
  isDefinedBy : List String
  deriving DecidableEq, Repr

/-- The ontology header (`a owl:Ontology`) of the vocabulary file, every statement of it in
file order: title, description, label, comment, publisher, the three creators and the maker
(blank nodes, written as their Turtle), creation date, preferred namespace and prefix, the
five `rdfs:seeAlso` links. -/
def ontologyHeader : List (String × String) :=
  [("dcterms:description", "Vocabulary URIs defined in the Linked Data Platform (LDP) namespace."),
   ("dcterms:title", "The W3C Linked Data Platform (LDP) Vocabulary"),
   ("rdfs:label", "W3C Linked Data Platform (LDP)"),
   ("rdfs:comment", "This ontology provides an informal representation of the concepts and terms as defined in the LDP specification.  Consult the LDP specification for normative reference."),
   ("dcterms:publisher", "http://www.w3.org/data#W3C"),
   ("dcterms:creator", "[foaf:name \"Steve Speicher\"]"),
   ("dcterms:creator", "[foaf:name \"John Arwe\"]"),
   ("dcterms:creator", "[foaf:name \"Ashok Malhotra\"]"),
   ("foaf:maker", "[foaf:homepage <http://www.w3.org/2012/ldp>]"),
   ("dcterms:created", "2015-02-26"),
   ("vann:preferredNamespaceUri", "http://www.w3.org/ns/ldp#"),
   ("vann:preferredNamespacePrefix", "ldp"),
   ("rdfs:seeAlso", "http://www.w3.org/2012/ldp"),
   ("rdfs:seeAlso", "http://www.w3.org/TR/ldp-ucr/"),
   ("rdfs:seeAlso", "http://www.w3.org/TR/ldp/"),
   ("rdfs:seeAlso", "http://www.w3.org/TR/ldp-paging/"),
   ("rdfs:seeAlso", "http://www.w3.org/2011/09/LinkedData/")]

/-- The header has 17 statements, three of them creators and five `rdfs:seeAlso`. -/
theorem ontologyHeader_counts :
    ontologyHeader.length = 17 ∧
    (ontologyHeader.filter (fun p => decide (p.1 = "dcterms:creator"))).length = 3 ∧
    (ontologyHeader.filter (fun p => decide (p.1 = "rdfs:seeAlso"))).length = 5 := by
  decide

/-- The 29 terms of the vocabulary file, in file order (generated). -/
def vocabulary : List Entity := [
  { iri := "http://www.w3.org/ns/ldp#Resource", kind := .cls, label := "Resource",
    comment := "A HTTP-addressable resource whose lifecycle is managed by a LDP server.",
    status := "stable",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#RDFSource", kind := .cls, label := "RDFSource",
    comment := "A Linked Data Platform Resource (LDPR) whose state is represented as RDF.",
    status := "stable",
    subClassOf := ["http://www.w3.org/ns/ldp#Resource"], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#NonRDFSource", kind := .cls, label := "NonRDFSource",
    comment := "A Linked Data Platform Resource (LDPR) whose state is NOT represented as RDF.",
    status := "stable",
    subClassOf := ["http://www.w3.org/ns/ldp#Resource"], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#Container", kind := .cls, label := "Container",
    comment := "A Linked Data Platform RDF Source (LDP-RS) that also conforms to additional patterns and conventions for managing membership. Readers should refer to the specification defining this ontology for the list of behaviors associated with it.",
    status := "stable",
    subClassOf := ["http://www.w3.org/ns/ldp#RDFSource"], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#BasicContainer", kind := .cls, label := "BasicContainer",
    comment := "An LDPC that uses a predefined predicate to simply link to its contained resources.",
    status := "stable",
    subClassOf := ["http://www.w3.org/ns/ldp#Container"], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#DirectContainer", kind := .cls, label := "DirectContainer",
    comment := "An LDPC that is similar to a LDP-DC but it allows an indirection with the ability to list as member a resource, such as a URI representing a real-world object, that is different from the resource that is created.",
    status := "stable",
    subClassOf := ["http://www.w3.org/ns/ldp#Container"], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#IndirectContainer", kind := .cls, label := "IndirectContainer",
    comment := "An LDPC that has the flexibility of choosing what form the membership triples take.",
    status := "stable",
    subClassOf := ["http://www.w3.org/ns/ldp#Container"], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#hasMemberRelation", kind := .prop, label := "hasMemberRelation",
    comment := "Indicates which predicate is used in membership triples, and that the membership triple pattern is < membership-constant-URI , object-of-hasMemberRelation, member-URI >.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Container"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#Property"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#isMemberOfRelation", kind := .prop, label := "isMemmberOfRelation",
    comment := "Indicates which predicate is used in membership triples, and that the membership triple pattern is < member-URI , object-of-isMemberOfRelation, membership-constant-URI >.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Container"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#Property"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#membershipResource", kind := .prop, label := "membershipResource",
    comment := "Indicates the membership-constant-URI in a membership triple.  Depending upon the membership triple pattern a container uses, as indicated by the presence of ldp:hasMemberRelation or ldp:isMemberOfRelation, the membership-constant-URI might occupy either the subject or object position in membership triples.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Container"], range := ["http://www.w3.org/2000/01/rdf-schema#Resource"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#insertedContentRelation", kind := .prop, label := "insertedContentRelation",
    comment := "Indicates which triple in a creation request should be used as the member-URI value in the membership triple added when the creation request is successful.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Container"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#Property"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#member", kind := .prop, label := "member",
    comment := "LDP servers should use this predicate as the membership predicate if there is no obvious predicate from an application vocabulary to use.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Resource"], range := ["http://www.w3.org/2000/01/rdf-schema#Resource"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#contains", kind := .prop, label := "contains",
    comment := "Links a container with resources created through the container.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Container"], range := ["http://www.w3.org/2000/01/rdf-schema#Resource"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#MemberSubject", kind := .individual, label := "MemberSubject",
    comment := "Used to indicate default and typical behavior for ldp:insertedContentRelation, where the member-URI value in the membership triple added when a creation request is successful is the URI assigned to the newly created resource.",
    status := "stable",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#PreferContainment", kind := .individual, label := "PreferContainment",
    comment := "URI identifying a LDPC's containment triples, for example to allow clients to express interest in receiving them.",
    status := "stable",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#PreferMembership", kind := .individual, label := "PreferMembership",
    comment := "URI identifying a LDPC's membership triples, for example to allow clients to express interest in receiving them.",
    status := "stable",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#PreferEmptyContainer", kind := .individual, label := "PreferEmptyContainer",
    comment := "Archaic alias for ldp:PreferMinimalContainer",
    status := "archaic",
    subClassOf := [], domain := [], range := [],
    equivalent := ["http://www.w3.org/ns/ldp#PreferMinimalContainer"], seeAlso := ["http://www.w3.org/ns/ldp#PreferMinimalContainer"],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#PreferMinimalContainer", kind := .individual, label := "PreferMinimalContainer",
    comment := "URI identifying the subset of a LDPC's triples present in an empty LDPC, for example to allow clients to express interest in receiving them.  Currently this excludes containment and membership triples, but in the future other exclusions might be added.  This definition is written to automatically exclude those new classes of triples.",
    status := "stable",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#constrainedBy", kind := .prop, label := "constrainedBy",
    comment := "Links a resource with constraints that the server requires requests like creation and update to conform to.",
    status := "stable",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Resource"], range := ["http://www.w3.org/2000/01/rdf-schema#Resource"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#pageSortCriteria", kind := .prop, label := "pageSortCriteria",
    comment := "Link to the list of sorting criteria used by the server in a representation.  Typically used on Link response headers as an extension link relation URI in the rel= parameter.",
    status := "testing",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#Page"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#List"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#PageSortCriterion", kind := .cls, label := "PageSortCriterion",
    comment := "Element in the list of sorting criteria used by the server to assign container members to pages.",
    status := "testing",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#pageSortPredicate", kind := .prop, label := "pageSortPredicate",
    comment := "Predicate used to specify the order of the members across a page sequence's in-sequence page resources; it asserts nothing about the order of members in the representation of a single page.",
    status := "testing",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#PageSortCriterion"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#Property"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#pageSortOrder", kind := .prop, label := "pageSortOrder",
    comment := "The ascending/descending/etc order used to order the members across pages in a page sequence.",
    status := "testing",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#PageSortCriterion"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#Resource"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#pageSortCollation", kind := .prop, label := "pageSortCollation",
    comment := "The collation used to order the members across pages in a page sequence when comparing strings.",
    status := "testing",
    subClassOf := [], domain := ["http://www.w3.org/ns/ldp#PageSortCriterion"], range := ["http://www.w3.org/1999/02/22-rdf-syntax-ns#Property"],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#Ascending", kind := .individual, label := "Ascending",
    comment := "Ascending order.",
    status := "testing",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#Descending", kind := .individual, label := "Descending",
    comment := "Descending order.",
    status := "testing",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#Page", kind := .cls, label := "Page",
    comment := "URI signifying that the resource is an in-sequence page resource, as defined by LDP Paging.  Typically used on Link rel='type' response headers.",
    status := "testing",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#pageSequence", kind := .prop, label := "Page",
    comment := "Link to a page sequence resource, as defined by LDP Paging.  Typically used to communicate the sorting criteria used to allocate LDPC members to pages.",
    status := "testing",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["http://www.w3.org/ns/ldp#"] },
  { iri := "http://www.w3.org/ns/ldp#inbox", kind := .prop, label := "inbox",
    comment := "Links a resource to a container where notifications for the resource can be created and discovered.",
    status := "stable",
    subClassOf := [], domain := [], range := [],
    equivalent := [], seeAlso := [],
    isDefinedBy := ["https://www.w3.org/TR/ldn/"] }
]

/-- Look a term up by IRI. -/
def Entity.find? (i : String) : Option Entity := vocabulary.find? (fun e => decide (e.iri = i))

/-- The vocabulary has 29 terms. -/
theorem vocabulary_length : vocabulary.length = 29 := by decide

/-- The terms the document names or uses: the classes of Fig. 2 and Fig. 3, the properties of
Section 5 (5.4.1.3 to 5.5.1.2), `ldp:contains`, `ldp:member` (5.4.1.2), `ldp:MemberSubject`
(5.4.1.5), `ldp:constrainedBy` (4.2.1.6), and the four Prefer URIs (7.2.2.4). -/
def documentTerms : List String :=
  [V.Resource, V.RDFSource, V.NonRDFSource, V.Container, V.BasicContainer, V.DirectContainer,
   V.IndirectContainer, V.contains, V.member, V.membershipResource, V.hasMemberRelation,
   V.isMemberOfRelation, V.insertedContentRelation, V.MemberSubject, V.constrainedBy,
   V.PreferContainment, V.PreferMembership, V.PreferMinimalContainer, V.PreferEmptyContainer]

/-- Every term the document uses is defined by the vocabulary file. -/
theorem documentTerms_defined : documentTerms.all (fun i => (Entity.find? i).isSome) = true := by
  decide

/-- The vocabulary terms the document does not mention (they belong to LDP Paging, the
Linked Data Notifications `ldp:inbox`, or are order individuals): 10 of 29. -/
def vocabularyOnly : List String :=
  (vocabulary.map (·.iri)).filter (fun i => decide (i ∉ documentTerms))

theorem vocabularyOnly_length : vocabularyOnly.length = 10 := by decide

/-- The kinds of the document's terms: classes for the seven types, individuals for
`MemberSubject` and the Prefer URIs, properties for the rest (as the file declares). -/
theorem kinds_of_document_terms :
    ((Entity.find? V.Container).map (·.kind) = some .cls) ∧
    ((Entity.find? V.contains).map (·.kind) = some .prop) ∧
    ((Entity.find? V.MemberSubject).map (·.kind) = some .individual) ∧
    ((Entity.find? V.PreferContainment).map (·.kind) = some .individual) ∧
    ((Entity.find? V.constrainedBy).map (·.kind) = some .prop) := by
  decide

/-- Fig. 2 / Fig. 3 against the vocabulary: for every LDP class except `IndirectContainer`
the vocabulary's `rdfs:subClassOf` is exactly the document's immediate superclass
(`LdpClass.parent`); `ldp:Resource` has none. -/
theorem hierarchy_agrees_except_indirect :
    ([LdpClass.resource, .rdfSource, .nonRdfSource, .container, .basic, .direct].all fun c =>
      ((Entity.find? c.iri).map (·.subClassOf)) =
        some ((c.parent.map LdpClass.iri).toList)) = true := by
  decide

/-- The one difference between the vocabulary and the behavioural conformance relation
`LdpClass.parent`: 5.5.1.1 says an Indirect Container "MUST also be a conforming LDP Direct
Container" (behaviour), and the vocabulary file declares `ldp:IndirectContainer
rdfs:subClassOf ldp:Container` only.  This is not a defect of the document: 5.5.1.1 itself
lets clients infer only `rdf:type ldp:Container`, and the Working Group kept the three
container classes flat on purpose (review NDW-1); see `vocabulary_matches_inferences`. -/
theorem hierarchy_indirect_differs :
    (Entity.find? V.IndirectContainer).map (·.subClassOf) = some [V.Container] ∧
    LdpClass.indirect.parent = some .direct := by
  decide

/-- 4.3.1.1, 5.2.1.1, 5.3.1.1, 5.4.1.1, 5.5.1.1: for every class for which a clause lets
clients infer an `rdf:type`, the vocabulary's `rdfs:subClassOf` is exactly that inferable
class (the Indirect Container included: `ldp:Container`). -/
theorem vocabulary_matches_inferences :
    ([LdpClass.resource, .rdfSource, .nonRdfSource, .container, .basic, .direct, .indirect].all
      fun c => match c.inferable with
        | some d => (Entity.find? c.iri).map (·.subClassOf) = some [d.iri]
        | none => true) = true := by
  decide

/-- Fig. 2 and Fig. 3 of the document (the class relationships), as the pairs
(subclass, superclass) the figures draw, agree with the prose hierarchy. -/
theorem figure_edges :
    [(LdpClass.rdfSource, LdpClass.resource), (.nonRdfSource, .resource), (.container, .rdfSource),
     (.basic, .container), (.direct, .container)].all (fun (a, b) => a.parent = some b) = true := by
  decide

/-- Every one of the 19 terms the document uses has status `stable` in the file, except
`ldp:PreferEmptyContainer`, which is `archaic` (see `prefer_empty_archaic`). -/
theorem stable_terms_cover_document :
    documentTerms.all (fun i => match Entity.find? i with
      | some e => decide (e.status = "stable" ∨ i = V.PreferEmptyContainer)
      | none => false) = true := by
  decide

/-- 7.2.2.4: `ldp:PreferEmptyContainer` is "the equivalent but deprecated term" of
`ldp:PreferMinimalContainer`.  The file marks it `archaic` and links it with
`owl:equivalentProperty`, although both are declared `owl:Individual` (an equivalence of
properties between individuals; Observation in the coverage file). -/
theorem prefer_empty_archaic :
    (Entity.find? V.PreferEmptyContainer).map (fun e => (e.status, e.equivalent, e.kind)) =
      some ("archaic", [V.PreferMinimalContainer], .individual) := by
  decide

/-- The four Prefer URIs name three portions (7.2.2.4). -/
theorem prefer_portions :
    Portion.ofIri V.PreferContainment = some .containment ∧
    Portion.ofIri V.PreferMembership = some .membership ∧
    Portion.ofIri V.PreferMinimalContainer = some .minimal ∧
    Portion.ofIri V.PreferEmptyContainer = some .minimal ∧
    Portion.ofIri V.member = none := by
  decide

/-- Domains of the container properties are `ldp:Container` (as the vocabulary declares), so
only containers carry them; `ldp:member` and `ldp:constrainedBy` have domain `ldp:Resource`. -/
theorem property_domains :
    ([V.hasMemberRelation, V.isMemberOfRelation, V.membershipResource,
      V.insertedContentRelation, V.contains].all fun i =>
        (Entity.find? i).map (·.domain) = some [V.Container]) = true ∧
    ([V.member, V.constrainedBy].all fun i =>
        (Entity.find? i).map (·.domain) = some [V.Resource]) = true := by
  decide

/-! ## Section 3: the status of the sections -/

/-- Section 3, "The status of the sections of Linked Data Platform 1.0 (this document) is as
follows", transcribed as printed: (number, title, normative?). -/
def sectionStatus : List (String × String × Bool) :=
  [("1", "Introduction", false), ("2", "Terminology", true), ("3", "Conformance", true),
   ("4", "Linked Data Platform Resources", true), ("5", "Linked Data Platform Containers", true),
   ("6", "Notable information from normative references", false),
   ("7", "HTTP Header Definitions", true), ("8", "Security Considerations", false),
   ("A", "Acknowledgements", false), ("B", "Change History", false),
   ("C.1", "Normative references", true), ("C.2", "Non-normative references", false)]

/-- The section headings of the document itself (numbers 1 to 9 and the appendices). -/
def sectionHeadings : List (String × String) :=
  [("1", "Introduction"), ("2", "Terminology"), ("3", "Conformance"),
   ("4", "Linked Data Platform Resources"), ("5", "Linked Data Platform Containers"),
   ("6", "Notable information from normative references"), ("7", "HTTP Header Definitions"),
   ("8", "Link Relations"), ("9", "Security Considerations"), ("A", "Acknowledgements"),
   ("B", "Change History"), ("C.1", "Normative references"), ("C.2", "Informative references")]

/-- The status list and the headings disagree exactly at section 8 / 9 (Observation 13): the
list gives "8. Security Considerations", the document's section 8 is "Link Relations", and
section 9 has no status; the list also calls C.2 "Non-normative references", the heading
"Informative references".  The other entries agree. -/
theorem sectionStatus_vs_headings :
    (sectionStatus.lookup "8").map (·.1) = some "Security Considerations" ∧
    sectionHeadings.lookup "8" = some "Link Relations" ∧
    sectionStatus.lookup "9" = none ∧
    (["1", "2", "3", "4", "5", "6", "7", "A", "B", "C.1"].all fun n =>
      (sectionStatus.lookup n).map (·.1) == sectionHeadings.lookup n) = true := by
  decide

end Owl2Verify.SemWeb.Full.Ldp
