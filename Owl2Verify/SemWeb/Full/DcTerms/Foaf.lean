import Owl2Verify.SemWeb.Full.DcTerms.FoafRdf1
import Owl2Verify.SemWeb.Full.DcTerms.FoafRdf2
import Owl2Verify.SemWeb.Full.DcTerms.FoafHtml
import Owl2Verify.SemWeb.Full.DcTerms.Rdfs

/-!
  Owl2Verify.SemWeb.Full.DcTerms.Foaf
  FOAF Vocabulary Specification 0.99 (Namespace Document 14 January 2014): every class and
  property, compared slot by slot with the RDF/OWL file index.rdf, the stability levels, the
  prose claims of the term descriptions that have formal content, and the OWL reading of the
  file (functional and inverse functional properties, disjoint classes, inverses).

  Slots compared (HTML table row = RDF predicate): heading "Class:"/"Property:" = `rdf:type`
  `rdfs:Class`/`rdf:Property`; label and comment line = `rdfs:label`, `rdfs:comment` (white
  space collapsed); Status = `vs:term_status`; Domain = `rdfs:domain`; Range = `rdfs:range`;
  Subclass Of = `rdfs:subClassOf`; Disjoint With = `owl:disjointWith`; Functional Property /
  Inverse Functional Property = `rdf:type owl:FunctionalProperty` /
  `owl:InverseFunctionalProperty`; for classes, "Properties include" = properties with this
  domain, "Used with" = properties with this range, "Has Subclass" = classes with
  `rdfs:subClassOf` this class.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-- The whole FOAF RDF/OWL file. -/
def foafRdf : Graph := foafRdfA ++ foafRdfB

/-- 633 triples; 13 `rdfs:Class` and 62 `rdf:Property` subjects (the A-Z index lists 13
    classes and 62 properties). -/
theorem foaf_counts :
    foafRdf.length = 633 ∧ (foafRdf.instancesOf rdfs_Class).length = 13 ∧
    (foafRdf.instancesOf rdf_Property).length = 62 ∧ foafHtmlTerms.length = 75 ∧
    (foafHtmlTerms.filter (·.kind == .cls)).length = 13 := by decide +kernel

/-- The slots of a FOAF term table. -/
inductive FoafSlot where
  | kind | label | comment | status | domain | range | subClassOf | disjointWith
  | functional | inverseFunctional | propertiesInclude | usedWith | hasSubclass
  deriving DecidableEq, Repr

def FoafSlot.all : List FoafSlot :=
  [.kind, .label, .comment, .status, .domain, .range, .subClassOf, .disjointWith, .functional,
   .inverseFunctional, .propertiesInclude, .usedWith, .hasSubclass]

/-- Subjects `s` with `s p o`. -/
def subjectsWith (g : Graph) (p : Iri) (o : Iri) : List Iri :=
  (g.filter fun t => t.p == p && t.o == .iri o).map (·.s)

/-- Agreement of one slot.  `gs` is the part of the graph about the term, `g` the whole file
    (for the reverse lists of class tables). -/
def foafSlotAgrees (g gs : Graph) (t : FoafHtmlTerm) : FoafSlot → Bool
  | .kind => gs.objs t.iri rdfType |>.contains
      (.iri (match t.kind with | .cls => rdfs_Class | .property => rdf_Property))
  | .label => true     -- text slots are checked by `rfl`: `foaf_labels_agree`
  | .comment => true   -- and `foaf_comments_agree`
  | .status => sameSet (gs.litObjs t.iri vs_term_status) [t.status]
  | .domain => sameSet (gs.iriObjs t.iri rdfs_domain) t.domain
  | .range => sameSet (gs.iriObjs t.iri rdfs_range) t.range
  | .subClassOf => sameSet (gs.iriObjs t.iri rdfs_subClassOf) t.subClassOf
  | .disjointWith => sameSet (gs.iriObjs t.iri owl_disjointWith) t.disjointWith
  | .functional => (gs.iriObjs t.iri rdfType).contains cFunctional == t.functional
  | .inverseFunctional => (gs.iriObjs t.iri rdfType).contains cInvFunctional == t.inverseFunctional
  | .propertiesInclude => t.kind == .property ||
      sameSet (subjectsWith g rdfs_domain t.iri) t.propertiesInclude
  | .usedWith => t.kind == .property ||
      sameSet (subjectsWith g rdfs_range t.iri) t.usedWith
  | .hasSubclass => t.kind == .property ||
      sameSet (subjectsWith g rdfs_subClassOf t.iri) t.hasSubclass

/-- All disagreements between the HTML tables and the RDF file. -/
def foafDisagreements (g : Graph) : List (Iri × FoafSlot) :=
  foafHtmlTerms.flatMap fun t =>
    let gs := g.filter (·.s == t.iri)
    (FoafSlot.all.filter fun s => !foafSlotAgrees g gs t s).map fun s => (t.iri, s)

/-- Text slots are compared by definitional equality (`rfl`), see `CompareChecks` for why.
    The four comments of the RDF file that contain a double space (the HTML rendering
    collapses it) are left out of the exact comparison. -/
def foafCommentDoubleSpace : List Iri := [foaf_maker, foaf_mbox, foaf_mbox_sha1sum, foaf_phone]

set_option maxRecDepth 200000 in
/-- The label of every term agrees with its `rdfs:label`. -/
theorem foaf_labels_agree :
    foafHtmlTerms.map (fun t => [t.label]) = foafHtmlTerms.map (fun t => foafRdf.litObjs t.iri rdfs_label) := by
  rfl

set_option maxRecDepth 200000 in
/-- The comment line of every term agrees with its `rdfs:comment` (except the four with a
    double space in the file). -/
theorem foaf_comments_agree :
    (foafHtmlTerms.filter (!foafCommentDoubleSpace.contains ·.iri)).map (fun t => [t.comment]) =
      (foafHtmlTerms.filter (!foafCommentDoubleSpace.contains ·.iri)).map
        (fun t => foafRdf.litObjs t.iri rdfs_comment) := by
  rfl

/-- The properties whose RDF range is `rdfs:Literal`: the HTML page prints no Range row for
    them (22 properties). -/
def literalRangeFoaf : List Iri :=
  (foafRdf.filter fun t => t.p == rdfs_range && t.o == .iri rdfs_Literal).map (·.s)

/-- The only disagreements: the 22 properties with range `rdfs:Literal` have no Range row in
    the HTML page (as sets: the HTML order differs from the file order).  Every other slot of every term (labels, comments, status, domains, other
    ranges, sub-classes, disjointness, the functional and inverse functional flags, and the
    "Properties include" / "Used with" / "Has Subclass" lists) agrees. -/
theorem foaf_html_vs_rdf :
    sameSet (foafDisagreements foafRdf) (literalRangeFoaf.map (·, FoafSlot.range)) = true ∧
    (foafDisagreements foafRdf).length = 22 ∧ literalRangeFoaf.length = 22 := by
  decide +kernel

/-- The HTML Range row is never printed with value `rdfs:Literal`. -/
theorem foaf_html_no_literal_range :
    foafHtmlTerms.all (fun t => !t.range.contains rdfs_Literal) = true := by decide +kernel

/-- `foaf:familyName` and `foaf:family_name` carry the same `rdfs:domain foaf:Person` triple
    twice in the RDF/XML file (harmless for the graph, which is a set). -/
theorem foaf_duplicate_domain :
    (foafRdf.filter fun t => t.p == rdfs_domain && t.o == .iri foaf_Person &&
      (t.s == foaf_familyName || t.s == foaf_family_name)).length = 4 ∧
    (dedup (foafRdf.filter fun t => t.p == rdfs_domain)).length + 2 =
      (foafRdf.filter fun t => t.p == rdfs_domain).length := by decide +kernel

/-! ## Status ("Evolution and Extension of FOAF") -/

/-- "As terms stabilise in usage and documentation, they progress through the categories
    'unstable', 'testing' and 'stable'. Older terms are marked 'archaic'". -/
def foafStatuses : List String := ["unstable", "testing", "stable", "archaic"]

/-- Every term has one of the four statuses: 9 unstable, 42 testing, 16 stable, 8 archaic. -/
theorem foaf_status_counts :
    foafHtmlTerms.all (fun t => foafStatuses.contains t.status) = true ∧
    foafStatuses.map (fun s => (foafHtmlTerms.filter (·.status == s)).length) = [9, 42, 16, 8] :=
  by decide +kernel

/-! ## Functional and inverse functional properties -/

/-- The 12 properties whose table says "Inverse Functional Property", in document order. -/
def foafIFP : List Iri :=
  [foaf_homepage, foaf_isPrimaryTopicOf, foaf_mbox, foaf_weblog, foaf_aimChatID,
   foaf_icqChatID, foaf_jabberID, foaf_logo, foaf_mbox_sha1sum, foaf_msnChatID,
   foaf_openid, foaf_yahooChatID]

/-- The 4 properties whose table says "Functional Property". -/
def foafFP : List Iri := [foaf_primaryTopic, foaf_gender, foaf_age, foaf_birthday]

theorem foaf_flags :
    (foafHtmlTerms.filter (·.inverseFunctional)).map (·.iri) = foafIFP ∧
    (foafHtmlTerms.filter (·.functional)).map (·.iri) = foafFP ∧
    sameSet (foafRdf.instancesOf cInvFunctional) foafIFP = true ∧
    sameSet (foafRdf.instancesOf cFunctional) foafFP = true := by decide +kernel

/-! ## Prose claims of the term descriptions -/

/-- Statements of the prose that have formal content, as triples (with their term). -/
def foafProseClaims : Graph :=
  [ -- homepage: "constrains homepage so that there can be only one thing that has any
    -- particular homepage"; "The homepage property is a sub-property of the more general page"
    ⟨foaf_homepage, rdfType, .iri cInvFunctional⟩,
    ⟨foaf_homepage, rdfs_subPropertyOf, .iri foaf_page⟩,
    -- isPrimaryTopicOf: "is inverse functional"; "page is a super-property of isPrimaryTopicOf";
    -- "homepage, is a sub-property of both page and isPrimaryTopicOf"
    ⟨foaf_isPrimaryTopicOf, rdfType, .iri cInvFunctional⟩,
    ⟨foaf_isPrimaryTopicOf, rdfs_subPropertyOf, .iri foaf_page⟩,
    ⟨foaf_homepage, rdfs_subPropertyOf, .iri foaf_isPrimaryTopicOf⟩,
    -- made: "an inverse of the maker property"
    ⟨foaf_made, owl_inverseOf, .iri foaf_maker⟩,
    -- page: "an inverse of the topic property"
    ⟨foaf_topic, owl_inverseOf, .iri foaf_page⟩,
    -- primaryTopic: "is functional"; "an inverse of the isPrimaryTopicOf property"
    ⟨foaf_primaryTopic, rdfType, .iri cFunctional⟩,
    ⟨foaf_primaryTopic, owl_inverseOf, .iri foaf_isPrimaryTopicOf⟩,
    -- mbox: "a 'static inverse functional property'"
    ⟨foaf_mbox, rdfType, .iri cInvFunctional⟩,
    -- Document: "The Image class is a sub-class of Document"
    ⟨foaf_Image, rdfs_subClassOf, .iri foaf_Document⟩,
    -- Agent: "A well known sub-class is Person"
    ⟨foaf_Person, rdfs_subClassOf, .iri foaf_Agent⟩,
    -- Changes in version 0.99: "adds three owl:equivalent classes to schema.org - Person
    -- (Person), Image (ImageObject), Document (CreativeWork)"
    ⟨foaf_Person, owl_equivalentClass, .iri schema_Person⟩,
    ⟨foaf_Image, owl_equivalentClass, .iri schema_ImageObject⟩,
    ⟨foaf_Document, owl_equivalentClass, .iri schema_CreativeWork⟩ ]

/-- Every prose claim is a triple of the RDF file. -/
theorem foaf_prose_in_rdf : subsetL foafProseClaims foafRdf = true := by decide +kernel

/-! ## OWL reading -/

/-- The introduction's example: "a very basic document describing a person" (RDF/XML,
    relative IRIs resolved against an assumed base `http://example.org/`). -/
def danbriExample : Graph :=
  [⟨u_example_org_danbri, rdfType, .iri foaf_Person⟩,
   ⟨u_example_org_danbri, foaf_name, .lit "Dan Brickley" "" noDt⟩,
   ⟨u_example_org_danbri, foaf_homepage, .iri u_danbri_org⟩,
   ⟨u_example_org_danbri, foaf_openid, .iri u_danbri_org⟩,
   ⟨u_example_org_danbri, foaf_img, .iri u_example_org_images_me_jpg⟩]

/-- The schema triples of FOAF that trigger rules (the rest only adds work to the closure). -/
def foafSchema : Graph := foafRdf.filter fun t => schemaPreds.contains t.p

/-- What the example entails with the FOAF file: the person is an Agent and a SpatialThing;
    the homepage is a Document whose primary topic and topic is the person; the image is an
    Image (so a Document) that depicts the person ("this person stands in foaf:homepage and
    foaf:openid relationship to a thing called http://danbri.org/ and a foaf:img relationship
    ..."). -/
theorem danbri_entailments :
    let c := closure 3 (foafSchema ++ danbriExample)
    subsetL
      [⟨u_example_org_danbri, rdfType, .iri foaf_Agent⟩,
       ⟨u_example_org_danbri, rdfType, .iri geo_SpatialThing⟩,
       ⟨u_danbri_org, rdfType, .iri foaf_Document⟩,
       ⟨u_example_org_danbri, foaf_isPrimaryTopicOf, .iri u_danbri_org⟩,
       ⟨u_example_org_danbri, foaf_page, .iri u_danbri_org⟩,
       ⟨u_danbri_org, foaf_primaryTopic, .iri u_example_org_danbri⟩,
       ⟨u_danbri_org, foaf_topic, .iri u_example_org_danbri⟩,
       ⟨u_example_org_danbri, foaf_depiction, .iri u_example_org_images_me_jpg⟩,
       ⟨u_example_org_images_me_jpg, foaf_depicts, .iri u_example_org_danbri⟩,
       ⟨u_example_org_images_me_jpg, rdfType, .iri foaf_Image⟩,
       ⟨u_example_org_images_me_jpg, rdfType, .iri foaf_Document⟩,
       ⟨u_example_org_images_me_jpg, rdfType, .iri schema_ImageObject⟩] c = true := by
  decide +kernel

/-- `foafSchema` is a part of the file, so entailments from it are entailments from the file. -/
theorem entails_mono (g h : Graph) (t : Triple) (hsub : ∀ x ∈ g, x ∈ h) :
    Entails g t → Entails h t := by
  intro he D I hm
  exact he D I ⟨hm.1, fun x hx => hm.2 x (hsub x hx)⟩

/-- The example graph with the whole file entails that the image depicts Dan Brickley. -/
theorem danbri_depicts :
    Entails (foafRdf ++ danbriExample)
      ⟨u_example_org_images_me_jpg, foaf_depicts, .iri u_example_org_danbri⟩ := by
  apply entails_mono (foafSchema ++ danbriExample)
  · intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · left; exact (List.mem_filter.mp hx).1
    · right; exact hx
  · exact entails_of_closure 3 _ _ (by decide +kernel)

/-- Membership of a triple of the file (decided). -/
theorem mbox_ifp_in_file : (⟨foaf_mbox, rdfType, .iri cInvFunctional⟩ : Triple) ∈ foafRdf := by
  decide +kernel

/-- "there is (across time and change) at most one individual that ever has any particular
    value for foaf:mbox": in every model of the file, two resources with the same mailbox are
    the same. -/
theorem mbox_identifies {D : Type} (I : Interp D) (x y : Iri) (m : Obj)
    (hm : Model I foafRdf) (hx : I.holds ⟨x, foaf_mbox, m⟩) (hy : I.holds ⟨y, foaf_mbox, m⟩) :
    I.di x = I.di y :=
  hm.1.invFunctional _ (hm.2 _ mbox_ifp_in_file) _ _ _ hx hy

theorem org_person_disjoint_in_file :
    (⟨foaf_Organization, owl_disjointWith, .iri foaf_Person⟩ : Triple) ∈ foafRdf := by
  decide +kernel

/-- Organization is "Disjoint With" Person: nothing is both. -/
theorem person_and_organization_inconsistent (x : Iri) :
    ¬ ∃ (D : Type) (I : Interp D), Model I
      (foafRdf ++ [⟨x, rdfType, .iri foaf_Person⟩, ⟨x, rdfType, .iri foaf_Organization⟩]) := by
  rintro ⟨D, I, hc, ht⟩
  have h1 := ht ⟨foaf_Organization, owl_disjointWith, .iri foaf_Person⟩
    (List.mem_append_left _ org_person_disjoint_in_file)
  have h2 := ht ⟨x, rdfType, .iri foaf_Person⟩ (by simp)
  have h3 := ht ⟨x, rdfType, .iri foaf_Organization⟩ (by simp)
  exact hc.disjoint _ _ h1 (I.di x) ⟨h3, h2⟩

/-- Person and Document are not declared disjoint (the file keeps the axiom commented out:
    "this was a mistake; tattoo'd people, for example"). -/
theorem person_document_not_disjoint :
    (foafRdf.filter fun t => t.p == owl_disjointWith &&
      ((t.s == foaf_Person && t.o == .iri foaf_Document) ||
       (t.s == foaf_Document && t.o == .iri foaf_Person))) = [] := by decide +kernel

end Owl2Verify.SemWeb.Full.DcTerms
