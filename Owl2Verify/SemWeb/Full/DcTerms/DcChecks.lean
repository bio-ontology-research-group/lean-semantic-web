import Owl2Verify.SemWeb.Full.DcTerms.Dcam
import Owl2Verify.SemWeb.Full.DcTerms.RdfsModel

/-!
  Owl2Verify.SemWeb.Full.DcTerms.DcChecks
  DCMI Metadata Terms: checks of the term data against statements of the document (Section 1
  text, the class hierarchy, the DCMI Type Vocabulary, the fifteen mirrored elements), the
  references between terms, and entailments and non-entailments of small data graphs under the
  RDFS reading of the schemas (2020-01-20 files and current files), with a description set of
  the Abstract Model for comparison.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-! ## Section 1 -/

/-- Section 1 as printed in the 2020-01-20 page: "a corresponding dcterms:date
    (http://purl.org/terms/date) with a formal range of 'literal'" (the current page prints
    http://purl.org/dc/terms/date). -/
def introDateUri2020 : String := "http://purl.org/terms/date"

/-- The printed URI is not the URI of `dcterms:date` (it lacks "/dc"). -/
theorem intro_date_uri_typo :
    t_date.uri = "http://purl.org/dc/terms/date" ∧ introDateUri2020 ≠ t_date.uri := by
  decide +kernel

/-! ## References between terms -/

/-- The IRIs a term refers to in its formal attributes. -/
def TermRecord.refs (r : TermRecord) : List Iri :=
  r.subPropertyOf ++ r.subClassOf ++ r.hasDomain ++ r.domainIncludes ++ r.hasRange ++
    r.rangeIncludes ++ r.memberOf ++ r.instanceOf ++ r.equivalentProperty

/-- IRIs outside the DCMI namespaces that terms refer to. -/
def externalRefs : List Iri := [rdfs_Literal, rdfs_Class, foaf_maker]

/-- References to IRIs that are neither terms of the document nor external: exactly one,
    `dcterms:Extent`, a "Range Includes" value of `dcterms:format` ("Range Includes
    http://purl.org/dc/terms/MediaType http://purl.org/dc/terms/Extent").  No class `Extent`
    is defined; the classes are `MediaTypeOrExtent` and `SizeOrDuration`, and `extent` is a
    property. -/
theorem dangling_refs :
    (htmlTerms.flatMap fun r => (r.refs.filter fun i =>
        !(htmlTerms.map (·.iri)).contains i && !externalRefs.contains i).map (r.iri, ·)) =
      [(dcterms_format, dcterms_Extent)] := by
  decide +kernel

/-- "Range Includes" values that are syntax encoding schemes (datatypes) rather than classes:
    exactly `dcterms:Period` for `dcterms:coverage` ("Range Includes ... Location ... Period
    ... Jurisdiction"), while the class of periods is `dcterms:PeriodOfTime` and the classes
    `Location`, `PeriodOfTime`, `Jurisdiction` are the three sub-classes of
    `LocationPeriodOrJurisdiction`. -/
theorem rangeIncludes_datatypes :
    (htmlTerms.flatMap fun r => (r.rangeIncludes.filter fun c =>
        htmlTerms.any fun t => t.iri == c && t.typeOfTerm == .datatype).map (r.iri, ·)) =
      [(dcterms_coverage, dcterms_Period)] := by
  decide +kernel

/-- The class hierarchy of Sections 6 and 7 (all "Subclass of" rows). -/
theorem subclass_edges :
    dcVocab.subClassOf =
      [(dcterms_AgentClass, rdfs_Class), (dcterms_FileFormat, dcterms_MediaType),
       (dcterms_Jurisdiction, dcterms_LocationPeriodOrJurisdiction),
       (dcterms_LicenseDocument, dcterms_RightsStatement),
       (dcterms_Location, dcterms_LocationPeriodOrJurisdiction),
       (dcterms_MediaType, dcterms_MediaTypeOrExtent),
       (dcterms_PeriodOfTime, dcterms_LocationPeriodOrJurisdiction),
       (dcterms_PhysicalMedium, dcterms_MediaType),
       (dcterms_SizeOrDuration, dcterms_MediaTypeOrExtent),
       (dcmitype_MovingImage, dcmitype_Image), (dcmitype_StillImage, dcmitype_Image)] := by
  decide +kernel

/-- Section 7: every DCMI type is a member of the vocabulary encoding scheme `DCMIType`
    ("Member Of http://purl.org/dc/terms/DCMIType"), and nothing else is. -/
theorem dcmitype_members :
    dcVocab.memberOf = section7Terms.map (·.iri, dcterms_DCMIType) ∧
    (section4Terms.filter (·.iri == dcterms_DCMIType)).length = 1 := by
  decide +kernel

/-- Section 1: "the original fifteen elements themselves were mirrored in the /terms/
    namespace": each /elements/1.1/ property has a /terms/ property of the same Name that is
    a sub-property of it. -/
theorem fifteen_mirrored :
    section3Terms.all (fun e => section2Terms.any fun t =>
      t.name == e.name && t.subPropertyOf.contains e.iri) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The mirrored properties have the same labels. -/
theorem fifteen_same_labels :
    section3Terms.map (·.label) =
      [t_contributor.label, t_coverage.label, t_creator.label, t_date.label,
       t_description.label, t_format.label, t_identifier.label, t_language.label,
       t_publisher.label, t_relation.label, t_rights.label, t_source.label, t_subject.label,
       t_title.label, t_type.label] := by rfl

set_option maxRecDepth 100000 in
/-- And the same definitions except for `creator` ("An entity primarily responsible for making
    the resource." against "An entity responsible for making the resource.") and `subject`
    ("The topic of the resource." against "A topic of the resource."). -/
theorem fifteen_same_definitions :
    [e_contributor.definition, e_coverage.definition, e_date.definition, e_description.definition,
     e_format.definition, e_identifier.definition, e_language.definition, e_publisher.definition,
     e_relation.definition, e_rights.definition, e_source.definition, e_title.definition,
     e_type.definition] =
    [t_contributor.definition, t_coverage.definition, t_date.definition, t_description.definition,
     t_format.definition, t_identifier.definition, t_language.definition, t_publisher.definition,
     t_relation.definition, t_rights.definition, t_source.definition, t_title.definition,
     t_type.definition] ∧
    e_creator.definition = "An entity primarily responsible for making the resource." ∧
    t_creator.definition = "An entity responsible for making the resource." ∧
    e_subject.definition = "The topic of the resource." ∧
    t_subject.definition = "A topic of the resource." := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Entailments under the RDFS reading -/

/-- A small data graph: a document with a creator, a collection with an accrual method, a
    painting with a title, and an image that is a moving image. -/
def exData : Graph :=
  [⟨u_example_org_doc1, dcterms_creator, .iri u_example_org_artist⟩,
   ⟨u_example_org_coll, dcterms_accrualMethod, .iri u_example_org_doc2⟩,
   ⟨u_example_org_painting, dcterms_title, .lit "Mona Lisa" "" noDt⟩,
   ⟨u_example_org_doc2, rdfType, .iri dcmitype_MovingImage⟩]

/-- The rule-triggering part of a graph. -/
def schemaPart (g : Graph) : Graph := g.filter fun t => schemaPreds.contains t.p

/-- With the current schemas: `dcterms:creator` gives `dc:creator` and (through
    `dcterms:contributor`) `dc:contributor`; the domain of `accrualMethod` makes the
    collection a `dcmitype:Collection`; a moving image is an image; and the equivalence with
    `foaf:maker` (stated in the /terms/ schema) gives `foaf:maker`. -/
theorem current_entailments :
    subsetL
      [⟨u_example_org_doc1, dc_creator, .iri u_example_org_artist⟩,
       ⟨u_example_org_doc1, dcterms_contributor, .iri u_example_org_artist⟩,
       ⟨u_example_org_doc1, dc_contributor, .iri u_example_org_artist⟩,
       ⟨u_example_org_doc1, foaf_maker, .iri u_example_org_artist⟩,
       ⟨u_example_org_coll, rdfType, .iri dcmitype_Collection⟩,
       ⟨u_example_org_doc2, rdfType, .iri dcmitype_Image⟩]
      (closure 3 (schemaPart schemaCurrent ++ exData)) = true := by
  decide +kernel

theorem entails_mono' (g h : Graph) (t : Triple) (hsub : ∀ x ∈ g, x ∈ h) :
    Entails g t → Entails h t := by
  intro he D I hm
  exact he D I ⟨hm.1, fun x hx => hm.2 x (hsub x hx)⟩

theorem schemaPart_sub (g d : Graph) : ∀ x ∈ schemaPart g ++ d, x ∈ g ++ d := by
  intro x hx
  simp only [List.mem_append, schemaPart, List.mem_filter] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx.1
  · exact Or.inr hx

/-- The current schemas with the data entail `dc:creator`. -/
theorem current_entails_dc_creator :
    Entails (schemaCurrent ++ exData) ⟨u_example_org_doc1, dc_creator, .iri u_example_org_artist⟩ :=
  entails_mono' _ _ _ (schemaPart_sub schemaCurrent exData)
    (entails_of_closure 2 _ _ (by decide +kernel))

/-- The 2020-01-20 schemas with the same data do not entail `dc:creator` (nor
    `dcterms:contributor`): the closure of the whole graph is reached after two rounds, has no
    OWL constraint, and lacks these triples, so the graph read as an interpretation is a
    countermodel (`not_entails_of_closed`). -/
theorem schema2020_closure_facts :
    let c := closure 2 (schema2020 ++ exData)
    closed c = true ∧ owlFree c = true ∧ typeFree c = true ∧ schemaObjsIri c = true ∧
    inverseFree c = true ∧
    c.contains ⟨u_example_org_doc1, dc_creator, .iri u_example_org_artist⟩ = false ∧
    c.contains ⟨u_example_org_doc1, dcterms_contributor, .iri u_example_org_artist⟩ = false ∧
    c.contains ⟨u_example_org_coll, rdfType, .iri dcmitype_Collection⟩ = true := by
  decide +kernel

theorem entails_closure_iff (n : Nat) (g : Graph) (t : Triple) :
    Entails (closure n g) t → Entails g t := by
  intro he D I hm
  exact he D I (closure_sound I n g hm)

theorem schema2020_not_entails_dc_creator :
    ¬ Entails (schema2020 ++ exData) ⟨u_example_org_doc1, dc_creator, .iri u_example_org_artist⟩ := by
  intro he
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := schema2020_closure_facts
  apply not_entails_of_closed _ _ h1 h2 h3 h4 h5 h6
  intro D I hm
  apply he D I
  refine ⟨hm.1, fun x hx => hm.2 x ?_⟩
  -- the closure contains the graph
  have : ∀ n (g : Graph), ∀ y ∈ g, y ∈ closure n g := by
    intro n
    induction n with
    | zero => intro g y hy; exact hy
    | succ n ih => intro g y hy; exact ih _ y (List.mem_append_left _ hy)
  exact this 2 _ x hx

/-! ## Literal range: RDFS reading against the Abstract Model -/

/-- `dcterms:title` with a non-literal (IRI) value. -/
def titleIriData : Graph := [⟨u_example_org_painting, dcterms_title, .iri u_example_org_artist⟩]

/-- In the RDFS reading of the schemas the graph has a model: `rdfs:range rdfs:Literal` only
    makes the value a member of `rdfs:Literal` (an IRI may denote a literal value). -/
theorem title_iri_rdfs_consistent :
    ∃ (D : Type) (I : Interp D), Model I (schema2020 ++ titleIriData) := by
  have h : let c := closure 2 (schema2020 ++ titleIriData)
      closed c = true ∧ owlFree c = true ∧ typeFree c = true ∧ schemaObjsIri c = true ∧
      inverseFree c = true := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨Obj, herbrand _, (herbrand_model _ h1 h2 h3 h4 h5).1, fun x hx => ?_⟩
  have : ∀ n (g : Graph), ∀ y ∈ g, y ∈ closure n g := by
    intro n
    induction n with
    | zero => intro g y hy; exact hy
    | succ n ih => intro g y hy; exact ih _ y (List.mem_append_left _ hy)
  exact (herbrand_model _ h1 h2 h3 h4 h5).2 x (this 2 _ x hx)

/-- The same statement as a description of the Abstract Model (a non-literal value surrogate
    with a value URI) is true in no world. -/
def titleIriDescriptionSet : DescriptionSet :=
  { descriptions := [{ statements := [⟨dcterms_title, .nonLiteral (some u_example_org_artist) none []⟩],
                       describedResourceUri := some u_example_org_painting }] }

theorem title_iri_dcam_inconsistent : ¬ ConsistentWith dcVocab titleIriDescriptionSet :=
  violation_inconsistent _ _ (by decide +kernel)

/-- With `dc:title` (no formal range) the rule finds nothing. -/
theorem dc_title_no_violation :
    literalRangeViolations dcVocab
      { descriptions := [{ statements := [⟨dc_title, .nonLiteral (some u_example_org_artist) none []⟩] }] }
      = [] := by decide +kernel

/-- Section 3 of the Abstract Model: "a description set might comprise descriptions of both a
    painting and the artist".  It is well formed, has no literal-range violation, and its RDF
    encoding (Table 1) is the expected graph. -/
def paintingSet : DescriptionSet :=
  { descriptions :=
      [{ statements :=
           [⟨dcterms_title, .literal (.plain "Mona Lisa" (some "en"))⟩,
            ⟨dcterms_creator, .nonLiteral (some u_example_org_artist) none [.plain "Leonardo" none]⟩,
            ⟨dcterms_type, .nonLiteral (some dcmitype_StillImage) (some dcterms_DCMIType) []⟩,
            ⟨dcterms_created, .literal (.typed "1503" dcterms_W3CDTF)⟩],
         describedResourceUri := some u_example_org_painting },
       { statements := [⟨foaf_name, .literal (.plain "Leonardo da Vinci" none)⟩],
         describedResourceUri := some u_example_org_artist }] }

theorem painting_checks :
    paintingSet.wf (fun _ => true) = true ∧ literalRangeViolations dcVocab paintingSet = [] ∧
    paintingSet.toGraph =
      [⟨u_example_org_painting, dcterms_title, .lit "Mona Lisa" "en" noDt⟩,
       ⟨u_example_org_painting, dcterms_creator, .iri u_example_org_artist⟩,
       ⟨u_example_org_artist, rdf_value, .lit "Leonardo" "" noDt⟩,
       ⟨u_example_org_painting, dcterms_type, .iri dcmitype_StillImage⟩,
       ⟨dcmitype_StillImage, dcam_memberOf, .iri dcterms_DCMIType⟩,
       ⟨u_example_org_painting, dcterms_created, .lit "1503" "" dcterms_W3CDTF⟩,
       ⟨u_example_org_artist, foaf_name, .lit "Leonardo da Vinci" "" noDt⟩] := by
  decide +kernel

/-- `dcam:rangeIncludes` and `dcam:domainIncludes` ("A suggested class for values / subjects of
    this property", Section 8) have no semantic condition: they trigger no rule. -/
theorem rangeIncludes_no_effect :
    schemaPreds.contains dcam_rangeIncludes = false ∧
    schemaPreds.contains dcam_domainIncludes = false := by
  decide

end Owl2Verify.SemWeb.Full.DcTerms
