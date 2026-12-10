/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Axiomatic

  OWL 2 RDF-Based Semantics (Second Edition), Part 4: Section 6 (Appendix: Axiomatic Triples,
  informative). Tables 6.1 - 6.5 as data, the correspondence of Section 6.2 / 6.3 between
  Tables 5.2 / 5.3 and axiomatic triples as a checker, and the proof that the checker is sound:
  every triple it accepts is true in every OWL 2 RDF-Based interpretation. All triples of
  Tables 6.1 - 6.5 are accepted except one (Observation 5: "owl:topObjectProperty rdf:type
  rdf:ObjectProperty", which uses an IRI that is in no vocabulary).
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Conditions

namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

/-! ## Section 6.1: Axiomatic Triples in RDF -/

/-- Section 6.1, examples (1) - (5) of RDF and RDFS axiomatic triples. -/
def sec61Examples : List Triple :=
  [tr (rdf .type) (rdf .type) (rdf .Property),
   tr (rdf .type) (rdfs .domain) (rdfs .Resource),
   tr (rdf .type) (rdfs .range) (rdfs .Class),
   tr (rdfs .Datatype) (rdfs .subClassOf) (rdfs .Class),
   tr (rdfs .isDefinedBy) (rdfs .subPropertyOf) (rdfs .seeAlso)]

/-- The examples are RDF / RDFS axiomatic triples of the RDF Semantics. -/
theorem sec61Examples_are_axioms : ∀ t ∈ sec61Examples, t ∈ rdfAxioms ∨ t ∈ rdfsAxioms := by
  decide

/-- Section 6.1: "the example axiomatic triples (1) – (5) can be equivalently restated as:
I(rdf:type) ∈ ICEXT(I(rdf:Property)) , IEXT(I(rdf:type)) ⊆ ICEXT(I(rdfs:Resource)) ×
ICEXT(I(rdfs:Class)) , ICEXT(I(rdfs:Datatype)) ⊆ ICEXT(I(rdfs:Class)) ,
IEXT(I(rdfs:isDefinedBy)) ⊆ IEXT(I(rdfs:seeAlso))". Proved (the first three) for every
D-interpretation, the last from the RDFS subPropertyOf condition. -/
theorem sec61_restated {DS : DatatypeSpec} {D : DatatypeMap DS.DV} (I : DInterp DS D) :
    I.cext (rdf .Property) (I.IS (rdf .type)) ∧
    (∀ x y, I.ext (rdf .type) x y → I.cext (rdfs .Resource) x ∧ I.cext (rdfs .Class) y) ∧
    (∀ x, I.cext (rdfs .Datatype) x → I.cext (rdfs .Class) x) ∧
    (∀ x y, I.ext (rdfs .isDefinedBy) x y → I.ext (rdfs .seeAlso) x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ext_of_holdsG I (I.rdfC.axioms (tr (rdf .type) (rdf .type) (rdf .Property)) (by decide))
  · intro x y h
    exact ⟨I.rdfsC.IR_res x, ICEXT_class I h⟩
  · intro x h
    have := I.rdfsC.subClass _ _
      (ext_of_holdsG I (I.rdfsC.axioms (tr (rdfs .Datatype) (rdfs .subClassOf) (rdfs .Class))
        (by decide)))
    exact this.2.2 x h
  · intro x y h
    have := I.rdfsC.subProp _ _
      (ext_of_holdsG I (I.rdfsC.axioms (tr (rdfs .isDefinedBy) (rdfs .subPropertyOf)
        (rdfs .seeAlso)) (by decide)))
    exact this.2.2 x y h

/-! ## Section 6.4: A Set of Axiomatic Triples (Tables 6.1 - 6.5) -/

/-- The IRI "rdf:ObjectProperty" that Table 6.2 uses in "owl:topObjectProperty rdf:type
rdf:ObjectProperty". It is in none of the vocabularies (Observation 5); modelled as an
ordinary IRI. -/
def rdfObjectPropertyTypo : IRI := .ex 0

/-- Table 6.1 rows "E rdf:type C . E rdfs:subClassOf C' ." (owl:Thing has only the first). -/
def table61 : List Triple :=
  let tc (E C : IRI) := tr E (rdf .type) C
  let sc (E C : IRI) := tr E (rdfs .subClassOf) C
  let rc := rdfs .Class
  [tc (owl .AllDifferent) rc, sc (owl .AllDifferent) (rdfs .Resource),
   tc (owl .AllDisjointClasses) rc, sc (owl .AllDisjointClasses) (rdfs .Resource),
   tc (owl .AllDisjointProperties) rc, sc (owl .AllDisjointProperties) (rdfs .Resource),
   tc (owl .Annotation) rc, sc (owl .Annotation) (rdfs .Resource),
   tc (owl .AnnotationProperty) rc, sc (owl .AnnotationProperty) (rdf .Property),
   tc (owl .AsymmetricProperty) rc, sc (owl .AsymmetricProperty) (owl .ObjectProperty),
   tc (owl .Axiom) rc, sc (owl .Axiom) (rdfs .Resource),
   tc (owl .Class) rc, sc (owl .Class) (rdfs .Class),
   tc (owl .DataRange) rc, sc (owl .DataRange) (rdfs .Datatype),
   tc (owl .DatatypeProperty) rc, sc (owl .DatatypeProperty) (rdf .Property),
   tc (owl .DeprecatedClass) rc, sc (owl .DeprecatedClass) (rdfs .Class),
   tc (owl .DeprecatedProperty) rc, sc (owl .DeprecatedProperty) (rdf .Property),
   tc (owl .FunctionalProperty) rc, sc (owl .FunctionalProperty) (rdf .Property),
   tc (owl .InverseFunctionalProperty) rc,
   sc (owl .InverseFunctionalProperty) (owl .ObjectProperty),
   tc (owl .IrreflexiveProperty) rc, sc (owl .IrreflexiveProperty) (owl .ObjectProperty),
   tc (owl .NamedIndividual) rc, sc (owl .NamedIndividual) (owl .Thing),
   tc (owl .NegativePropertyAssertion) rc, sc (owl .NegativePropertyAssertion) (rdfs .Resource),
   tc (owl .Nothing) (owl .Class), sc (owl .Nothing) (owl .Thing),
   tc (owl .ObjectProperty) rc, sc (owl .ObjectProperty) (rdf .Property),
   tc (owl .Ontology) rc, sc (owl .Ontology) (rdfs .Resource),
   tc (owl .OntologyProperty) rc, sc (owl .OntologyProperty) (rdf .Property),
   tc (owl .ReflexiveProperty) rc, sc (owl .ReflexiveProperty) (owl .ObjectProperty),
   tc (owl .Restriction) rc, sc (owl .Restriction) (owl .Class),
   tc (owl .SymmetricProperty) rc, sc (owl .SymmetricProperty) (owl .ObjectProperty),
   tc (owl .Thing) (owl .Class),
   tc (owl .TransitiveProperty) rc, sc (owl .TransitiveProperty) (owl .ObjectProperty)]

/-- One Table 6.2 entry: "E rdf:type T1 . [E rdf:type T2 .] E rdfs:domain C1 . E rdfs:range
C2 .". -/
def propAx (E : IRI) (types : List IRI) (dom rng : IRI) : List Triple :=
  types.map (fun T => tr E (rdf .type) T) ++
    [tr E (rdfs .domain) dom, tr E (rdfs .range) rng]

/-- Table 6.2: Axiomatic Triples for the Properties of the OWL 2 RDF-Based Vocabulary. -/
def table62 : List Triple :=
  let P := rdf .Property
  let R := owl .Restriction
  let NPA := owl .NegativePropertyAssertion
  let L := rdf .List
  let NNI := xsd .nonNegativeInteger
  propAx (owl .allValuesFrom) [P] R (rdfs .Class) ++
  propAx (owl .annotatedProperty) [P] (rdfs .Resource) (rdfs .Resource) ++
  propAx (owl .annotatedSource) [P] (rdfs .Resource) (rdfs .Resource) ++
  propAx (owl .annotatedTarget) [P] (rdfs .Resource) (rdfs .Resource) ++
  propAx (owl .assertionProperty) [P] NPA P ++
  propAx (owl .backwardCompatibleWith) [owl .AnnotationProperty, owl .OntologyProperty]
    (owl .Ontology) (owl .Ontology) ++
  propAx (owl .bottomDataProperty) [owl .DatatypeProperty] (owl .Thing) (rdfs .Literal) ++
  propAx (owl .bottomObjectProperty) [owl .ObjectProperty] (owl .Thing) (owl .Thing) ++
  propAx (owl .cardinality) [P] R NNI ++
  propAx (owl .complementOf) [P] (owl .Class) (owl .Class) ++
  propAx (owl .datatypeComplementOf) [P] (rdfs .Datatype) (rdfs .Datatype) ++
  propAx (owl .deprecated) [owl .AnnotationProperty] (rdfs .Resource) (rdfs .Resource) ++
  propAx (owl .differentFrom) [P] (owl .Thing) (owl .Thing) ++
  propAx (owl .disjointUnionOf) [P] (owl .Class) L ++
  propAx (owl .disjointWith) [P] (owl .Class) (owl .Class) ++
  propAx (owl .distinctMembers) [P] (owl .AllDifferent) L ++
  propAx (owl .equivalentClass) [P] (rdfs .Class) (rdfs .Class) ++
  propAx (owl .equivalentProperty) [P] P P ++
  propAx (owl .hasKey) [P] (owl .Class) L ++
  propAx (owl .hasSelf) [P] R (rdfs .Resource) ++
  propAx (owl .hasValue) [P] R (rdfs .Resource) ++
  propAx (owl .imports) [owl .OntologyProperty] (owl .Ontology) (owl .Ontology) ++
  propAx (owl .incompatibleWith) [owl .AnnotationProperty, owl .OntologyProperty]
    (owl .Ontology) (owl .Ontology) ++
  propAx (owl .intersectionOf) [P] (rdfs .Class) L ++
  propAx (owl .inverseOf) [P] (owl .ObjectProperty) (owl .ObjectProperty) ++
  propAx (owl .maxCardinality) [P] R NNI ++
  propAx (owl .maxQualifiedCardinality) [P] R NNI ++
  propAx (owl .members) [P] (rdfs .Resource) L ++
  propAx (owl .minCardinality) [P] R NNI ++
  propAx (owl .minQualifiedCardinality) [P] R NNI ++
  propAx (owl .onClass) [P] R (owl .Class) ++
  propAx (owl .onDataRange) [P] R (rdfs .Datatype) ++
  propAx (owl .onDatatype) [P] (rdfs .Datatype) (rdfs .Datatype) ++
  propAx (owl .oneOf) [P] (rdfs .Class) L ++
  propAx (owl .onProperty) [P] R P ++
  propAx (owl .onProperties) [P] R L ++
  propAx (owl .priorVersion) [owl .AnnotationProperty, owl .OntologyProperty]
    (owl .Ontology) (owl .Ontology) ++
  propAx (owl .propertyChainAxiom) [P] (owl .ObjectProperty) L ++
  propAx (owl .propertyDisjointWith) [P] P P ++
  propAx (owl .qualifiedCardinality) [P] R NNI ++
  propAx (owl .sameAs) [P] (owl .Thing) (owl .Thing) ++
  propAx (owl .someValuesFrom) [P] R (rdfs .Class) ++
  propAx (owl .sourceIndividual) [P] NPA (owl .Thing) ++
  propAx (owl .targetIndividual) [P] NPA (owl .Thing) ++
  propAx (owl .targetValue) [P] NPA (rdfs .Literal) ++
  propAx (owl .topDataProperty) [owl .DatatypeProperty] (owl .Thing) (rdfs .Literal) ++
  propAx (owl .topObjectProperty) [rdfObjectPropertyTypo] (owl .Thing) (owl .Thing) ++
  propAx (owl .unionOf) [P] (rdfs .Class) L ++
  propAx (owl .versionInfo) [owl .AnnotationProperty] (rdfs .Resource) (rdfs .Resource) ++
  propAx (owl .versionIRI) [owl .OntologyProperty] (owl .Ontology) (owl .Ontology) ++
  propAx (owl .withRestrictions) [P] (rdfs .Datatype) L

/-- Table 6.3: "E rdf:type rdfs:Datatype . E rdfs:subClassOf rdfs:Literal ." for every
datatype name of Table 3.3. -/
def table63 : List Triple :=
  DtName.all.flatMap (fun d =>
    [tr (.dt d) (rdf .type) (rdfs .Datatype), tr (.dt d) (rdfs .subClassOf) (rdfs .Literal)])

/-- Table 6.4: "E rdf:type owl:DatatypeProperty . E rdfs:domain rdfs:Resource . E rdfs:range
rdfs:Literal ." for every facet name of Table 3.4. -/
def table64 : List Triple :=
  FacetName.all.flatMap (fun f => propAx (.facet f) [owl .DatatypeProperty]
    (rdfs .Resource) (rdfs .Literal))

/-- Table 6.5: Additional Axiomatic Triples for Classes and Properties of the RDFS
Vocabulary. -/
def table65 : List Triple :=
  [tr (rdfs .Class) (rdfs .subClassOf) (owl .Class)] ++
  propAx (rdfs .comment) [owl .AnnotationProperty] (rdfs .Resource) (rdfs .Literal) ++
  [tr (rdfs .Datatype) (rdfs .subClassOf) (owl .DataRange)] ++
  propAx (rdfs .isDefinedBy) [owl .AnnotationProperty] (rdfs .Resource) (rdfs .Resource) ++
  propAx (rdfs .label) [owl .AnnotationProperty] (rdfs .Resource) (rdfs .Literal) ++
  [tr (rdfs .Literal) (rdf .type) (rdfs .Datatype),
   tr (rdf .Property) (rdfs .subClassOf) (owl .ObjectProperty),
   tr (rdfs .Resource) (rdfs .subClassOf) (owl .Thing)] ++
  propAx (rdfs .seeAlso) [owl .AnnotationProperty] (rdfs .Resource) (rdfs .Resource)

/-- Sizes of the tables as printed: Table 6.1 has 51 triples, 6.2 has 156 (51 properties with
type, domain and range, three of them with two types), 6.3 has 66, 6.4 has 27, 6.5 has 17. -/
theorem table6_sizes :
    table61.length = 51 ∧ table62.length = 156 ∧ table63.length = 66 ∧ table64.length = 27 ∧
    table65.length = 17 := by decide +kernel

/-! ## Sections 6.2 / 6.3: from the semantic-condition tables to axiomatic triples -/

/-- Section 6.2: "C is the IRI of a vocabulary class with ICEXT(I(C)) = S". The vocabulary
classes whose extension is a named set. -/
def classOf : IRI → Option SetRef
  | .owl .Class => some .IC
  | .rdfs .Class => some .IC
  | .rdfs .Resource => some .IR
  | .owl .Thing => some .IR
  | .rdfs .Literal => some .LV
  | .rdfs .Datatype => some .IDC
  | .owl .DataRange => some .IDC
  | .rdf .Property => some .IP
  | .owl .ObjectProperty => some .IP
  | .owl .DatatypeProperty => some .IODP
  | .owl .OntologyProperty => some .IOXP
  | .owl .AnnotationProperty => some .IOAP
  | .owl .Ontology => some .IX
  | .rdf .List => some .ISEQ
  | .dt .nonNegativeInteger => some .INNI
  | .owl .Restriction => some RR
  | .owl .NegativePropertyAssertion => some RNPA
  | .owl .AllDifferent => some (.cextOf (owl .AllDifferent))
  | _ => none

/-- Syntactic inclusion between the sets (sound by Table 5.1, `SetRef.le_sound`). -/
def SetRef.le : SetRef → SetRef → Bool
  | _, .IR => true
  | .empty, _ => true
  | .IDC, .IC => true
  | .IODP, .IP => true
  | .IOXP, .IP => true
  | .IOAP, .IP => true
  | S, T => S == T

/-- Second column of Table 5.2 / 5.3 for an IRI (with the datatype and facet rows). -/
def memsOf (E : IRI) : List SetRef :=
  ((table52 ++ table52Datatypes).filter (fun r => r.E == E)).map (·.mem) ++
    ((table53 ++ table53Facets).filter (fun r => r.E == E)).flatMap (·.mems)

/-- Is `t` an axiomatic triple that follows from one row of Table 5.2 / 5.3 as described in
Sections 6.2 and 6.3 ("E rdf:type C", "E rdfs:subClassOf C", "E rdfs:domain C",
"E rdfs:range C", where C names a set as in `classOf`), with all IRIs in the required
vocabulary? -/
def derivable (t : Triple) : Bool :=
  match t with
  | ⟨.iri E, .iri P, .iri C⟩ =>
    isOwl2RequiredVocab E && isOwl2RequiredVocab P && isOwl2RequiredVocab C &&
    match classOf C with
    | none => false
    | some S =>
      if P = rdf .type then (memsOf E).any (fun M => M.le S)
      else if P = rdfs .subClassOf then
        ((table52 ++ table52Datatypes).filter (fun r => r.E == E)).any
          (fun r => r.mem.le .IC && r.ext.le S)
      else if P = rdfs .domain then
        ((table53 ++ table53Facets).filter (fun r => r.E == E)).any
          (fun r => r.mems.any (fun M => M.le .IP) &&
            match r.ext with
            | .subProd S1 _ | .eqProd S1 _ => S1.le S
            | .empty => true)
      else if P = rdfs .range then
        ((table53 ++ table53Facets).filter (fun r => r.E == E)).any
          (fun r => r.mems.any (fun M => M.le .IP) &&
            match r.ext with
            | .subProd _ S2 | .eqProd _ S2 => S2.le S
            | .empty => true)
      else false
  | _ => false

/-- Every triple of Tables 6.1 - 6.5 is derivable in the sense of Sections 6.2 / 6.3, except
exactly the Table 6.2 triple "owl:topObjectProperty rdf:type rdf:ObjectProperty". -/
theorem table6_derivable :
    table61.all derivable = true ∧ table63.all derivable = true ∧
    table64.all derivable = true ∧ table65.all derivable = true ∧
    table62.filter (fun t => !derivable t) =
      [tr (owl .topObjectProperty) (rdf .type) rdfObjectPropertyTypo] := by
  decide +kernel

/-- Conversely (Section 6.2, first paragraph): every row of Table 5.2 yields a "E rdf:type C"
triple in Tables 6.1 / 6.5, except the four RDF / RDFS classes rdfs:Class, rdfs:Datatype,
rdf:Property, rdfs:Resource (whose typing triples are already RDFS-valid, Section 6.2: "some of
the axiomatic triples obtained in this way already follow from the semantics of RDF and
RDFS"); every row of Table 5.3 yields at least one "E rdf:type C" triple in Tables 6.2 / 6.5. -/
theorem table6_covers_types :
    (table52.filter (fun r => !(table61 ++ table65).any (fun t => t.s == .iri r.E &&
      t.p == .iri (rdf .type)))).map (·.E) =
      [rdfs .Class, rdfs .Datatype, rdf .Property, rdfs .Resource] ∧
    table53.all (fun r => (table62 ++ table65).any (fun t => t.s == .iri r.E &&
      t.p == .iri (rdf .type))) = true := by
  decide +kernel

/-! ## Soundness of the correspondence (Sections 6.2, 6.3) -/

section Sound
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV} (I : DInterp DS D)

/-- `SetRef.le` is sound for every interpretation satisfying Table 5.1. -/
theorem SetRef.le_sound (h51 : Table51 I.toInterp) {S T : SetRef} (h : S.le T = true) :
    ∀ x, S.den I.toInterp x → T.den I.toInterp x := by
  intro x hx
  unfold SetRef.le at h
  split at h
  · exact trivial
  · exact absurd hx id
  · exact (h51.IDC_sub x hx).1
  · exact (h51.IODP_sub x hx).1
  · exact (h51.IOXP_sub x hx).1
  · exact (h51.IOAP_sub x hx).1
  · have : _ = _ := beq_iff_eq.mp h
    subst this
    exact hx

/-- A row of Table 5.2 holds (given Table 5.2). -/
theorem row52 (h52 : Table52 I.toInterp) (r : ClassRow) (hr : r ∈ table52) :
    r.holds I.toInterp := h52 r (List.mem_append_left _ hr)

/-- A datatype row of Section 5.2 holds. -/
theorem row52dt (h52 : Table52 I.toInterp) (r : ClassRow) (hr : r ∈ table52Datatypes) :
    r.holds I.toInterp := h52 r (List.mem_append_right _ hr)

/-- Section 6.2: "C is the IRI of a vocabulary class with ICEXT(I(C)) = S": `classOf` is
sound, and C denotes a class. -/
theorem classOf_sound (hI : IsOwl2Interp I) {C : IRI} {S : SetRef} (h : classOf C = some S) :
    I.IC (I.IS C) ∧ ∀ x, I.cext C x ↔ S.den I.toInterp x := by
  obtain ⟨_, te, _, sec⟩ := hI
  have h51 := sec.t51
  have h52 := sec.t52
  have eqrow : ∀ E S, (⟨E, .IC, .eq, S⟩ : ClassRow) ∈ table52 →
      I.IC (I.IS E) ∧ ∀ x, I.cext E x ↔ S.den I.toInterp x := by
    intro E S hm
    have := row52 I h52 _ hm
    exact ⟨this.1, this.2⟩
  have subrow : ∀ E S, (⟨E, .IC, .sub, S⟩ : ClassRow) ∈ table52 →
      I.IC (I.IS E) := by
    intro E S hm
    exact (row52 I h52 _ hm).1
  unfold classOf at h
  split at h <;> (try simp at h) <;> (try subst h)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · have := row52 I h52 ⟨rdfs .Literal, .IDC, .eq, .LV⟩ (by decide)
    exact ⟨(h51.IDC_sub _ this.1).1, this.2⟩
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact eqrow _ _ (by decide)
  · exact ⟨ICEXT_class I (nil_ISEQ I), fun x => Iff.rfl⟩
  · have := row52dt I h52 ⟨.dt .nonNegativeInteger, .IDC, .sub, .LV⟩ (by decide)
    exact ⟨(h51.IDC_sub _ this.1).1, fun x => Iff.rfl⟩
  · exact ⟨subrow _ .IC (by decide), fun x => Iff.rfl⟩
  · exact ⟨subrow _ .IR (by decide), fun x => Iff.rfl⟩
  · exact ⟨subrow _ .IR (by decide), fun x => Iff.rfl⟩

/-- The second column of Tables 5.2 / 5.3 is sound. -/
theorem memsOf_sound (hI : IsOwl2Interp I) {E : IRI} {M : SetRef} (h : M ∈ memsOf E) :
    M.den I.toInterp (I.IS E) := by
  obtain ⟨_, te, _, sec⟩ := hI
  unfold memsOf at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨hr', hE⟩ := List.mem_filter.mp hr
    have hE : r.E = E := beq_iff_eq.mp hE
    subst hE
    exact (sec.t52 r hr').1
  · obtain ⟨r, hr, hM⟩ := List.mem_flatMap.mp h
    obtain ⟨hr', hE⟩ := List.mem_filter.mp hr
    have hE : r.E = E := beq_iff_eq.mp hE
    subst hE
    exact (sec.t53 r hr').1 M hM

/-- Sections 6.2 / 6.3 are sound: every derivable triple is true in every OWL 2 RDF-Based
interpretation (hence OWL 2 RDF-Based entailed by the empty graph). -/
theorem derivable_sound (hI : IsOwl2Interp I) (t : Triple) (h : derivable t = true) :
    I.holdsG t := by
  obtain ⟨s, p, o⟩ := t
  cases s with
  | blank _ => simp [derivable] at h
  | lit _ => simp [derivable] at h
  | iri E =>
  cases p with
  | blank _ => simp [derivable] at h
  | lit _ => simp [derivable] at h
  | iri P =>
  cases o with
  | blank _ => simp [derivable] at h
  | lit _ => simp [derivable] at h
  | iri C =>
  have hI' := hI
  obtain ⟨hV, te, _, sec⟩ := hI'
  have h51 := sec.t51
  have h58 := sec.t58
  unfold derivable at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hE, hP⟩, hC⟩, h⟩ := h
  cases hc : classOf C with
  | none => simp [hc] at h
  | some S =>
  rw [hc] at h
  simp only at h
  have ⟨hCc, hCext⟩ := classOf_sound I hI hc
  show I.holdsG (tr E P C)
  rw [holdsG_tr_iff]
  suffices hx : I.IEXT (I.IS P) (I.IS E) (I.IS C) from
    ⟨⟨hV E hE, hV P hP, hV C hC⟩, I.IEXT_dom _ _ _ hx, hx⟩
  by_cases h1 : P = rdf .type
  · subst h1
    simp only [ite_true] at h
    obtain ⟨M, hM, hle⟩ := List.any_eq_true.mp h
    exact (hCext _).2 (SetRef.le_sound I h51 hle _ (memsOf_sound I hI hM))
  · simp only [h1, ite_false] at h
    by_cases h2 : P = rdfs .subClassOf
    · subst h2
      simp only [ite_true] at h
      obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hle
      obtain ⟨hr', hEq⟩ := List.mem_filter.mp hr
      have hEq : r.E = E := beq_iff_eq.mp hEq
      subst hEq
      have hrow := sec.t52 r hr'
      refine (h58.subClassOf _ _).2 ⟨SetRef.le_sound I h51 hle.1 _ hrow.1, hCc, ?_⟩
      intro x hx
      apply (hCext x).2
      apply SetRef.le_sound I h51 hle.2
      have h2 := hrow.2
      cases hrel : r.rel with
      | sub => rw [hrel] at h2; exact h2 x hx
      | eq => rw [hrel] at h2; exact (h2 x).1 hx
    · simp only [h2, ite_false] at h
      by_cases h3 : P = rdfs .domain
      · subst h3
        simp only [ite_true] at h
        obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true] at hle
        obtain ⟨hr', hEq⟩ := List.mem_filter.mp hr
        have hEq : r.E = E := beq_iff_eq.mp hEq
        subst hEq
        have hrow := sec.t53 r hr'
        obtain ⟨M, hM, hMle⟩ := List.any_eq_true.mp hle.1
        refine (h58.domain _ _).2
          ⟨SetRef.le_sound I h51 hMle _ (hrow.1 M hM), hCc, ?_⟩
        intro x y hxy
        apply (hCext x).2
        have h2 := hrow.2
        have h3 := hle.2
        cases hext : r.ext with
        | subProd S1 S2 =>
          rw [hext] at h2 h3
          exact SetRef.le_sound I h51 h3 _ (h2 x y hxy).1
        | eqProd S1 S2 =>
          rw [hext] at h2 h3
          exact SetRef.le_sound I h51 h3 _ ((h2 x y).1 hxy).1
        | empty =>
          rw [hext] at h2
          exact absurd hxy (h2 x y)
      · simp only [h3, ite_false] at h
        by_cases h4 : P = rdfs .range
        · subst h4
          simp only [ite_true] at h
          obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true] at hle
          obtain ⟨hr', hEq⟩ := List.mem_filter.mp hr
          have hEq : r.E = E := beq_iff_eq.mp hEq
          subst hEq
          have hrow := sec.t53 r hr'
          obtain ⟨M, hM, hMle⟩ := List.any_eq_true.mp hle.1
          refine (h58.range _ _).2
            ⟨SetRef.le_sound I h51 hMle _ (hrow.1 M hM), hCc, ?_⟩
          intro x y hxy
          apply (hCext y).2
          have h2 := hrow.2
          have h3 := hle.2
          cases hext : r.ext with
          | subProd S1 S2 =>
            rw [hext] at h2 h3
            exact SetRef.le_sound I h51 h3 _ (h2 x y hxy).2
          | eqProd S1 S2 =>
            rw [hext] at h2 h3
            exact SetRef.le_sound I h51 h3 _ ((h2 x y).1 hxy).2
          | empty =>
            rw [hext] at h2
            exact absurd hxy (h2 x y)
        · simp only [h4, ite_false] at h
          exact absurd h (by simp)

/-- Section 6 (informative) claim, proved for Tables 6.1, 6.3, 6.4, 6.5 and all of Table 6.2
except the one triple of Observation 5: every axiomatic triple of Section 6.4 is true in every
OWL 2 RDF-Based interpretation ("an explicit example set of axiomatic triples that is
compatible with the OWL 2 RDF-Based Semantics"). -/
theorem table6_valid (hI : IsOwl2Interp I) :
    ∀ t ∈ table61 ++ table63 ++ table64 ++ table65 ++
      table62.filter (fun t => t ≠ tr (owl .topObjectProperty) (rdf .type) rdfObjectPropertyTypo),
      I.holdsG t := by
  intro t ht
  apply derivable_sound I hI t
  have hall : (table61 ++ table63 ++ table64 ++ table65 ++
      table62.filter (fun t => t ≠ tr (owl .topObjectProperty) (rdf .type)
        rdfObjectPropertyTypo)).all derivable = true := by decide +kernel
  exact List.all_eq_true.mp hall t ht

end Sound

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
