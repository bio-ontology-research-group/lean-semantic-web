/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Validation

  OWL 2 RDF-Based Semantics (Second Edition), Part 6: validation of the translation.
  * Section 7.1: the transformed entailment query ( G1 , G2 ) is an OWL 2 RDF-Based entailment
    (`ex71_G1_entails_G2`), and the Step 2 example calculation of Section 7.3.
  * Stated facts of the document: owl:members / owl:distinctMembers "have an equivalent formal
    meaning" (Section 5.10); "owl:topObjectProperty relates every two individuals ...
    owl:bottomObjectProperty and owl:bottomDataProperty stand both for the empty relationship"
    (Section 5.3); INNI is the set of natural numbers; the omitted consequence of the
    owl:someValuesFrom example in the notes of Section 5.
  * Observations: the Table 5.7 reading makes datatype restrictions unsatisfiable
    (Observation 2); the Section 4.2 IL clause (Observation 1); the earlier audit's
    proof-sketch slip (`rdfbased_lv_not_disjoint`) restated against this model.
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Appendix
import Owl2Verify.SemWeb.OwlRdfBased

namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

section Generic
variable {DS : DatatypeSpec}

/-- Satisfaction of a triple depends only on the denotations of its blank nodes. -/
theorem Interp.holds_congr (I : Interp DS) (A A' : Nat → I.U) (t : Triple)
    (hs : ∀ b, t.s = .blank b → A b = A' b) (hp : ∀ b, t.p = .blank b → A b = A' b)
    (ho : ∀ b, t.o = .blank b → A b = A' b) (h : I.holds A t) : I.holds A' t := by
  have den_eq : ∀ x : Term, (∀ b, x = .blank b → A b = A' b) → I.den A x = I.den A' x := by
    intro x hx
    cases x with
    | blank b => exact hx b rfl
    | iri u => rfl
    | lit l => rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [← den_eq _ hp]; exact h4
  · rw [← den_eq _ hp, ← den_eq _ hs, ← den_eq _ ho]; exact h5

end Generic

/-! ## Section 7.1: Example on Semantic Differences -/

/-- ex:o1, ex:o2, ex:c1, ex:c2, ex:c3. -/
def exO1 : IRI := .ex 1
def exO2 : IRI := .ex 2
def exC1 : IRI := .ex 11
def exC2 : IRI := .ex 12
def exC3 : IRI := .ex 13

/-- Blank nodes: _:x = 0, the two list cells of "( ex:c2 ex:c3 )" = 1, 2, _:o = 3. -/
def bX : Term := .blank 0
def bL1 : Term := .blank 1
def bL2 : Term := .blank 2
def bO : Term := .blank 3

/-- "_:x owl:unionOf ( ex:c2 ex:c3 )" with its list expanded. -/
def list71 : List Triple :=
  [⟨bX, .iri (owl .unionOf), bL1⟩,
   ⟨bL1, .iri (rdf .first), .iri exC2⟩, ⟨bL1, .iri (rdf .rest), bL2⟩,
   ⟨bL2, .iri (rdf .first), .iri exC3⟩, ⟨bL2, .iri (rdf .rest), .iri (rdf .nil)⟩]

/-- Section 7.1, G1*. -/
def g71G1s : List Triple :=
  [tr exO1 (rdf .type) (owl .Ontology), tr exC1 (rdf .type) (owl .Class),
   tr exC2 (rdf .type) (owl .Class), tr exC1 (rdfs .subClassOf) exC2]

/-- Section 7.1, G2*. -/
def g71G2s : List Triple :=
  [tr exO2 (rdf .type) (owl .Ontology), tr exC1 (rdf .type) (owl .Class),
   tr exC2 (rdf .type) (owl .Class), tr exC3 (rdf .type) (owl .Class),
   ⟨.iri exC1, .iri (rdfs .subClassOf), bX⟩, ⟨bX, .iri (rdf .type), .iri (owl .Class)⟩] ++
  list71 ++ [⟨.iri exC3, .iri (rdfs .label), .lit (.plain "c3" none)⟩]

/-- Section 7.1, the transformed G1. -/
def g71G1 : List Triple :=
  [tr exO1 (rdf .type) (owl .Ontology), tr exC1 (rdf .type) (owl .Class),
   tr exC2 (rdf .type) (owl .Class), tr exC3 (rdf .type) (owl .Class),
   tr exC1 (rdfs .subClassOf) exC2, ⟨bX, .iri (owl .equivalentClass), bX⟩,
   ⟨bX, .iri (rdf .type), .iri (owl .Class)⟩] ++ list71

/-- Section 7.1, the transformed G2. -/
def g71G2 : List Triple :=
  [⟨bO, .iri (rdf .type), .iri (owl .Ontology)⟩, tr exC1 (rdf .type) (owl .Class),
   tr exC2 (rdf .type) (owl .Class), tr exC3 (rdf .type) (owl .Class),
   ⟨.iri exC1, .iri (rdfs .subClassOf), bX⟩, ⟨bX, .iri (rdf .type), .iri (owl .Class)⟩] ++ list71

/-- The resolutions of Section 7.1 as stated: G1 = G1* plus the declaration of ex:c3 (Reason 2)
and the copied class expression with "_:x owl:equivalentClass _:x" (Reason 4); G2 = G2* minus
the annotation (Reason 1) with the header subject replaced by a blank node (Reason 3). -/
theorem ex71_resolutions :
    (∀ t ∈ g71G1s, t ∈ g71G1) ∧
    g71G2 = (g71G2s.filter (fun t => t.p != .iri (rdfs .label) &&
      t != tr exO2 (rdf .type) (owl .Ontology))).cons
      ⟨bO, .iri (rdf .type), .iri (owl .Ontology)⟩ := by
  decide

/-- G1 contains no blank node `_:o` (= 3). -/
theorem g71G1_no_bO : ∀ t ∈ g71G1, t.s ≠ bO ∧ t.p ≠ bO ∧ t.o ≠ bO := by decide

section Ex71
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV}

/-- In an OWL 2 RDF-Based interpretation, "c rdf:type owl:Class" gives c ∈ IC (Table 5.2). -/
theorem IC_of_typeClass (I : DInterp DS D) (hI : IsOwl2Interp I) {c : I.U}
    (h : I.cext (owl .Class) c) : I.IC c := by
  obtain ⟨_, _, _, sec⟩ := hI
  exact ((row52 I sec.t52 ⟨owl .Class, .IC, .eq, .IC⟩ (by decide)).2 c).1 h

/-- Section 7.1, conclusion: "it is now possible to show ... that G1 OWL 2 RDF-Based entails G2
as well". Proved for every datatype map D. -/
theorem ex71_G1_entails_G2 : Owl2EntailsG D (Graph.ofList g71G1) (Graph.ofList g71G2) := by
  intro I hI h1 G hG
  subst hG
  refine ⟨hI, ?_⟩
  obtain ⟨_, A, hA⟩ := h1 _ rfl
  have hA' : ∀ t ∈ g71G1, I.holds A t := fun t ht => hA t ht
  have hI' := hI
  obtain ⟨_, _, _, sec⟩ := hI'
  let A' : Nat → I.U := fun b => if b = 3 then I.IS exO1 else A b
  refine ⟨A', ?_⟩
  -- every triple of G1 also holds under A'
  have keep : ∀ t ∈ g71G1, I.holds A' t := by
    intro t ht
    have hn := g71G1_no_bO t ht
    apply Interp.holds_congr _ A A' t _ _ _ (hA' t ht)
    · intro b hb
      have : b ≠ 3 := by intro h3; subst h3; exact hn.1 hb
      simp [A', this]
    · intro b hb
      have : b ≠ 3 := by intro h3; subst h3; exact hn.2.1 hb
      simp [A', this]
    · intro b hb
      have : b ≠ 3 := by intro h3; subst h3; exact hn.2.2 hb
      simp [A', this]
  -- facts from G1
  have hc1 := hA' (tr exC1 (rdf .type) (owl .Class)) (by decide)
  have hx := hA' ⟨bX, .iri (rdf .type), .iri (owl .Class)⟩ (by decide)
  have hsub := hA' (tr exC1 (rdfs .subClassOf) exC2) (by decide)
  have hun := hA' ⟨bX, .iri (owl .unionOf), bL1⟩ (by decide)
  have hf1 := hA' ⟨bL1, .iri (rdf .first), .iri exC2⟩ (by decide)
  have hr1 := hA' ⟨bL1, .iri (rdf .rest), bL2⟩ (by decide)
  have hf2 := hA' ⟨bL2, .iri (rdf .first), .iri exC3⟩ (by decide)
  have hr2 := hA' ⟨bL2, .iri (rdf .rest), .iri (rdf .nil)⟩ (by decide)
  have hhd := hA' (tr exO1 (rdf .type) (owl .Ontology)) (by decide)
  have hseq : I.IsSeq (A 1) [I.IS exC2, I.IS exC3] :=
    ⟨hf1.2.2.2.2, A 2, hr1.2.2.2.2, hf2.2.2.2.2, I.IS (rdf .nil), hr2.2.2.2.2, rfl⟩
  have hunion := ((sec.t54.unionOf (A 0) (A 1) _ hseq).1 hun.2.2.2.2).2.2
  have hsub' := ((sec.t58.subClassOf _ _).1 hsub.2.2.2.2).2.2
  have hICc1 : I.IC (I.IS exC1) := IC_of_typeClass I hI hc1.2.2.2.2
  have hICx : I.IC (A 0) := IC_of_typeClass I hI hx.2.2.2.2
  have hsubx : I.ext (rdfs .subClassOf) (I.IS exC1) (A 0) := by
    refine (sec.t58.subClassOf _ _).2 ⟨hICc1, hICx, fun y hy => ?_⟩
    exact (hunion y).2 ⟨I.IS exC2, by simp, hsub' y hy⟩
  intro t ht
  simp only [Graph.ofList, g71G2, list71, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- _:o rdf:type owl:Ontology
    exact ⟨trivial, hhd.2.1, hhd.2.2.1, hhd.2.2.2.1, by simpa [Interp.den, A', bO, tr] using hhd.2.2.2.2⟩
  · exact keep _ (by decide)
  · exact keep _ (by decide)
  · exact keep _ (by decide)
  · -- ex:c1 rdfs:subClassOf _:x
    refine ⟨hc1.1, hsub.2.1, trivial, hsub.2.2.2.1, ?_⟩
    simpa [Interp.den, A', bX, Interp.ext] using hsubx
  · exact keep _ (by decide)
  · exact keep _ (by decide)
  · exact keep _ (by decide)
  · exact keep _ (by decide)
  · exact keep _ (by decide)
  · exact keep _ (by decide)

/-- Section 7.3, Step 2 example: if I satisfies gA = "ex:c1 rdfs:subClassOf _:x . _:x rdf:type
owl:Class . _:x owl:unionOf ( ex:c2 ex:c3 )", then "ICEXT(I(ex:c1)) ⊆ ICEXT(I(ex:c2)) ∪
ICEXT(I(ex:c3))". -/
theorem step2_example (I : DInterp DS D) (hI : IsOwl2Interp I)
    (h : I.satisfies (Graph.ofList
      ([⟨.iri exC1, .iri (rdfs .subClassOf), bX⟩, ⟨bX, .iri (rdf .type), .iri (owl .Class)⟩] ++
        list71))) :
    ∀ y, I.cext exC1 y → I.cext exC2 y ∨ I.cext exC3 y := by
  obtain ⟨_, _, _, sec⟩ := hI
  obtain ⟨A, hA⟩ := h
  have g := fun t (ht : t ∈ ([⟨.iri exC1, .iri (rdfs .subClassOf), bX⟩,
    ⟨bX, .iri (rdf .type), .iri (owl .Class)⟩] ++ list71 : List Triple)) => hA t ht
  have hs := g ⟨.iri exC1, .iri (rdfs .subClassOf), bX⟩ (by decide)
  have hun := g ⟨bX, .iri (owl .unionOf), bL1⟩ (by decide)
  have hf1 := g ⟨bL1, .iri (rdf .first), .iri exC2⟩ (by decide)
  have hr1 := g ⟨bL1, .iri (rdf .rest), bL2⟩ (by decide)
  have hf2 := g ⟨bL2, .iri (rdf .first), .iri exC3⟩ (by decide)
  have hr2 := g ⟨bL2, .iri (rdf .rest), .iri (rdf .nil)⟩ (by decide)
  have hseq : I.IsSeq (A 1) [I.IS exC2, I.IS exC3] :=
    ⟨hf1.2.2.2.2, A 2, hr1.2.2.2.2, hf2.2.2.2.2, I.IS (rdf .nil), hr2.2.2.2.2, rfl⟩
  have hunion := ((sec.t54.unionOf (A 0) (A 1) _ hseq).1 hun.2.2.2.2).2.2
  have hsub := ((sec.t58.subClassOf _ _).1 hs.2.2.2.2).2.2
  intro y hy
  obtain ⟨c, hc, hcy⟩ := (hunion y).1 (hsub y hy)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Or.inl hcy
  · exact Or.inr hcy

end Ex71

/-! ## Facts stated in Section 5 -/

section Facts
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV}

/-- Section 5.10: "there are two alternative ways to specify owl:AllDifferent axioms, by using
either the property owl:members ... or ... owl:distinctMembers. Both variants have an
equivalent formal meaning." -/
theorem allDifferent_variants_equivalent (I : DInterp DS D) (hI : IsOwl2Interp I)
    (s : I.U) (as : List I.U) (hs : I.IsSeq s as) :
    (∃ z, I.cext (owl .AllDifferent) z ∧ I.ext (owl .members) z s) ↔
      (∃ z, I.cext (owl .AllDifferent) z ∧ I.ext (owl .distinctMembers) z s) := by
  obtain ⟨_, _, _, sec⟩ := hI
  constructor
  · rintro ⟨z, hz, hm⟩
    exact sec.t510.allDifferent_distinctMembers_ex s as hs
      (sec.t510.allDifferent_members z s as hs hz hm)
  · rintro ⟨z, hz, hm⟩
    exact sec.t510.allDifferent_members_ex s as hs
      (sec.t510.allDifferent_distinctMembers z s as hs hz hm)

/-- Section 5.3, informative notes: "owl:topObjectProperty relates every two individuals in
the universe with each other. Likewise, owl:topDataProperty relates every individual with
every data value. Further, owl:bottomObjectProperty and owl:bottomDataProperty stand both for
the empty relationship." -/
theorem top_bottom_properties (I : DInterp DS D) (hI : IsOwl2Interp I) :
    (∀ x y, I.ext (owl .topObjectProperty) x y) ∧
    (∀ x y, I.ext (owl .topDataProperty) x y ↔ I.LV y) ∧
    (∀ x y, ¬ I.ext (owl .bottomObjectProperty) x y) ∧
    (∀ x y, ¬ I.ext (owl .bottomDataProperty) x y) := by
  obtain ⟨_, _, _, sec⟩ := hI
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · exact ((row53 sec.t53 ⟨owl .topObjectProperty, [.IP], .eqProd .IR .IR⟩ (by decide)).2 x y).2
      ⟨trivial, trivial⟩
  · have := (row53 sec.t53 ⟨owl .topDataProperty, [.IODP], .eqProd .IR .LV⟩ (by decide)).2 x y
    exact ⟨fun h => (this.1 h).2, fun h => this.2 ⟨trivial, h⟩⟩
  · exact (row53 sec.t53 ⟨owl .bottomObjectProperty, [.IP], .empty⟩ (by decide)).2 x y
  · exact (row53 sec.t53 ⟨owl .bottomDataProperty, [.IODP], .empty⟩ (by decide)).2 x y

/-- Table 5.2: owl:Nothing has the empty extension, owl:Thing the whole universe. -/
theorem nothing_thing (I : DInterp DS D) (hI : IsOwl2Interp I) :
    (∀ x, ¬ I.cext (owl .Nothing) x) ∧ (∀ x, I.cext (owl .Thing) x) := by
  obtain ⟨_, _, _, sec⟩ := hI
  exact ⟨fun x h => ((row52 I sec.t52 ⟨owl .Nothing, .IC, .eq, .empty⟩ (by decide)).2 x).1 h,
    fun x => ((row52 I sec.t52 ⟨owl .Thing, .IC, .eq, .IR⟩ (by decide)).2 x).2 trivial⟩

/-- Section 5, "Set names": "INNI: The set of all nonnegative integers. This set equals the
value space of the datatype xsd:nonNegativeInteger": INNI = { natVal k }. -/
theorem INNI_eq_nat (hD : IsOwl2DatatypeMap DS D) (I : DInterp DS D) :
    ∀ x, I.INNI x ↔ ∃ k, x = I.natVal k := by
  intro x
  have := I.dC.ext_VS _ _ (hD.2 .nonNegativeInteger) x
  simp only [Interp.INNI, Interp.cext, Interp.natVal]
  rw [this]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, rfl⟩ := (DS.nni_VS v).1 hv
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨DS.nat k, (DS.nni_VS _).2 ⟨k, rfl⟩, rfl⟩

/-- Notes on the Form of Semantic Conditions (Section 5): "the omitted consequence can be
obtained from the third column of the entry for owl:someValuesFrom in the table in Section
5.3, which determines that IEXT(I(owl:someValuesFrom)) ⊆ ICEXT(I(owl:Restriction)) × IC". -/
theorem someValuesFrom_restriction (I : DInterp DS D) (hI : IsOwl2Interp I) (z c : I.U)
    (h : I.ext (owl .someValuesFrom) z c) : I.cext (owl .Restriction) z ∧ I.IC c := by
  obtain ⟨_, _, _, sec⟩ := hI
  exact (row53 sec.t53 ⟨owl .someValuesFrom, [.IP], .subProd RR .IC⟩ (by decide)).2 z c h

/-- Section 5.8: the "iff" conditions of Table 5.8 imply the RDFS "if-then" conditions they
strengthen (sub-class: "If <x,y> is in IEXT(I(rdfs:subClassOf)) then x and y are in IC and
ICEXT(x) is a subset of ICEXT(y)"; reflexivity on IC), so retaining both is consistent. -/
theorem table58_strengthens_rdfs (I : Interp DS) (h : Table58 I) :
    (∀ x y, I.ext (rdfs .subClassOf) x y → I.IC x ∧ I.IC y ∧ ∀ u, I.ICEXT x u → I.ICEXT y u) ∧
    (∀ x, I.IC x → I.ext (rdfs .subClassOf) x x) ∧
    (∀ x, I.IP x → I.ext (rdfs .subPropertyOf) x x) :=
  ⟨fun x y hxy => (h.subClassOf x y).1 hxy,
   fun x hx => (h.subClassOf x x).2 ⟨hx, hx, fun _ hu => hu⟩,
   fun x hx => (h.subPropertyOf x x).2 ⟨hx, hx, fun _ _ hu => hu⟩⟩

end Facts

/-! ## Observation 2: Table 5.7 read literally makes datatype restrictions unsatisfiable -/

section Obs2
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV}

/-- Table 5.7 quantifies over every property f1 ∈ IP and every value v1 with ( z1 , v1 ) ∈
IEXT(f1). Taking f1 = I(owl:topObjectProperty) (which relates z1 to every individual, Table
5.3), every individual y of the universe must be a data value and ( I(owl:topObjectProperty)
, y ) ∈ IFS(d). -/
theorem t57_every_individual_is_facet_value (I : DInterp DS D) (hI : IsOwl2Interp I)
    {z d s z1 : I.U} (h1 : I.ext (owl .onDatatype) z d) (h2 : I.ext (owl .withRestrictions) z s)
    (hs : I.IsSeq s [z1]) :
    ∀ y, I.IODP (I.IS (owl .topObjectProperty)) ∧ I.LV y ∧
      IFS D I.toInterp d (I.IS (owl .topObjectProperty)) y := by
  obtain ⟨_, _, _, sec⟩ := hI
  intro y
  have htop := row53 sec.t53 ⟨owl .topObjectProperty, [.IP], .eqProd .IR .IR⟩ (by decide)
  have hIP : I.IP (I.IS (owl .topObjectProperty)) := htop.1 .IP (by decide)
  have hext : I.IEXT (I.IS (owl .topObjectProperty)) z1 y := (htop.2 z1 y).2 ⟨trivial, trivial⟩
  have := sec.t57 z d s [(z1, I.IS (owl .topObjectProperty), y)] hs
    (by intro r hr; simp at hr; subst hr; exact hIP) h1 h2
    (by intro r hr; simp at hr; subst hr; exact hext)
  exact this.1 _ (List.mem_singleton.2 rfl)

/-- Consequence: if some data value b is not a constraining value of any facet of the
datatype u (e.g. for u = xsd:integer, a boolean or a string value: the facets of xsd:integer
take numbers), then no OWL 2 RDF-Based interpretation satisfies a datatype restriction on u
with one facet. -/
theorem datatype_restriction_unsat (hD : IsOwl2DatatypeMap DS D) (u : DtName) (b : DS.DV)
    (hb : ∀ F, ¬ (DS.spec u).FS F b) (I : DInterp DS D) (hI : IsOwl2Interp I)
    {z s z1 : I.U} (h1 : I.ext (owl .onDatatype) z (I.IS (.dt u)))
    (h2 : I.ext (owl .withRestrictions) z s) (hs : I.IsSeq s [z1]) : False := by
  obtain ⟨_, _, hifs⟩ := t57_every_individual_is_facet_value I hI h1 h2 hs (I.dv b)
  obtain ⟨u', dd, F, v', hu', hIS, hFS, _, hv⟩ := hifs
  have hbv : b = v' := I.dv_inj _ _ hv
  subst hbv
  have hdd : dd = DS.spec u := (I.dC.IS_dt u' (.dt u) dd (DS.spec u) hu' (hD.2 u)).1 hIS
  subst hdd
  exact hb F hFS

/-- The datatype restriction "xsd:integer restricted by xsd:minInclusive 0" in RDF:
_:z owl:onDatatype xsd:integer . _:z owl:withRestrictions ( _:f ) .
_:f xsd:minInclusive "0"^^xsd:integer . -/
def g57 : List Triple :=
  [⟨.blank 0, .iri (owl .onDatatype), .iri (xsd .integer)⟩,
   ⟨.blank 0, .iri (owl .withRestrictions), .blank 1⟩,
   ⟨.blank 1, .iri (rdf .first), .blank 2⟩, ⟨.blank 1, .iri (rdf .rest), .iri (rdf .nil)⟩,
   ⟨.blank 2, .iri (.facet .minInclusive), .lit (.typed "0" (xsd .integer))⟩]

/-- Observation 2, concrete form: under the literal reading of Table 5.7, the graph `g57` is
OWL 2 RDF-Based inconsistent for every OWL 2 RDF-Based datatype map whose xsd:integer facet
space does not use every data value as a constraining value (true of the OWL 2 datatype map,
where e.g. boolean values are no constraining value of xsd:integer). -/
theorem g57_inconsistent (hD : IsOwl2DatatypeMap DS D) (b : DS.DV)
    (hb : ∀ F, ¬ (DS.spec .integer).FS F b) :
    ¬ Owl2Consistent D (fun G => G = Graph.ofList g57) := by
  rintro ⟨I, hI, hsat⟩
  obtain ⟨_, A, hA⟩ := hsat _ rfl
  have g := fun t (ht : t ∈ g57) => hA t ht
  have h1 := (g ⟨.blank 0, .iri (owl .onDatatype), .iri (xsd .integer)⟩ (by decide)).2.2.2.2
  have h2 := (g ⟨.blank 0, .iri (owl .withRestrictions), .blank 1⟩ (by decide)).2.2.2.2
  have h3 := (g ⟨.blank 1, .iri (rdf .first), .blank 2⟩ (by decide)).2.2.2.2
  have h4 := (g ⟨.blank 1, .iri (rdf .rest), .iri (rdf .nil)⟩ (by decide)).2.2.2.2
  exact datatype_restriction_unsat hD .integer b hb I hI h1 h2 ⟨h3, _, h4, rfl⟩

end Obs2

/-! ## Observation 1: the IL clause of Section 4.2 -/

section Obs1
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV}

/-- Section 4.2 says "otherwise IL("s"^^u) is not in LV" also when u denotes no datatype of D
(the RDF Semantics condition only covers datatypes of D). Consequence: "ex:a rdfs:label
"s"^^ex:5 ." (rdfs:label has range LV, Table 5.3) forces ex:5 to denote a datatype of D. -/
theorem unknown_datatype_literal (I : DInterp DS D) (hI : IsOwl2Interp I)
    (h : I.satisfies (Graph.ofList
      [⟨.iri (.ex 1), .iri (rdfs .label), .lit (.typed "s" (.ex 5))⟩])) :
    ∃ u d, D u = some d ∧ I.IS (.ex 5) = I.IS u := by
  obtain ⟨_, _, _, sec⟩ := hI
  obtain ⟨A, hA⟩ := h
  have ht := hA _ (List.mem_singleton.2 rfl)
  have hLV : I.LV (I.IL "s" (.ex 5)) :=
    ((row53 sec.t53 ⟨rdfs .label, [.IOAP], .subProd .IR .LV⟩ (by decide)).2 _ _ ht.2.2.2.2).2
  apply Classical.byContradiction
  intro hno
  exact I.dC.IL_unknown "s" (.ex 5) ht.2.2.1 hno hLV

end Obs1

/-! ## Earlier audit, restated: the proof sketch of Section 7.3 (Step 1) -/

/-- Section 7.3, Step 1: "ΔI := IR and ΔD := LV". The Direct Semantics requires ΔD to be
"a nonempty set disjoint with ΔI"; in every OWL 2 RDF-Based interpretation LV is nonempty and
contained in IR, so the two domains are never disjoint. This restates the earlier audit's
`OwlRdfBased.rdfbased_lv_not_disjoint` with LV and IR taken from the full model. -/
theorem proofsketch_step1_domains_overlap {DS : DatatypeSpec} {D : DatatypeMap DS.DV}
    (hD : IsOwl2DatatypeMap DS D) (I : DInterp DS D) :
    ¬ (∀ x, I.LV x → ¬ True) := by
  have hLV : I.LV (I.natVal 0) :=
    I.dC.VS_LV _ _ (hD.2 .nonNegativeInteger) _ ((DS.nni_VS _).2 ⟨0, rfl⟩)
  exact OwlRdfBased.rdfbased_lv_not_disjoint (U := I.U) (fun _ => True) I.LV
    (fun _ _ => trivial) ⟨_, hLV⟩

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
