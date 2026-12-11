import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Basic
import Owl2Verify.SemWeb.Full.OwlDirectSemantics.WellFormed

/-!
  Owl2Verify.SemWeb.Full.OwlDirectSemantics.Checks

  Further checks added in the completion pass (December 2026):
  * Section 2.4, the remark that a model "can always be coerced into an interpretation J that
    satisfies O" (`model_coerced`);
  * Section 1, annotations are ignored (`satAnnotatedOntology_annotations`);
  * Section 2.5, Boolean conjunctive queries with anonymous individuals (review item
    NOWL-39, observation 9): the literal definition makes `C(_:b)` a non-answer although
    the ontology asserts `ClassAssertion( C _:b )`, while ontology entailment treats the same
    anonymous individual existentially;
  * cases of the OWL 2 test suite (approved tests with Direct Semantics, transcribed by hand
    from the test-suite export; IRIs with the prefix `:` = <http://example.org/>).
-/

namespace Owl2Verify.SemWeb.Full.OwlDirectSemantics

attribute [local simp] owlThing owlNothing owlTopObjectProperty owlBottomObjectProperty
  owlTopDataProperty owlBottomDataProperty rdfsLiteral

/-! ## Section 2.4 and Section 1 -/

section General

variable {Val : Type} {D : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}

/-- Section 2.4: "a model I of O may not satisfy O directly; however, by modifying the
    interpretation of anonymous individuals, I can always be coerced into an interpretation J
    that satisfies O." J differs from I at most in ⋅I on anonymous individuals. -/
theorem model_coerced (resolve : Resolver) (I : Interpretation D V Δ X) (O : Ontology)
    (h : I.IsModel resolve O) :
    ∃ J : Interpretation D V Δ X, J.SatOntology resolve O ∧ J.ΔD = I.ΔD ∧ J.C = I.C ∧
      J.OP = I.OP ∧ J.DP = I.DP ∧ J.DT = I.DT ∧ J.NAMED = I.NAMED ∧
      ∀ iri, J.ind (.named iri) = I.ind (.named iri) := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨I.withInd f hf, hs, rfl, rfl, rfl, rfl, rfl, rfl, hf⟩

/-- Section 1: ontology annotations and axiom annotations do not affect satisfaction. -/
theorem satAnnotatedOntology_annotations (resolve : Resolver) (I : Interpretation D V Δ X)
    (O : AnnotatedOntology) (anns : List Annotation) :
    I.SatAnnotatedOntology resolve { O with annotations := anns } ↔
      I.SatAnnotatedOntology resolve O := Iff.rfl

end General

/-- An annotated ontology with an ontology annotation, an annotated axiom and an annotation
    assertion strips to the bare ontology. -/
example : (AnnotatedOntology.strip
    { ontologyIRI := some "urn:o", versionIRI := some "urn:o:1",
      annotations := [.mk [] "http://www.w3.org/2000/01/rdf-schema#comment"
        (.literal ⟨"an ontology", xsdString⟩)],
      axioms := [.axiom [.mk [] "http://www.w3.org/2000/01/rdf-schema#label"
          (.literal ⟨"sub", xsdString⟩)] (.SubClassOf (.Class "urn:A") (.Class "urn:B")),
        .annotationAxiom (.AnnotationAssertion []
          "http://www.w3.org/2000/01/rdf-schema#label" (.iri "urn:A") (.literal ⟨"A", xsdString⟩))] }).axioms.length
    = 2 := rfl

/-! ## Helpers for small ontologies without imports -/

section Helpers

variable {Val : Type} (resolve : Resolver) (D : DatatypeMap Val) (V : Vocabulary)

/-- An ontology without imports is inconsistent if no interpretation satisfies all of its
    axioms (the interpretation J of Section 2.4 is an interpretation). -/
theorem inconsistent_of_noSat (O : Ontology) (hO : O.imports = [])
    (H : ∀ (Δ X : Type) (J : Interpretation D V Δ X), (∀ ax ∈ O.axioms, J.Sat ax) → False) :
    ¬ Consistent resolve D V O := by
  rintro ⟨Δ, X, I, hI⟩
  rw [isModel_noImports resolve I O hO] at hI
  obtain ⟨f, h, hs⟩ := hI
  exact H Δ X _ hs

/-- O entails O1 (both without imports) if every interpretation satisfying the axioms of O
    satisfies those of O1. -/
theorem entails_of_sat (O O1 : Ontology) (hO : O.imports = []) (hO1 : O1.imports = [])
    (H : ∀ (Δ X : Type) (J : Interpretation D V Δ X), (∀ ax ∈ O.axioms, J.Sat ax) →
      ∀ ax ∈ O1.axioms, J.Sat ax) :
    Entails resolve D V O O1 := by
  intro Δ X I hI
  rw [isModel_noImports resolve I O hO] at hI
  rw [isModel_noImports resolve I O1 hO1]
  obtain ⟨f, h, hs⟩ := hI
  exact ⟨f, h, H Δ X _ hs⟩

end Helpers

/-! ## Section 2.5: anonymous individuals in conjunctive queries (NOWL-39) -/

/-- Review item NOWL-39 (observation 9), part 1: with O_anon = { ClassAssertion( :A _:b ) }
    the query `A(_:b)`, which mentions the same anonymous individual, is NOT an answer under
    the literal definition ("Q is true in each model of O"), because in the model I2 the
    element (_:b)^I lies outside A (only ⋅J must put it inside). -/
theorem bcq_anonymous_literal_not_answer :
    ¬ BCQAnswer (fun _ => none) D0 V0 ⟨0, 0, [.C "urn:A" (.ind (.anon "" "b"))]⟩ Oanon := by
  intro h
  obtain ⟨σ, τ, _, hat⟩ := h E2 Empty I2 I2_model
  have := hat _ (List.mem_cons_self ..)
  simp [Interpretation.AtomTrue, Interpretation.ITerm.val, I2, mk0] at this

/-- NOWL-39, part 2: the query with a variable, ∃ x : A(x), is an answer. -/
theorem bcq_variable_answer {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    BCQAnswer resolve D V ⟨1, 0, [.C "urn:A" (.var 0)]⟩ Oanon := by
  intro Δ X I hI
  rw [isModel_noImports resolve I Oanon rfl] at hI
  obtain ⟨f, h, hs⟩ := hI
  have ha := hs _ (List.mem_cons_self ..)
  obtain ⟨d, _⟩ := I.ΔD_nonempty
  refine ⟨fun _ => f (.anon "" "b"), fun _ => d, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
  intro at_ hat
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hat
  subst hat
  exact ha

/-- NOWL-39, part 3: ontology entailment treats the anonymous individual existentially:
    O_anon entails { ClassAssertion( :A _:y ) } (and, with y = b, its own axiom), although
    the query `A(_:b)` is not an answer. -/
theorem Oanon_entails_anon {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) (s y : String) :
    Entails resolve D V Oanon ⟨none, [], [.ClassAssertion (.Class "urn:A") (.anon s y)]⟩ := by
  intro Δ X I hI
  rw [isModel_noImports resolve I Oanon rfl] at hI
  rw [isModel_noImports resolve I _ rfl]
  obtain ⟨f, h, hs⟩ := hI
  have ha := hs _ (List.mem_cons_self ..)
  refine ⟨fun a => match a with
    | .named i => I.ind (.named i)
    | .anon _ _ => f (.anon "" "b"), fun _ => rfl, ?_⟩
  intro ax hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  exact ha

/-! ## OWL 2 test suite cases (Direct Semantics) -/

/-- Test `bnode2somevaluesfrom` (positive entailment, "Shows that a BNode is an existential
    variable"; premise in RDF/XML, read as functional syntax):
    { ObjectPropertyAssertion( :p :a _:x ) } entails
    { ClassAssertion( ObjectSomeValuesFrom( :p owl:Thing ) :a ) }. -/
theorem test_bnode2somevaluesfrom {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    Entails resolve D V
      ⟨none, [], [.ObjectPropertyAssertion (.ObjectProperty "http://example.org/p")
        (.named "http://example.org/a") (.anon "" "x")]⟩
      ⟨none, [], [.ClassAssertion (.ObjectSomeValuesFrom (.ObjectProperty "http://example.org/p")
        (.Class owlThing)) (.named "http://example.org/a")]⟩ := by
  apply entails_of_sat _ _ _ _ _ rfl rfl
  intro Δ X J hs ax hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  exact ⟨_, hs _ (List.mem_cons_self ..), J.C_thing _⟩

/-- Test `DisjointClasses-002` (inconsistency): { DisjointClasses( :Boy :Girl ),
    ClassAssertion( :Boy :Stewie ), ClassAssertion( :Girl :Stewie ) }. -/
theorem test_DisjointClasses_002 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    ¬ Consistent resolve D V ⟨none, [], [
      .DisjointClasses [.Class "http://example.org/Boy", .Class "http://example.org/Girl"],
      .ClassAssertion (.Class "http://example.org/Boy") (.named "http://example.org/Stewie"),
      .ClassAssertion (.Class "http://example.org/Girl") (.named "http://example.org/Stewie")]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Interpretation.Sat, AllIdxNe_pair] at h1
  exact h1.1 _ ⟨h2, h3⟩

/-- Test `New-Feature-AsymmetricProperty-001` (inconsistency). -/
theorem test_AsymmetricProperty_001 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    ¬ Consistent resolve D V ⟨none, [], [
      .AsymmetricObjectProperty (.ObjectProperty "http://example.org/parentOf"),
      .ObjectPropertyAssertion (.ObjectProperty "http://example.org/parentOf")
        (.named "http://example.org/Peter") (.named "http://example.org/Stewie"),
      .ObjectPropertyAssertion (.ObjectProperty "http://example.org/parentOf")
        (.named "http://example.org/Stewie") (.named "http://example.org/Peter")]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact h1 _ _ h2 h3

/-- Test `New-Feature-IrreflexiveProperty-001` (inconsistency). -/
theorem test_IrreflexiveProperty_001 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    ¬ Consistent resolve D V ⟨none, [], [
      .IrreflexiveObjectProperty (.ObjectProperty "http://example.org/marriedTo"),
      .ObjectPropertyAssertion (.ObjectProperty "http://example.org/marriedTo")
        (.named "http://example.org/Peter") (.named "http://example.org/Peter")]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact h1 _ h2

/-- Test `New-Feature-NegativeObjectPropertyAssertion-001` (inconsistency). -/
theorem test_NegativeObjectPropertyAssertion_001 {Val : Type} (resolve : Resolver)
    (D : DatatypeMap Val) (V : Vocabulary) :
    ¬ Consistent resolve D V ⟨none, [], [
      .NegativeObjectPropertyAssertion (.ObjectProperty "http://example.org/hasSon")
        (.named "http://example.org/Peter") (.named "http://example.org/Meg"),
      .ObjectPropertyAssertion (.ObjectProperty "http://example.org/hasSon")
        (.named "http://example.org/Peter") (.named "http://example.org/Meg")]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  exact hs _ (List.mem_cons_self ..) (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- Test `New-Feature-BottomObjectProperty-001` (inconsistency):
    { ClassAssertion( ObjectSomeValuesFrom( owl:bottomObjectProperty owl:Thing ) :i ) }. -/
theorem test_BottomObjectProperty_001 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    ¬ Consistent resolve D V ⟨none, [], [
      .ClassAssertion (.ObjectSomeValuesFrom (.ObjectProperty owlBottomObjectProperty)
        (.Class owlThing)) (.named "http://example.org/i")]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  obtain ⟨y, hy, _⟩ := hs _ (List.mem_cons_self ..)
  exact J.OP_bottom _ _ hy

/-- Test `New-Feature-TopObjectProperty-001` (inconsistency): { ClassAssertion(
    ObjectComplementOf( ObjectSomeValuesFrom( owl:topObjectProperty owl:Thing ) ) :i ) }. -/
theorem test_TopObjectProperty_001 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    ¬ Consistent resolve D V ⟨none, [], [
      .ClassAssertion (.ObjectComplementOf (.ObjectSomeValuesFrom
        (.ObjectProperty owlTopObjectProperty) (.Class owlThing))) (.named "http://example.org/i")]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  exact hs _ (List.mem_cons_self ..)
    ⟨J.ind (.named "http://example.org/i"), J.OP_top _ _, J.C_thing _⟩

/-- Test `New-Feature-DisjointObjectProperties-001` (positive entailment):
    { DisjointObjectProperties( :hasFather :hasMother ),
      ObjectPropertyAssertion( :hasFather :Stewie :Peter ),
      ObjectPropertyAssertion( :hasMother :Stewie :Lois ) } entails
    { DifferentIndividuals( :Peter :Lois ) }. -/
theorem test_DisjointObjectProperties_001 {Val : Type} (resolve : Resolver)
    (D : DatatypeMap Val) (V : Vocabulary) :
    Entails resolve D V
      ⟨none, [], [
        .DisjointObjectProperties [.ObjectProperty "http://example.org/hasFather",
          .ObjectProperty "http://example.org/hasMother"],
        .ObjectPropertyAssertion (.ObjectProperty "http://example.org/hasFather")
          (.named "http://example.org/Stewie") (.named "http://example.org/Peter"),
        .ObjectPropertyAssertion (.ObjectProperty "http://example.org/hasMother")
          (.named "http://example.org/Stewie") (.named "http://example.org/Lois")]⟩
      ⟨none, [], [.DifferentIndividuals [.named "http://example.org/Peter",
        .named "http://example.org/Lois"]]⟩ := by
  apply entails_of_sat _ _ _ _ _ rfl rfl
  intro Δ X J hs ax hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Interpretation.Sat, AllIdxNe_pair] at h1 h2 h3 ⊢
  refine ⟨fun he => ?_, fun he => ?_⟩
  · exact h1.1 _ _ ⟨h2, by rw [he]; exact h3⟩
  · exact h1.1 _ _ ⟨h2, by rw [← he]; exact h3⟩

/-- Test `New-Feature-ObjectPropertyChain-001` (positive entailment):
    { SubObjectPropertyOf( ObjectPropertyChain( :hasMother :hasSister ) :hasAunt ),
      ObjectPropertyAssertion( :hasMother :Stewie :Lois ),
      ObjectPropertyAssertion( :hasSister :Lois :Carol ) } entails
    { ObjectPropertyAssertion( :hasAunt :Stewie :Carol ) }. -/
theorem test_ObjectPropertyChain_001 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    Entails resolve D V
      ⟨none, [], [
        .SubObjectPropertyOfChain [.ObjectProperty "http://example.org/hasMother",
          .ObjectProperty "http://example.org/hasSister"] (.ObjectProperty "http://example.org/hasAunt"),
        .ObjectPropertyAssertion (.ObjectProperty "http://example.org/hasMother")
          (.named "http://example.org/Stewie") (.named "http://example.org/Lois"),
        .ObjectPropertyAssertion (.ObjectProperty "http://example.org/hasSister")
          (.named "http://example.org/Lois") (.named "http://example.org/Carol")]⟩
      ⟨none, [], [.ObjectPropertyAssertion (.ObjectProperty "http://example.org/hasAunt")
        (.named "http://example.org/Stewie") (.named "http://example.org/Carol")]⟩ := by
  apply entails_of_sat _ _ _ _ _ rfl rfl
  intro Δ X J hs ax hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact h1 _ _ ⟨_, h2, _, h3, rfl⟩

/-- Test `New-Feature-SelfRestriction-001` (positive entailment):
    { ClassAssertion( ObjectHasSelf( :likes ) :Peter ) } entails
    { ObjectPropertyAssertion( :likes :Peter :Peter ) }. -/
theorem test_SelfRestriction_001 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) :
    Entails resolve D V
      ⟨none, [], [.ClassAssertion (.ObjectHasSelf (.ObjectProperty "http://example.org/likes"))
        (.named "http://example.org/Peter")]⟩
      ⟨none, [], [.ObjectPropertyAssertion (.ObjectProperty "http://example.org/likes")
        (.named "http://example.org/Peter") (.named "http://example.org/Peter")]⟩ := by
  apply entails_of_sat _ _ _ _ _ rfl rfl
  intro Δ X J hs ax hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  have h := hs _ (List.mem_cons_self ..)
  exact h

/-- The literal "123-45-6789" (a plain literal without language tag, i.e. an xsd:string). -/
def ssnLit : Literal := ⟨"123-45-6789", xsdString⟩

/-- Test `New-Feature-Keys-002` (inconsistency): { HasKey( owl:Thing () ( :hasSSN ) ),
    DataPropertyAssertion( :hasSSN :Peter "123-45-6789" ),
    DataPropertyAssertion( :hasSSN :Peter_Griffin "123-45-6789" ),
    DifferentIndividuals( :Peter :Peter_Griffin ) }. The two individuals must be in the
    vocabulary (Section 2.5: the ontology refers only to V), so that they are in NAMED. -/
theorem test_Keys_002 {Val : Type} (resolve : Resolver) (D : DatatypeMap Val) (V : Vocabulary)
    (hP : V.VI (.named "http://example.org/Peter"))
    (hPG : V.VI (.named "http://example.org/Peter_Griffin")) :
    ¬ Consistent resolve D V ⟨none, [], [
      .HasKey (.Class owlThing) [] ["http://example.org/hasSSN"],
      .DataPropertyAssertion "http://example.org/hasSSN" (.named "http://example.org/Peter") ssnLit,
      .DataPropertyAssertion "http://example.org/hasSSN"
        (.named "http://example.org/Peter_Griffin") ssnLit,
      .DifferentIndividuals [.named "http://example.org/Peter",
        .named "http://example.org/Peter_Griffin"]]⟩ := by
  apply inconsistent_of_noSat _ _ _ _ rfl
  intro Δ X J hs
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  simp only [Interpretation.Sat, AllIdxNe_pair] at h4
  exact h4.1 (h1 _ _ [] [J.LT ssnLit] (J.C_thing _) (J.NAMED_mem _ hP) (J.C_thing _)
    (J.NAMED_mem _ hPG) trivial ⟨⟨h2, h3⟩, trivial⟩)

/-- Individual interpretation for Keys-004: :Peter and :Peter_Griffin denote `ea`,
    :StPeter denotes `ec`. -/
def indK4 : Individual → E3
  | .named i => if i = "http://example.org/StPeter" then .ec else .ea
  | .anon _ _ => .eb

/-- Countermodel for Keys-004 over D0 and V0: GriffinFamilyMember = {ea}, hasName relates
    ea and ec to every value, every element is NAMED. -/
def IK4 : Interpretation D0 V0 E3 Empty :=
  mk0 E3 (fun c x => c = "http://example.org/GriffinFamilyMember" ∧ x = .ea)
    (fun _ _ _ => False)
    (fun p x _ => p = "http://example.org/hasName" ∧ (x = .ea ∨ x = .ec))
    indK4 (fun _ => True) (fun _ => trivial)

/-- The premise ontology of Keys-004. -/
def OK4 : Ontology := ⟨none, [], [
  .HasKey (.Class "http://example.org/GriffinFamilyMember") [] ["http://example.org/hasName"],
  .DataPropertyAssertion "http://example.org/hasName" (.named "http://example.org/Peter")
    ⟨"Peter", xsdString⟩,
  .ClassAssertion (.Class "http://example.org/GriffinFamilyMember") (.named "http://example.org/Peter"),
  .DataPropertyAssertion "http://example.org/hasName" (.named "http://example.org/Peter_Griffin")
    ⟨"Peter", xsdString⟩,
  .ClassAssertion (.Class "http://example.org/GriffinFamilyMember")
    (.named "http://example.org/Peter_Griffin"),
  .DataPropertyAssertion "http://example.org/hasName" (.named "http://example.org/StPeter")
    ⟨"Peter", xsdString⟩]⟩

theorem IK4_sat : IK4.SatOntology (fun _ => none) OK4 := by
  intro ax hax
  rw [inAxiomClosure_noImports _ OK4 rfl] at hax
  simp only [OK4, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl
  · intro x y _ _ hx _ hy _ _ _
    simp [Interpretation.CE, IK4, mk0] at hx hy
    rw [hx, hy]
  all_goals simp [Interpretation.Sat, Interpretation.CE, Interpretation.LT, IK4, mk0, indK4]

/-- Test `New-Feature-Keys-004` (negative entailment and consistency): OK4 is consistent and
    does not entail { SameIndividual( :Peter :StPeter ) } (:StPeter is not a
    GriffinFamilyMember, so the key does not apply to it). -/
theorem test_Keys_004 :
    Consistent (fun _ => none) D0 V0 OK4 ∧
    ¬ Entails (fun _ => none) D0 V0 OK4
      ⟨none, [], [.SameIndividual [.named "http://example.org/Peter",
        .named "http://example.org/StPeter"]]⟩ := by
  have hm := isModel_of_satOntology _ IK4 OK4 IK4_sat
  refine ⟨⟨E3, Empty, IK4, hm⟩, fun h => ?_⟩
  have h2 := h E3 Empty IK4 hm
  rw [isModel_noImports _ IK4 _ rfl] at h2
  obtain ⟨f, hf, hs⟩ := h2
  have := hs _ (List.mem_cons_self ..)
  simp only [Interpretation.Sat, AllIdx_pair, Interpretation.withInd] at this
  have he := this.2.1
  rw [hf, hf] at he
  simp [IK4, mk0, indK4] at he

end Owl2Verify.SemWeb.Full.OwlDirectSemantics
