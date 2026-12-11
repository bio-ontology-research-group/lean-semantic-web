/-!
  Owl2Verify.SemWeb.Full.OwlDirectSemantics.Syntax

  Abstract syntax used by the Lean translation of
  "OWL 2 Web Ontology Language: Direct Semantics (Second Edition)",
  W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-direct-semantics/ .

  The Direct Semantics is defined "directly on the constructs of the structural
  specification of OWL 2" (Section 1). This module defines its OWL 2 abstract syntax
  itself (deliberately independent of any separate formalisation of the Structural
  Specification): exactly the constructs that have a row in Tables 1, 3, 4, 5, 6, 7, 8, 9
  and 10, plus declarations and annotation axioms (which Section 1 says carry no meaning),
  ontologies with imports, and the axiom closure with anonymous individuals standardised
  apart (Section 2.3.7).

  Constructor names keep the functional-style syntax names of the specification.
  IRIs are `String`s (full IRIs; prefixes are only used in comments).
-/

namespace Owl2Verify.SemWeb.Full.OwlDirectSemantics

/-- IRIs of entities (classes, properties, datatypes, facets, named individuals). -/
abbrev IRI := String

/-! ## Built-in IRIs mentioned in Sections 2.1 and 2.2 -/

/-- `owl:Thing` (Section 2.1, V_C "containing at least the classes owl:Thing and owl:Nothing"). -/
def owlThing : IRI := "http://www.w3.org/2002/07/owl#Thing"
/-- `owl:Nothing` (Section 2.1). -/
def owlNothing : IRI := "http://www.w3.org/2002/07/owl#Nothing"
/-- `owl:topObjectProperty` (Section 2.1, V_OP). -/
def owlTopObjectProperty : IRI := "http://www.w3.org/2002/07/owl#topObjectProperty"
/-- `owl:bottomObjectProperty` (Section 2.1, V_OP). -/
def owlBottomObjectProperty : IRI := "http://www.w3.org/2002/07/owl#bottomObjectProperty"
/-- `owl:topDataProperty` (Section 2.1, V_DP). -/
def owlTopDataProperty : IRI := "http://www.w3.org/2002/07/owl#topDataProperty"
/-- `owl:bottomDataProperty` (Section 2.1, V_DP). -/
def owlBottomDataProperty : IRI := "http://www.w3.org/2002/07/owl#bottomDataProperty"
/-- `rdfs:Literal` (Section 2.1, "N_DT ... does not contain the datatype rdfs:Literal"). -/
def rdfsLiteral : IRI := "http://www.w3.org/2000/01/rdf-schema#Literal"

/-! ## Individuals and literals -/

/-- Section 2.1: "V_I is a set of individuals (named and anonymous)"; convention
    "a denotes an individual (named or anonymous)".
    An anonymous individual carries a `scope` (the empty string for anonymous individuals of
    the root ontology) next to its node ID. The scope exists only to standardise anonymous
    individuals apart in the axiom closure (Section 2.3.7); see `Axiom.standardizeApart`. -/
inductive Individual where
  | named (iri : IRI)
  | anon (scope : String) (nodeID : String)
  deriving DecidableEq, Repr

/-- Whether an individual is named (used for `NAMED`, Section 2.2, and for models,
    Section 2.4). -/
def Individual.isNamed : Individual → Bool
  | .named _ => true
  | .anon _ _ => false

/-- Section 2.1: literals "LV^^DT" with lexical form LV and datatype DT
    ("LV is the lexical form of lt and DT is the datatype of lt", Section 2.2).
    Language-tagged literals are, in the structural specification, abbreviations of
    rdf:PlainLiteral literals and are not modelled separately. -/
structure Literal where
  lexicalForm : String
  datatype : IRI
  deriving DecidableEq, Repr

/-! ## Expressions (Tables 1, 3, 4) -/

/-- Section 2.1 conventions "OP denotes an object property; OPE denotes an object property
    expression". Table 1: the only non-atomic expression is `ObjectInverseOf( OP )`. -/
inductive ObjectPropertyExpression where
  | ObjectProperty (op : IRI)
  | ObjectInverseOf (op : IRI)
  deriving DecidableEq, Repr

/-- Section 2.1 conventions "DP denotes a data property; DPE denotes a data property
    expression". OWL 2 has no data property expression other than a data property (the
    document has no table for them). -/
abbrev DataPropertyExpression := IRI

/-- Table 3, "Interpreting Data Ranges": one constructor per row, plus a datatype
    (`DT` used as a data range). `DatatypeRestriction` carries its facet/literal pairs
    `F1 lt1 ... Fn ltn`. -/
inductive DataRange where
  | Datatype (dt : IRI)
  | DataIntersectionOf (drs : List DataRange)
  | DataUnionOf (drs : List DataRange)
  | DataComplementOf (dr : DataRange)
  | DataOneOf (lts : List Literal)
  | DatatypeRestriction (dt : IRI) (restrictions : List (IRI × Literal))
  deriving Repr

/-- Table 4, "Interpreting Class Expressions": one constructor per row. The unqualified and
    qualified cardinality rows are separate rows in Table 4 and are separate constructors
    here; the qualified ones carry the suffix `Q` (e.g. `ObjectMinCardinalityQ n OPE CE` is
    the row `ObjectMinCardinality( n OPE CE )`). `DataSomeValuesFrom` and
    `DataAllValuesFrom` take the list `DPE1 ... DPEn`. -/
inductive ClassExpression where
  | Class (c : IRI)
  | ObjectIntersectionOf (ces : List ClassExpression)
  | ObjectUnionOf (ces : List ClassExpression)
  | ObjectComplementOf (ce : ClassExpression)
  | ObjectOneOf (as : List Individual)
  | ObjectSomeValuesFrom (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectAllValuesFrom (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectHasValue (ope : ObjectPropertyExpression) (a : Individual)
  | ObjectHasSelf (ope : ObjectPropertyExpression)
  | ObjectMinCardinality (n : Nat) (ope : ObjectPropertyExpression)
  | ObjectMaxCardinality (n : Nat) (ope : ObjectPropertyExpression)
  | ObjectExactCardinality (n : Nat) (ope : ObjectPropertyExpression)
  | ObjectMinCardinalityQ (n : Nat) (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectMaxCardinalityQ (n : Nat) (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectExactCardinalityQ (n : Nat) (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | DataSomeValuesFrom (dpes : List DataPropertyExpression) (dr : DataRange)
  | DataAllValuesFrom (dpes : List DataPropertyExpression) (dr : DataRange)
  | DataHasValue (dpe : DataPropertyExpression) (lt : Literal)
  | DataMinCardinality (n : Nat) (dpe : DataPropertyExpression)
  | DataMaxCardinality (n : Nat) (dpe : DataPropertyExpression)
  | DataExactCardinality (n : Nat) (dpe : DataPropertyExpression)
  | DataMinCardinalityQ (n : Nat) (dpe : DataPropertyExpression) (dr : DataRange)
  | DataMaxCardinalityQ (n : Nat) (dpe : DataPropertyExpression) (dr : DataRange)
  | DataExactCardinalityQ (n : Nat) (dpe : DataPropertyExpression) (dr : DataRange)
  deriving Repr

/-! ## Axioms (Tables 5 to 10) -/

/-- Entity kinds for declarations. Section 1: declarations "are used only to disambiguate
    ... in the functional-style syntax; therefore, they are not mentioned explicitly in
    this document". -/
inductive EntityKind where
  | Class | Datatype | ObjectProperty | DataProperty | AnnotationProperty | NamedIndividual
  deriving DecidableEq, Repr

/-- All axiom kinds with a row in Tables 5 to 10, plus `Declaration` and `AnnotationAxiom`
    (Section 1: annotations "have no semantic meaning in OWL 2 and are ignored"; the content
    of annotation axioms is not represented). `SubObjectPropertyOfChain chain OPE` is the row
    `SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE )`. -/
inductive Axiom where
  -- Table 5
  | SubClassOf (sub sup : ClassExpression)
  | EquivalentClasses (ces : List ClassExpression)
  | DisjointClasses (ces : List ClassExpression)
  | DisjointUnion (c : IRI) (ces : List ClassExpression)
  -- Table 6
  | SubObjectPropertyOf (sub sup : ObjectPropertyExpression)
  | SubObjectPropertyOfChain (chain : List ObjectPropertyExpression) (sup : ObjectPropertyExpression)
  | EquivalentObjectProperties (opes : List ObjectPropertyExpression)
  | DisjointObjectProperties (opes : List ObjectPropertyExpression)
  | ObjectPropertyDomain (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectPropertyRange (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | InverseObjectProperties (ope1 ope2 : ObjectPropertyExpression)
  | FunctionalObjectProperty (ope : ObjectPropertyExpression)
  | InverseFunctionalObjectProperty (ope : ObjectPropertyExpression)
  | ReflexiveObjectProperty (ope : ObjectPropertyExpression)
  | IrreflexiveObjectProperty (ope : ObjectPropertyExpression)
  | SymmetricObjectProperty (ope : ObjectPropertyExpression)
  | AsymmetricObjectProperty (ope : ObjectPropertyExpression)
  | TransitiveObjectProperty (ope : ObjectPropertyExpression)
  -- Table 7
  | SubDataPropertyOf (sub sup : DataPropertyExpression)
  | EquivalentDataProperties (dpes : List DataPropertyExpression)
  | DisjointDataProperties (dpes : List DataPropertyExpression)
  | DataPropertyDomain (dpe : DataPropertyExpression) (ce : ClassExpression)
  | DataPropertyRange (dpe : DataPropertyExpression) (dr : DataRange)
  | FunctionalDataProperty (dpe : DataPropertyExpression)
  -- Table 8
  | DatatypeDefinition (dt : IRI) (dr : DataRange)
  -- Table 9
  | HasKey (ce : ClassExpression) (opes : List ObjectPropertyExpression)
      (dpes : List DataPropertyExpression)
  -- Table 10
  | SameIndividual (as : List Individual)
  | DifferentIndividuals (as : List Individual)
  | ClassAssertion (ce : ClassExpression) (a : Individual)
  | ObjectPropertyAssertion (ope : ObjectPropertyExpression) (a1 a2 : Individual)
  | NegativeObjectPropertyAssertion (ope : ObjectPropertyExpression) (a1 a2 : Individual)
  | DataPropertyAssertion (dpe : DataPropertyExpression) (a : Individual) (lt : Literal)
  | NegativeDataPropertyAssertion (dpe : DataPropertyExpression) (a : Individual) (lt : Literal)
  -- No semantics (Section 1)
  | Declaration (kind : EntityKind) (iri : IRI)
  | AnnotationAxiom
  deriving Repr

/-- An OWL 2 ontology: optional ontology IRI, imported ontology IRIs, and axioms
    (ontology annotations are ignored, Section 1). -/
structure Ontology where
  ontologyIRI : Option IRI := none
  imports : List IRI := []
  axioms : List Axiom
  deriving Repr

/-! ## Renaming individuals (needed for standardising anonymous individuals apart) -/

mutual
/-- Apply `f` to every individual occurring in a class expression. -/
def ClassExpression.mapInd (f : Individual → Individual) : ClassExpression → ClassExpression
  | .Class c => .Class c
  | .ObjectIntersectionOf ces => .ObjectIntersectionOf (ClassExpression.mapIndList f ces)
  | .ObjectUnionOf ces => .ObjectUnionOf (ClassExpression.mapIndList f ces)
  | .ObjectComplementOf ce => .ObjectComplementOf (ce.mapInd f)
  | .ObjectOneOf as => .ObjectOneOf (as.map f)
  | .ObjectSomeValuesFrom ope ce => .ObjectSomeValuesFrom ope (ce.mapInd f)
  | .ObjectAllValuesFrom ope ce => .ObjectAllValuesFrom ope (ce.mapInd f)
  | .ObjectHasValue ope a => .ObjectHasValue ope (f a)
  | .ObjectHasSelf ope => .ObjectHasSelf ope
  | .ObjectMinCardinality n ope => .ObjectMinCardinality n ope
  | .ObjectMaxCardinality n ope => .ObjectMaxCardinality n ope
  | .ObjectExactCardinality n ope => .ObjectExactCardinality n ope
  | .ObjectMinCardinalityQ n ope ce => .ObjectMinCardinalityQ n ope (ce.mapInd f)
  | .ObjectMaxCardinalityQ n ope ce => .ObjectMaxCardinalityQ n ope (ce.mapInd f)
  | .ObjectExactCardinalityQ n ope ce => .ObjectExactCardinalityQ n ope (ce.mapInd f)
  | .DataSomeValuesFrom dpes dr => .DataSomeValuesFrom dpes dr
  | .DataAllValuesFrom dpes dr => .DataAllValuesFrom dpes dr
  | .DataHasValue dpe lt => .DataHasValue dpe lt
  | .DataMinCardinality n dpe => .DataMinCardinality n dpe
  | .DataMaxCardinality n dpe => .DataMaxCardinality n dpe
  | .DataExactCardinality n dpe => .DataExactCardinality n dpe
  | .DataMinCardinalityQ n dpe dr => .DataMinCardinalityQ n dpe dr
  | .DataMaxCardinalityQ n dpe dr => .DataMaxCardinalityQ n dpe dr
  | .DataExactCardinalityQ n dpe dr => .DataExactCardinalityQ n dpe dr
/-- `mapInd` on a list of class expressions. -/
def ClassExpression.mapIndList (f : Individual → Individual) :
    List ClassExpression → List ClassExpression
  | [] => []
  | ce :: ces => ce.mapInd f :: ClassExpression.mapIndList f ces
end

/-- Apply `f` to every individual occurring in an axiom. -/
def Axiom.mapInd (f : Individual → Individual) : Axiom → Axiom
  | .SubClassOf a b => .SubClassOf (a.mapInd f) (b.mapInd f)
  | .EquivalentClasses ces => .EquivalentClasses (ces.map (·.mapInd f))
  | .DisjointClasses ces => .DisjointClasses (ces.map (·.mapInd f))
  | .DisjointUnion c ces => .DisjointUnion c (ces.map (·.mapInd f))
  | .SubObjectPropertyOf a b => .SubObjectPropertyOf a b
  | .SubObjectPropertyOfChain ch b => .SubObjectPropertyOfChain ch b
  | .EquivalentObjectProperties l => .EquivalentObjectProperties l
  | .DisjointObjectProperties l => .DisjointObjectProperties l
  | .ObjectPropertyDomain ope ce => .ObjectPropertyDomain ope (ce.mapInd f)
  | .ObjectPropertyRange ope ce => .ObjectPropertyRange ope (ce.mapInd f)
  | .InverseObjectProperties a b => .InverseObjectProperties a b
  | .FunctionalObjectProperty p => .FunctionalObjectProperty p
  | .InverseFunctionalObjectProperty p => .InverseFunctionalObjectProperty p
  | .ReflexiveObjectProperty p => .ReflexiveObjectProperty p
  | .IrreflexiveObjectProperty p => .IrreflexiveObjectProperty p
  | .SymmetricObjectProperty p => .SymmetricObjectProperty p
  | .AsymmetricObjectProperty p => .AsymmetricObjectProperty p
  | .TransitiveObjectProperty p => .TransitiveObjectProperty p
  | .SubDataPropertyOf a b => .SubDataPropertyOf a b
  | .EquivalentDataProperties l => .EquivalentDataProperties l
  | .DisjointDataProperties l => .DisjointDataProperties l
  | .DataPropertyDomain dpe ce => .DataPropertyDomain dpe (ce.mapInd f)
  | .DataPropertyRange dpe dr => .DataPropertyRange dpe dr
  | .FunctionalDataProperty dpe => .FunctionalDataProperty dpe
  | .DatatypeDefinition dt dr => .DatatypeDefinition dt dr
  | .HasKey ce opes dpes => .HasKey (ce.mapInd f) opes dpes
  | .SameIndividual as => .SameIndividual (as.map f)
  | .DifferentIndividuals as => .DifferentIndividuals (as.map f)
  | .ClassAssertion ce a => .ClassAssertion (ce.mapInd f) (f a)
  | .ObjectPropertyAssertion ope a b => .ObjectPropertyAssertion ope (f a) (f b)
  | .NegativeObjectPropertyAssertion ope a b => .NegativeObjectPropertyAssertion ope (f a) (f b)
  | .DataPropertyAssertion dpe a lt => .DataPropertyAssertion dpe (f a) lt
  | .NegativeDataPropertyAssertion dpe a lt => .NegativeDataPropertyAssertion dpe (f a) lt
  | .Declaration k i => .Declaration k i
  | .AnnotationAxiom => .AnnotationAxiom

/-! ## Imports closure and axiom closure (Section 2.3.7)

Section 2.3.7: "An OWL 2 ontology O is satisfied in an interpretation I if all axioms in the
axiom closure of O (with anonymous individuals standardized apart as described in Section
5.6.2 of the OWL 2 Specification [OWL 2 Specification]) are satisfied in I."

The imports closure and axiom closure are defined in the Structural Specification
(Section 3.4); resolving an import IRI to an ontology document is outside both documents and
is a PARAMETER `resolve : IRI → Option Ontology`. Each ontology reached through the import
IRI `iri` is identified by the key `some iri`, the root ontology by `none`. -/

/-- Parameter: resolution of import IRIs to ontologies (document retrieval and parsing). -/
abbrev Resolver := IRI → Option Ontology

/-- Ontologies in the imports closure of `O`, with the key under which they were reached
    (`none` for `O` itself, `some iri` for an ontology reached via `Import( iri )`). -/
inductive Reach (resolve : Resolver) (O : Ontology) : Option IRI → Ontology → Prop where
  | root : Reach resolve O none O
  | step {k : Option IRI} {O1 O2 : Ontology} {iri : IRI} :
      Reach resolve O k O1 → iri ∈ O1.imports → resolve iri = some O2 →
      Reach resolve O (some iri) O2

/-- Standardising anonymous individuals apart: every anonymous individual of an ontology
    reached via the import IRI `iri` is moved into the scope `iri`; the root ontology keeps
    its anonymous individuals. Anonymous individuals with the same node ID in different
    ontologies of the closure thus become different individuals. -/
def standardizeInd : Option IRI → Individual → Individual
  | none, a => a
  | some _, .named i => .named i
  | some iri, .anon _ n => .anon iri n

/-- Standardising one axiom apart (see `standardizeInd`); the root ontology's axioms are
    left unchanged. -/
def Axiom.standardizeApart : Option IRI → Axiom → Axiom
  | none, ax => ax
  | some iri, ax => ax.mapInd (standardizeInd (some iri))

/-- Section 2.3.7 "the axiom closure of O (with anonymous individuals standardized apart)":
    the axioms of all ontologies in the imports closure, standardised apart. -/
def InAxiomClosure (resolve : Resolver) (O : Ontology) (ax : Axiom) : Prop :=
  ∃ k O', Reach resolve O k O' ∧ ∃ ax0 ∈ O'.axioms, ax = ax0.standardizeApart k

/-- Executable imports closure, explored to depth `fuel`. Modelling note: the depth bound
    is a fuel argument; any fuel at least the length of the longest acyclic import path
    reaches every ontology. Soundness: `reachFuel_sound`. -/
def reachFuel (resolve : Resolver) : Nat → Option IRI → Ontology → List (Option IRI × Ontology)
  | 0, k, O => [(k, O)]
  | n + 1, k, O =>
    (k, O) :: (O.imports.filterMap (fun i => (resolve i).map (fun O2 => (i, O2)))).flatMap
      (fun p => reachFuel resolve n (some p.1) p.2)

/-- Executable axiom closure up to import depth `fuel`. -/
def axiomClosureFuel (resolve : Resolver) (fuel : Nat) (O : Ontology) : List Axiom :=
  (reachFuel resolve fuel none O).flatMap (fun p => p.2.axioms.map (·.standardizeApart p.1))

theorem reachFuel_sound (resolve : Resolver) (O : Ontology) :
    ∀ (n : Nat) (k : Option IRI) (O1 : Ontology), Reach resolve O k O1 →
      ∀ p ∈ reachFuel resolve n k O1, Reach resolve O p.1 p.2 := by
  intro n
  induction n with
  | zero =>
    intro k O1 h p hp
    simp [reachFuel] at hp
    subst hp; exact h
  | succ n ih =>
    intro k O1 h p hp
    simp only [reachFuel, List.mem_cons, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at hp
    rcases hp with hp | ⟨q, ⟨i, hi, O2, hr, hq⟩, hp⟩
    · subst hp; exact h
    · subst hq
      exact ih (some i) O2 (Reach.step h hi hr) p hp

/-- Soundness of the executable axiom closure. -/
theorem axiomClosureFuel_sound (resolve : Resolver) (fuel : Nat) (O : Ontology) (ax : Axiom)
    (h : ax ∈ axiomClosureFuel resolve fuel O) : InAxiomClosure resolve O ax := by
  simp only [axiomClosureFuel, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨p, hp, ax0, hax0, rfl⟩
  exact ⟨p.1, p.2, reachFuel_sound resolve O fuel none O Reach.root p hp, ax0, hax0, rfl⟩

/-- For the root ontology, standardising apart is the identity. -/
theorem standardizeApart_none (ax : Axiom) : ax.standardizeApart none = ax := rfl

/-- Structural Specification, Section 5.6.2: "if anonymous individuals with the same node ID
    occur in two different ontologies in the import closure of O, then one of these
    individuals MUST be replaced in the axiom closure of O with a fresh anonymous individual".
    Anonymous individuals as written in an ontology have the empty scope; import IRIs are
    nonempty. Then two anonymous individuals reached under different keys never coincide
    after standardisation, whatever their node IDs. -/
theorem standardizeInd_apart {k1 k2 : Option IRI} (hk : k1 ≠ k2)
    (h1 : ∀ i, k1 = some i → i ≠ "") (h2 : ∀ i, k2 = some i → i ≠ "") (n1 n2 : String) :
    standardizeInd k1 (.anon "" n1) ≠ standardizeInd k2 (.anon "" n2) := by
  match k1, k2 with
  | none, none => exact absurd rfl hk
  | none, some j =>
    intro h
    simp only [standardizeInd, Individual.anon.injEq] at h
    exact h2 j rfl h.1.symm
  | some i, none =>
    intro h
    simp only [standardizeInd, Individual.anon.injEq] at h
    exact h1 i rfl h.1
  | some i, some j =>
    intro h
    simp only [standardizeInd, Individual.anon.injEq] at h
    exact hk (by rw [h.1])

/-! ## Annotations (Section 1)

Section 1: "OWL 2 allows ontologies, anonymous individuals, and axioms to be annotated;
furthermore, annotations themselves can contain additional annotations. All these types of
annotations, however, have no semantic meaning in OWL 2 and are ignored in this document."
The annotation syntax is transcribed from the Structural Specification (Sections 3, 10.1,
10.2); `AnnotatedOntology.strip` forgets it, and satisfaction of an annotated ontology is
satisfaction of its stripped form (`Interpretation.SatAnnotatedOntology`). -/

/-- Structural Specification 10.1: "AnnotationValue := AnonymousIndividual | IRI | Literal". -/
inductive AnnotationValue where
  | anonymousIndividual (a : Individual)
  | iri (i : IRI)
  | literal (lt : Literal)

/-- Structural Specification 10.1: "Annotation := 'Annotation' '(' annotationAnnotations
    AnnotationProperty AnnotationValue ')'", "annotationAnnotations := { Annotation }". -/
inductive Annotation where
  | mk (annotationAnnotations : List Annotation) (property : IRI) (value : AnnotationValue)

/-- Structural Specification 10.2.1: "AnnotationSubject := IRI | AnonymousIndividual". -/
inductive AnnotationSubject where
  | iri (i : IRI)
  | anonymousIndividual (a : Individual)

/-- Structural Specification 10.2: "AnnotationAxiom := AnnotationAssertion |
    SubAnnotationPropertyOf | AnnotationPropertyDomain | AnnotationPropertyRange", each with
    its axiom annotations. -/
inductive AnnotationAxiomContent where
  | AnnotationAssertion (axiomAnnotations : List Annotation) (ap : IRI)
      (subject : AnnotationSubject) (value : AnnotationValue)
  | SubAnnotationPropertyOf (axiomAnnotations : List Annotation) (sub sup : IRI)
  | AnnotationPropertyDomain (axiomAnnotations : List Annotation) (ap : IRI) (domain : IRI)
  | AnnotationPropertyRange (axiomAnnotations : List Annotation) (ap : IRI) (range : IRI)

/-- An axiom as it occurs in an ontology: a logical axiom or declaration with its
    "axiomAnnotations := { Annotation }", or an annotation axiom. -/
inductive AnnotatedAxiom where
  | axiom (axiomAnnotations : List Annotation) (ax : Axiom)
  | annotationAxiom (content : AnnotationAxiomContent)

/-- Structural Specification 3.5 / functional syntax: "Ontology := 'Ontology' '('
    [ ontologyIRI [ versionIRI ] ] directlyImportsDocuments ontologyAnnotations axioms ')'". -/
structure AnnotatedOntology where
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  imports : List IRI := []
  annotations : List Annotation := []
  axioms : List AnnotatedAxiom

/-- Forget axiom annotations; annotation axioms become the meaningless `AnnotationAxiom`. -/
def AnnotatedAxiom.strip : AnnotatedAxiom → Axiom
  | .axiom _ ax => ax
  | .annotationAxiom _ => .AnnotationAxiom

/-- Forget ontology annotations, the version IRI and all axiom annotations ("ignored in this
    document"). -/
def AnnotatedOntology.strip (O : AnnotatedOntology) : Ontology :=
  { ontologyIRI := O.ontologyIRI, imports := O.imports,
    axioms := O.axioms.map AnnotatedAxiom.strip }

/-- Ontology annotations do not change the stripped ontology. -/
theorem AnnotatedOntology.strip_annotations (O : AnnotatedOntology) (anns : List Annotation) :
    ({ O with annotations := anns }).strip = O.strip := rfl

/-- Axiom annotations do not change the stripped axiom. -/
theorem AnnotatedAxiom.strip_axiomAnnotations (anns anns' : List Annotation) (ax : Axiom) :
    (AnnotatedAxiom.axiom anns ax).strip = (AnnotatedAxiom.axiom anns' ax).strip := rfl

/-- The axiom closure of an ontology without imports is its own axiom list. -/
theorem inAxiomClosure_noImports (resolve : Resolver) (O : Ontology) (h : O.imports = [])
    (ax : Axiom) : InAxiomClosure resolve O ax ↔ ax ∈ O.axioms := by
  constructor
  · rintro ⟨k, O', hr, ax0, hax0, rfl⟩
    cases hr with
    | root => exact hax0
    | step hr' hi _ =>
      -- only the root is reachable: its import list is empty
      have hroot : ∀ k O1, Reach resolve O k O1 → k = none ∧ O1 = O := by
        intro k O1 hr1
        induction hr1 with
        | root => exact ⟨rfl, rfl⟩
        | step _ hi1 _ ih => rw [ih.2, h] at hi1; cases hi1
      rw [(hroot _ _ hr').2, h] at hi; cases hi
  · intro hax
    exact ⟨none, O, Reach.root, ax, hax, rfl⟩

end Owl2Verify.SemWeb.Full.OwlDirectSemantics
