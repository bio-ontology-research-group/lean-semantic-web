/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 5: Theorem PR1 (end of
Section 4.3) stated, with its three side conditions as decidable checks, and the
computational-properties table of Section 5 (Table 10) recorded as stated claims.

Theorem PR1 relates three other specifications: the OWL 2 Direct Semantics (entailment), the OWL 2
Mapping to RDF Graphs (RDF(O)) and the datatype map. They are parameters (`PR1Params`); the
theorem is stated as a `Prop`, not proved (the earlier audit shows it is false as written).
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Engine

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-! ## Entity usage (for the first condition of PR1) -/

/-- The six types of entity of the Structural Specification (5.1-5.6). -/
inductive EntityKind where
  | «class» | datatype | objectProperty | dataProperty | annotationProperty | namedIndividual
deriving DecidableEq, Repr

/-- Usage of an object property expression. -/
def sigOPE : ObjectPropertyExpression → List (EntityKind × IRI)
  | .prop p => [(.objectProperty, p)]
  | .inverseOf p => [(.objectProperty, p)]

/-- Usage of an individual (anonymous individuals are not IRIs). -/
def sigInd : Individual → List (EntityKind × IRI)
  | .named i => [(.namedIndividual, i)]
  | .anon _ => []

mutual
/-- IRIs used in a data range, with their entity type. -/
def sigDR : DataRange → List (EntityKind × IRI)
  | .datatype d => [(.datatype, d)]
  | .dataIntersectionOf rs => sigDRs rs
  | .dataUnionOf rs => sigDRs rs
  | .dataComplementOf r => sigDR r
  | .dataOneOf _ => []
  | .datatypeRestriction d _ => [(.datatype, d)]
/-- List version of `sigDR`. -/
def sigDRs : List DataRange → List (EntityKind × IRI)
  | [] => []
  | r :: rs => sigDR r ++ sigDRs rs
end

/-- Optional data range. -/
def sigDRo : Option DataRange → List (EntityKind × IRI)
  | none => []
  | some r => sigDR r

/-- Data properties. -/
def sigDPs (ps : List DataPropertyExpression) : List (EntityKind × IRI) :=
  ps.map fun p => (.dataProperty, p)

mutual
/-- IRIs used in a class expression, with their entity type. -/
def sigCE : ClassExpression → List (EntityKind × IRI)
  | .class c => [(.class, c)]
  | .objectIntersectionOf cs => sigCEs cs
  | .objectUnionOf cs => sigCEs cs
  | .objectComplementOf c => sigCE c
  | .objectOneOf is => is.flatMap sigInd
  | .objectSomeValuesFrom p c => sigOPE p ++ sigCE c
  | .objectAllValuesFrom p c => sigOPE p ++ sigCE c
  | .objectHasValue p i => sigOPE p ++ sigInd i
  | .objectHasSelf p => sigOPE p
  | .objectMinCardinality _ p c => sigOPE p ++ sigCEo c
  | .objectMaxCardinality _ p c => sigOPE p ++ sigCEo c
  | .objectExactCardinality _ p c => sigOPE p ++ sigCEo c
  | .dataSomeValuesFrom ps r => sigDPs ps ++ sigDR r
  | .dataAllValuesFrom ps r => sigDPs ps ++ sigDR r
  | .dataHasValue p _ => sigDPs [p]
  | .dataMinCardinality _ p r => sigDPs [p] ++ sigDRo r
  | .dataMaxCardinality _ p r => sigDPs [p] ++ sigDRo r
  | .dataExactCardinality _ p r => sigDPs [p] ++ sigDRo r
/-- List version of `sigCE`. -/
def sigCEs : List ClassExpression → List (EntityKind × IRI)
  | [] => []
  | c :: cs => sigCE c ++ sigCEs cs
/-- Optional class expression. -/
def sigCEo : Option ClassExpression → List (EntityKind × IRI)
  | none => []
  | some c => sigCE c
end

/-- Usage of an entity in a declaration. -/
def sigEntity : Entity → List (EntityKind × IRI)
  | .class c => [(.class, c)]
  | .datatype d => [(.datatype, d)]
  | .objectProperty p => [(.objectProperty, p)]
  | .dataProperty p => [(.dataProperty, p)]
  | .annotationProperty p => [(.annotationProperty, p)]
  | .namedIndividual i => [(.namedIndividual, i)]

/-- IRIs used in an axiom, with their entity type. -/
def sigAxiom : Axiom → List (EntityKind × IRI)
  | .declaration e => sigEntity e
  | .subClassOf a b => sigCE a ++ sigCE b
  | .equivalentClasses cs => sigCEs cs
  | .disjointClasses cs => sigCEs cs
  | .disjointUnion c cs => (.class, c) :: sigCEs cs
  | .subObjectPropertyOf (.ope p) q => sigOPE p ++ sigOPE q
  | .subObjectPropertyOf (.chain ps) q => ps.flatMap sigOPE ++ sigOPE q
  | .equivalentObjectProperties ps => ps.flatMap sigOPE
  | .disjointObjectProperties ps => ps.flatMap sigOPE
  | .inverseObjectProperties p q => sigOPE p ++ sigOPE q
  | .objectPropertyDomain p c => sigOPE p ++ sigCE c
  | .objectPropertyRange p c => sigOPE p ++ sigCE c
  | .functionalObjectProperty p => sigOPE p
  | .inverseFunctionalObjectProperty p => sigOPE p
  | .reflexiveObjectProperty p => sigOPE p
  | .irreflexiveObjectProperty p => sigOPE p
  | .symmetricObjectProperty p => sigOPE p
  | .asymmetricObjectProperty p => sigOPE p
  | .transitiveObjectProperty p => sigOPE p
  | .subDataPropertyOf p q => sigDPs [p, q]
  | .equivalentDataProperties ps => sigDPs ps
  | .disjointDataProperties ps => sigDPs ps
  | .dataPropertyDomain p c => sigDPs [p] ++ sigCE c
  | .dataPropertyRange p r => sigDPs [p] ++ sigDR r
  | .functionalDataProperty p => sigDPs [p]
  | .datatypeDefinition d r => (.datatype, d) :: sigDR r
  | .hasKey c ops dps => sigCE c ++ ops.flatMap sigOPE ++ sigDPs dps
  | .sameIndividual is => is.flatMap sigInd
  | .differentIndividuals is => is.flatMap sigInd
  | .classAssertion c i => sigCE c ++ sigInd i
  | .objectPropertyAssertion p s t => sigOPE p ++ sigInd s ++ sigInd t
  | .negativeObjectPropertyAssertion p s t => sigOPE p ++ sigInd s ++ sigInd t
  | .dataPropertyAssertion p s _ => sigDPs [p] ++ sigInd s
  | .negativeDataPropertyAssertion p s _ => sigDPs [p] ++ sigInd s
  | .annotationAssertion ap _ _ => [(.annotationProperty, ap)]
  | .subAnnotationPropertyOf p q => [(.annotationProperty, p), (.annotationProperty, q)]
  | .annotationPropertyDomain p _ => [(.annotationProperty, p)]
  | .annotationPropertyRange p _ => [(.annotationProperty, p)]

/-- All (entity type, IRI) usages in an ontology. -/
def signature (O : Ontology) : List (EntityKind × IRI) := O.axioms.flatMap sigAxiom

/-- PR1, first condition: "neither O1 nor O2 contains a IRI that is used for more than one type
of entity (i.e., no IRIs is used both as, say, a class and an individual)". -/
def noPunning (O : Ontology) : Bool :=
  let s := signature O
  s.all fun a => s.all fun b => a.2 != b.2 || a.1 == b.1

/-- PR1, second condition: "O1 does not contain SubAnnotationPropertyOf,
AnnotationPropertyDomain, and AnnotationPropertyRange axioms". -/
def noAnnotationPropertyAxioms (O : Ontology) : Bool :=
  O.axioms.all fun ax => match ax with
    | .subAnnotationPropertyOf _ _ => false
    | .annotationPropertyDomain _ _ => false
    | .annotationPropertyRange _ _ => false
    | _ => true

/-- PR1, third condition: "each axiom in O2 is an assertion of the form as specified below, for
a, a1, ..., an named individuals: ClassAssertion( C a ) where C is a class,
ObjectPropertyAssertion( OP a1 a2 ) where OP is an object property, DataPropertyAssertion( DP a v )
where DP is a data property, or SameIndividual( a1 ... an )." -/
def pr1Assertion : Axiom → Bool
  | .classAssertion (.class _) (.named _) => true
  | .objectPropertyAssertion (.prop _) (.named _) (.named _) => true
  | .dataPropertyAssertion _ (.named _) _ => true
  | .sameIndividual is => is.all isNamed
  | _ => false

/-- The third condition for a whole ontology. -/
def pr1Assertions (O : Ontology) : Bool := O.axioms.all pr1Assertion

/-- The specifications Theorem PR1 refers to, as parameters: the datatype map, the Section 11
global restrictions, the OWL 2 Mapping to RDF Graphs `RDF(O)` (blank nodes of the output are
Skolem constants), and entailment under the OWL 2 Direct Semantics. -/
structure PR1Params where
  D : DatatypeMap
  S11 : Ontology → Bool
  RDF : Ontology → List Triple
  DirectEntails : Ontology → Ontology → Prop

/-- Theorem PR1 (Section 4.3), as stated: "Let R be the OWL 2 RL/RDF rules as defined above.
Furthermore, let O1 and O2 be OWL 2 RL ontologies satisfying [the three conditions] ... Then, O1
entails O2 under the OWL 2 Direct Semantics if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2))
under the standard first-order semantics." Stated, not proved (see Validation and the earlier
audit's PROF-1 and PROF-2: it is false as written). -/
def TheoremPR1 (P : PR1Params) : Prop :=
  ∀ O1 O2 : Ontology,
    inRL P.S11 O1 = true → inRL P.S11 O2 = true →
    noPunning O1 = true → noPunning O2 = true →
    noAnnotationPropertyAxioms O1 = true →
    pr1Assertions O2 = true →
    (P.DirectEntails O1 O2 ↔ FOEntails P.D rlRules (P.RDF O1) (P.RDF O2))

/-! ## Section 5: Computational Properties (Table 10), stated claims -/

/-- Section 5: the four complexity measures. Recorded as their definitions in words. -/
def complexityMeasures : List (String × String) :=
  [("Data Complexity", "the complexity measured with respect to the total size of the assertions in the ontology"),
   ("Taxonomic Complexity", "the complexity measured with respect to the total size of the axioms (without assertions) in the ontology"),
   ("Query Complexity", "the complexity measured with respect to the total size of the conjunctive query (defined only for conjunctive query answering)"),
   ("Combined Complexity", "the complexity measured with respect to the total size of the axioms and the assertions in the ontology, the conjunctive query (in the case of conjunctive query answering), and the expression(s) being checked (in the case of class expression satisfiability, class expression subsumption, or instance checking)")]

/-- One row of Table 10. -/
structure ComplexityRow where
  language : String
  problems : String
  taxonomic : String
  data : String
  query : String
  combined : String
deriving Repr

/-- Table 10. Complexity of the Profiles, verbatim. These are claims of the document; none is
proved here. -/
def table10 : List ComplexityRow := [
  ⟨"OWL 2 RDF-Based Semantics", "Ontology Consistency, Class Expression Satisfiability, Class Expression Subsumption, Instance Checking, Conjunctive Query Answering",
    "Undecidable", "Undecidable", "Undecidable", "Undecidable"⟩,
  ⟨"OWL 2 Direct Semantics", "Ontology Consistency, Class Expression Satisfiability, Class Expression Subsumption, Instance Checking",
    "N2EXPTIME-complete (NEXPTIME-complete if the property hierarchy can be translated into a polynomially-sized nondeterministic finite automaton)",
    "Decidable, but complexity open (NP-Hard)", "Not Applicable",
    "N2EXPTIME-complete (NEXPTIME-complete if the property hierarchy can be translated into a polynomially-sized nondeterministic finite automaton)"⟩,
  ⟨"OWL 2 Direct Semantics", "Conjunctive Query Answering",
    "Decidability open", "Decidability open", "Decidability open", "Decidability open"⟩,
  ⟨"OWL 2 EL", "Ontology Consistency, Class Expression Satisfiability, Class Expression Subsumption, Instance Checking",
    "PTIME-complete", "PTIME-complete", "Not Applicable", "PTIME-complete"⟩,
  ⟨"OWL 2 EL", "Conjunctive Query Answering",
    "in EXPTIME (PTIME-complete if the property hierarchy can be translated into a polynomially-sized nondeterministic finite automaton)",
    "PTIME-complete", "NP-complete",
    "in EXPTIME (PSPACE-complete if the property hierarchy can be translated into a polynomially-sized nondeterministic finite automaton)"⟩,
  ⟨"OWL 2 QL", "Ontology Consistency, Class Expression Satisfiability, Class Expression Subsumption, Instance Checking",
    "NLogSpace-complete", "In AC0", "Not Applicable", "NLogSpace-complete"⟩,
  ⟨"OWL 2 QL", "Conjunctive Query Answering",
    "NLogSpace-complete", "In AC0", "NP-complete", "NP-complete"⟩,
  ⟨"OWL 2 RL", "Ontology Consistency",
    "PTIME-complete", "PTIME-complete", "Not Applicable", "PTIME-complete"⟩,
  ⟨"OWL 2 RL", "Class Expression Satisfiability, Class Expression Subsumption, Instance Checking",
    "PTIME-complete", "PTIME-complete", "Not Applicable",
    "co-NP-complete (PTIME-complete for atomic class expressions)"⟩,
  ⟨"OWL 2 RL", "Conjunctive Query Answering",
    "PTIME-complete", "PTIME-complete", "NP-complete", "NP-complete"⟩,
  ⟨"OWL 1 DL", "Ontology Consistency, Class Expression Satisfiability, Class Expression Subsumption, Instance Checking",
    "NEXPTIME-complete", "Decidable, but complexity open (NP-Hard)", "Not Applicable",
    "NEXPTIME-complete"⟩,
  ⟨"OWL 1 DL", "Conjunctive Query Answering",
    "Decidability open", "Decidability open", "Decidability open", "Decidability open"⟩]

theorem table10_rows : table10.length = 12 := by decide

end Owl2Verify.SemWeb.Full.OwlProfilesFull
