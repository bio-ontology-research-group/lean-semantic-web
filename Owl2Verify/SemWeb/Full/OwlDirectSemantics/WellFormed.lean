import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Semantics

/-!
  Owl2Verify.SemWeb.Full.OwlDirectSemantics.WellFormed

  The Direct Semantics is defined "on the constructs of the structural specification of
  OWL 2" (Section 1). The abstract syntax of `Syntax.lean` uses lists for the argument
  sequences of the functional-style grammar; this file transcribes the restrictions that
  the grammar productions and the prose of the Structural Specification (W3C Recommendation
  11 December 2012, Sections 7 to 9) put on those lists:

  * minimum argument counts of the grammar, for instance
    "ObjectIntersectionOf := 'ObjectIntersectionOf' '(' ClassExpression ClassExpression
    { ClassExpression } ')'" (at least two), "ObjectOneOf := 'ObjectOneOf' '(' Individual
    { Individual } ')'" (at least one);
  * arities of data ranges (Section 7: positive arity; 7.1, 7.2: arguments of the same
    arity; 8.4.1, 8.4.2: "a data range DR whose arity MUST be n"; 8.5: "a unary data range
    DR"; 9.3.5 "The arity of DR MUST be one"; 9.4 "the latter MUST be a unary data range");
  * keys: "In each such axiom in an OWL ontology, m or n (or both) MUST be larger than zero"
    (9.5).

  The checks are executable `Bool` functions, so concrete expressions are checked by `rfl`.
  The global restrictions of OWL 2 DL (Structural Specification 11) are not part of
  well-formedness and are not transcribed here.
-/

namespace Owl2Verify.SemWeb.Full.OwlDirectSemantics

/-! ## Arity -/

mutual
/-- Structural Specification 7: "Each data range is associated with a positive arity". -/
theorem DataRange.arity_pos : (dr : DataRange) → 0 < dr.arity
  | .Datatype _ => by simp [DataRange.arity]
  | .DataIntersectionOf drs => by
      simp only [DataRange.arity]; exact DataRange.arityList_pos drs
  | .DataUnionOf drs => by
      simp only [DataRange.arity]; exact DataRange.arityList_pos drs
  | .DataComplementOf dr => by
      simp only [DataRange.arity]; exact DataRange.arity_pos dr
  | .DataOneOf _ => by simp [DataRange.arity]
  | .DatatypeRestriction _ _ => by simp [DataRange.arity]
/-- `arityList` is positive. -/
theorem DataRange.arityList_pos : (drs : List DataRange) → 0 < DataRange.arityList drs
  | [] => by simp [DataRange.arityList]
  | dr :: _ => by simp only [DataRange.arityList]; exact DataRange.arity_pos dr
end

/-- All data ranges of the list have arity `n`. -/
def DataRange.allArity (n : Nat) : List DataRange → Bool
  | [] => true
  | dr :: drs => dr.arity == n && DataRange.allArity n drs

/-! ## Data ranges (Structural Specification 7) -/

mutual
/-- Well-formedness of a data range:
    * "DataIntersectionOf := 'DataIntersectionOf' '(' DataRange DataRange { DataRange } ')'"
      and "All data ranges DR[i] MUST be of the same arity" (7.1);
    * the same for `DataUnionOf` (7.2);
    * "DataOneOf := 'DataOneOf' '(' Literal { Literal } ')'" (7.4);
    * "DatatypeRestriction := 'DatatypeRestriction' '(' Datatype constrainingFacet
      restrictionValue { constrainingFacet restrictionValue } ')'" (7.5). -/
def DataRange.wf : DataRange → Bool
  | .Datatype _ => true
  | .DataIntersectionOf drs =>
      decide (2 ≤ drs.length) && DataRange.wfList drs &&
        DataRange.allArity (DataRange.arityList drs) drs
  | .DataUnionOf drs =>
      decide (2 ≤ drs.length) && DataRange.wfList drs &&
        DataRange.allArity (DataRange.arityList drs) drs
  | .DataComplementOf dr => dr.wf
  | .DataOneOf lts => decide (1 ≤ lts.length)
  | .DatatypeRestriction _ rs => decide (1 ≤ rs.length)
/-- `wf` for every data range of a list. -/
def DataRange.wfList : List DataRange → Bool
  | [] => true
  | dr :: drs => dr.wf && DataRange.wfList drs
end

/-! ## Class expressions (Structural Specification 8) -/

mutual
/-- Well-formedness of a class expression:
    * `ObjectIntersectionOf`, `ObjectUnionOf`: at least two operands (8.1.1, 8.1.2);
    * "ObjectOneOf := 'ObjectOneOf' '(' Individual { Individual }')'" (8.1.4);
    * "DataSomeValuesFrom := 'DataSomeValuesFrom' '(' DataPropertyExpression
      { DataPropertyExpression } DataRange ')'" with "a data range DR whose arity MUST be n"
      (8.4.1), likewise `DataAllValuesFrom` (8.4.2);
    * qualified data cardinalities take "a unary data range DR" (8.5.1 to 8.5.3). -/
def ClassExpression.wf : ClassExpression → Bool
  | .Class _ => true
  | .ObjectIntersectionOf ces => decide (2 ≤ ces.length) && ClassExpression.wfList ces
  | .ObjectUnionOf ces => decide (2 ≤ ces.length) && ClassExpression.wfList ces
  | .ObjectComplementOf ce => ce.wf
  | .ObjectOneOf as => decide (1 ≤ as.length)
  | .ObjectSomeValuesFrom _ ce => ce.wf
  | .ObjectAllValuesFrom _ ce => ce.wf
  | .ObjectHasValue _ _ => true
  | .ObjectHasSelf _ => true
  | .ObjectMinCardinality _ _ => true
  | .ObjectMaxCardinality _ _ => true
  | .ObjectExactCardinality _ _ => true
  | .ObjectMinCardinalityQ _ _ ce => ce.wf
  | .ObjectMaxCardinalityQ _ _ ce => ce.wf
  | .ObjectExactCardinalityQ _ _ ce => ce.wf
  | .DataSomeValuesFrom dpes dr => decide (1 ≤ dpes.length) && dr.wf && dr.arity == dpes.length
  | .DataAllValuesFrom dpes dr => decide (1 ≤ dpes.length) && dr.wf && dr.arity == dpes.length
  | .DataHasValue _ _ => true
  | .DataMinCardinality _ _ => true
  | .DataMaxCardinality _ _ => true
  | .DataExactCardinality _ _ => true
  | .DataMinCardinalityQ _ _ dr => dr.wf && dr.arity == 1
  | .DataMaxCardinalityQ _ _ dr => dr.wf && dr.arity == 1
  | .DataExactCardinalityQ _ _ dr => dr.wf && dr.arity == 1
/-- `wf` for every class expression of a list. -/
def ClassExpression.wfList : List ClassExpression → Bool
  | [] => true
  | ce :: ces => ce.wf && ClassExpression.wfList ces
end

/-! ## Axioms (Structural Specification 9) -/

/-- Well-formedness of an axiom (grammar of Section 9 and the arity and key conditions):
    * "EquivalentClasses := ... ClassExpression ClassExpression { ClassExpression }",
      likewise `DisjointClasses` and "disjointClassExpressions := ClassExpression
      ClassExpression { ClassExpression }" (9.1);
    * "propertyExpressionChain := 'ObjectPropertyChain' '(' ObjectPropertyExpression
      ObjectPropertyExpression { ObjectPropertyExpression } ')'", at least two operands of
      `EquivalentObjectProperties`, `DisjointObjectProperties` (9.2);
    * at least two operands of `EquivalentDataProperties`, `DisjointDataProperties`;
      `DataPropertyRange`: "The arity of DR MUST be one" (9.3);
    * `DatatypeDefinition`: "the latter MUST be a unary data range" (9.4);
    * `HasKey`: "m or n (or both) MUST be larger than zero" (9.5);
    * "SameIndividual := ... Individual Individual { Individual }", likewise
      `DifferentIndividuals` (9.6). -/
def Axiom.wf : Axiom → Bool
  | .SubClassOf a b => a.wf && b.wf
  | .EquivalentClasses ces => decide (2 ≤ ces.length) && ClassExpression.wfList ces
  | .DisjointClasses ces => decide (2 ≤ ces.length) && ClassExpression.wfList ces
  | .DisjointUnion _ ces => decide (2 ≤ ces.length) && ClassExpression.wfList ces
  | .SubObjectPropertyOf _ _ => true
  | .SubObjectPropertyOfChain ch _ => decide (2 ≤ ch.length)
  | .EquivalentObjectProperties l => decide (2 ≤ l.length)
  | .DisjointObjectProperties l => decide (2 ≤ l.length)
  | .ObjectPropertyDomain _ ce => ce.wf
  | .ObjectPropertyRange _ ce => ce.wf
  | .InverseObjectProperties _ _ => true
  | .FunctionalObjectProperty _ => true
  | .InverseFunctionalObjectProperty _ => true
  | .ReflexiveObjectProperty _ => true
  | .IrreflexiveObjectProperty _ => true
  | .SymmetricObjectProperty _ => true
  | .AsymmetricObjectProperty _ => true
  | .TransitiveObjectProperty _ => true
  | .SubDataPropertyOf _ _ => true
  | .EquivalentDataProperties l => decide (2 ≤ l.length)
  | .DisjointDataProperties l => decide (2 ≤ l.length)
  | .DataPropertyDomain _ ce => ce.wf
  | .DataPropertyRange _ dr => dr.wf && dr.arity == 1
  | .FunctionalDataProperty _ => true
  | .DatatypeDefinition _ dr => dr.wf && dr.arity == 1
  | .HasKey ce opes dpes => ce.wf && (decide (1 ≤ opes.length) || decide (1 ≤ dpes.length))
  | .SameIndividual as => decide (2 ≤ as.length)
  | .DifferentIndividuals as => decide (2 ≤ as.length)
  | .ClassAssertion ce _ => ce.wf
  | .ObjectPropertyAssertion _ _ _ => true
  | .NegativeObjectPropertyAssertion _ _ _ => true
  | .DataPropertyAssertion _ _ _ => true
  | .NegativeDataPropertyAssertion _ _ _ => true
  | .Declaration _ _ => true
  | .AnnotationAxiom => true

/-- An ontology is well formed if each of its axioms is. -/
def Ontology.wf (O : Ontology) : Bool := O.axioms.all Axiom.wf

/-! ## Checks (examples of the Structural Specification, Sections 7 to 9) -/

/-- xsd IRIs used in the examples. -/
def xsdNonNegativeInteger : IRI := "http://www.w3.org/2001/XMLSchema#nonNegativeInteger"
def xsdNonPositiveInteger : IRI := "http://www.w3.org/2001/XMLSchema#nonPositiveInteger"
def xsdString : IRI := "http://www.w3.org/2001/XMLSchema#string"
def xsdInteger : IRI := "http://www.w3.org/2001/XMLSchema#integer"

/-- 7.1: `DataIntersectionOf( xsd:nonNegativeInteger xsd:nonPositiveInteger )`. -/
example : (DataRange.DataIntersectionOf
    [.Datatype xsdNonNegativeInteger, .Datatype xsdNonPositiveInteger]).wf = true := rfl

/-- 7.1 grammar: an intersection with one operand is not well formed. -/
example : (DataRange.DataIntersectionOf [.Datatype xsdString]).wf = false := rfl

/-- 7.2: `DataUnionOf( xsd:string xsd:integer )`, arity one. -/
example : (DataRange.DataUnionOf [.Datatype xsdString, .Datatype xsdInteger]).wf = true ∧
    (DataRange.DataUnionOf [.Datatype xsdString, .Datatype xsdInteger]).arity = 1 := ⟨rfl, rfl⟩

/-- 7.4: `DataOneOf( "Peter" "1"^^xsd:integer )`; an empty enumeration is not well formed. -/
example : (DataRange.DataOneOf [⟨"Peter", xsdString⟩, ⟨"1", xsdInteger⟩]).wf = true ∧
    (DataRange.DataOneOf []).wf = false := ⟨rfl, rfl⟩

/-- 7.5: `DatatypeRestriction( xsd:integer xsd:minInclusive "5"^^xsd:integer
    xsd:maxExclusive "10"^^xsd:integer )`; a restriction without facets is not well formed. -/
example : (DataRange.DatatypeRestriction xsdInteger
      [("http://www.w3.org/2001/XMLSchema#minInclusive", ⟨"5", xsdInteger⟩),
       ("http://www.w3.org/2001/XMLSchema#maxExclusive", ⟨"10", xsdInteger⟩)]).wf = true ∧
    (DataRange.DatatypeRestriction xsdInteger []).wf = false := ⟨rfl, rfl⟩

/-- 8.4.1: "a data range DR whose arity MUST be n": with two data properties and a unary
    data range the expression is not well formed; with one it is. -/
example : (ClassExpression.DataSomeValuesFrom ["urn:p"] (.Datatype xsdInteger)).wf = true ∧
    (ClassExpression.DataSomeValuesFrom ["urn:p", "urn:q"] (.Datatype xsdInteger)).wf = false :=
  ⟨rfl, rfl⟩

/-- 9.5: `HasKey( owl:Thing () ( a:hasSSN ) )` is well formed; `HasKey( CE () () )` is not. -/
example : (Axiom.HasKey (.Class owlThing) [] ["urn:hasSSN"]).wf = true ∧
    (Axiom.HasKey (.Class owlThing) [] []).wf = false := ⟨rfl, rfl⟩

/-- 9.1, 9.2, 9.6: one-operand class equivalence, one-element property chains and
    one-individual `SameIndividual` are not well formed. -/
example : (Axiom.EquivalentClasses [.Class "urn:A"]).wf = false ∧
    (Axiom.SubObjectPropertyOfChain [.ObjectProperty "urn:p"] (.ObjectProperty "urn:q")).wf
      = false ∧
    (Axiom.SameIndividual [.named "urn:a"]).wf = false := ⟨rfl, rfl, rfl⟩

/-- 9.4: a datatype definition needs a unary data range. -/
example : (Axiom.DatatypeDefinition "urn:dt"
    (.DataComplementOf (.DataUnionOf [.Datatype xsdString, .Datatype xsdInteger]))).wf = true :=
  rfl

end Owl2Verify.SemWeb.Full.OwlDirectSemantics
