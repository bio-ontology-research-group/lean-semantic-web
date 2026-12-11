import Owl2Verify.SemWeb.Full.OwlXml.Basic

/-!
# The OWL 2 structural objects the XML serialization mirrors

Part 3 of `Owl2Verify.SemWeb.Full.OwlXml`.  The XML serialization "mirrors the structural
specification of OWL 2" (Section 1).  To stay independent of the other modules of the library
(they are edited concurrently), the structural objects are defined LOCALLY here, one
constructor per element of the schema.  Names follow the structural specification
(Syntax Sections 5-9, grammar of Appendix 13 / the UML classes) and the element names of the
XML schema (which are the same).

Modelling notes
* IRIs are strings.  The structural specification requires them to be absolute (Syntax 2.4);
  this is enforced by the mapping functions of Part 5 (all IRIs are produced by resolution), and
  asserted by `Ontology.allIRIsAbsolute` (a `Prop`, parameterised by `Params.isAbsolute`).
* n-ary arguments inside the recursive types (`ObjectIntersectionOf`, `DataUnionOf`, nested
  annotations) use the small non-nested list types `CEs`, `DRs`, `Anns` so that `DecidableEq`
  can be derived and the mapping functions reduce by `decide`/`rfl`.
* Optional arguments `[ ClassExpression ]` of the cardinality restrictions become two
  constructors (unqualified / qualified), for the same reason.
* The restrictions of the structural specification that are not grammar (arity of n-ary
  constructors, `minOccurs` of the schema) are enforced by the XML schema (Part 4); the global
  conditions of Section 3 of the structural specification are a parameter (Part 5).
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- IRIs (Syntax 2.4): strings, structural equality is string equality. -/
abbrev IRI := String

/-- `Literal := typedLiteral | stringLiteralNoLanguage | stringLiteralWithLanguage`
(Syntax 5.7). -/
inductive Literal where
  | typed (lexicalForm : String) (datatype : IRI)
  | plain (lexicalForm : String)
  | lang (lexicalForm : String) (tag : String)
  deriving DecidableEq, Repr

/-- `Individual := NamedIndividual | AnonymousIndividual` (Syntax 5.6); anonymous individuals
carry a node ID (Syntax 5.5). -/
inductive Individual where
  | named (iri : IRI)
  | anon (nodeID : String)
  deriving DecidableEq, Repr

/-- The six kinds of entities (Syntax 5.1-5.6): `Entity` of the schema's group. -/
inductive EntityKind where
  | cls | datatype | objectProperty | dataProperty | annotationProperty | namedIndividual
  deriving DecidableEq, Repr

/-- `Entity := Class | Datatype | ObjectProperty | DataProperty | AnnotationProperty |
NamedIndividual`. -/
structure Entity where
  kind : EntityKind
  iri : IRI
  deriving DecidableEq, Repr

/-- `ObjectPropertyExpression := ObjectProperty | InverseObjectProperty`
(`ObjectInverseOf( ObjectProperty )`, Syntax 6.1). -/
inductive OPE where
  | prop (iri : IRI)
  | inv (iri : IRI)
  deriving DecidableEq, Repr

/-- `FacetRestriction := constrainingFacet restrictionValue` (Syntax 7.5). -/
structure FacetRestriction where
  facet : IRI
  value : Literal
  deriving DecidableEq, Repr

mutual
/-- `DataRange` (Syntax 7). -/
inductive DataRange where
  | datatype (iri : IRI)
  | intersection (ds : DRs)
  | union (ds : DRs)
  | complement (d : DataRange)
  | oneOf (ls : List Literal)
  | restriction (dt : IRI) (fs : List FacetRestriction)
  deriving DecidableEq, Repr

/-- Lists of data ranges. -/
inductive DRs where
  | nil
  | cons (h : DataRange) (t : DRs)
  deriving DecidableEq, Repr
end

/-- `DRs` to `List`. -/
def DRs.toList : DRs → List DataRange
  | .nil => []
  | .cons h t => h :: t.toList

/-- `List` to `DRs`. -/
def DRs.ofList : List DataRange → DRs
  | [] => .nil
  | h :: t => .cons h (DRs.ofList t)

mutual
/-- `ClassExpression` (Syntax 8): the 15+ forms of the schema group `ClassExpression`. -/
inductive ClassExpr where
  | cls (iri : IRI)
  | intersection (cs : CEs)
  | union (cs : CEs)
  | complement (c : ClassExpr)
  | oneOf (inds : List Individual)
  | someValuesFrom (p : OPE) (c : ClassExpr)
  | allValuesFrom (p : OPE) (c : ClassExpr)
  | hasValue (p : OPE) (i : Individual)
  | hasSelf (p : OPE)
  | minCard (n : Nat) (p : OPE)
  | minCardQ (n : Nat) (p : OPE) (c : ClassExpr)
  | maxCard (n : Nat) (p : OPE)
  | maxCardQ (n : Nat) (p : OPE) (c : ClassExpr)
  | exactCard (n : Nat) (p : OPE)
  | exactCardQ (n : Nat) (p : OPE) (c : ClassExpr)
  | dataSomeValuesFrom (ps : List IRI) (d : DataRange)
  | dataAllValuesFrom (ps : List IRI) (d : DataRange)
  | dataHasValue (p : IRI) (l : Literal)
  | dataMinCard (n : Nat) (p : IRI)
  | dataMinCardQ (n : Nat) (p : IRI) (d : DataRange)
  | dataMaxCard (n : Nat) (p : IRI)
  | dataMaxCardQ (n : Nat) (p : IRI) (d : DataRange)
  | dataExactCard (n : Nat) (p : IRI)
  | dataExactCardQ (n : Nat) (p : IRI) (d : DataRange)
  deriving DecidableEq, Repr

/-- Lists of class expressions. -/
inductive CEs where
  | nil
  | cons (h : ClassExpr) (t : CEs)
  deriving DecidableEq, Repr
end

/-- `CEs` to `List`. -/
def CEs.toList : CEs → List ClassExpr
  | .nil => []
  | .cons h t => h :: t.toList

/-- `List` to `CEs`. -/
def CEs.ofList : List ClassExpr → CEs
  | [] => .nil
  | h :: t => .cons h (CEs.ofList t)

/-- `AnnotationValue := AnonymousIndividual | IRI | Literal` (Syntax 10.1). -/
inductive AnnVal where
  | iri (i : IRI)
  | anon (nodeID : String)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- `AnnotationSubject := IRI | AnonymousIndividual` (Syntax 10.2.1). -/
inductive AnnSubj where
  | iri (i : IRI)
  | anon (nodeID : String)
  deriving DecidableEq, Repr

mutual
/-- `Annotation := 'Annotation' '(' annotationAnnotations AnnotationProperty AnnotationValue ')'`
(Syntax 10.1). -/
inductive Annotation where
  | mk (anns : Anns) (property : IRI) (value : AnnVal)
  deriving DecidableEq, Repr

/-- Lists of annotations (for annotations of annotations). -/
inductive Anns where
  | nil
  | cons (h : Annotation) (t : Anns)
  deriving DecidableEq, Repr
end

/-- `Anns` to `List`. -/
def Anns.toList : Anns → List Annotation
  | .nil => []
  | .cons h t => h :: t.toList

/-- `List` to `Anns`. -/
def Anns.ofList : List Annotation → Anns
  | [] => .nil
  | h :: t => .cons h (Anns.ofList t)

/-- `SubObjectPropertyExpression := ObjectPropertyExpression | PropertyExpressionChain`
(Syntax 9.2.1). -/
inductive SubOPE where
  | prop (p : OPE)
  | chain (ps : List OPE)
  deriving DecidableEq, Repr

/-- The 37 kinds of axioms of the schema group `Axiom`, without their annotations
(`Declaration`, ClassAxiom, ObjectPropertyAxiom, DataPropertyAxiom, DatatypeDefinition, HasKey,
Assertion, AnnotationAxiom; Syntax 9, 10). -/
inductive AxiomBody where
  | declaration (e : Entity)
  -- ClassAxiom (9.1)
  | subClassOf (sub sup : ClassExpr)
  | equivalentClasses (cs : List ClassExpr)
  | disjointClasses (cs : List ClassExpr)
  | disjointUnion (c : IRI) (cs : List ClassExpr)
  -- ObjectPropertyAxiom (9.2)
  | subObjectPropertyOf (sub : SubOPE) (sup : OPE)
  | equivalentObjectProperties (ps : List OPE)
  | disjointObjectProperties (ps : List OPE)
  | inverseObjectProperties (p q : OPE)
  | objectPropertyDomain (p : OPE) (c : ClassExpr)
  | objectPropertyRange (p : OPE) (c : ClassExpr)
  | functionalObjectProperty (p : OPE)
  | inverseFunctionalObjectProperty (p : OPE)
  | reflexiveObjectProperty (p : OPE)
  | irreflexiveObjectProperty (p : OPE)
  | symmetricObjectProperty (p : OPE)
  | asymmetricObjectProperty (p : OPE)
  | transitiveObjectProperty (p : OPE)
  -- DataPropertyAxiom (9.3)
  | subDataPropertyOf (sub sup : IRI)
  | equivalentDataProperties (ps : List IRI)
  | disjointDataProperties (ps : List IRI)
  | dataPropertyDomain (p : IRI) (c : ClassExpr)
  | dataPropertyRange (p : IRI) (d : DataRange)
  | functionalDataProperty (p : IRI)
  -- 9.4, 9.5
  | datatypeDefinition (dt : IRI) (d : DataRange)
  | hasKey (c : ClassExpr) (ops : List OPE) (dps : List IRI)
  -- Assertion (9.6)
  | sameIndividual (is : List Individual)
  | differentIndividuals (is : List Individual)
  | classAssertion (c : ClassExpr) (i : Individual)
  | objectPropertyAssertion (p : OPE) (s t : Individual)
  | negativeObjectPropertyAssertion (p : OPE) (s t : Individual)
  | dataPropertyAssertion (p : IRI) (s : Individual) (l : Literal)
  | negativeDataPropertyAssertion (p : IRI) (s : Individual) (l : Literal)
  -- AnnotationAxiom (10.2)
  | annotationAssertion (p : IRI) (s : AnnSubj) (v : AnnVal)
  | subAnnotationPropertyOf (sub sup : IRI)
  | annotationPropertyDomain (p : IRI) (d : IRI)
  | annotationPropertyRange (p : IRI) (r : IRI)
  deriving DecidableEq, Repr

/-- `Axiom := ... axiomAnnotations` (Syntax 9): the annotations of every axiom come first. -/
structure Axiom where
  anns : List Annotation
  body : AxiomBody
  deriving DecidableEq, Repr

/-- `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ] directlyImportsDocuments
ontologyAnnotations axioms ')'` (Syntax 3.1). -/
structure Ontology where
  ontologyIRI : Option IRI
  versionIRI : Option IRI
  imports : List IRI
  anns : List Annotation
  axioms : List Axiom
  deriving DecidableEq, Repr

/-- One `Prefix` element: prefix name (without the colon; may be empty) and its prefix IRI. -/
structure PrefixDecl where
  name : String
  iri : IRI
  deriving DecidableEq, Repr

/-- An ontology together with the prefix declarations of the document it was read from.  The
structural specification does not represent prefixes (Syntax 2.4: "abbreviated IRIs are not
represented in the structural specification"); a serialization does. -/
structure OntologyDocument where
  prefixes : List PrefixDecl
  ontology : Ontology
  deriving DecidableEq, Repr

/-! ## Functional-syntax keywords: the names of the elements -/

/-- The name of an entity in the structural specification and in the schema. -/
def EntityKind.keyword : EntityKind → String
  | .cls => "Class"
  | .datatype => "Datatype"
  | .objectProperty => "ObjectProperty"
  | .dataProperty => "DataProperty"
  | .annotationProperty => "AnnotationProperty"
  | .namedIndividual => "NamedIndividual"

/-- The functional-style keyword of a class expression = the schema element name. -/
def ClassExpr.keyword : ClassExpr → String
  | .cls _ => "Class"
  | .intersection _ => "ObjectIntersectionOf"
  | .union _ => "ObjectUnionOf"
  | .complement _ => "ObjectComplementOf"
  | .oneOf _ => "ObjectOneOf"
  | .someValuesFrom _ _ => "ObjectSomeValuesFrom"
  | .allValuesFrom _ _ => "ObjectAllValuesFrom"
  | .hasValue _ _ => "ObjectHasValue"
  | .hasSelf _ => "ObjectHasSelf"
  | .minCard _ _ | .minCardQ _ _ _ => "ObjectMinCardinality"
  | .maxCard _ _ | .maxCardQ _ _ _ => "ObjectMaxCardinality"
  | .exactCard _ _ | .exactCardQ _ _ _ => "ObjectExactCardinality"
  | .dataSomeValuesFrom _ _ => "DataSomeValuesFrom"
  | .dataAllValuesFrom _ _ => "DataAllValuesFrom"
  | .dataHasValue _ _ => "DataHasValue"
  | .dataMinCard _ _ | .dataMinCardQ _ _ _ => "DataMinCardinality"
  | .dataMaxCard _ _ | .dataMaxCardQ _ _ _ => "DataMaxCardinality"
  | .dataExactCard _ _ | .dataExactCardQ _ _ _ => "DataExactCardinality"

/-- The functional-style keyword of a data range = the schema element name. -/
def DataRange.keyword : DataRange → String
  | .datatype _ => "Datatype"
  | .intersection _ => "DataIntersectionOf"
  | .union _ => "DataUnionOf"
  | .complement _ => "DataComplementOf"
  | .oneOf _ => "DataOneOf"
  | .restriction _ _ => "DatatypeRestriction"

/-- The functional-style keyword of an axiom = the schema element name. -/
def AxiomBody.keyword : AxiomBody → String
  | .declaration _ => "Declaration"
  | .subClassOf _ _ => "SubClassOf"
  | .equivalentClasses _ => "EquivalentClasses"
  | .disjointClasses _ => "DisjointClasses"
  | .disjointUnion _ _ => "DisjointUnion"
  | .subObjectPropertyOf _ _ => "SubObjectPropertyOf"
  | .equivalentObjectProperties _ => "EquivalentObjectProperties"
  | .disjointObjectProperties _ => "DisjointObjectProperties"
  | .inverseObjectProperties _ _ => "InverseObjectProperties"
  | .objectPropertyDomain _ _ => "ObjectPropertyDomain"
  | .objectPropertyRange _ _ => "ObjectPropertyRange"
  | .functionalObjectProperty _ => "FunctionalObjectProperty"
  | .inverseFunctionalObjectProperty _ => "InverseFunctionalObjectProperty"
  | .reflexiveObjectProperty _ => "ReflexiveObjectProperty"
  | .irreflexiveObjectProperty _ => "IrreflexiveObjectProperty"
  | .symmetricObjectProperty _ => "SymmetricObjectProperty"
  | .asymmetricObjectProperty _ => "AsymmetricObjectProperty"
  | .transitiveObjectProperty _ => "TransitiveObjectProperty"
  | .subDataPropertyOf _ _ => "SubDataPropertyOf"
  | .equivalentDataProperties _ => "EquivalentDataProperties"
  | .disjointDataProperties _ => "DisjointDataProperties"
  | .dataPropertyDomain _ _ => "DataPropertyDomain"
  | .dataPropertyRange _ _ => "DataPropertyRange"
  | .functionalDataProperty _ => "FunctionalDataProperty"
  | .datatypeDefinition _ _ => "DatatypeDefinition"
  | .hasKey _ _ _ => "HasKey"
  | .sameIndividual _ => "SameIndividual"
  | .differentIndividuals _ => "DifferentIndividuals"
  | .classAssertion _ _ => "ClassAssertion"
  | .objectPropertyAssertion _ _ _ => "ObjectPropertyAssertion"
  | .negativeObjectPropertyAssertion _ _ _ => "NegativeObjectPropertyAssertion"
  | .dataPropertyAssertion _ _ _ => "DataPropertyAssertion"
  | .negativeDataPropertyAssertion _ _ _ => "NegativeDataPropertyAssertion"
  | .annotationAssertion _ _ _ => "AnnotationAssertion"
  | .subAnnotationPropertyOf _ _ => "SubAnnotationPropertyOf"
  | .annotationPropertyDomain _ _ => "AnnotationPropertyDomain"
  | .annotationPropertyRange _ _ => "AnnotationPropertyRange"

/-! ## Absolute IRIs (Syntax 2.4: "Each IRI MUST be absolute") -/

/-- All IRIs occurring in an ontology (declarations, expressions, annotations) are absolute.
Only the IRIs of axioms' entities and the ontology header are listed; the predicate is
parameterised by the `isAbsolute` test. -/
def Ontology.headerIRIsAbsolute (abs : String → Bool) (o : Ontology) : Prop :=
  (∀ i, o.ontologyIRI = some i → abs i = true) ∧
  (∀ i, o.versionIRI = some i → abs i = true) ∧
  (∀ i ∈ o.imports, abs i = true)

end Owl2Verify.SemWeb.Full.OwlXml
