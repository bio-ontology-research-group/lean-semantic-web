import Owl2Verify.SemWeb.Full.OwlStructuralFull.Restrictions

/-!
# OWL 2 Structural Specification: the UML figures, row by row

Part 9 of `Owl2Verify.SemWeb.Full.OwlStructuralFull` (completion pass, December 2026). §2.1:
"The structural specification of OWL 2 consists of all the figures in this document and the
notion of structural equivalence". Figures 1–23 (saved under `src/fig/`) are transcribed here as
data: every generalisation, every attribute and every association end with its multiplicity and
its `{ ordered, nonunique }` mark ("By default, all associations are sets").

Each association row names the Lean field that represents it. Single-valued ends (`1`) are plain
fields and optional ends (`0..1`) are `Option` fields; this is checked by the types of
`Syntax.lean`. For every multi-valued end the theorems `fig*_rows` check, on a sample object,
that structural equivalence (`*.structEq`) treats it as a set (order and repetitions ignored)
or as a list (`{ ordered, nonunique }`), and that the lower bound (`1..*`, `2..*`) is enforced by
the grammar checks (`*.grammarOK`).
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull.Metamodel

open Owl2Verify.SemWeb.Full.OwlStructuralFull

/-- UML multiplicities used in the figures: `1`, `0..1`, `*`, `1..*`, `2..*`. -/
inductive Mult where
  | one | zeroOrOne | many | oneOrMore | twoOrMore
  deriving DecidableEq, Repr

/-- One association end of a figure. -/
structure Assoc where
  figure : Nat
  source : String
  role : String
  target : String
  mult : Mult
  /-- `{ ordered, nonunique }` -/
  ordered : Bool := false
  /-- derived association (name preceded by `/`) -/
  derived : Bool := false
  /-- the Lean representation -/
  lean : String
  deriving Repr

/-- One generalisation arrow (`sub` is a `sup`). -/
structure Gen where
  figure : Nat
  sub : String
  sup : String
  deriving Repr

/-- One attribute of a UML class. -/
structure Attr where
  figure : Nat
  cls : String
  name : String
  type : String
  lean : String
  deriving Repr

/-- Abstract UML classes (bold italic in the figures). -/
def abstractClasses : List String :=
  ["Axiom", "Entity", "ClassExpression", "DataRange", "Individual", "ObjectPropertyExpression",
   "DataPropertyExpression", "ClassAxiom", "ObjectPropertyAxiom", "DataPropertyAxiom",
   "Assertion", "AnnotationAxiom", "AnnotationSubject", "AnnotationValue"]

/-- Generalisations of Figures 2–23. -/
def generalizations : List Gen :=
  -- Figure 2
  [⟨2, "Class", "Entity"⟩, ⟨2, "Class", "ClassExpression"⟩, ⟨2, "ObjectProperty", "Entity"⟩,
   ⟨2, "DataProperty", "Entity"⟩, ⟨2, "AnnotationProperty", "Entity"⟩,
   ⟨2, "Datatype", "Entity"⟩, ⟨2, "Datatype", "DataRange"⟩,
   ⟨2, "NamedIndividual", "Entity"⟩, ⟨2, "NamedIndividual", "Individual"⟩,
   ⟨2, "AnonymousIndividual", "Individual"⟩,
   -- Figure 3
   ⟨3, "Declaration", "Axiom"⟩,
   -- Figure 4
   ⟨4, "ObjectProperty", "ObjectPropertyExpression"⟩,
   ⟨4, "InverseObjectProperty", "ObjectPropertyExpression"⟩,
   -- Figure 5
   ⟨5, "DataProperty", "DataPropertyExpression"⟩,
   -- Figure 6
   ⟨6, "DataComplementOf", "DataRange"⟩, ⟨6, "DataUnionOf", "DataRange"⟩,
   ⟨6, "DataOneOf", "DataRange"⟩, ⟨6, "Datatype", "DataRange"⟩,
   ⟨6, "DatatypeRestriction", "DataRange"⟩, ⟨6, "DataIntersectionOf", "DataRange"⟩,
   -- Figure 7
   ⟨7, "ObjectUnionOf", "ClassExpression"⟩, ⟨7, "ObjectComplementOf", "ClassExpression"⟩,
   ⟨7, "ObjectOneOf", "ClassExpression"⟩, ⟨7, "ObjectIntersectionOf", "ClassExpression"⟩,
   -- Figure 8
   ⟨8, "ObjectAllValuesFrom", "ClassExpression"⟩, ⟨8, "ObjectHasSelf", "ClassExpression"⟩,
   ⟨8, "ObjectHasValue", "ClassExpression"⟩, ⟨8, "ObjectSomeValuesFrom", "ClassExpression"⟩,
   -- Figure 9
   ⟨9, "ObjectMaxCardinality", "ClassExpression"⟩,
   ⟨9, "ObjectMinCardinality", "ClassExpression"⟩,
   ⟨9, "ObjectExactCardinality", "ClassExpression"⟩,
   -- Figure 10
   ⟨10, "DataSomeValuesFrom", "ClassExpression"⟩, ⟨10, "DataAllValuesFrom", "ClassExpression"⟩,
   ⟨10, "DataHasValue", "ClassExpression"⟩,
   -- Figure 11
   ⟨11, "DataMinCardinality", "ClassExpression"⟩, ⟨11, "DataMaxCardinality", "ClassExpression"⟩,
   ⟨11, "DataExactCardinality", "ClassExpression"⟩,
   -- Figure 12
   ⟨12, "Declaration", "Axiom"⟩, ⟨12, "ClassAxiom", "Axiom"⟩,
   ⟨12, "ObjectPropertyAxiom", "Axiom"⟩, ⟨12, "DataPropertyAxiom", "Axiom"⟩,
   ⟨12, "DatatypeDefinition", "Axiom"⟩, ⟨12, "HasKey", "Axiom"⟩, ⟨12, "Assertion", "Axiom"⟩,
   ⟨12, "AnnotationAxiom", "Axiom"⟩,
   -- Figure 13
   ⟨13, "SubClassOf", "ClassAxiom"⟩, ⟨13, "EquivalentClasses", "ClassAxiom"⟩,
   ⟨13, "DisjointClasses", "ClassAxiom"⟩, ⟨13, "DisjointUnion", "ClassAxiom"⟩,
   -- Figure 14
   ⟨14, "EquivalentObjectProperties", "ObjectPropertyAxiom"⟩,
   ⟨14, "DisjointObjectProperties", "ObjectPropertyAxiom"⟩,
   ⟨14, "SubObjectPropertyOf", "ObjectPropertyAxiom"⟩,
   ⟨14, "ObjectPropertyDomain", "ObjectPropertyAxiom"⟩,
   ⟨14, "ObjectPropertyRange", "ObjectPropertyAxiom"⟩,
   ⟨14, "InverseObjectProperties", "ObjectPropertyAxiom"⟩,
   -- Figure 15
   ⟨15, "FunctionalObjectProperty", "ObjectPropertyAxiom"⟩,
   ⟨15, "InverseFunctionalObjectProperty", "ObjectPropertyAxiom"⟩,
   ⟨15, "ReflexiveObjectProperty", "ObjectPropertyAxiom"⟩,
   ⟨15, "IrreflexiveObjectProperty", "ObjectPropertyAxiom"⟩,
   ⟨15, "SymmetricObjectProperty", "ObjectPropertyAxiom"⟩,
   ⟨15, "AsymmetricObjectProperty", "ObjectPropertyAxiom"⟩,
   ⟨15, "TransitiveObjectProperty", "ObjectPropertyAxiom"⟩,
   -- Figure 16
   ⟨16, "SubDataPropertyOf", "DataPropertyAxiom"⟩,
   ⟨16, "DisjointDataProperties", "DataPropertyAxiom"⟩,
   ⟨16, "EquivalentDataProperties", "DataPropertyAxiom"⟩,
   ⟨16, "FunctionalDataProperty", "DataPropertyAxiom"⟩,
   ⟨16, "DataPropertyDomain", "DataPropertyAxiom"⟩,
   ⟨16, "DataPropertyRange", "DataPropertyAxiom"⟩,
   -- Figure 17
   ⟨17, "DatatypeDefinition", "Axiom"⟩, ⟨17, "Datatype", "DataRange"⟩,
   -- Figure 18
   ⟨18, "HasKey", "Axiom"⟩,
   -- Figure 19
   ⟨19, "Assertion", "Axiom"⟩, ⟨19, "SameIndividual", "Assertion"⟩,
   ⟨19, "DifferentIndividuals", "Assertion"⟩, ⟨19, "ClassAssertion", "Assertion"⟩,
   -- Figure 20
   ⟨20, "ObjectPropertyAssertion", "Assertion"⟩,
   ⟨20, "NegativeObjectPropertyAssertion", "Assertion"⟩,
   -- Figure 21
   ⟨21, "DataPropertyAssertion", "Assertion"⟩,
   ⟨21, "NegativeDataPropertyAssertion", "Assertion"⟩,
   -- Figure 22
   ⟨22, "AnonymousIndividual", "AnnotationValue"⟩, ⟨22, "IRI", "AnnotationValue"⟩,
   ⟨22, "Literal", "AnnotationValue"⟩,
   -- Figure 23
   ⟨23, "AnnotationAssertion", "AnnotationAxiom"⟩,
   ⟨23, "SubAnnotationPropertyOf", "AnnotationAxiom"⟩,
   ⟨23, "AnnotationPropertyDomain", "AnnotationAxiom"⟩,
   ⟨23, "AnnotationPropertyRange", "AnnotationAxiom"⟩,
   ⟨23, "IRI", "AnnotationSubject"⟩, ⟨23, "AnonymousIndividual", "AnnotationSubject"⟩,
   ⟨23, "IRI", "AnnotationValue"⟩, ⟨23, "AnonymousIndividual", "AnnotationValue"⟩,
   ⟨23, "Literal", "AnnotationValue"⟩]

/-- Attributes of Figures 2, 6, 9, 10, 11, 21, 22, 23. -/
def attributes : List Attr :=
  [⟨2, "DataRange", "arity", "UnlimitedNatural", "DataRange.arity"⟩,
   ⟨2, "AnonymousIndividual", "nodeID", "String", "Individual.AnonymousIndividual nodeID"⟩,
   ⟨2, "Literal", "lexicalForm", "String", "Literal.lexicalForm"⟩,
   ⟨6, "Literal", "lexicalForm", "String", "Literal.lexicalForm"⟩,
   ⟨9, "ObjectMinCardinality", "cardinality", "UnlimitedNatural", "n : Nat"⟩,
   ⟨9, "ObjectMaxCardinality", "cardinality", "UnlimitedNatural", "n : Nat"⟩,
   ⟨9, "ObjectExactCardinality", "cardinality", "UnlimitedNatural", "n : Nat"⟩,
   ⟨10, "Literal", "lexicalValue", "String", "Literal.lexicalForm"⟩,
   ⟨11, "DataMinCardinality", "cardinality", "UnlimitedNatural", "n : Nat"⟩,
   ⟨11, "DataMaxCardinality", "cardinality", "UnlimitedNatural", "n : Nat"⟩,
   ⟨11, "DataExactCardinality", "cardinality", "UnlimitedNatural", "n : Nat"⟩,
   ⟨21, "Literal", "lexicalValue", "String", "Literal.lexicalForm"⟩,
   ⟨22, "AnonymousIndividual", "nodeID", "String", "AnnotationValue.anonymous nodeID"⟩,
   ⟨22, "Literal", "lexicalForm", "String", "Literal.lexicalForm"⟩,
   ⟨23, "AnonymousIndividual", "nodeID", "String", "AnnotationSubject.anonymous nodeID"⟩,
   ⟨23, "Literal", "lexicalForm", "String", "Literal.lexicalForm"⟩]

/-- Association ends of Figures 1–23. -/
def associations : List Assoc :=
  -- Figure 1
  [{ figure := 1, source := "Ontology", role := "directlyImportsDocuments", target := "IRI",
     mult := .many, lean := "Ontology.directlyImportsDocuments" },
   { figure := 1, source := "Ontology", role := "directlyImports", target := "Ontology",
     mult := .many, derived := true, lean := "directlyImports" },
   { figure := 1, source := "Ontology", role := "imports", target := "Ontology", mult := .many,
     derived := true, lean := "Imports" },
   { figure := 1, source := "Ontology", role := "ontologyIRI", target := "IRI",
     mult := .zeroOrOne, lean := "Ontology.ontologyIRI" },
   { figure := 1, source := "Ontology", role := "versionIRI", target := "IRI",
     mult := .zeroOrOne, lean := "Ontology.versionIRI" },
   { figure := 1, source := "Ontology", role := "ontologyAnnotations", target := "Annotation",
     mult := .many, lean := "Ontology.ontologyAnnotations" },
   { figure := 1, source := "Ontology", role := "axioms", target := "Axiom", mult := .many,
     lean := "Ontology.axioms" },
   { figure := 1, source := "Axiom", role := "axiomAnnotations", target := "Annotation",
     mult := .many, lean := "first field `anns` of every Axiom constructor" },
   { figure := 1, source := "Annotation", role := "annotationAnnotations",
     target := "Annotation", mult := .many, lean := "Annotation.mk annotationAnnotations" },
   -- Figure 2
   { figure := 2, source := "Entity", role := "entityIRI", target := "IRI", mult := .one,
     lean := "Entity.iri" },
   { figure := 2, source := "Literal", role := "datatype", target := "Datatype", mult := .one,
     lean := "Literal.datatype" },
   -- Figure 3
   { figure := 3, source := "Declaration", role := "entity", target := "Entity", mult := .one,
     lean := "Axiom.Declaration entity" },
   -- Figure 4
   { figure := 4, source := "InverseObjectProperty", role := "objectProperty",
     target := "ObjectProperty", mult := .one, lean := "ObjectPropertyExpression.ObjectInverseOf op" },
   -- Figure 6
   { figure := 6, source := "DataUnionOf", role := "dataRanges", target := "DataRange",
     mult := .twoOrMore, lean := "DataRange.DataUnionOf dataRanges" },
   { figure := 6, source := "DataIntersectionOf", role := "dataRanges", target := "DataRange",
     mult := .twoOrMore, lean := "DataRange.DataIntersectionOf dataRanges" },
   { figure := 6, source := "DataComplementOf", role := "dataRange", target := "DataRange",
     mult := .one, lean := "DataRange.DataComplementOf dataRange" },
   { figure := 6, source := "DataOneOf", role := "literals", target := "Literal",
     mult := .oneOrMore, lean := "DataRange.DataOneOf literals" },
   { figure := 6, source := "DatatypeRestriction", role := "datatype", target := "Datatype",
     mult := .one, lean := "DataRange.DatatypeRestriction dt" },
   { figure := 6, source := "DatatypeRestriction", role := "restrictions",
     target := "FacetRestriction", mult := .oneOrMore,
     lean := "DataRange.DatatypeRestriction restrictions" },
   { figure := 6, source := "FacetRestriction", role := "constrainingFacet", target := "IRI",
     mult := .one, lean := "first component of a restriction pair" },
   { figure := 6, source := "FacetRestriction", role := "restrictionValue", target := "Literal",
     mult := .one, lean := "second component of a restriction pair" },
   -- Figure 7
   { figure := 7, source := "ObjectUnionOf", role := "classExpressions",
     target := "ClassExpression", mult := .twoOrMore,
     lean := "ClassExpression.ObjectUnionOf classExpressions" },
   { figure := 7, source := "ObjectIntersectionOf", role := "classExpressions",
     target := "ClassExpression", mult := .twoOrMore,
     lean := "ClassExpression.ObjectIntersectionOf classExpressions" },
   { figure := 7, source := "ObjectComplementOf", role := "classExpression",
     target := "ClassExpression", mult := .one,
     lean := "ClassExpression.ObjectComplementOf classExpression" },
   { figure := 7, source := "ObjectOneOf", role := "individuals", target := "Individual",
     mult := .oneOrMore, lean := "ClassExpression.ObjectOneOf individuals" },
   -- Figure 8
   { figure := 8, source := "ObjectSomeValuesFrom", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 8, source := "ObjectSomeValuesFrom", role := "classExpression",
     target := "ClassExpression", mult := .one, lean := "ce" },
   { figure := 8, source := "ObjectAllValuesFrom", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 8, source := "ObjectAllValuesFrom", role := "classExpression",
     target := "ClassExpression", mult := .one, lean := "ce" },
   { figure := 8, source := "ObjectHasValue", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 8, source := "ObjectHasValue", role := "individual", target := "Individual",
     mult := .one, lean := "individual" },
   { figure := 8, source := "ObjectHasSelf", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   -- Figure 9
   { figure := 9, source := "ObjectMinCardinality", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 9, source := "ObjectMinCardinality", role := "classExpression",
     target := "ClassExpression", mult := .zeroOrOne, lean := "ce : Option ClassExpression" },
   { figure := 9, source := "ObjectMaxCardinality", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 9, source := "ObjectMaxCardinality", role := "classExpression",
     target := "ClassExpression", mult := .zeroOrOne, lean := "ce : Option ClassExpression" },
   { figure := 9, source := "ObjectExactCardinality", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 9, source := "ObjectExactCardinality", role := "classExpression",
     target := "ClassExpression", mult := .zeroOrOne, lean := "ce : Option ClassExpression" },
   -- Figure 10
   { figure := 10, source := "DataSomeValuesFrom", role := "dataPropertyExpressions",
     target := "DataPropertyExpression", mult := .oneOrMore, ordered := true,
     lean := "ClassExpression.DataSomeValuesFrom dpes" },
   { figure := 10, source := "DataSomeValuesFrom", role := "dataRange", target := "DataRange",
     mult := .one, lean := "dr" },
   { figure := 10, source := "DataAllValuesFrom", role := "dataPropertyExpressions",
     target := "DataPropertyExpression", mult := .oneOrMore, ordered := true,
     lean := "ClassExpression.DataAllValuesFrom dpes" },
   { figure := 10, source := "DataAllValuesFrom", role := "dataRange", target := "DataRange",
     mult := .one, lean := "dr" },
   { figure := 10, source := "DataHasValue", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 10, source := "DataHasValue", role := "literal", target := "Literal",
     mult := .one, lean := "lt" },
   -- Figure 11
   { figure := 11, source := "DataMinCardinality", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 11, source := "DataMinCardinality", role := "dataRange", target := "DataRange",
     mult := .zeroOrOne, lean := "dr : Option DataRange" },
   { figure := 11, source := "DataMaxCardinality", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 11, source := "DataMaxCardinality", role := "dataRange", target := "DataRange",
     mult := .zeroOrOne, lean := "dr : Option DataRange" },
   { figure := 11, source := "DataExactCardinality", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 11, source := "DataExactCardinality", role := "dataRange", target := "DataRange",
     mult := .zeroOrOne, lean := "dr : Option DataRange" },
   -- Figure 13
   { figure := 13, source := "SubClassOf", role := "subClassExpression",
     target := "ClassExpression", mult := .one, lean := "sub" },
   { figure := 13, source := "SubClassOf", role := "superClassExpression",
     target := "ClassExpression", mult := .one, lean := "sup" },
   { figure := 13, source := "EquivalentClasses", role := "classExpressions",
     target := "ClassExpression", mult := .twoOrMore, lean := "Axiom.EquivalentClasses ces" },
   { figure := 13, source := "DisjointClasses", role := "classExpressions",
     target := "ClassExpression", mult := .twoOrMore, lean := "Axiom.DisjointClasses ces" },
   { figure := 13, source := "DisjointUnion", role := "disjointClassExpressions",
     target := "ClassExpression", mult := .twoOrMore, lean := "Axiom.DisjointUnion ces" },
   { figure := 13, source := "DisjointUnion", role := "class", target := "Class", mult := .one,
     lean := "Axiom.DisjointUnion c" },
   -- Figure 14
   { figure := 14, source := "EquivalentObjectProperties", role := "objectPropertyExpressions",
     target := "ObjectPropertyExpression", mult := .twoOrMore,
     lean := "Axiom.EquivalentObjectProperties opes" },
   { figure := 14, source := "DisjointObjectProperties", role := "objectPropertyExpressions",
     target := "ObjectPropertyExpression", mult := .twoOrMore,
     lean := "Axiom.DisjointObjectProperties opes" },
   { figure := 14, source := "SubObjectPropertyOf", role := "subObjectPropertyExpressions",
     target := "ObjectPropertyExpression", mult := .oneOrMore, ordered := true,
     lean := "SubObjectPropertyExpression (ope = one element, ObjectPropertyChain = two or more)" },
   { figure := 14, source := "SubObjectPropertyOf", role := "superObjectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "sup" },
   { figure := 14, source := "ObjectPropertyDomain", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 14, source := "ObjectPropertyDomain", role := "domain",
     target := "ClassExpression", mult := .one, lean := "ce" },
   { figure := 14, source := "ObjectPropertyRange", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 14, source := "ObjectPropertyRange", role := "range",
     target := "ClassExpression", mult := .one, lean := "ce" },
   { figure := 14, source := "InverseObjectProperties", role := "objectPropertyExpression1",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope1" },
   { figure := 14, source := "InverseObjectProperties", role := "objectPropertyExpression2",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope2" },
   -- Figure 15 (one row per characteristic)
   { figure := 15, source := "FunctionalObjectProperty", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 15, source := "InverseFunctionalObjectProperty",
     role := "objectPropertyExpression", target := "ObjectPropertyExpression", mult := .one,
     lean := "ope" },
   { figure := 15, source := "ReflexiveObjectProperty", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 15, source := "IrreflexiveObjectProperty", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 15, source := "SymmetricObjectProperty", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 15, source := "AsymmetricObjectProperty", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 15, source := "TransitiveObjectProperty", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   -- Figure 16
   { figure := 16, source := "SubDataPropertyOf", role := "subDataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "sub" },
   { figure := 16, source := "SubDataPropertyOf", role := "superDataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "sup" },
   { figure := 16, source := "DisjointDataProperties", role := "dataPropertyExpressions",
     target := "DataPropertyExpression", mult := .twoOrMore,
     lean := "Axiom.DisjointDataProperties dpes" },
   { figure := 16, source := "EquivalentDataProperties", role := "dataPropertyExpressions",
     target := "DataPropertyExpression", mult := .twoOrMore,
     lean := "Axiom.EquivalentDataProperties dpes" },
   { figure := 16, source := "FunctionalDataProperty", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 16, source := "DataPropertyDomain", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 16, source := "DataPropertyDomain", role := "domain",
     target := "ClassExpression", mult := .one, lean := "ce" },
   { figure := 16, source := "DataPropertyRange", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 16, source := "DataPropertyRange", role := "range", target := "DataRange",
     mult := .one, lean := "dr" },
   -- Figure 17
   { figure := 17, source := "DatatypeDefinition", role := "datatype", target := "Datatype",
     mult := .one, lean := "dt" },
   { figure := 17, source := "DatatypeDefinition", role := "dataRange", target := "DataRange",
     mult := .one, lean := "dr" },
   -- Figure 18
   { figure := 18, source := "HasKey", role := "objectPropertyExpressions",
     target := "ObjectPropertyExpression", mult := .many, lean := "Axiom.HasKey opes" },
   { figure := 18, source := "HasKey", role := "dataPropertyExpressions",
     target := "DataPropertyExpression", mult := .many, lean := "Axiom.HasKey dpes" },
   { figure := 18, source := "HasKey", role := "classExpression", target := "ClassExpression",
     mult := .one, lean := "Axiom.HasKey ce" },
   -- Figure 19
   { figure := 19, source := "SameIndividual", role := "individuals", target := "Individual",
     mult := .twoOrMore, lean := "Axiom.SameIndividual inds" },
   { figure := 19, source := "DifferentIndividuals", role := "individuals",
     target := "Individual", mult := .twoOrMore, lean := "Axiom.DifferentIndividuals inds" },
   { figure := 19, source := "ClassAssertion", role := "classExpression",
     target := "ClassExpression", mult := .one, lean := "ce" },
   { figure := 19, source := "ClassAssertion", role := "individual", target := "Individual",
     mult := .one, lean := "a" },
   -- Figure 20
   { figure := 20, source := "ObjectPropertyAssertion", role := "objectPropertyExpression",
     target := "ObjectPropertyExpression", mult := .one, lean := "ope" },
   { figure := 20, source := "ObjectPropertyAssertion", role := "sourceIndividual",
     target := "Individual", mult := .one, lean := "source" },
   { figure := 20, source := "ObjectPropertyAssertion", role := "targetIndividual",
     target := "Individual", mult := .one, lean := "target" },
   { figure := 20, source := "NegativeObjectPropertyAssertion",
     role := "objectPropertyExpression", target := "ObjectPropertyExpression", mult := .one,
     lean := "ope" },
   { figure := 20, source := "NegativeObjectPropertyAssertion", role := "sourceIndividual",
     target := "Individual", mult := .one, lean := "source" },
   { figure := 20, source := "NegativeObjectPropertyAssertion", role := "targetIndividual",
     target := "Individual", mult := .one, lean := "target" },
   -- Figure 21
   { figure := 21, source := "DataPropertyAssertion", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 21, source := "DataPropertyAssertion", role := "sourceIndividual",
     target := "Individual", mult := .one, lean := "source" },
   { figure := 21, source := "DataPropertyAssertion", role := "targetValue",
     target := "Literal", mult := .one, lean := "target" },
   { figure := 21, source := "NegativeDataPropertyAssertion", role := "dataPropertyExpression",
     target := "DataPropertyExpression", mult := .one, lean := "dpe" },
   { figure := 21, source := "NegativeDataPropertyAssertion", role := "sourceIndividual",
     target := "Individual", mult := .one, lean := "source" },
   { figure := 21, source := "NegativeDataPropertyAssertion", role := "targetValue",
     target := "Literal", mult := .one, lean := "target" },
   -- Figure 22
   { figure := 22, source := "Annotation", role := "annotationProperty",
     target := "AnnotationProperty", mult := .one, lean := "Annotation.mk property" },
   { figure := 22, source := "Annotation", role := "annotationValue",
     target := "AnnotationValue", mult := .one, lean := "Annotation.mk value" },
   { figure := 22, source := "Annotation", role := "annotationAnnotations",
     target := "Annotation", mult := .many, lean := "Annotation.mk annotationAnnotations" },
   -- Figure 23
   { figure := 23, source := "SubAnnotationPropertyOf", role := "subAnnotationProperty",
     target := "AnnotationProperty", mult := .one, lean := "sub" },
   { figure := 23, source := "SubAnnotationPropertyOf", role := "superAnnotationProperty",
     target := "AnnotationProperty", mult := .one, lean := "sup" },
   { figure := 23, source := "AnnotationPropertyDomain", role := "annotationProperty",
     target := "AnnotationProperty", mult := .one, lean := "ap" },
   { figure := 23, source := "AnnotationPropertyDomain", role := "domain", target := "IRI",
     mult := .one, lean := "u" },
   { figure := 23, source := "AnnotationPropertyRange", role := "annotationProperty",
     target := "AnnotationProperty", mult := .one, lean := "ap" },
   { figure := 23, source := "AnnotationPropertyRange", role := "range", target := "IRI",
     mult := .one, lean := "u" },
   { figure := 23, source := "AnnotationAssertion", role := "annotationProperty",
     target := "AnnotationProperty", mult := .one, lean := "ap" },
   { figure := 23, source := "AnnotationAssertion", role := "annotationSubject",
     target := "AnnotationSubject", mult := .one, lean := "subject" },
   { figure := 23, source := "AnnotationAssertion", role := "annotationValue",
     target := "AnnotationValue", mult := .one, lean := "value" }]

/-- Table sizes (for the coverage file). -/
example : associations.length = 115 ∧ generalizations.length = 91 ∧ attributes.length = 16 ∧
    abstractClasses.length = 14 := by decide

/-- The multi-valued association ends. -/
def multiValued : List Assoc :=
  associations.filter (fun a => a.mult == .many || a.mult == .oneOrMore || a.mult == .twoOrMore)

/-- The ordered ones: exactly the two dataPropertyExpressions ends of Figure 10 and the
subObjectPropertyExpressions end of Figure 14. -/
example : (multiValued.filter (·.ordered)).map (fun a => (a.figure, a.source)) =
    [(10, "DataSomeValuesFrom"), (10, "DataAllValuesFrom"), (14, "SubObjectPropertyOf")] := by
  decide

/-! ## Row checks for the multi-valued association ends

Sample atoms; `x`, `y` distinct members of each association. -/

private def i (s : String) : IRI := ⟨"http://a/" ++ s⟩
private def cA : ClassExpression := .Class (i "A")
private def cB : ClassExpression := .Class (i "B")
private def dA : DataRange := .Datatype (i "A")
private def dB : DataRange := .Datatype (i "B")
private def lA : Literal := ⟨"a", i "dt"⟩
private def lB : Literal := ⟨"b", i "dt"⟩
private def iA : Individual := .NamedIndividual (i "a")
private def iB : Individual := .NamedIndividual (i "b")
private def pA : ObjectPropertyExpression := .ObjectProperty (i "p")
private def pB : ObjectPropertyExpression := .ObjectProperty (i "q")
private def anA : Annotation := .mk [] (i "ap") (.literal lA)
private def anB : Annotation := .mk [] (i "ap") (.literal lB)
private def ax1 : Axiom := .SubClassOf [] cA cB
private def ax2 : Axiom := .SubClassOf [] cB cA

/-- Figure 1 (and Figure 22): `directlyImportsDocuments`, `ontologyAnnotations`, `axioms`,
`axiomAnnotations`, `annotationAnnotations` are sets. -/
theorem fig1_rows :
    Ontology.structEq ⟨none, none, [i "o1", i "o2"], [anA, anB], [ax1, ax2]⟩
      ⟨none, none, [i "o2", i "o1", i "o1"], [anB, anA, anA], [ax2, ax1, ax2]⟩ = true ∧
    Ontology.structEq ⟨none, none, [i "o1"], [], []⟩ ⟨none, none, [i "o2"], [], []⟩ = false ∧
    Axiom.structEq (.SubClassOf [anA, anB] cA cB) (.SubClassOf [anB, anA, anB] cA cB) = true ∧
    Annotation.structEq (.mk [anA, anB] (i "ap") (.literal lA))
      (.mk [anB, anA, anA] (i "ap") (.literal lA)) = true := by decide

/-- Figure 6: `dataRanges` of DataUnionOf / DataIntersectionOf are sets with at least two
members, `literals` of DataOneOf and `restrictions` of DatatypeRestriction are sets with at
least one member. -/
theorem fig6_rows :
    (DataRange.DataUnionOf [dA, dB]).structEq (.DataUnionOf [dB, dA, dA]) = true ∧
    (DataRange.DataIntersectionOf [dA, dB]).structEq (.DataIntersectionOf [dB, dA, dB]) = true ∧
    (DataRange.DataOneOf [lA, lB]).structEq (.DataOneOf [lB, lA, lA]) = true ∧
    (DataRange.DatatypeRestriction (i "dt") [(i "f", lA), (i "g", lB)]).structEq
      (.DatatypeRestriction (i "dt") [(i "g", lB), (i "f", lA)]) = true ∧
    (DataRange.DataUnionOf [dA]).grammarOK = false ∧
    (DataRange.DataIntersectionOf [dA]).grammarOK = false ∧
    (DataRange.DataOneOf []).grammarOK = false ∧
    (DataRange.DatatypeRestriction (i "dt") []).grammarOK = false := by decide

/-- Figure 7: `classExpressions` (two or more) and `individuals` (one or more) are sets. -/
theorem fig7_rows :
    (ClassExpression.ObjectUnionOf [cA, cB]).structEq (.ObjectUnionOf [cB, cA, cA]) = true ∧
    (ClassExpression.ObjectIntersectionOf [cA, cB]).structEq
      (.ObjectIntersectionOf [cB, cA, cB]) = true ∧
    (ClassExpression.ObjectOneOf [iA, iB]).structEq (.ObjectOneOf [iB, iA, iA]) = true ∧
    (ClassExpression.ObjectUnionOf [cA]).grammarOK = false ∧
    (ClassExpression.ObjectIntersectionOf [cA]).grammarOK = false ∧
    (ClassExpression.ObjectOneOf []).grammarOK = false := by decide

/-- Figure 10: `dataPropertyExpressions` are `{ ordered, nonunique }` lists with at least one
member: order and repetitions matter. -/
theorem fig10_rows :
    (ClassExpression.DataSomeValuesFrom [i "p", i "q"] dA).structEq
      (.DataSomeValuesFrom [i "q", i "p"] dA) = false ∧
    (ClassExpression.DataAllValuesFrom [i "p", i "q"] dA).structEq
      (.DataAllValuesFrom [i "q", i "p"] dA) = false ∧
    (ClassExpression.DataSomeValuesFrom [i "p", i "p"] dA).structEq
      (.DataSomeValuesFrom [i "p"] dA) = false ∧
    (ClassExpression.DataSomeValuesFrom [i "p", i "q"] dA).structEq
      (.DataSomeValuesFrom [i "p", i "q"] dA) = true ∧
    (ClassExpression.DataSomeValuesFrom [] dA).grammarOK = false ∧
    (ClassExpression.DataAllValuesFrom [] dA).grammarOK = false := by decide

/-- Figure 13: `classExpressions` of EquivalentClasses / DisjointClasses and
`disjointClassExpressions` of DisjointUnion are sets with at least two members. -/
theorem fig13_rows :
    Axiom.structEq (.EquivalentClasses [] [cA, cB]) (.EquivalentClasses [] [cB, cA, cA]) = true ∧
    Axiom.structEq (.DisjointClasses [] [cA, cB]) (.DisjointClasses [] [cB, cA, cB]) = true ∧
    Axiom.structEq (.DisjointUnion [] (i "C") [cA, cB])
      (.DisjointUnion [] (i "C") [cB, cA, cA]) = true ∧
    (Axiom.EquivalentClasses [] [cA]).grammarOK = false ∧
    (Axiom.DisjointClasses [] [cA]).grammarOK = false ∧
    (Axiom.DisjointUnion [] (i "C") [cA]).grammarOK = false := by decide

/-- Figure 14: `objectPropertyExpressions` of EquivalentObjectProperties /
DisjointObjectProperties are sets (two or more); `subObjectPropertyExpressions` of
SubObjectPropertyOf is an ordered list (a chain when it has two or more members). -/
theorem fig14_rows :
    Axiom.structEq (.EquivalentObjectProperties [] [pA, pB])
      (.EquivalentObjectProperties [] [pB, pA, pA]) = true ∧
    Axiom.structEq (.DisjointObjectProperties [] [pA, pB])
      (.DisjointObjectProperties [] [pB, pA, pB]) = true ∧
    Axiom.structEq (.SubObjectPropertyOf [] (.ObjectPropertyChain [pA, pB]) pA)
      (.SubObjectPropertyOf [] (.ObjectPropertyChain [pB, pA]) pA) = false ∧
    Axiom.structEq (.SubObjectPropertyOf [] (.ObjectPropertyChain [pA, pA]) pA)
      (.SubObjectPropertyOf [] (.ObjectPropertyChain [pA]) pA) = false ∧
    (Axiom.EquivalentObjectProperties [] [pA]).grammarOK = false ∧
    (Axiom.DisjointObjectProperties [] [pA]).grammarOK = false ∧
    (Axiom.SubObjectPropertyOf [] (.ObjectPropertyChain [pA]) pB).grammarOK = false := by decide

/-- Figure 16: `dataPropertyExpressions` of EquivalentDataProperties / DisjointDataProperties
are sets with at least two members. -/
theorem fig16_rows :
    Axiom.structEq (.EquivalentDataProperties [] [i "p", i "q"])
      (.EquivalentDataProperties [] [i "q", i "p", i "p"]) = true ∧
    Axiom.structEq (.DisjointDataProperties [] [i "p", i "q"])
      (.DisjointDataProperties [] [i "q", i "p", i "q"]) = true ∧
    (Axiom.EquivalentDataProperties [] [i "p"]).grammarOK = false ∧
    (Axiom.DisjointDataProperties [] [i "p"]).grammarOK = false := by decide

/-- Figure 18: both property ends of HasKey are sets with multiplicity `*` (the grammar allows
zero; §9.5's "m or n (or both) MUST be larger than zero" is `Axiom.hasKeyOK`). -/
theorem fig18_rows :
    Axiom.structEq (.HasKey [] cA [pA, pB] [i "p", i "q"])
      (.HasKey [] cA [pB, pA, pA] [i "q", i "p", i "q"]) = true ∧
    (Axiom.HasKey [] cA [] []).grammarOK = true := by decide

/-- Figure 19: `individuals` of SameIndividual / DifferentIndividuals are sets with at least two
members. -/
theorem fig19_rows :
    Axiom.structEq (.SameIndividual [] [iA, iB]) (.SameIndividual [] [iB, iA, iA]) = true ∧
    Axiom.structEq (.DifferentIndividuals [] [iA, iB])
      (.DifferentIndividuals [] [iB, iA, iB]) = true ∧
    (Axiom.SameIndividual [] [iA]).grammarOK = false ∧
    (Axiom.DifferentIndividuals [] [iA]).grammarOK = false := by decide

/-- Single-valued ends: one representative check per kind of position (the value matters). -/
theorem single_valued_rows :
    Axiom.structEq (.SubClassOf [] cA cB) (.SubClassOf [] cB cA) = false ∧
    Axiom.structEq (.InverseObjectProperties [] pA pB) (.InverseObjectProperties [] pB pA) = false ∧
    (ClassExpression.ObjectMinCardinality 1 pA none).structEq
      (.ObjectMinCardinality 1 pA (some (.Class owlThing))) = false ∧
    (ClassExpression.DataMinCardinality 1 (i "p") none).structEq
      (.DataMinCardinality 1 (i "p") (some (.Datatype rdfsLiteral))) = false := by decide

end Owl2Verify.SemWeb.Full.OwlStructuralFull.Metamodel
