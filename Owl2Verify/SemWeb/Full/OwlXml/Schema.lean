import Owl2Verify.SemWeb.Full.OwlXml.Basic

/-!
# OWL 2 XML Serialization, Section 3.4: the XML Schema as data

Part 2 of `Owl2Verify.SemWeb.Full.OwlXml`.  The normative schema (Section 3.4, identical to
`https://www.w3.org/2009/09/owl2-xml.xsd` except for two types, see `Schema.fileVariant`) is
transcribed MECHANICALLY into Lean data: one `CType` per `xsd:complexType` (87), one Lean
definition per `xsd:group` (17, content-model particles), one `ElemDecl` per
`xsd:element name=...` (74 global + 2 local), the `xsd:unique` identity constraint.  The
generated part of this file (everything after the marker) was produced by a script from the
saved schema text, so each declaration is a literal image of its XSD source.

Modelling notes
* Content models are `Part`s (XSD particles: element, sequence, choice, `minOccurs`/`maxOccurs`);
  matching is by Brzozowski derivatives over the list of child element names.  XSD requires
  deterministic ("unique particle attribution") content models; the language accepted is the
  same, so UPA is not modelled.
* Type derivation is `extension` only (the schema uses nothing else): the content of a derived
  type is the base content followed by its own particle; attributes accumulate.  The chain
  has length at most 4; lookup uses a fuel of 8.
* Abstract types (`abstract="true"`) have no element declaration; `Class` etc. are declared
  with their concrete types.  `xsi:type` substitution is not modelled.
* Elements are looked up by local name: the two local declarations have names that occur nowhere
  else, so there is no ambiguity.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- XSD particles (`xsd:sequence`, `xsd:choice`, `xsd:element`, `xsd:group` references with
`minOccurs`/`maxOccurs`).  `rep p lo hi` is `p` with `minOccurs=lo`, `maxOccurs=hi`
(`none` = `unbounded`). `fail` is the empty language (used by the derivative). -/
inductive Part where
  | fail
  | eps
  | el (name : String)
  | seq (a b : Part)
  | alt (a b : Part)
  | rep (p : Part) (lo : Nat) (hi : Option Nat)
  deriving DecidableEq, Repr

namespace Part

/-- Smart sequence (language preserving). -/
def mkSeq : Part → Part → Part
  | .fail, _ => .fail
  | _, .fail => .fail
  | .eps, b => b
  | a, .eps => a
  | a, b => .seq a b

/-- Smart choice (language preserving). -/
def mkAlt : Part → Part → Part
  | .fail, b => b
  | a, .fail => a
  | a, b => .alt a b

/-- Does the content model accept the empty sequence of children? -/
def nullable : Part → Bool
  | .fail => false
  | .eps => true
  | .el _ => false
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .rep p lo _ => lo == 0 || p.nullable

/-- Derivative with respect to the next child element name. -/
def deriv (c : String) : Part → Part
  | .fail => .fail
  | .eps => .fail
  | .el n => if n == c then .eps else .fail
  | .seq a b =>
      if a.nullable then mkAlt (mkSeq (a.deriv c) b) (b.deriv c) else mkSeq (a.deriv c) b
  | .alt a b => mkAlt (a.deriv c) (b.deriv c)
  | .rep p lo hi =>
      match hi with
      | some 0 => .fail
      | _ => mkSeq (p.deriv c) (.rep p (lo - 1) (hi.map (· - 1)))

/-- A content model accepts a sequence of child element names. -/
def accepts (p : Part) (names : List String) : Bool :=
  (names.foldl (fun p c => p.deriv c) p).nullable

end Part

/-- The simple types that occur in the schema: `xsd:anyURI`, the schema's own
`abbreviatedIRI` (a restriction of `xsd:string` by the pattern `PrefixedName`), `xsd:NCName`,
`xsd:nonNegativeInteger`, the anonymous restriction of `xsd:string` by `PN_PREFIX|` (the `name`
of a `Prefix`), and `xsd:string`. -/
inductive SType where
  | anyURI
  | abbreviatedIRI
  | NCName
  | nonNegativeInteger
  | prefixName
  | string
  deriving DecidableEq, Repr

/-- `xsd:attribute name type use`. -/
structure AttrDecl where
  name : String
  type : SType
  required : Bool
  deriving DecidableEq, Repr

/-- The content of a complex type: element-only content given by a particle (appended to the
base content in an extension), or simple content (an extension of a simple type). -/
inductive CContent where
  | elems (p : Part)
  | simple (t : SType)
  deriving DecidableEq, Repr

/-- `xsd:complexType`.  `base` is the type extended (`xsd:extension base`), `special` records
`<xsd:attributeGroup ref="xml:specialAttrs"/>` (the attributes `xml:base`, `xml:lang`,
`xml:space`, `xml:id`). -/
structure CType where
  name : String
  abstract : Bool
  base : Option String
  content : CContent
  attrs : List AttrDecl
  special : Bool
  deriving DecidableEq, Repr

/-- `xsd:element name type`; `global` is false for the two local declarations. -/
structure ElemDecl where
  name : String
  type : String
  global : Bool
  deriving DecidableEq, Repr

/-! ### Generated part: groups, complex types, element declarations -/

/-- XSD `group name="Entity"`. -/
def g_Entity : Part := .alt (.el "Class") (.alt (.el "Datatype") (.alt (.el "ObjectProperty") (.alt (.el "DataProperty") (.alt (.el "AnnotationProperty") (.el "NamedIndividual")))))

/-- XSD `group name="Individual"`. -/
def g_Individual : Part := .alt (.el "NamedIndividual") (.el "AnonymousIndividual")

/-- XSD `group name="ObjectPropertyExpression"`. -/
def g_ObjectPropertyExpression : Part := .alt (.el "ObjectProperty") (.el "ObjectInverseOf")

/-- XSD `group name="DataPropertyExpression"`. -/
def g_DataPropertyExpression : Part := .el "DataProperty"

/-- XSD `group name="DataRange"`. -/
def g_DataRange : Part := .alt (.el "Datatype") (.alt (.el "DataIntersectionOf") (.alt (.el "DataUnionOf") (.alt (.el "DataComplementOf") (.alt (.el "DataOneOf") (.el "DatatypeRestriction")))))

/-- XSD `group name="ClassExpression"`. -/
def g_ClassExpression : Part := .alt (.el "Class") (.alt (.el "ObjectIntersectionOf") (.alt (.el "ObjectUnionOf") (.alt (.el "ObjectComplementOf") (.alt (.el "ObjectOneOf") (.alt (.el "ObjectSomeValuesFrom") (.alt (.el "ObjectAllValuesFrom") (.alt (.el "ObjectHasValue") (.alt (.el "ObjectHasSelf") (.alt (.el "ObjectMinCardinality") (.alt (.el "ObjectMaxCardinality") (.alt (.el "ObjectExactCardinality") (.alt (.el "DataSomeValuesFrom") (.alt (.el "DataAllValuesFrom") (.alt (.el "DataHasValue") (.alt (.el "DataMinCardinality") (.alt (.el "DataMaxCardinality") (.el "DataExactCardinality")))))))))))))))))

/-- XSD `group name="ObjectPropertyAxiom"`. -/
def g_ObjectPropertyAxiom : Part := .alt (.el "SubObjectPropertyOf") (.alt (.el "EquivalentObjectProperties") (.alt (.el "DisjointObjectProperties") (.alt (.el "InverseObjectProperties") (.alt (.el "ObjectPropertyDomain") (.alt (.el "ObjectPropertyRange") (.alt (.el "FunctionalObjectProperty") (.alt (.el "InverseFunctionalObjectProperty") (.alt (.el "ReflexiveObjectProperty") (.alt (.el "IrreflexiveObjectProperty") (.alt (.el "SymmetricObjectProperty") (.alt (.el "AsymmetricObjectProperty") (.el "TransitiveObjectProperty"))))))))))))

/-- XSD `group name="AnnotationAxiom"`. -/
def g_AnnotationAxiom : Part := .alt (.el "AnnotationAssertion") (.alt (.el "SubAnnotationPropertyOf") (.alt (.el "AnnotationPropertyDomain") (.el "AnnotationPropertyRange")))

/-- XSD `group name="DataPropertyAxiom"`. -/
def g_DataPropertyAxiom : Part := .alt (.el "SubDataPropertyOf") (.alt (.el "EquivalentDataProperties") (.alt (.el "DisjointDataProperties") (.alt (.el "DataPropertyDomain") (.alt (.el "DataPropertyRange") (.el "FunctionalDataProperty")))))

/-- XSD `group name="Assertion"`. -/
def g_Assertion : Part := .alt (.el "SameIndividual") (.alt (.el "DifferentIndividuals") (.alt (.el "ClassAssertion") (.alt (.el "ObjectPropertyAssertion") (.alt (.el "NegativeObjectPropertyAssertion") (.alt (.el "DataPropertyAssertion") (.el "NegativeDataPropertyAssertion"))))))

/-- XSD `group name="ClassAxiom"`. -/
def g_ClassAxiom : Part := .alt (.el "SubClassOf") (.alt (.el "EquivalentClasses") (.alt (.el "DisjointClasses") (.el "DisjointUnion")))

/-- XSD `group name="Axiom"`. -/
def g_Axiom : Part := .alt (.el "Declaration") (.alt (g_ClassAxiom) (.alt (g_ObjectPropertyAxiom) (.alt (g_DataPropertyAxiom) (.alt (.el "DatatypeDefinition") (.alt (.el "HasKey") (.alt (g_Assertion) (g_AnnotationAxiom)))))))

/-- XSD `group name="AnnotationSubject"`. -/
def g_AnnotationSubject : Part := .alt (.el "IRI") (.alt (.el "AbbreviatedIRI") (.el "AnonymousIndividual"))

/-- XSD `group name="AnnotationValue"`. -/
def g_AnnotationValue : Part := .alt (.el "IRI") (.alt (.el "AbbreviatedIRI") (.alt (.el "AnonymousIndividual") (.el "Literal")))

/-- XSD `group name="axiomAnnotations"`. -/
def g_axiomAnnotations : Part := .rep (.el "Annotation") 0 none

/-- XSD `group name="ontologyAnnotations"`. -/
def g_ontologyAnnotations : Part := .rep (.el "Annotation") 0 none

/-- XSD `group name="annotationAnnotations"`. -/
def g_annotationAnnotations : Part := .rep (.el "Annotation") 0 none

/-- XSD `complexType name="Prefix"`. -/
def t_Prefix : CType :=
  { name := "Prefix", abstract := false, base := none,
    content := .elems .eps,
    attrs := [⟨"name", .prefixName, true⟩, ⟨"IRI", .anyURI, true⟩], special := false }

/-- XSD `complexType name="Import"`. -/
def t_Import : CType :=
  { name := "Import", abstract := false, base := none,
    content := .simple .anyURI,
    attrs := [], special := true }

/-- XSD `complexType name="Ontology"`. -/
def t_Ontology : CType :=
  { name := "Ontology", abstract := false, base := none,
    content := .elems (.seq (.rep (.el "Prefix") 0 none) (.seq (.rep (.el "Import") 0 none) (.seq (g_ontologyAnnotations) (.rep (g_Axiom) 0 none)))),
    attrs := [⟨"ontologyIRI", .anyURI, false⟩, ⟨"versionIRI", .anyURI, false⟩], special := true }

/-- XSD `complexType name="Class"`. -/
def t_Class : CType :=
  { name := "Class", abstract := false, base := (some "ClassExpression"),
    content := .elems .eps,
    attrs := [⟨"IRI", .anyURI, false⟩, ⟨"abbreviatedIRI", .abbreviatedIRI, false⟩], special := false }

/-- XSD `complexType name="Datatype"`. -/
def t_Datatype : CType :=
  { name := "Datatype", abstract := false, base := (some "DataRange"),
    content := .elems .eps,
    attrs := [⟨"IRI", .anyURI, false⟩, ⟨"abbreviatedIRI", .abbreviatedIRI, false⟩], special := false }

/-- XSD `complexType name="ObjectProperty"`. -/
def t_ObjectProperty : CType :=
  { name := "ObjectProperty", abstract := false, base := (some "ObjectPropertyExpression"),
    content := .elems .eps,
    attrs := [⟨"IRI", .anyURI, false⟩, ⟨"abbreviatedIRI", .abbreviatedIRI, false⟩], special := false }

/-- XSD `complexType name="DataProperty"`. -/
def t_DataProperty : CType :=
  { name := "DataProperty", abstract := false, base := (some "DataPropertyExpression"),
    content := .elems .eps,
    attrs := [⟨"IRI", .anyURI, false⟩, ⟨"abbreviatedIRI", .abbreviatedIRI, false⟩], special := false }

/-- XSD `complexType name="AnnotationProperty"`. -/
def t_AnnotationProperty : CType :=
  { name := "AnnotationProperty", abstract := false, base := none,
    content := .elems .eps,
    attrs := [⟨"IRI", .anyURI, false⟩, ⟨"abbreviatedIRI", .abbreviatedIRI, false⟩], special := true }

/-- XSD `complexType name="Individual"` (abstract). -/
def t_Individual : CType :=
  { name := "Individual", abstract := true, base := none,
    content := .elems .eps,
    attrs := [], special := true }

/-- XSD `complexType name="NamedIndividual"`. -/
def t_NamedIndividual : CType :=
  { name := "NamedIndividual", abstract := false, base := (some "Individual"),
    content := .elems .eps,
    attrs := [⟨"IRI", .anyURI, false⟩, ⟨"abbreviatedIRI", .abbreviatedIRI, false⟩], special := false }

/-- XSD `complexType name="AnonymousIndividual"`. -/
def t_AnonymousIndividual : CType :=
  { name := "AnonymousIndividual", abstract := false, base := (some "Individual"),
    content := .elems .eps,
    attrs := [⟨"nodeID", .NCName, true⟩], special := false }

/-- XSD `complexType name="Literal"`. -/
def t_Literal : CType :=
  { name := "Literal", abstract := false, base := none,
    content := .simple .string,
    attrs := [⟨"datatypeIRI", .anyURI, false⟩], special := true }

/-- XSD `complexType name="Declaration"`. -/
def t_Declaration : CType :=
  { name := "Declaration", abstract := false, base := (some "Axiom"),
    content := .elems (g_Entity),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectPropertyExpression"` (abstract). -/
def t_ObjectPropertyExpression : CType :=
  { name := "ObjectPropertyExpression", abstract := true, base := none,
    content := .elems .eps,
    attrs := [], special := true }

/-- XSD `complexType name="ObjectInverseOf"`. -/
def t_ObjectInverseOf : CType :=
  { name := "ObjectInverseOf", abstract := false, base := (some "ObjectPropertyExpression"),
    content := .elems (.el "ObjectProperty"),
    attrs := [], special := false }

/-- XSD `complexType name="DataPropertyExpression"` (abstract). -/
def t_DataPropertyExpression : CType :=
  { name := "DataPropertyExpression", abstract := true, base := none,
    content := .elems .eps,
    attrs := [], special := true }

/-- XSD `complexType name="DataRange"` (abstract). -/
def t_DataRange : CType :=
  { name := "DataRange", abstract := true, base := none,
    content := .elems .eps,
    attrs := [], special := true }

/-- XSD `complexType name="DataIntersectionOf"`. -/
def t_DataIntersectionOf : CType :=
  { name := "DataIntersectionOf", abstract := false, base := (some "DataRange"),
    content := .elems (.rep (g_DataRange) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DataUnionOf"`. -/
def t_DataUnionOf : CType :=
  { name := "DataUnionOf", abstract := false, base := (some "DataRange"),
    content := .elems (.rep (g_DataRange) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DataComplementOf"`. -/
def t_DataComplementOf : CType :=
  { name := "DataComplementOf", abstract := false, base := (some "DataRange"),
    content := .elems (g_DataRange),
    attrs := [], special := false }

/-- XSD `complexType name="DataOneOf"`. -/
def t_DataOneOf : CType :=
  { name := "DataOneOf", abstract := false, base := (some "DataRange"),
    content := .elems (.rep (.el "Literal") 1 none),
    attrs := [], special := false }

/-- XSD `complexType name="DatatypeRestriction"`. -/
def t_DatatypeRestriction : CType :=
  { name := "DatatypeRestriction", abstract := false, base := (some "DataRange"),
    content := .elems (.seq (.el "Datatype") (.rep (.el "FacetRestriction") 1 none)),
    attrs := [], special := false }

/-- XSD `complexType name="FacetRestriction"`. -/
def t_FacetRestriction : CType :=
  { name := "FacetRestriction", abstract := false, base := none,
    content := .elems (.el "Literal"),
    attrs := [⟨"facet", .anyURI, true⟩], special := true }

/-- XSD `complexType name="ClassExpression"` (abstract). -/
def t_ClassExpression : CType :=
  { name := "ClassExpression", abstract := true, base := none,
    content := .elems .eps,
    attrs := [], special := true }

/-- XSD `complexType name="ObjectIntersectionOf"`. -/
def t_ObjectIntersectionOf : CType :=
  { name := "ObjectIntersectionOf", abstract := false, base := (some "ClassExpression"),
    content := .elems (.rep (g_ClassExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectUnionOf"`. -/
def t_ObjectUnionOf : CType :=
  { name := "ObjectUnionOf", abstract := false, base := (some "ClassExpression"),
    content := .elems (.rep (g_ClassExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectComplementOf"`. -/
def t_ObjectComplementOf : CType :=
  { name := "ObjectComplementOf", abstract := false, base := (some "ClassExpression"),
    content := .elems (g_ClassExpression),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectOneOf"`. -/
def t_ObjectOneOf : CType :=
  { name := "ObjectOneOf", abstract := false, base := (some "ClassExpression"),
    content := .elems (.rep (g_Individual) 1 none),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectSomeValuesFrom"`. -/
def t_ObjectSomeValuesFrom : CType :=
  { name := "ObjectSomeValuesFrom", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_ObjectPropertyExpression) (g_ClassExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectAllValuesFrom"`. -/
def t_ObjectAllValuesFrom : CType :=
  { name := "ObjectAllValuesFrom", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_ObjectPropertyExpression) (g_ClassExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectHasValue"`. -/
def t_ObjectHasValue : CType :=
  { name := "ObjectHasValue", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_ObjectPropertyExpression) (g_Individual)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectHasSelf"`. -/
def t_ObjectHasSelf : CType :=
  { name := "ObjectHasSelf", abstract := false, base := (some "ClassExpression"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectMinCardinality"`. -/
def t_ObjectMinCardinality : CType :=
  { name := "ObjectMinCardinality", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_ObjectPropertyExpression) (.rep (g_ClassExpression) 0 (some 1))),
    attrs := [⟨"cardinality", .nonNegativeInteger, true⟩], special := false }

/-- XSD `complexType name="ObjectMaxCardinality"`. -/
def t_ObjectMaxCardinality : CType :=
  { name := "ObjectMaxCardinality", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_ObjectPropertyExpression) (.rep (g_ClassExpression) 0 (some 1))),
    attrs := [⟨"cardinality", .nonNegativeInteger, true⟩], special := false }

/-- XSD `complexType name="ObjectExactCardinality"`. -/
def t_ObjectExactCardinality : CType :=
  { name := "ObjectExactCardinality", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_ObjectPropertyExpression) (.rep (g_ClassExpression) 0 (some 1))),
    attrs := [⟨"cardinality", .nonNegativeInteger, true⟩], special := false }

/-- XSD `complexType name="DataSomeValuesFrom"`. -/
def t_DataSomeValuesFrom : CType :=
  { name := "DataSomeValuesFrom", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (.rep (g_DataPropertyExpression) 1 none) (g_DataRange)),
    attrs := [], special := false }

/-- XSD `complexType name="DataAllValuesFrom"`. -/
def t_DataAllValuesFrom : CType :=
  { name := "DataAllValuesFrom", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (.rep (g_DataPropertyExpression) 1 none) (g_DataRange)),
    attrs := [], special := false }

/-- XSD `complexType name="DataHasValue"`. -/
def t_DataHasValue : CType :=
  { name := "DataHasValue", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_DataPropertyExpression) (.el "Literal")),
    attrs := [], special := false }

/-- XSD `complexType name="DataMinCardinality"`. -/
def t_DataMinCardinality : CType :=
  { name := "DataMinCardinality", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_DataPropertyExpression) (.rep (g_DataRange) 0 (some 1))),
    attrs := [⟨"cardinality", .nonNegativeInteger, true⟩], special := false }

/-- XSD `complexType name="DataMaxCardinality"`. -/
def t_DataMaxCardinality : CType :=
  { name := "DataMaxCardinality", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_DataPropertyExpression) (.rep (g_DataRange) 0 (some 1))),
    attrs := [⟨"cardinality", .nonNegativeInteger, true⟩], special := false }

/-- XSD `complexType name="DataExactCardinality"`. -/
def t_DataExactCardinality : CType :=
  { name := "DataExactCardinality", abstract := false, base := (some "ClassExpression"),
    content := .elems (.seq (g_DataPropertyExpression) (.rep (g_DataRange) 0 (some 1))),
    attrs := [⟨"cardinality", .nonNegativeInteger, true⟩], special := false }

/-- XSD `complexType name="Axiom"` (abstract). -/
def t_Axiom : CType :=
  { name := "Axiom", abstract := true, base := none,
    content := .elems (g_axiomAnnotations),
    attrs := [], special := true }

/-- XSD `complexType name="ClassAxiom"` (abstract). -/
def t_ClassAxiom : CType :=
  { name := "ClassAxiom", abstract := true, base := (some "Axiom"),
    content := .elems .eps,
    attrs := [], special := false }

/-- XSD `complexType name="SubClassOf"`. -/
def t_SubClassOf : CType :=
  { name := "SubClassOf", abstract := false, base := (some "ClassAxiom"),
    content := .elems (.seq (g_ClassExpression) (g_ClassExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="EquivalentClasses"`. -/
def t_EquivalentClasses : CType :=
  { name := "EquivalentClasses", abstract := false, base := (some "ClassAxiom"),
    content := .elems (.rep (g_ClassExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DisjointClasses"`. -/
def t_DisjointClasses : CType :=
  { name := "DisjointClasses", abstract := false, base := (some "ClassAxiom"),
    content := .elems (.rep (g_ClassExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DisjointUnion"`. -/
def t_DisjointUnion : CType :=
  { name := "DisjointUnion", abstract := false, base := (some "ClassAxiom"),
    content := .elems (.seq (.el "Class") (.rep (g_ClassExpression) 2 none)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectPropertyAxiom"` (abstract). -/
def t_ObjectPropertyAxiom : CType :=
  { name := "ObjectPropertyAxiom", abstract := true, base := (some "Axiom"),
    content := .elems .eps,
    attrs := [], special := false }

/-- XSD `complexType name="SubObjectPropertyOf"`. -/
def t_SubObjectPropertyOf : CType :=
  { name := "SubObjectPropertyOf", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (.seq (.alt (g_ObjectPropertyExpression) (.el "ObjectPropertyChain")) (g_ObjectPropertyExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectPropertyChain"`. -/
def t_ObjectPropertyChain : CType :=
  { name := "ObjectPropertyChain", abstract := false, base := none,
    content := .elems (.rep (g_ObjectPropertyExpression) 2 none),
    attrs := [], special := true }

/-- XSD `complexType name="EquivalentObjectProperties"`. -/
def t_EquivalentObjectProperties : CType :=
  { name := "EquivalentObjectProperties", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (.rep (g_ObjectPropertyExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DisjointObjectProperties"`. -/
def t_DisjointObjectProperties : CType :=
  { name := "DisjointObjectProperties", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (.rep (g_ObjectPropertyExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectPropertyDomain"`. -/
def t_ObjectPropertyDomain : CType :=
  { name := "ObjectPropertyDomain", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (.seq (g_ObjectPropertyExpression) (g_ClassExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectPropertyRange"`. -/
def t_ObjectPropertyRange : CType :=
  { name := "ObjectPropertyRange", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (.seq (g_ObjectPropertyExpression) (g_ClassExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="InverseObjectProperties"`. -/
def t_InverseObjectProperties : CType :=
  { name := "InverseObjectProperties", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (.rep (g_ObjectPropertyExpression) 2 (some 2)),
    attrs := [], special := false }

/-- XSD `complexType name="FunctionalObjectProperty"`. -/
def t_FunctionalObjectProperty : CType :=
  { name := "FunctionalObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="InverseFunctionalObjectProperty"`. -/
def t_InverseFunctionalObjectProperty : CType :=
  { name := "InverseFunctionalObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="ReflexiveObjectProperty"`. -/
def t_ReflexiveObjectProperty : CType :=
  { name := "ReflexiveObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="IrreflexiveObjectProperty"`. -/
def t_IrreflexiveObjectProperty : CType :=
  { name := "IrreflexiveObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="SymmetricObjectProperty"`. -/
def t_SymmetricObjectProperty : CType :=
  { name := "SymmetricObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="AsymmetricObjectProperty"`. -/
def t_AsymmetricObjectProperty : CType :=
  { name := "AsymmetricObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="TransitiveObjectProperty"`. -/
def t_TransitiveObjectProperty : CType :=
  { name := "TransitiveObjectProperty", abstract := false, base := (some "ObjectPropertyAxiom"),
    content := .elems (g_ObjectPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="DataPropertyAxiom"` (abstract). -/
def t_DataPropertyAxiom : CType :=
  { name := "DataPropertyAxiom", abstract := true, base := (some "Axiom"),
    content := .elems .eps,
    attrs := [], special := false }

/-- XSD `complexType name="SubDataPropertyOf"`. -/
def t_SubDataPropertyOf : CType :=
  { name := "SubDataPropertyOf", abstract := false, base := (some "DataPropertyAxiom"),
    content := .elems (.seq (g_DataPropertyExpression) (g_DataPropertyExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="EquivalentDataProperties"`. -/
def t_EquivalentDataProperties : CType :=
  { name := "EquivalentDataProperties", abstract := false, base := (some "DataPropertyAxiom"),
    content := .elems (.rep (g_DataPropertyExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DisjointDataProperties"`. -/
def t_DisjointDataProperties : CType :=
  { name := "DisjointDataProperties", abstract := false, base := (some "DataPropertyAxiom"),
    content := .elems (.rep (g_DataPropertyExpression) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DataPropertyDomain"`. -/
def t_DataPropertyDomain : CType :=
  { name := "DataPropertyDomain", abstract := false, base := (some "DataPropertyAxiom"),
    content := .elems (.seq (g_DataPropertyExpression) (g_ClassExpression)),
    attrs := [], special := false }

/-- XSD `complexType name="DataPropertyRange"`. -/
def t_DataPropertyRange : CType :=
  { name := "DataPropertyRange", abstract := false, base := (some "DataPropertyAxiom"),
    content := .elems (.seq (g_DataPropertyExpression) (g_DataRange)),
    attrs := [], special := false }

/-- XSD `complexType name="FunctionalDataProperty"`. -/
def t_FunctionalDataProperty : CType :=
  { name := "FunctionalDataProperty", abstract := false, base := (some "DataPropertyAxiom"),
    content := .elems (g_DataPropertyExpression),
    attrs := [], special := false }

/-- XSD `complexType name="DatatypeDefinition"`. -/
def t_DatatypeDefinition : CType :=
  { name := "DatatypeDefinition", abstract := false, base := (some "Axiom"),
    content := .elems (.seq (.el "Datatype") (g_DataRange)),
    attrs := [], special := false }

/-- XSD `complexType name="HasKey"`. -/
def t_HasKey : CType :=
  { name := "HasKey", abstract := false, base := (some "Axiom"),
    content := .elems (.seq (g_ClassExpression) (.seq (.rep (g_ObjectPropertyExpression) 0 none) (.rep (g_DataPropertyExpression) 0 none))),
    attrs := [], special := false }

/-- XSD `complexType name="Assertion"` (abstract). -/
def t_Assertion : CType :=
  { name := "Assertion", abstract := true, base := (some "Axiom"),
    content := .elems .eps,
    attrs := [], special := false }

/-- XSD `complexType name="SameIndividual"`. -/
def t_SameIndividual : CType :=
  { name := "SameIndividual", abstract := false, base := (some "Assertion"),
    content := .elems (.rep (g_Individual) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="DifferentIndividuals"`. -/
def t_DifferentIndividuals : CType :=
  { name := "DifferentIndividuals", abstract := false, base := (some "Assertion"),
    content := .elems (.rep (g_Individual) 2 none),
    attrs := [], special := false }

/-- XSD `complexType name="ClassAssertion"`. -/
def t_ClassAssertion : CType :=
  { name := "ClassAssertion", abstract := false, base := (some "Assertion"),
    content := .elems (.seq (g_ClassExpression) (g_Individual)),
    attrs := [], special := false }

/-- XSD `complexType name="ObjectPropertyAssertion"`. -/
def t_ObjectPropertyAssertion : CType :=
  { name := "ObjectPropertyAssertion", abstract := false, base := (some "Assertion"),
    content := .elems (.seq (g_ObjectPropertyExpression) (.seq (g_Individual) (g_Individual))),
    attrs := [], special := false }

/-- XSD `complexType name="NegativeObjectPropertyAssertion"`. -/
def t_NegativeObjectPropertyAssertion : CType :=
  { name := "NegativeObjectPropertyAssertion", abstract := false, base := (some "Assertion"),
    content := .elems (.seq (g_ObjectPropertyExpression) (.seq (g_Individual) (g_Individual))),
    attrs := [], special := false }

/-- XSD `complexType name="DataPropertyAssertion"`. -/
def t_DataPropertyAssertion : CType :=
  { name := "DataPropertyAssertion", abstract := false, base := (some "Assertion"),
    content := .elems (.seq (g_DataPropertyExpression) (.seq (g_Individual) (.el "Literal"))),
    attrs := [], special := false }

/-- XSD `complexType name="NegativeDataPropertyAssertion"`. -/
def t_NegativeDataPropertyAssertion : CType :=
  { name := "NegativeDataPropertyAssertion", abstract := false, base := (some "Assertion"),
    content := .elems (.seq (g_DataPropertyExpression) (.seq (g_Individual) (.el "Literal"))),
    attrs := [], special := false }

/-- XSD `complexType name="IRI"`. -/
def t_IRI : CType :=
  { name := "IRI", abstract := false, base := none,
    content := .simple .anyURI,
    attrs := [], special := true }

/-- XSD `complexType name="AbbreviatedIRI"`. -/
def t_AbbreviatedIRI : CType :=
  { name := "AbbreviatedIRI", abstract := false, base := none,
    content := .simple .abbreviatedIRI,
    attrs := [], special := true }

/-- XSD `complexType name="Annotation"`. -/
def t_Annotation : CType :=
  { name := "Annotation", abstract := false, base := none,
    content := .elems (.seq (g_annotationAnnotations) (.seq (.el "AnnotationProperty") (g_AnnotationValue))),
    attrs := [], special := true }

/-- XSD `complexType name="AnnotationAxiom"` (abstract). -/
def t_AnnotationAxiom : CType :=
  { name := "AnnotationAxiom", abstract := true, base := (some "Axiom"),
    content := .elems .eps,
    attrs := [], special := false }

/-- XSD `complexType name="AnnotationAssertion"`. -/
def t_AnnotationAssertion : CType :=
  { name := "AnnotationAssertion", abstract := false, base := (some "AnnotationAxiom"),
    content := .elems (.seq (.el "AnnotationProperty") (.seq (g_AnnotationSubject) (g_AnnotationValue))),
    attrs := [], special := false }

/-- XSD `complexType name="SubAnnotationPropertyOf"`. -/
def t_SubAnnotationPropertyOf : CType :=
  { name := "SubAnnotationPropertyOf", abstract := false, base := (some "AnnotationAxiom"),
    content := .elems (.seq (.el "AnnotationProperty") (.el "AnnotationProperty")),
    attrs := [], special := false }

/-- XSD `complexType name="AnnotationPropertyDomain"`. -/
def t_AnnotationPropertyDomain : CType :=
  { name := "AnnotationPropertyDomain", abstract := false, base := (some "AnnotationAxiom"),
    content := .elems (.seq (.el "AnnotationProperty") (.alt (.el "IRI") (.el "AbbreviatedIRI"))),
    attrs := [], special := false }

/-- XSD `complexType name="AnnotationPropertyRange"`. -/
def t_AnnotationPropertyRange : CType :=
  { name := "AnnotationPropertyRange", abstract := false, base := (some "AnnotationAxiom"),
    content := .elems (.seq (.el "AnnotationProperty") (.alt (.el "IRI") (.el "AbbreviatedIRI"))),
    attrs := [], special := false }

/-- All complex types of the schema, in document order. -/
def schemaTypes : List CType :=
  [t_Prefix, t_Import, t_Ontology, t_Class, t_Datatype, t_ObjectProperty, t_DataProperty, t_AnnotationProperty, t_Individual, t_NamedIndividual, t_AnonymousIndividual, t_Literal, t_Declaration, t_ObjectPropertyExpression, t_ObjectInverseOf, t_DataPropertyExpression, t_DataRange, t_DataIntersectionOf, t_DataUnionOf, t_DataComplementOf, t_DataOneOf, t_DatatypeRestriction, t_FacetRestriction, t_ClassExpression, t_ObjectIntersectionOf, t_ObjectUnionOf, t_ObjectComplementOf, t_ObjectOneOf, t_ObjectSomeValuesFrom, t_ObjectAllValuesFrom, t_ObjectHasValue, t_ObjectHasSelf, t_ObjectMinCardinality, t_ObjectMaxCardinality, t_ObjectExactCardinality, t_DataSomeValuesFrom, t_DataAllValuesFrom, t_DataHasValue, t_DataMinCardinality, t_DataMaxCardinality, t_DataExactCardinality, t_Axiom, t_ClassAxiom, t_SubClassOf, t_EquivalentClasses, t_DisjointClasses, t_DisjointUnion, t_ObjectPropertyAxiom, t_SubObjectPropertyOf, t_ObjectPropertyChain, t_EquivalentObjectProperties, t_DisjointObjectProperties, t_ObjectPropertyDomain, t_ObjectPropertyRange, t_InverseObjectProperties, t_FunctionalObjectProperty, t_InverseFunctionalObjectProperty, t_ReflexiveObjectProperty, t_IrreflexiveObjectProperty, t_SymmetricObjectProperty, t_AsymmetricObjectProperty, t_TransitiveObjectProperty, t_DataPropertyAxiom, t_SubDataPropertyOf, t_EquivalentDataProperties, t_DisjointDataProperties, t_DataPropertyDomain, t_DataPropertyRange, t_FunctionalDataProperty, t_DatatypeDefinition, t_HasKey, t_Assertion, t_SameIndividual, t_DifferentIndividuals, t_ClassAssertion, t_ObjectPropertyAssertion, t_NegativeObjectPropertyAssertion, t_DataPropertyAssertion, t_NegativeDataPropertyAssertion, t_IRI, t_AbbreviatedIRI, t_Annotation, t_AnnotationAxiom, t_AnnotationAssertion, t_SubAnnotationPropertyOf, t_AnnotationPropertyDomain, t_AnnotationPropertyRange]

/-- All element declarations: the global ones, then the two local ones
(`ObjectPropertyChain` in `SubObjectPropertyOf`, `FacetRestriction` in `DatatypeRestriction`). -/
def schemaElements : List ElemDecl :=
  [⟨"Prefix", "Prefix", true⟩,
   ⟨"Import", "Import", true⟩,
   ⟨"Ontology", "Ontology", true⟩,
   ⟨"Class", "Class", true⟩,
   ⟨"Datatype", "Datatype", true⟩,
   ⟨"ObjectProperty", "ObjectProperty", true⟩,
   ⟨"DataProperty", "DataProperty", true⟩,
   ⟨"AnnotationProperty", "AnnotationProperty", true⟩,
   ⟨"NamedIndividual", "NamedIndividual", true⟩,
   ⟨"AnonymousIndividual", "AnonymousIndividual", true⟩,
   ⟨"Literal", "Literal", true⟩,
   ⟨"Declaration", "Declaration", true⟩,
   ⟨"ObjectInverseOf", "ObjectInverseOf", true⟩,
   ⟨"DataIntersectionOf", "DataIntersectionOf", true⟩,
   ⟨"DataUnionOf", "DataUnionOf", true⟩,
   ⟨"DataComplementOf", "DataComplementOf", true⟩,
   ⟨"DataOneOf", "DataOneOf", true⟩,
   ⟨"DatatypeRestriction", "DatatypeRestriction", true⟩,
   ⟨"ObjectIntersectionOf", "ObjectIntersectionOf", true⟩,
   ⟨"ObjectUnionOf", "ObjectUnionOf", true⟩,
   ⟨"ObjectComplementOf", "ObjectComplementOf", true⟩,
   ⟨"ObjectOneOf", "ObjectOneOf", true⟩,
   ⟨"ObjectSomeValuesFrom", "ObjectSomeValuesFrom", true⟩,
   ⟨"ObjectAllValuesFrom", "ObjectAllValuesFrom", true⟩,
   ⟨"ObjectHasValue", "ObjectHasValue", true⟩,
   ⟨"ObjectHasSelf", "ObjectHasSelf", true⟩,
   ⟨"ObjectMinCardinality", "ObjectMinCardinality", true⟩,
   ⟨"ObjectMaxCardinality", "ObjectMaxCardinality", true⟩,
   ⟨"ObjectExactCardinality", "ObjectExactCardinality", true⟩,
   ⟨"DataSomeValuesFrom", "DataSomeValuesFrom", true⟩,
   ⟨"DataAllValuesFrom", "DataAllValuesFrom", true⟩,
   ⟨"DataHasValue", "DataHasValue", true⟩,
   ⟨"DataMinCardinality", "DataMinCardinality", true⟩,
   ⟨"DataMaxCardinality", "DataMaxCardinality", true⟩,
   ⟨"DataExactCardinality", "DataExactCardinality", true⟩,
   ⟨"SubClassOf", "SubClassOf", true⟩,
   ⟨"EquivalentClasses", "EquivalentClasses", true⟩,
   ⟨"DisjointClasses", "DisjointClasses", true⟩,
   ⟨"DisjointUnion", "DisjointUnion", true⟩,
   ⟨"SubObjectPropertyOf", "SubObjectPropertyOf", true⟩,
   ⟨"EquivalentObjectProperties", "EquivalentObjectProperties", true⟩,
   ⟨"DisjointObjectProperties", "DisjointObjectProperties", true⟩,
   ⟨"ObjectPropertyDomain", "ObjectPropertyDomain", true⟩,
   ⟨"ObjectPropertyRange", "ObjectPropertyRange", true⟩,
   ⟨"InverseObjectProperties", "InverseObjectProperties", true⟩,
   ⟨"FunctionalObjectProperty", "FunctionalObjectProperty", true⟩,
   ⟨"InverseFunctionalObjectProperty", "InverseFunctionalObjectProperty", true⟩,
   ⟨"ReflexiveObjectProperty", "ReflexiveObjectProperty", true⟩,
   ⟨"IrreflexiveObjectProperty", "IrreflexiveObjectProperty", true⟩,
   ⟨"SymmetricObjectProperty", "SymmetricObjectProperty", true⟩,
   ⟨"AsymmetricObjectProperty", "AsymmetricObjectProperty", true⟩,
   ⟨"TransitiveObjectProperty", "TransitiveObjectProperty", true⟩,
   ⟨"SubDataPropertyOf", "SubDataPropertyOf", true⟩,
   ⟨"EquivalentDataProperties", "EquivalentDataProperties", true⟩,
   ⟨"DisjointDataProperties", "DisjointDataProperties", true⟩,
   ⟨"DataPropertyDomain", "DataPropertyDomain", true⟩,
   ⟨"DataPropertyRange", "DataPropertyRange", true⟩,
   ⟨"FunctionalDataProperty", "FunctionalDataProperty", true⟩,
   ⟨"DatatypeDefinition", "DatatypeDefinition", true⟩,
   ⟨"HasKey", "HasKey", true⟩,
   ⟨"SameIndividual", "SameIndividual", true⟩,
   ⟨"DifferentIndividuals", "DifferentIndividuals", true⟩,
   ⟨"ClassAssertion", "ClassAssertion", true⟩,
   ⟨"ObjectPropertyAssertion", "ObjectPropertyAssertion", true⟩,
   ⟨"NegativeObjectPropertyAssertion", "NegativeObjectPropertyAssertion", true⟩,
   ⟨"DataPropertyAssertion", "DataPropertyAssertion", true⟩,
   ⟨"NegativeDataPropertyAssertion", "NegativeDataPropertyAssertion", true⟩,
   ⟨"IRI", "IRI", true⟩,
   ⟨"AbbreviatedIRI", "AbbreviatedIRI", true⟩,
   ⟨"Annotation", "Annotation", true⟩,
   ⟨"AnnotationAssertion", "AnnotationAssertion", true⟩,
   ⟨"SubAnnotationPropertyOf", "SubAnnotationPropertyOf", true⟩,
   ⟨"AnnotationPropertyDomain", "AnnotationPropertyDomain", true⟩,
   ⟨"AnnotationPropertyRange", "AnnotationPropertyRange", true⟩,
   ⟨"FacetRestriction", "FacetRestriction", false⟩,
   ⟨"ObjectPropertyChain", "ObjectPropertyChain", false⟩]

/-- The `xsd:unique` identity constraints. -/
def schemaUniques : List (String × String × String) :=
  [("Ontology", "owl:Prefix", "@name")]

/-- The names of the 17 `xsd:group`s of the schema (their content models are the `g_...`
definitions above). -/
def schemaGroupNames : List String :=
  ["Entity", "Individual", "ObjectPropertyExpression", "DataPropertyExpression", "DataRange",
   "ClassExpression", "Axiom", "ClassAxiom", "ObjectPropertyAxiom", "DataPropertyAxiom",
   "Assertion", "AnnotationSubject", "AnnotationValue", "axiomAnnotations",
   "ontologyAnnotations", "annotationAnnotations", "AnnotationAxiom"]

/-! The two types in which the downloadable schema file `owl2-xml.xsd` differs from the schema
printed in Section 3.4: there, `AnnotationPropertyDomain` and `AnnotationPropertyRange` have the
content `AnnotationProperty IRI AbbreviatedIRI` (a plain sequence: BOTH elements required),
whereas Section 3.4 has `AnnotationProperty (IRI | AbbreviatedIRI)`. -/

namespace Schema
/-- XSD `complexType name="AnnotationPropertyDomain"`. -/
def tFile_AnnotationPropertyDomain : CType :=
  { name := "AnnotationPropertyDomain", abstract := false, base := (some "AnnotationAxiom"),
    content := .elems (.seq (.el "AnnotationProperty") (.seq (.el "IRI") (.el "AbbreviatedIRI"))),
    attrs := [], special := false }

/-- XSD `complexType name="AnnotationPropertyRange"`. -/
def tFile_AnnotationPropertyRange : CType :=
  { name := "AnnotationPropertyRange", abstract := false, base := (some "AnnotationAxiom"),
    content := .elems (.seq (.el "AnnotationProperty") (.seq (.el "IRI") (.el "AbbreviatedIRI"))),
    attrs := [], special := false }

/-- The types of the schema FILE: those of `schemaTypes`, with the two types above replaced. -/
def fileVariant : List CType :=
  schemaTypes.map (fun t =>
    if t.name == "AnnotationPropertyDomain" then tFile_AnnotationPropertyDomain
    else if t.name == "AnnotationPropertyRange" then tFile_AnnotationPropertyRange
    else t)
end Schema

/-! ### Looking up types and elements; effective content and attributes of a type -/

/-- Find a complex type by name in a list of types. -/
def findTypeIn (ts : List CType) (n : String) : Option CType := ts.find? (fun t => t.name == n)

/-- Find a complex type of the schema of Section 3.4. -/
def findType (n : String) : Option CType := findTypeIn schemaTypes n

/-- Declared type name of an element (global or local declaration). -/
def elemTypeName (n : String) : Option String :=
  (schemaElements.find? (fun e => e.name == n)).map (·.type)

/-- Particle of the own content of a type (empty for simple content). -/
def CType.ownPart (t : CType) : Part :=
  match t.content with
  | .elems p => p
  | .simple _ => .eps

/-- Effective content model of a type: for an extension, the base content, then the own
particle (XSD 1.1 Part 1, 3.4.2: content type of a complex type with `extension`).  Fuel 8
bounds the length of the derivation chain (at most 4 here). -/
def effPart (ts : List CType) : Nat → CType → Part
  | 0, t => t.ownPart
  | f + 1, t =>
      match t.base with
      | none => t.ownPart
      | some b =>
          match findTypeIn ts b with
          | none => t.ownPart
          | some bt => Part.mkSeq (effPart ts f bt) t.ownPart

/-- Effective attribute declarations (base first). -/
def effAttrs (ts : List CType) : Nat → CType → List AttrDecl
  | 0, t => t.attrs
  | f + 1, t =>
      match t.base with
      | none => t.attrs
      | some b =>
          match findTypeIn ts b with
          | none => t.attrs
          | some bt => effAttrs ts f bt ++ t.attrs

/-- Does the type (or an ancestor) allow the attributes of `xml:specialAttrs`? -/
def effSpecial (ts : List CType) : Nat → CType → Bool
  | 0, t => t.special
  | f + 1, t =>
      t.special ||
      match t.base with
      | none => false
      | some b =>
          match findTypeIn ts b with
          | none => false
          | some bt => effSpecial ts f bt

/-- The simple type of a simple-content type (own `extension` of a simple type). -/
def CType.simpleBase (t : CType) : Option SType :=
  match t.content with
  | .simple s => some s
  | .elems _ => none

end Owl2Verify.SemWeb.Full.OwlXml
