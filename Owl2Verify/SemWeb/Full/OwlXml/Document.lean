import Owl2Verify.SemWeb.Full.OwlXml.TextXml
import Owl2Verify.SemWeb.Full.OwlXml.Functional

/-!
# Documents, conformance, derivation, GRDDL, media type (Sections 1, 3.2-3.3, 4, 5, 6)

Part 8 of `Owl2Verify.SemWeb.Full.OwlXml`.

* Section 3.2: imports are not handled at the XML level; the conditions of Section 3 of the OWL 2
  structural specification (delegated: parameter `OwlConditions`); `importsClosure`.
* Section 3.3: the schema covers the whole structural specification (`schemaCoversStructure`).
* Section 4: the definition of an OWL 2 XML serialization ontology document.
* Section 5: the derivation from the functional syntax (what is checkable about it).
* Section 1: GRDDL and RDF (parameters only).
* Section 6: the media type registration, as data.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-! ## Section 3.2: imports and global conditions -/

/-- The parts of the OWL 2 structural specification (Section 3: "Ontologies") that Sections 3.2
and 4 invoke and that are NOT part of this document:

* `owl2`: `o` is an OWL 2 ontology ("MUST satisfy the conditions on OWL 2 ontologies from
  Section 3"), i.e. structurally correct: the global restrictions and the typing constraints;
* `owl2DL`: `o`, together with its imports closure, is an OWL 2 DL ontology ("Some of these
  conditions involve imported ontologies"). -/
structure OwlConditions where
  owl2 : Ontology → Prop
  owl2DL : Ontology → List Ontology → Prop

/-- The imports closure of an ontology (Section 5: "Get the imports closure of the ontology"),
computed breadth-first from the `Import` IRIs by a loader (a parameter: "OWL imports are not
handled at the XML level, but must be handled separately").  The fuel bounds the number of
documents visited; documents that cannot be loaded are skipped. -/
def importsClosureAux (load : IRI → Option Ontology) :
    Nat → List IRI → List IRI → List Ontology → List Ontology
  | 0, _, _, acc => acc.reverse
  | _ + 1, _, [], acc => acc.reverse
  | f + 1, seen, i :: rest, acc =>
      if seen.contains i then importsClosureAux load f seen rest acc
      else
        match load i with
        | none => importsClosureAux load f (i :: seen) rest acc
        | some o => importsClosureAux load f (i :: seen) (rest ++ o.imports) (o :: acc)

/-- The imports closure of `o`, without `o` itself, with a fuel of `fuel` documents. -/
def importsClosure (load : IRI → Option Ontology) (fuel : Nat) (o : Ontology) : List Ontology :=
  importsClosureAux load fuel [] o.imports []

/-! ## Section 4: the OWL 2 XML serialization ontology document -/

/-- Section 4: "a sequence of Unicode characters ... that can be parsed into an XML document that
conforms to the XML schema defined in this document and adheres to the constraints described in
Section 3": the text parses (parameter `X`), is schema valid, satisfies the prose constraints of
Section 3.1. -/
def IsOwlXmlDocument (P : Params) (X : XmlParser) (text : String) : Prop :=
  ∃ root, X.parse text = some root ∧ SchemaValid P root ∧ ProseOk P root

/-- The ontology document a text denotes (Section 5: resolve IRIs, expand abbreviated IRIs). -/
def documentOf (P : Params) (X : XmlParser) (docBase : IRI) (text : String) : Option OntologyDocument :=
  match X.parse text with
  | some root => (fromXml P docBase root).toOption
  | none => none

/-- Section 3.2: "An OWL 2 ontology written in the XML serialization of OWL 2 MUST satisfy the
conditions on OWL 2 ontologies from Section 3 of the OWL 2 Specification." -/
def IsOwl2XmlOntology (P : Params) (X : XmlParser) (C : OwlConditions) (docBase : IRI)
    (text : String) : Prop :=
  IsOwlXmlDocument P X text ∧ ∃ d, documentOf P X docBase text = some d ∧ C.owl2 d.ontology

/-- Section 3.2: an OWL 2 DL ontology written in the XML serialization MUST satisfy the
conditions on OWL 2 DL ontologies; they involve the imports closure (`load`, `fuel`). -/
def IsOwl2DLXmlOntology (P : Params) (X : XmlParser) (C : OwlConditions) (docBase : IRI)
    (load : IRI → Option Ontology) (fuel : Nat) (text : String) : Prop :=
  IsOwl2XmlOntology P X C docBase text ∧
    ∃ d, documentOf P X docBase text = some d ∧ C.owl2DL d.ontology (importsClosure load fuel d.ontology)

/-- An executable approximation of Section 4 for a given tree: no errors from the schema, the
prose constraints, or the mapping. -/
def treeErrors (P : Params) (docBase : IRI) (root : XNode) : List Err :=
  validateDoc P root ++ proseErrors P root ++
    (match fromXml P docBase root with | .error e => [e] | .ok _ => [])

/-! ## Section 3.3: profiles -/

/-- Section 3.3: "The XML schema presented here covers the entire OWL 2 structural
specification, and thus includes all the features available in OWL 2 profiles."  What is
checkable here: every axiom form of the structural objects (`AxiomBody.keyword`) is a global
element of the schema, and the content model `Axiom` accepts exactly that one element. -/
def axiomKeywords : List String :=
  ["Declaration", "SubClassOf", "EquivalentClasses", "DisjointClasses", "DisjointUnion",
   "SubObjectPropertyOf", "EquivalentObjectProperties", "DisjointObjectProperties",
   "InverseObjectProperties", "ObjectPropertyDomain", "ObjectPropertyRange",
   "FunctionalObjectProperty", "InverseFunctionalObjectProperty", "ReflexiveObjectProperty",
   "IrreflexiveObjectProperty", "SymmetricObjectProperty", "AsymmetricObjectProperty",
   "TransitiveObjectProperty", "SubDataPropertyOf", "EquivalentDataProperties",
   "DisjointDataProperties", "DataPropertyDomain", "DataPropertyRange", "FunctionalDataProperty",
   "DatatypeDefinition", "HasKey", "SameIndividual", "DifferentIndividuals", "ClassAssertion",
   "ObjectPropertyAssertion", "NegativeObjectPropertyAssertion", "DataPropertyAssertion",
   "NegativeDataPropertyAssertion", "AnnotationAssertion", "SubAnnotationPropertyOf",
   "AnnotationPropertyDomain", "AnnotationPropertyRange"]

/-- The element names of the class expression forms. -/
def classExprKeywords : List String :=
  ["Class", "ObjectIntersectionOf", "ObjectUnionOf", "ObjectComplementOf", "ObjectOneOf",
   "ObjectSomeValuesFrom", "ObjectAllValuesFrom", "ObjectHasValue", "ObjectHasSelf",
   "ObjectMinCardinality", "ObjectMaxCardinality", "ObjectExactCardinality",
   "DataSomeValuesFrom", "DataAllValuesFrom", "DataHasValue", "DataMinCardinality",
   "DataMaxCardinality", "DataExactCardinality"]

/-- The element names of the data range forms. -/
def dataRangeKeywords : List String :=
  ["Datatype", "DataIntersectionOf", "DataUnionOf", "DataComplementOf", "DataOneOf",
   "DatatypeRestriction"]

/-- Every keyword is accepted, alone, by the corresponding group of the schema. -/
def schemaCoversStructure : Prop :=
  (∀ k ∈ axiomKeywords, g_Axiom.accepts [k] = true ∧ (elemTypeName k).isSome = true) ∧
  (∀ k ∈ classExprKeywords, g_ClassExpression.accepts [k] = true ∧ (elemTypeName k).isSome = true) ∧
  (∀ k ∈ dataRangeKeywords, g_DataRange.accepts [k] = true ∧ (elemTypeName k).isSome = true)

/-! ## Section 5: the derivation from the functional syntax (informative) -/

/-- "In the case where there are multiple parent classes, only the most useful parents are mapped
into the active type hierarchy. The excluded groups are: Entity, AnnotationSubject,
AnnotationValue." -/
def excludedGroups : List String := ["Entity", "AnnotationSubject", "AnnotationValue"]

/-- "Some groups are mere documentation in the schema, and therefore are not included as types:
axiomAnnotations, ontologyAnnotations, annotationAnnotations." -/
def documentationGroups : List String :=
  ["axiomAnnotations", "ontologyAnnotations", "annotationAnnotations"]

/-- "Each UML class that is intended to be instantiated is mapped to a global element ... Each
such element has an XML Schema type with the same name." -/
def elementsHaveSameNamedType : Prop := (schemaElements.all fun e => e.type == e.name) = true

/-- "Each UML class that is not intended to be instantiated directly ... is mapped to a global
element group ... For all except a select few, there is a corresponding global, abstract XML
Schema type with the same name." -/
def groupsHaveAbstractType : Prop :=
  (schemaGroupNames.all fun g =>
    excludedGroups.contains g || documentationGroups.contains g ||
      ((findType g).map (·.abstract)).getD false) = true

/-- The documentation groups and the excluded groups are not types (the excluded ones have no
type; the documentation ones are not even declared as types). -/
def excludedAreNotAbstractTypes : Prop :=
  ((documentationGroups ++ excludedGroups).all fun g => (findType g).isNone) = true

/-- Section 5, last paragraph: "Each axiom in the XML syntax of OWL 2 contains complete information
about the type of all the entities in it": the kind of an entity is determined by its element
name. -/
theorem entityKind_determined (k k' : EntityKind) (h : k.keyword = k'.keyword) : k = k' := by
  cases k <;> cases k' <;> simp_all [EntityKind.keyword]

/-! ## Section 1: GRDDL and RDF (parameters) -/

/-- RDF terms, locally (the RDF graph of the OWL 2 Mapping to RDF Graphs is another
specification). -/
inductive RdfTerm where
  | iri (i : IRI)
  | bnode (label : String)
  | lit (lexicalForm : String) (datatype : Option IRI) (lang : Option String)
  deriving DecidableEq, Repr

/-- A graph: a list of triples. -/
abbrev RdfGraph := List (RdfTerm × RdfTerm × RdfTerm)

/-- Section 1: "As a notational variant of the functional syntax, every OWL 2 ontology serialized
according to this specification can also be serialized as an RDF document ... A suitable XSLT
stylesheet, along with GRDDL, can allow GRDDL aware software to treat documents serialized as
OWL/XML as if they were serialized as RDF/XML."  The stylesheet is a parameter
(`transform`, a function from the XML tree to an RDF graph), as is the OWL 2 Mapping to RDF
Graphs (`mapping`) and graph equivalence (`same`, isomorphism of blank nodes). -/
structure Grddl where
  transform : XNode → RdfGraph
  mapping : Ontology → RdfGraph
  same : RdfGraph → RdfGraph → Prop

/-- What "treat OWL/XML as if serialized as RDF/XML" means formally: the transformation of the
serialization of an ontology is the RDF mapping of the ontology (the only formal content of the
GRDDL remarks, and of the informative reference OWL-XGX). -/
def Grddl.Faithful (G : Grddl) : Prop :=
  ∀ d : OntologyDocument, G.same (G.transform (toXml d)) (G.mapping d.ontology)

/-! ## Section 6: media type, file extension, Macintosh file type -/

/-- The registration template of Section 6 (all fields that carry data). -/
structure MediaTypeRegistration where
  typeName : String
  subtypeName : String
  requiredParameters : List String
  optionalParameters : List String
  fileExtensions : List String
  macFileType : String
  baseURI : String
  intendedUsage : String
  restrictions : String
  /-- "The syntax of the OWL XML Serialization is expressed over code points in Unicode." -/
  encodingConsiderations : String
  /-- "OWL XML documents are XML documents and thus may have initial strings similar to any XML document." -/
  magicNumbers : String
  interoperabilityConsiderations : String
  publishedSpecification : String
  applications : String
  contact : List String
  changeController : String
  deriving DecidableEq, Repr

/-- Section 6: "The Internet Media Type / MIME Type for the OWL XML Serialization is
application/owl+xml. It is recommended that OWL XML Serialization files have the extension .owx
... file type of TEXT"; Type name `application`, subtype `owl+xml`, required parameters none,
optional parameter `charset`, base URI "As in XML", intended usage COMMON, restrictions none. -/
def owlXmlMediaType : MediaTypeRegistration where
  typeName := "application"
  subtypeName := "owl+xml"
  requiredParameters := []
  optionalParameters := ["charset"]
  fileExtensions := [".owx"]
  macFileType := "TEXT"
  baseURI := "As in XML"
  intendedUsage := "COMMON"
  restrictions := "None"
  encodingConsiderations := "The syntax of the OWL XML Serialization is expressed over code points in Unicode [UNICODE]."
  magicNumbers := "OWL XML documents are XML documents and thus may have initial strings similar to any XML document."
  interoperabilityConsiderations := "There are no known interoperability issues."
  publishedSpecification := "This specification."
  applications := "None at current time."
  contact := ["Ivan Herman, ivan@w3.org", "Sandro Hawke, sandro@w3.org"]
  changeController := "The OWL XML Serialization is the product of the W3C OWL Working Group; W3C reserves change control over this specification."

/-- `type/subtype`. -/
def MediaTypeRegistration.mime (m : MediaTypeRegistration) : String := m.typeName ++ "/" ++ m.subtypeName

/-- The file name ends with `.owx` (all lowercase). -/
def hasRecommendedExtension (fileName : String) : Bool :=
  isPrefixL ".owx".toList.reverse fileName.toList.reverse

end Owl2Verify.SemWeb.Full.OwlXml
