import Owl2Verify.SemWeb.Full.SchemaOrg.Vocab
import Owl2Verify.SemWeb.Full.SchemaOrg.Core

/-!
  Owl2Verify.SemWeb.Full.SchemaOrg.Instance
  The generic model of `Core` instantiated with the vocabulary fragment of `Vocab`, and checks
  of the fragment against the statements of the data model page, the meta-section page and the
  term pages (DataType, the data types, Class, Property, domainIncludes, rangeIncludes,
  inverseOf, supersededBy).  Expected values are taken from those pages, not from the code.
-/

namespace Owl2Verify.SemWeb.Full.SchemaOrg

/-- Nodes of data graphs: vocabulary terms, container membership properties `rdf:_n`, blank
    nodes, and example IRIs (`e k`). -/
inductive Node where
  | t (x : Term)
  | cm (n : Nat)
  | b (k : Nat)
  | e (k : Nat)
  deriving DecidableEq, Repr

/-- Data type classes of the fragment and their lexical checks. -/
def termKind : Term → Option DT.DTKind
  | .Boolean => some .boolean
  | .Text => some .text
  | .URL => some .url
  | .Number => some .number
  | .Integer => some .integer
  | .Float => some .float
  | .Date => some .date
  | .DateTime => some .dateTime
  | .Time => some .time
  | .CssSelectorType => some .cssSelector
  | .XPathType => some .xpath
  | .PronounceableText => some .pronounceableText
  | .Quantity => some .quantity
  | .Distance => some .distance
  | .Duration => some .duration
  | .Energy => some .energy
  | .Mass => some .mass
  | _ => none

/-- The distinguished terms, over `Node`. -/
def VN : Vocab Node where
  rdf_type := .t .rdf_type
  rdfs_Class := .t .rdfs_Class
  rdf_Property := .t .rdf_Property
  rdfs_subClassOf := .t .rdfs_subClassOf
  rdfs_subPropertyOf := .t .rdfs_subPropertyOf
  Class := .t .Class
  Property := .t .Property
  domainIncludes := .t .domainIncludes
  rangeIncludes := .t .rangeIncludes
  inverseOf := .t .inverseOf
  supersededBy := .t .supersededBy
  DataType := .t .DataType
  Thing := .t .Thing
  Text := .t .Text
  URL := .t .URL
  Role := .t .Role
  Enumeration := .t .Enumeration
  rdf_first := .t .rdf_first
  rdf_rest := .t .rdf_rest
  rdf_nil := .t .rdf_nil
  rdf_Seq := .t .rdf_Seq
  rdf_Bag := .t .rdf_Bag
  rdf_Alt := .t .rdf_Alt
  cm := .cm
  dtKind
    | .t x => termKind x
    | _ => none

/-- The fragment's statements over `Node`. -/
def fragmentGraph : List (Node × Node × Node) :=
  fragmentTriples.map fun (a, b, c) => (.t a, .t b, .t c)

/-- The fragment read as a schema (through the reflective reading `Schema.ofGraph`). -/
def frag : Schema Node := Schema.ofGraph VN fragmentGraph

/-- A checker configuration: example IRIs and terms are IRIs, blank nodes are not; text IRIs
    of the form `https://schema.org/X` are resolved for the few terms the examples use. -/
def cfgWith (collections lenient : Bool) : Config Node where
  V := VN
  P := DT.exampleParams
  isIRI
    | .b _ => false
    | _ => true
  resolve
    | "https://schema.org/Book" => some (.t .Book)
    | "https://schema.org/Product" => some (.t .Product)
    | _ => none
  supportsCollections := collections
  lenient := lenient

/-! ## Reflection -/

/-- Writing the schema back as triples and reading it again gives the same schema. -/
theorem frag_roundtrip : Schema.ofGraph VN (frag.toGraph VN) = frag := by decide +kernel

/-- `schema:domainIncludes` "Relates a property to a class": its own domain is Property and its
    range Class; likewise `rangeIncludes`, `inverseOf` (Property to Property), and
    `supersededBy` ("Relates a term (i.e. a property, class or enumeration) to one that
    supersedes it"). -/
theorem reflection_meta :
    frag.domainsOf (.t .domainIncludes) = [.t .Property] ∧
    frag.rangesOf (.t .domainIncludes) = [.t .Class] ∧
    frag.domainsOf (.t .rangeIncludes) = [.t .Property] ∧
    frag.rangesOf (.t .rangeIncludes) = [.t .Class] ∧
    frag.domainsOf (.t .inverseOf) = [.t .Property] ∧
    frag.rangesOf (.t .inverseOf) = [.t .Property] ∧
    frag.domainsOf (.t .supersededBy) = [.t .Class, .t .Enumeration, .t .Property] ∧
    frag.rangesOf (.t .supersededBy) = [.t .Class, .t .Enumeration, .t .Property] := by
  decide +kernel

/-- `schema:Class` "equivalent to rdfs:Class", `schema:Property` "equivalent to rdf:Property";
    both are sub-classes of Intangible (term pages). -/
theorem class_property_equivalences :
    (.Class, .owl_equivalentClass, .rdfs_Class) ∈ fragmentTriples ∧
    (.Property, .owl_equivalentClass, .rdf_Property) ∈ fragmentTriples ∧
    frag.isSubTypeOf (.t .Class) (.t .Intangible) = true ∧
    frag.isSubTypeOf (.t .Property) (.t .Intangible) = true := by
  decide +kernel

/-! ## Data types -/

/-- DataType page, "More specific Data Types": Boolean, Date, DateTime, Number, Quantity, Text,
    Time (the direct instances of `schema:DataType`). -/
theorem direct_dataTypes :
    frag.dataTypes.length = 7 ∧
    ([Term.Boolean, .Date, .DateTime, .Number, .Quantity, .Text, .Time].all fun x =>
      frag.dataTypes.contains (.t x)) = true := by
  decide +kernel

/-- `schema:DataType rdfs:subClassOf rdfs:Class`: data types are classes (DataType is a
    meta-class). -/
theorem dataType_metaclass : frag.isSubTypeOf (.t .DataType) (.t .rdfs_Class) = true := by
  decide +kernel

/-- Breadcrumbs of the term pages: Integer and Float under Number; URL, CssSelectorType,
    XPathType, PronounceableText under Text; Distance, Duration, Energy, Mass under Quantity;
    no data type is under Thing; Enumeration and Role are under Intangible under Thing. -/
theorem datatype_hierarchy :
    ([(Term.Integer, Term.Number), (.Float, .Number), (.URL, .Text), (.CssSelectorType, .Text),
      (.XPathType, .Text), (.PronounceableText, .Text), (.Distance, .Quantity),
      (.Duration, .Quantity), (.Energy, .Quantity), (.Mass, .Quantity),
      (.Enumeration, .Intangible), (.Intangible, .Thing), (.Role, .Intangible)].all fun (a, b) =>
      frag.isSubTypeOf (.t a) (.t b)) = true ∧
    ([Term.Boolean, .Text, .URL, .Number, .Integer, .Float, .Date, .DateTime, .Time,
      .Quantity, .Mass].all fun a => !frag.isSubTypeOf (.t a) (.t .Thing)) = true := by
  decide +kernel

/-- Every class of the fragment is under Thing or under a data type, or is DataType itself:
    the hierarchy has the two roots the term pages show. -/
theorem two_roots :
    (frag.types.all fun c =>
      frag.isSubTypeOf c (.t .Thing) || frag.dataTypes.any (frag.isSubTypeOf c) ||
      c == .t .DataType) = true := by
  decide +kernel

/-- Boolean: True or False. -/
theorem boolean_members :
    (frag.members.filter (·.2 == .t .Boolean)).map (·.1) = [.t .True, .t .False] := by
  decide +kernel

/-! ## Statements of the data model page about particular terms -/

/-- inverseOf: "Inverse properties relate the same pairs of items to each other, but in
    reversed direction" -- the fragment's inverse statements come in pairs. -/
theorem inverseOf_symmetric :
    (frag.inverseOf.all fun (a, b) => frag.inverseOf.contains (b, a)) = true := by
  decide +kernel

/-- Background notes, mainEntity: mainEntity and mainEntityOfPage are inverses; "about is
    similar to mainEntity" (mainEntity is a sub-property of about). -/
theorem mainEntity_facts :
    frag.inverseOf.contains (.t .mainEntity, .t .mainEntityOfPage) = true ∧
    frag.isSubPropOf (.t .mainEntity) (.t .about) = true := by
  decide +kernel

/-- Background notes, identifier: "the various product-related GTIN codes" and sku are
    sub-properties of identifier; "we do not treat isicV4 as a subproperty of identifier". -/
theorem identifier_facts :
    ([Term.sku, .gtin, .gtin8, .gtin12, .gtin13, .gtin14].all fun p =>
      frag.isSubPropOf (.t p) (.t .identifier)) = true ∧
    frag.isSubPropOf (.t .isicV4) (.t .identifier) = false := by
  decide +kernel

/-- `schema:additionalType rdfs:subPropertyOf rdf:type`: "in this case corresponds to the use
    of rdf:type in RDF". -/
theorem additionalType_is_type :
    frag.isSubPropOf (.t .additionalType) (.t .rdf_type) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SchemaOrg
