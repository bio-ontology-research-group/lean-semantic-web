import Owl2Verify.SemWeb.Full.OwlMappingRdf.Syntax
/-!
# OWL 2 Mapping to RDF Graphs: the string form of the reserved IRIs (Section 1)

Section 1: "Full IRIs are abbreviated using the prefixes from the OWL 2 Specification". The
prefixes are those of Table 2 of the Structural Specification (`rdf:`, `rdfs:`, `xsd:`, `owl:`).
In the model IRIs are numbers; the numbers below 1000 are the reserved vocabulary the Mapping
uses. `reservedName` gives the abbreviated IRI of each of them and `expandAbbreviated` expands
an abbreviated IRI with the prefix table to the full IRI.
-/
namespace Owl2Verify.SemWeb.Full.OwlMappingRdf

/-- Table 2 of the Structural Specification: the standard prefix names and their prefix IRIs. -/
def prefixTable : List (String × String) :=
  [("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("owl", "http://www.w3.org/2002/07/owl#")]

/-- The abbreviated IRI `pre:local` expanded with the prefix table. -/
def expandAbbreviated (s : String) : Option String :=
  match s.toList.span (fun c => c != ':') with
  | (pre, ':' :: loc) =>
    if loc.contains ':' then none
    else (prefixTable.lookup (String.ofList pre)).map (· ++ String.ofList loc)
  | _ => none

/-- The abbreviated name of a reserved IRI (the IRIs the Mapping names; the numbers 125 to 148
are the other datatypes of the OWL 2 datatype map in the order of the comment on `xsdOther`). -/
def reservedName : IRI → Option String
  | ⟨1⟩ => some "rdf:type"
  | ⟨2⟩ => some "rdf:first"
  | ⟨3⟩ => some "rdf:rest"
  | ⟨4⟩ => some "rdf:nil"
  | ⟨5⟩ => some "rdf:List"
  | ⟨6⟩ => some "rdf:Property"
  | ⟨7⟩ => some "rdf:PlainLiteral"
  | ⟨8⟩ => some "rdf:XMLLiteral"
  | ⟨10⟩ => some "rdfs:subClassOf"
  | ⟨11⟩ => some "rdfs:subPropertyOf"
  | ⟨12⟩ => some "rdfs:domain"
  | ⟨13⟩ => some "rdfs:range"
  | ⟨14⟩ => some "rdfs:Class"
  | ⟨15⟩ => some "rdfs:Datatype"
  | ⟨16⟩ => some "rdfs:Literal"
  | ⟨17⟩ => some "rdfs:label"
  | ⟨18⟩ => some "rdfs:comment"
  | ⟨19⟩ => some "rdfs:seeAlso"
  | ⟨20⟩ => some "rdfs:isDefinedBy"
  | ⟨30⟩ => some "owl:Ontology"
  | ⟨31⟩ => some "owl:imports"
  | ⟨32⟩ => some "owl:versionIRI"
  | ⟨33⟩ => some "owl:Class"
  | ⟨34⟩ => some "owl:ObjectProperty"
  | ⟨35⟩ => some "owl:DatatypeProperty"
  | ⟨36⟩ => some "owl:AnnotationProperty"
  | ⟨37⟩ => some "owl:NamedIndividual"
  | ⟨38⟩ => some "owl:OntologyProperty"
  | ⟨39⟩ => some "owl:Restriction"
  | ⟨40⟩ => some "owl:DataRange"
  | ⟨41⟩ => some "owl:Axiom"
  | ⟨42⟩ => some "owl:Annotation"
  | ⟨43⟩ => some "owl:annotatedSource"
  | ⟨44⟩ => some "owl:annotatedProperty"
  | ⟨45⟩ => some "owl:annotatedTarget"
  | ⟨46⟩ => some "owl:AllDisjointClasses"
  | ⟨47⟩ => some "owl:AllDisjointProperties"
  | ⟨48⟩ => some "owl:AllDifferent"
  | ⟨49⟩ => some "owl:NegativePropertyAssertion"
  | ⟨50⟩ => some "owl:members"
  | ⟨51⟩ => some "owl:distinctMembers"
  | ⟨52⟩ => some "owl:sourceIndividual"
  | ⟨53⟩ => some "owl:assertionProperty"
  | ⟨54⟩ => some "owl:targetIndividual"
  | ⟨55⟩ => some "owl:targetValue"
  | ⟨56⟩ => some "owl:inverseOf"
  | ⟨57⟩ => some "owl:intersectionOf"
  | ⟨58⟩ => some "owl:unionOf"
  | ⟨59⟩ => some "owl:complementOf"
  | ⟨60⟩ => some "owl:datatypeComplementOf"
  | ⟨61⟩ => some "owl:oneOf"
  | ⟨62⟩ => some "owl:onDatatype"
  | ⟨63⟩ => some "owl:withRestrictions"
  | ⟨64⟩ => some "owl:onProperty"
  | ⟨65⟩ => some "owl:onProperties"
  | ⟨66⟩ => some "owl:someValuesFrom"
  | ⟨67⟩ => some "owl:allValuesFrom"
  | ⟨68⟩ => some "owl:hasValue"
  | ⟨69⟩ => some "owl:hasSelf"
  | ⟨70⟩ => some "owl:minCardinality"
  | ⟨71⟩ => some "owl:maxCardinality"
  | ⟨72⟩ => some "owl:cardinality"
  | ⟨73⟩ => some "owl:minQualifiedCardinality"
  | ⟨74⟩ => some "owl:maxQualifiedCardinality"
  | ⟨75⟩ => some "owl:qualifiedCardinality"
  | ⟨76⟩ => some "owl:onClass"
  | ⟨77⟩ => some "owl:onDataRange"
  | ⟨78⟩ => some "owl:equivalentClass"
  | ⟨79⟩ => some "owl:disjointWith"
  | ⟨80⟩ => some "owl:disjointUnionOf"
  | ⟨81⟩ => some "owl:propertyChainAxiom"
  | ⟨82⟩ => some "owl:equivalentProperty"
  | ⟨83⟩ => some "owl:propertyDisjointWith"
  | ⟨84⟩ => some "owl:FunctionalProperty"
  | ⟨85⟩ => some "owl:InverseFunctionalProperty"
  | ⟨86⟩ => some "owl:ReflexiveProperty"
  | ⟨87⟩ => some "owl:IrreflexiveProperty"
  | ⟨88⟩ => some "owl:SymmetricProperty"
  | ⟨89⟩ => some "owl:AsymmetricProperty"
  | ⟨90⟩ => some "owl:TransitiveProperty"
  | ⟨91⟩ => some "owl:hasKey"
  | ⟨92⟩ => some "owl:sameAs"
  | ⟨93⟩ => some "owl:differentFrom"
  | ⟨94⟩ => some "owl:DeprecatedClass"
  | ⟨95⟩ => some "owl:DeprecatedProperty"
  | ⟨96⟩ => some "owl:deprecated"
  | ⟨97⟩ => some "owl:Thing"
  | ⟨98⟩ => some "owl:Nothing"
  | ⟨99⟩ => some "owl:topObjectProperty"
  | ⟨100⟩ => some "owl:bottomObjectProperty"
  | ⟨101⟩ => some "owl:topDataProperty"
  | ⟨102⟩ => some "owl:bottomDataProperty"
  | ⟨103⟩ => some "owl:versionInfo"
  | ⟨104⟩ => some "owl:priorVersion"
  | ⟨105⟩ => some "owl:backwardCompatibleWith"
  | ⟨106⟩ => some "owl:incompatibleWith"
  | ⟨107⟩ => some "owl:real"
  | ⟨108⟩ => some "owl:rational"
  | ⟨120⟩ => some "xsd:boolean"
  | ⟨121⟩ => some "xsd:nonNegativeInteger"
  | ⟨122⟩ => some "xsd:integer"
  | ⟨123⟩ => some "xsd:decimal"
  | ⟨124⟩ => some "xsd:string"
  | ⟨125⟩ => some "xsd:double"
  | ⟨126⟩ => some "xsd:float"
  | ⟨127⟩ => some "xsd:nonPositiveInteger"
  | ⟨128⟩ => some "xsd:positiveInteger"
  | ⟨129⟩ => some "xsd:negativeInteger"
  | ⟨130⟩ => some "xsd:long"
  | ⟨131⟩ => some "xsd:int"
  | ⟨132⟩ => some "xsd:short"
  | ⟨133⟩ => some "xsd:byte"
  | ⟨134⟩ => some "xsd:unsignedLong"
  | ⟨135⟩ => some "xsd:unsignedInt"
  | ⟨136⟩ => some "xsd:unsignedShort"
  | ⟨137⟩ => some "xsd:unsignedByte"
  | ⟨138⟩ => some "xsd:normalizedString"
  | ⟨139⟩ => some "xsd:token"
  | ⟨140⟩ => some "xsd:language"
  | ⟨141⟩ => some "xsd:Name"
  | ⟨142⟩ => some "xsd:NCName"
  | ⟨143⟩ => some "xsd:NMTOKEN"
  | ⟨144⟩ => some "xsd:hexBinary"
  | ⟨145⟩ => some "xsd:base64Binary"
  | ⟨146⟩ => some "xsd:anyURI"
  | ⟨147⟩ => some "xsd:dateTime"
  | ⟨148⟩ => some "xsd:dateTimeStamp"
  | ⟨160⟩ => some "xsd:minInclusive"
  | ⟨161⟩ => some "xsd:maxInclusive"
  | _ => none

/-- The full IRI of a reserved IRI: the abbreviation expanded with the prefix table. -/
def reservedFull (i : IRI) : Option String := (reservedName i).bind expandAbbreviated

theorem expand_examples :
    expandAbbreviated "owl:Class" = some "http://www.w3.org/2002/07/owl#Class" ∧
    expandAbbreviated "rdf:first" = some "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" ∧
    expandAbbreviated "rdfs:subClassOf" = some "http://www.w3.org/2000/01/rdf-schema#subClassOf" ∧
    expandAbbreviated "xsd:integer" = some "http://www.w3.org/2001/XMLSchema#integer" ∧
    expandAbbreviated "ex:foo" = none := by decide +kernel

/-- Different reserved IRIs have different names, every named reserved IRI has a full IRI, and
no number from 200 to 999 is named (checked for the numbers below 1000). -/
theorem reserved_injective_and_total :
    (List.range 200).all (fun a => (List.range 200).all (fun b =>
      match reservedName ⟨a⟩, reservedName ⟨b⟩ with
      | some x, some y => !(x == y) || a == b
      | _, _ => true)) = true ∧
    (List.range 200).all (fun a => (reservedName ⟨a⟩).isNone || (reservedFull ⟨a⟩).isSome) = true ∧
    (List.range 800).all (fun a => (reservedName ⟨a + 200⟩).isNone) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlMappingRdf
