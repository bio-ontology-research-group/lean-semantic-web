/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Vocab

  OWL 2 Web Ontology Language RDF-Based Semantics (Second Edition),
  W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-rdf-based-semantics/ .

  Part 1 of the complete translation: Section 2 (syntax: generalized RDF graphs),
  Section 3 (standard prefixes, vocabulary, datatype names, facet names), and the RDF / RDFS
  vocabularies and axiomatic triples of the RDF Semantics (W3C Recommendation 10 February
  2004, https://www.w3.org/TR/2004/REC-rdf-mt-20040210/), on which this specification is built
  ("the complete definition of the OWL 2 RDF-Based Semantics is given by the combination of
  both the RDF Semantics document and the document at hand", Section 1).

  Coverage: audit/semweb/coverage/owl-rdf-based.md.
-/
namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

/-! ## Section 3.1: standard prefix names -/

/-- Table 3.1: the standard prefix names. -/
inductive Pfx where
  | owl
  | rdf
  | rdfs
  | xsd
  deriving DecidableEq, Repr

/-- Table 3.1: Standard Prefixes (prefix name, prefix IRI). -/
def standardPrefixes : List (Pfx × String) :=
  [(.owl, "http://www.w3.org/2002/07/owl#"),
   (.rdf, "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   (.rdfs, "http://www.w3.org/2000/01/rdf-schema#"),
   (.xsd, "http://www.w3.org/2001/XMLSchema#")]

/-- A prefix is standard if Table 3.1 lists it. -/
def Pfx.isStandard (p : Pfx) : Bool := standardPrefixes.any (fun q => q.1 == p)

/-! ## Section 3.2 - 3.4 and RDF / RDFS vocabularies (enumerations) -/

/-- RDF vocabulary (RDF Semantics 2004, Section 3.1), except `rdf:_n` (see `IRI.cmp`) and `rdf:XMLLiteral` / `rdf:PlainLiteral` (datatype names, Table 3.3) and `rdf:langRange` (facet name, Table 3.4). -/
inductive RdfV where
  | «type»
  | «Property»
  | «nil»
  | «List»
  | «Statement»
  | «subject»
  | «predicate»
  | «object»
  | «first»
  | «rest»
  | «Seq»
  | «Bag»
  | «Alt»
  | «value»
  deriving DecidableEq, Repr

/-- All constructors of `RdfV`, in the order of the specification table. -/
def RdfV.all : _root_.List RdfV :=
  [.«type», .«Property», .«nil», .«List», .«Statement», .«subject», .«predicate», .«object», .«first», .«rest», .«Seq», .«Bag», .«Alt», .«value»]

/-- Prefixed name as printed in the specification. -/
def RdfV.name : RdfV → _root_.String
  | .«type» => "rdf:type"
  | .«Property» => "rdf:Property"
  | .«nil» => "rdf:nil"
  | .«List» => "rdf:List"
  | .«Statement» => "rdf:Statement"
  | .«subject» => "rdf:subject"
  | .«predicate» => "rdf:predicate"
  | .«object» => "rdf:object"
  | .«first» => "rdf:first"
  | .«rest» => "rdf:rest"
  | .«Seq» => "rdf:Seq"
  | .«Bag» => "rdf:Bag"
  | .«Alt» => "rdf:Alt"
  | .«value» => "rdf:value"

/-- Prefix of the name (Table 3.1). -/
def RdfV.pfx : RdfV → Pfx
  | .«type» => .rdf
  | .«Property» => .rdf
  | .«nil» => .rdf
  | .«List» => .rdf
  | .«Statement» => .rdf
  | .«subject» => .rdf
  | .«predicate» => .rdf
  | .«object» => .rdf
  | .«first» => .rdf
  | .«rest» => .rdf
  | .«Seq» => .rdf
  | .«Bag» => .rdf
  | .«Alt» => .rdf
  | .«value» => .rdf

/-- RDFS vocabulary (RDF Semantics 2004, Section 4.1). -/
inductive RdfsV where
  | «domain»
  | «range»
  | «Resource»
  | «Literal»
  | «Datatype»
  | «Class»
  | «subClassOf»
  | «subPropertyOf»
  | «member»
  | «Container»
  | «ContainerMembershipProperty»
  | «comment»
  | «seeAlso»
  | «isDefinedBy»
  | «label»
  deriving DecidableEq, Repr

/-- All constructors of `RdfsV`, in the order of the specification table. -/
def RdfsV.all : _root_.List RdfsV :=
  [.«domain», .«range», .«Resource», .«Literal», .«Datatype», .«Class», .«subClassOf», .«subPropertyOf», .«member», .«Container», .«ContainerMembershipProperty», .«comment», .«seeAlso», .«isDefinedBy», .«label»]

/-- Prefixed name as printed in the specification. -/
def RdfsV.name : RdfsV → _root_.String
  | .«domain» => "rdfs:domain"
  | .«range» => "rdfs:range"
  | .«Resource» => "rdfs:Resource"
  | .«Literal» => "rdfs:Literal"
  | .«Datatype» => "rdfs:Datatype"
  | .«Class» => "rdfs:Class"
  | .«subClassOf» => "rdfs:subClassOf"
  | .«subPropertyOf» => "rdfs:subPropertyOf"
  | .«member» => "rdfs:member"
  | .«Container» => "rdfs:Container"
  | .«ContainerMembershipProperty» => "rdfs:ContainerMembershipProperty"
  | .«comment» => "rdfs:comment"
  | .«seeAlso» => "rdfs:seeAlso"
  | .«isDefinedBy» => "rdfs:isDefinedBy"
  | .«label» => "rdfs:label"

/-- Prefix of the name (Table 3.1). -/
def RdfsV.pfx : RdfsV → Pfx
  | .«domain» => .rdfs
  | .«range» => .rdfs
  | .«Resource» => .rdfs
  | .«Literal» => .rdfs
  | .«Datatype» => .rdfs
  | .«Class» => .rdfs
  | .«subClassOf» => .rdfs
  | .«subPropertyOf» => .rdfs
  | .«member» => .rdfs
  | .«Container» => .rdfs
  | .«ContainerMembershipProperty» => .rdfs
  | .«comment» => .rdfs
  | .«seeAlso» => .rdfs
  | .«isDefinedBy» => .rdfs
  | .«label» => .rdfs

/-- Table 3.2: OWL 2 RDF-Based Vocabulary (77 IRIs, without datatype and facet names). -/
inductive OwlV where
  | «AllDifferent»
  | «AllDisjointClasses»
  | «AllDisjointProperties»
  | «allValuesFrom»
  | «annotatedProperty»
  | «annotatedSource»
  | «annotatedTarget»
  | «Annotation»
  | «AnnotationProperty»
  | «assertionProperty»
  | «AsymmetricProperty»
  | «Axiom»
  | «backwardCompatibleWith»
  | «bottomDataProperty»
  | «bottomObjectProperty»
  | «cardinality»
  | «Class»
  | «complementOf»
  | «DataRange»
  | «datatypeComplementOf»
  | «DatatypeProperty»
  | «deprecated»
  | «DeprecatedClass»
  | «DeprecatedProperty»
  | «differentFrom»
  | «disjointUnionOf»
  | «disjointWith»
  | «distinctMembers»
  | «equivalentClass»
  | «equivalentProperty»
  | «FunctionalProperty»
  | «hasKey»
  | «hasSelf»
  | «hasValue»
  | «imports»
  | «incompatibleWith»
  | «intersectionOf»
  | «InverseFunctionalProperty»
  | «inverseOf»
  | «IrreflexiveProperty»
  | «maxCardinality»
  | «maxQualifiedCardinality»
  | «members»
  | «minCardinality»
  | «minQualifiedCardinality»
  | «NamedIndividual»
  | «NegativePropertyAssertion»
  | «Nothing»
  | «ObjectProperty»
  | «onClass»
  | «onDataRange»
  | «onDatatype»
  | «oneOf»
  | «onProperty»
  | «onProperties»
  | «Ontology»
  | «OntologyProperty»
  | «priorVersion»
  | «propertyChainAxiom»
  | «propertyDisjointWith»
  | «qualifiedCardinality»
  | «ReflexiveProperty»
  | «Restriction»
  | «sameAs»
  | «someValuesFrom»
  | «sourceIndividual»
  | «SymmetricProperty»
  | «targetIndividual»
  | «targetValue»
  | «Thing»
  | «topDataProperty»
  | «topObjectProperty»
  | «TransitiveProperty»
  | «unionOf»
  | «versionInfo»
  | «versionIRI»
  | «withRestrictions»
  deriving DecidableEq, Repr

/-- All constructors of `OwlV`, in the order of the specification table. -/
def OwlV.all : _root_.List OwlV :=
  [.«AllDifferent», .«AllDisjointClasses», .«AllDisjointProperties», .«allValuesFrom», .«annotatedProperty», .«annotatedSource», .«annotatedTarget», .«Annotation», .«AnnotationProperty», .«assertionProperty», .«AsymmetricProperty», .«Axiom», .«backwardCompatibleWith», .«bottomDataProperty», .«bottomObjectProperty», .«cardinality», .«Class», .«complementOf», .«DataRange», .«datatypeComplementOf», .«DatatypeProperty», .«deprecated», .«DeprecatedClass», .«DeprecatedProperty», .«differentFrom», .«disjointUnionOf», .«disjointWith», .«distinctMembers», .«equivalentClass», .«equivalentProperty», .«FunctionalProperty», .«hasKey», .«hasSelf», .«hasValue», .«imports», .«incompatibleWith», .«intersectionOf», .«InverseFunctionalProperty», .«inverseOf», .«IrreflexiveProperty», .«maxCardinality», .«maxQualifiedCardinality», .«members», .«minCardinality», .«minQualifiedCardinality», .«NamedIndividual», .«NegativePropertyAssertion», .«Nothing», .«ObjectProperty», .«onClass», .«onDataRange», .«onDatatype», .«oneOf», .«onProperty», .«onProperties», .«Ontology», .«OntologyProperty», .«priorVersion», .«propertyChainAxiom», .«propertyDisjointWith», .«qualifiedCardinality», .«ReflexiveProperty», .«Restriction», .«sameAs», .«someValuesFrom», .«sourceIndividual», .«SymmetricProperty», .«targetIndividual», .«targetValue», .«Thing», .«topDataProperty», .«topObjectProperty», .«TransitiveProperty», .«unionOf», .«versionInfo», .«versionIRI», .«withRestrictions»]

/-- Prefixed name as printed in the specification. -/
def OwlV.name : OwlV → _root_.String
  | .«AllDifferent» => "owl:AllDifferent"
  | .«AllDisjointClasses» => "owl:AllDisjointClasses"
  | .«AllDisjointProperties» => "owl:AllDisjointProperties"
  | .«allValuesFrom» => "owl:allValuesFrom"
  | .«annotatedProperty» => "owl:annotatedProperty"
  | .«annotatedSource» => "owl:annotatedSource"
  | .«annotatedTarget» => "owl:annotatedTarget"
  | .«Annotation» => "owl:Annotation"
  | .«AnnotationProperty» => "owl:AnnotationProperty"
  | .«assertionProperty» => "owl:assertionProperty"
  | .«AsymmetricProperty» => "owl:AsymmetricProperty"
  | .«Axiom» => "owl:Axiom"
  | .«backwardCompatibleWith» => "owl:backwardCompatibleWith"
  | .«bottomDataProperty» => "owl:bottomDataProperty"
  | .«bottomObjectProperty» => "owl:bottomObjectProperty"
  | .«cardinality» => "owl:cardinality"
  | .«Class» => "owl:Class"
  | .«complementOf» => "owl:complementOf"
  | .«DataRange» => "owl:DataRange"
  | .«datatypeComplementOf» => "owl:datatypeComplementOf"
  | .«DatatypeProperty» => "owl:DatatypeProperty"
  | .«deprecated» => "owl:deprecated"
  | .«DeprecatedClass» => "owl:DeprecatedClass"
  | .«DeprecatedProperty» => "owl:DeprecatedProperty"
  | .«differentFrom» => "owl:differentFrom"
  | .«disjointUnionOf» => "owl:disjointUnionOf"
  | .«disjointWith» => "owl:disjointWith"
  | .«distinctMembers» => "owl:distinctMembers"
  | .«equivalentClass» => "owl:equivalentClass"
  | .«equivalentProperty» => "owl:equivalentProperty"
  | .«FunctionalProperty» => "owl:FunctionalProperty"
  | .«hasKey» => "owl:hasKey"
  | .«hasSelf» => "owl:hasSelf"
  | .«hasValue» => "owl:hasValue"
  | .«imports» => "owl:imports"
  | .«incompatibleWith» => "owl:incompatibleWith"
  | .«intersectionOf» => "owl:intersectionOf"
  | .«InverseFunctionalProperty» => "owl:InverseFunctionalProperty"
  | .«inverseOf» => "owl:inverseOf"
  | .«IrreflexiveProperty» => "owl:IrreflexiveProperty"
  | .«maxCardinality» => "owl:maxCardinality"
  | .«maxQualifiedCardinality» => "owl:maxQualifiedCardinality"
  | .«members» => "owl:members"
  | .«minCardinality» => "owl:minCardinality"
  | .«minQualifiedCardinality» => "owl:minQualifiedCardinality"
  | .«NamedIndividual» => "owl:NamedIndividual"
  | .«NegativePropertyAssertion» => "owl:NegativePropertyAssertion"
  | .«Nothing» => "owl:Nothing"
  | .«ObjectProperty» => "owl:ObjectProperty"
  | .«onClass» => "owl:onClass"
  | .«onDataRange» => "owl:onDataRange"
  | .«onDatatype» => "owl:onDatatype"
  | .«oneOf» => "owl:oneOf"
  | .«onProperty» => "owl:onProperty"
  | .«onProperties» => "owl:onProperties"
  | .«Ontology» => "owl:Ontology"
  | .«OntologyProperty» => "owl:OntologyProperty"
  | .«priorVersion» => "owl:priorVersion"
  | .«propertyChainAxiom» => "owl:propertyChainAxiom"
  | .«propertyDisjointWith» => "owl:propertyDisjointWith"
  | .«qualifiedCardinality» => "owl:qualifiedCardinality"
  | .«ReflexiveProperty» => "owl:ReflexiveProperty"
  | .«Restriction» => "owl:Restriction"
  | .«sameAs» => "owl:sameAs"
  | .«someValuesFrom» => "owl:someValuesFrom"
  | .«sourceIndividual» => "owl:sourceIndividual"
  | .«SymmetricProperty» => "owl:SymmetricProperty"
  | .«targetIndividual» => "owl:targetIndividual"
  | .«targetValue» => "owl:targetValue"
  | .«Thing» => "owl:Thing"
  | .«topDataProperty» => "owl:topDataProperty"
  | .«topObjectProperty» => "owl:topObjectProperty"
  | .«TransitiveProperty» => "owl:TransitiveProperty"
  | .«unionOf» => "owl:unionOf"
  | .«versionInfo» => "owl:versionInfo"
  | .«versionIRI» => "owl:versionIRI"
  | .«withRestrictions» => "owl:withRestrictions"

/-- Prefix of the name (Table 3.1). -/
def OwlV.pfx : OwlV → Pfx
  | .«AllDifferent» => .owl
  | .«AllDisjointClasses» => .owl
  | .«AllDisjointProperties» => .owl
  | .«allValuesFrom» => .owl
  | .«annotatedProperty» => .owl
  | .«annotatedSource» => .owl
  | .«annotatedTarget» => .owl
  | .«Annotation» => .owl
  | .«AnnotationProperty» => .owl
  | .«assertionProperty» => .owl
  | .«AsymmetricProperty» => .owl
  | .«Axiom» => .owl
  | .«backwardCompatibleWith» => .owl
  | .«bottomDataProperty» => .owl
  | .«bottomObjectProperty» => .owl
  | .«cardinality» => .owl
  | .«Class» => .owl
  | .«complementOf» => .owl
  | .«DataRange» => .owl
  | .«datatypeComplementOf» => .owl
  | .«DatatypeProperty» => .owl
  | .«deprecated» => .owl
  | .«DeprecatedClass» => .owl
  | .«DeprecatedProperty» => .owl
  | .«differentFrom» => .owl
  | .«disjointUnionOf» => .owl
  | .«disjointWith» => .owl
  | .«distinctMembers» => .owl
  | .«equivalentClass» => .owl
  | .«equivalentProperty» => .owl
  | .«FunctionalProperty» => .owl
  | .«hasKey» => .owl
  | .«hasSelf» => .owl
  | .«hasValue» => .owl
  | .«imports» => .owl
  | .«incompatibleWith» => .owl
  | .«intersectionOf» => .owl
  | .«InverseFunctionalProperty» => .owl
  | .«inverseOf» => .owl
  | .«IrreflexiveProperty» => .owl
  | .«maxCardinality» => .owl
  | .«maxQualifiedCardinality» => .owl
  | .«members» => .owl
  | .«minCardinality» => .owl
  | .«minQualifiedCardinality» => .owl
  | .«NamedIndividual» => .owl
  | .«NegativePropertyAssertion» => .owl
  | .«Nothing» => .owl
  | .«ObjectProperty» => .owl
  | .«onClass» => .owl
  | .«onDataRange» => .owl
  | .«onDatatype» => .owl
  | .«oneOf» => .owl
  | .«onProperty» => .owl
  | .«onProperties» => .owl
  | .«Ontology» => .owl
  | .«OntologyProperty» => .owl
  | .«priorVersion» => .owl
  | .«propertyChainAxiom» => .owl
  | .«propertyDisjointWith» => .owl
  | .«qualifiedCardinality» => .owl
  | .«ReflexiveProperty» => .owl
  | .«Restriction» => .owl
  | .«sameAs» => .owl
  | .«someValuesFrom» => .owl
  | .«sourceIndividual» => .owl
  | .«SymmetricProperty» => .owl
  | .«targetIndividual» => .owl
  | .«targetValue» => .owl
  | .«Thing» => .owl
  | .«topDataProperty» => .owl
  | .«topObjectProperty» => .owl
  | .«TransitiveProperty» => .owl
  | .«unionOf» => .owl
  | .«versionInfo» => .owl
  | .«versionIRI» => .owl
  | .«withRestrictions» => .owl

/-- Table 3.3: Datatypes of the OWL 2 RDF-Based Semantics (33 IRIs). -/
inductive DtName where
  | «anyURI»
  | «base64Binary»
  | «boolean»
  | «byte»
  | «dateTime»
  | «dateTimeStamp»
  | «decimal»
  | «double»
  | «float»
  | «hexBinary»
  | «int»
  | «integer»
  | «language»
  | «long»
  | «Name»
  | «NCName»
  | «negativeInteger»
  | «NMTOKEN»
  | «nonNegativeInteger»
  | «nonPositiveInteger»
  | «normalizedString»
  | «PlainLiteral»
  | «positiveInteger»
  | «rational»
  | «real»
  | «short»
  | «string»
  | «token»
  | «unsignedByte»
  | «unsignedInt»
  | «unsignedLong»
  | «unsignedShort»
  | «XMLLiteral»
  deriving DecidableEq, Repr

/-- All constructors of `DtName`, in the order of the specification table. -/
def DtName.all : _root_.List DtName :=
  [.«anyURI», .«base64Binary», .«boolean», .«byte», .«dateTime», .«dateTimeStamp», .«decimal», .«double», .«float», .«hexBinary», .«int», .«integer», .«language», .«long», .«Name», .«NCName», .«negativeInteger», .«NMTOKEN», .«nonNegativeInteger», .«nonPositiveInteger», .«normalizedString», .«PlainLiteral», .«positiveInteger», .«rational», .«real», .«short», .«string», .«token», .«unsignedByte», .«unsignedInt», .«unsignedLong», .«unsignedShort», .«XMLLiteral»]

/-- Prefixed name as printed in the specification. -/
def DtName.name : DtName → _root_.String
  | .«anyURI» => "xsd:anyURI"
  | .«base64Binary» => "xsd:base64Binary"
  | .«boolean» => "xsd:boolean"
  | .«byte» => "xsd:byte"
  | .«dateTime» => "xsd:dateTime"
  | .«dateTimeStamp» => "xsd:dateTimeStamp"
  | .«decimal» => "xsd:decimal"
  | .«double» => "xsd:double"
  | .«float» => "xsd:float"
  | .«hexBinary» => "xsd:hexBinary"
  | .«int» => "xsd:int"
  | .«integer» => "xsd:integer"
  | .«language» => "xsd:language"
  | .«long» => "xsd:long"
  | .«Name» => "xsd:Name"
  | .«NCName» => "xsd:NCName"
  | .«negativeInteger» => "xsd:negativeInteger"
  | .«NMTOKEN» => "xsd:NMTOKEN"
  | .«nonNegativeInteger» => "xsd:nonNegativeInteger"
  | .«nonPositiveInteger» => "xsd:nonPositiveInteger"
  | .«normalizedString» => "xsd:normalizedString"
  | .«PlainLiteral» => "rdf:PlainLiteral"
  | .«positiveInteger» => "xsd:positiveInteger"
  | .«rational» => "owl:rational"
  | .«real» => "owl:real"
  | .«short» => "xsd:short"
  | .«string» => "xsd:string"
  | .«token» => "xsd:token"
  | .«unsignedByte» => "xsd:unsignedByte"
  | .«unsignedInt» => "xsd:unsignedInt"
  | .«unsignedLong» => "xsd:unsignedLong"
  | .«unsignedShort» => "xsd:unsignedShort"
  | .«XMLLiteral» => "rdf:XMLLiteral"

/-- Prefix of the name (Table 3.1). -/
def DtName.pfx : DtName → Pfx
  | .«anyURI» => .xsd
  | .«base64Binary» => .xsd
  | .«boolean» => .xsd
  | .«byte» => .xsd
  | .«dateTime» => .xsd
  | .«dateTimeStamp» => .xsd
  | .«decimal» => .xsd
  | .«double» => .xsd
  | .«float» => .xsd
  | .«hexBinary» => .xsd
  | .«int» => .xsd
  | .«integer» => .xsd
  | .«language» => .xsd
  | .«long» => .xsd
  | .«Name» => .xsd
  | .«NCName» => .xsd
  | .«negativeInteger» => .xsd
  | .«NMTOKEN» => .xsd
  | .«nonNegativeInteger» => .xsd
  | .«nonPositiveInteger» => .xsd
  | .«normalizedString» => .xsd
  | .«PlainLiteral» => .rdf
  | .«positiveInteger» => .xsd
  | .«rational» => .owl
  | .«real» => .owl
  | .«short» => .xsd
  | .«string» => .xsd
  | .«token» => .xsd
  | .«unsignedByte» => .xsd
  | .«unsignedInt» => .xsd
  | .«unsignedLong» => .xsd
  | .«unsignedShort» => .xsd
  | .«XMLLiteral» => .rdf

/-- Table 3.4: Facets of the OWL 2 RDF-Based Semantics (9 IRIs). -/
inductive FacetName where
  | «langRange»
  | «length»
  | «maxExclusive»
  | «maxInclusive»
  | «maxLength»
  | «minExclusive»
  | «minInclusive»
  | «minLength»
  | «pattern»
  deriving DecidableEq, Repr

/-- All constructors of `FacetName`, in the order of the specification table. -/
def FacetName.all : _root_.List FacetName :=
  [.«langRange», .«length», .«maxExclusive», .«maxInclusive», .«maxLength», .«minExclusive», .«minInclusive», .«minLength», .«pattern»]

/-- Prefixed name as printed in the specification. -/
def FacetName.name : FacetName → _root_.String
  | .«langRange» => "rdf:langRange"
  | .«length» => "xsd:length"
  | .«maxExclusive» => "xsd:maxExclusive"
  | .«maxInclusive» => "xsd:maxInclusive"
  | .«maxLength» => "xsd:maxLength"
  | .«minExclusive» => "xsd:minExclusive"
  | .«minInclusive» => "xsd:minInclusive"
  | .«minLength» => "xsd:minLength"
  | .«pattern» => "xsd:pattern"

/-- Prefix of the name (Table 3.1). -/
def FacetName.pfx : FacetName → Pfx
  | .«langRange» => .rdf
  | .«length» => .xsd
  | .«maxExclusive» => .xsd
  | .«maxInclusive» => .xsd
  | .«maxLength» => .xsd
  | .«minExclusive» => .xsd
  | .«minInclusive» => .xsd
  | .«minLength» => .xsd
  | .«pattern» => .xsd

/-- An IRI. Section 2.1: "this document uses an extended notion of an RDF graph by allowing
the RDF triples in an RDF graph to contain arbitrary IRIs".
Modelling: the reserved vocabularies are enumerated; `cmp n` is the container membership
property `rdf:_(n+1)`; every other IRI is `ex n`. IRI syntax (RFC 3987) is not modelled. -/
inductive IRI where
  | rdf (v : RdfV)
  | cmp (n : Nat)
  | rdfs (v : RdfsV)
  | owl (v : OwlV)
  | dt (d : DtName)
  | facet (f : FacetName)
  | ex (n : Nat)
  deriving DecidableEq, Repr

/-- Prefixed name of an IRI (Section 2.1 convention "prefix:localpart"). -/
def IRI.name : IRI → String
  | .rdf v => v.name
  | .cmp n => "rdf:_" ++ toString (n + 1)
  | .rdfs v => v.name
  | .owl v => v.name
  | .dt d => d.name
  | .facet f => f.name
  | .ex n => "ex:" ++ toString n


/-! ### Section 2.1: syntax (generalized RDF graphs) -/

/-- A literal (RDF Concepts 6.5): plain literal with optional language tag, or typed
literal `"s"^^u`. -/
inductive Literal where
  | plain (s : String) (lang : Option String)
  | typed (s : String) (dt : IRI)
  deriving DecidableEq, Repr

/-- An RDF term: IRI, blank node, or literal. -/
inductive Term where
  | iri (u : IRI)
  | blank (b : Nat)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- Section 2.1: "an RDF graph MAY contain generalized RDF triples", i.e. "IRIs, literals and
blank nodes to occur in the subject, predicate and object position". Triples are therefore
generalized here; `Triple.isStandard` is the RDF Concepts 6.1 restriction. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- RDF Concepts 6.1 (as restated in Section 2.1): subject an IRI or blank node, predicate an
IRI. -/
def Triple.isStandard (t : Triple) : Bool :=
  (match t.s with | .iri _ | .blank _ => true | .lit _ => false) &&
  (match t.p with | .iri _ => true | _ => false)

/-- Section 2.1: an RDF graph is a set of RDF triples ("OWL 2 Full ontology").
Sets are predicates (graphs may be infinite). -/
def Graph := Triple → Prop

/-- A finite graph given by a list of triples. -/
def Graph.ofList (l : List Triple) : Graph := fun t => t ∈ l

/-- Section 2.1: "every RDF graph consisting entirely of RDF triples according to Section 6.1
of RDF Concepts is also a generalized RDF graph": the standard graphs are a subset. -/
def Graph.isStandard (G : Graph) : Prop := ∀ t, G t → t.isStandard = true

/-! ### Shorthands -/

abbrev rdf (v : RdfV) : IRI := .rdf v
abbrev rdfs (v : RdfsV) : IRI := .rdfs v
abbrev owl (v : OwlV) : IRI := .owl v
abbrev xsd (d : DtName) : IRI := .dt d

/-- A ground triple of three IRIs. -/
def tr (s p o : IRI) : Triple := ⟨.iri s, .iri p, .iri o⟩

/-! ### Vocabularies as sets of IRIs -/

/-- rdfV (RDF Semantics 2004, Section 3.1): the RDF vocabulary, including `rdf:XMLLiteral` and
all `rdf:_n`. -/
def isRdfVocab : IRI → Bool
  | .rdf _ => true
  | .cmp _ => true
  | .dt .XMLLiteral => true
  | _ => false

/-- rdfsV (RDF Semantics 2004, Section 4.1). -/
def isRdfsVocab : IRI → Bool
  | .rdfs _ => true
  | _ => false

/-- Table 3.2: the OWL 2 RDF-Based vocabulary. -/
def isOwlVocab : IRI → Bool
  | .owl _ => true
  | _ => false

/-- Section 3.3: datatype names. -/
def isDatatypeName : IRI → Bool
  | .dt _ => true
  | _ => false

/-- Section 3.4: facet names. -/
def isFacetName : IRI → Bool
  | .facet _ => true
  | _ => false

/-- Definition 4.2 / 4.3: "a vocabulary that includes the RDF and RDFS vocabularies and the
OWL 2 RDF-Based vocabulary together with all the datatype and facet names listed in
Section 3". -/
def isOwl2RequiredVocab (u : IRI) : Bool :=
  isRdfVocab u || isRdfsVocab u || isOwlVocab u || isDatatypeName u || isFacetName u

/-! ### RDF and RDFS axiomatic triples (RDF Semantics 2004, Sections 3.1 and 4.1) -/

/-- RDF axiomatic triples (finite part; the `rdf:_n` triples are `rdfAxiomsCmp`). -/
def rdfAxioms : List Triple :=
  [tr (rdf .type) (rdf .type) (rdf .Property),
   tr (rdf .subject) (rdf .type) (rdf .Property),
   tr (rdf .predicate) (rdf .type) (rdf .Property),
   tr (rdf .object) (rdf .type) (rdf .Property),
   tr (rdf .first) (rdf .type) (rdf .Property),
   tr (rdf .rest) (rdf .type) (rdf .Property),
   tr (rdf .value) (rdf .type) (rdf .Property),
   tr (rdf .nil) (rdf .type) (rdf .List)]

/-- RDF axiomatic triples `rdf:_n rdf:type rdf:Property .` -/
def rdfAxiomsCmp (n : Nat) : List Triple :=
  [tr (.cmp n) (rdf .type) (rdf .Property)]

/-- RDFS axiomatic triples (finite part). -/
def rdfsAxioms : List Triple :=
  [tr (rdf .type) (rdfs .domain) (rdfs .Resource),
   tr (rdfs .domain) (rdfs .domain) (rdf .Property),
   tr (rdfs .range) (rdfs .domain) (rdf .Property),
   tr (rdfs .subPropertyOf) (rdfs .domain) (rdf .Property),
   tr (rdfs .subClassOf) (rdfs .domain) (rdfs .Class),
   tr (rdf .subject) (rdfs .domain) (rdf .Statement),
   tr (rdf .predicate) (rdfs .domain) (rdf .Statement),
   tr (rdf .object) (rdfs .domain) (rdf .Statement),
   tr (rdfs .member) (rdfs .domain) (rdfs .Resource),
   tr (rdf .first) (rdfs .domain) (rdf .List),
   tr (rdf .rest) (rdfs .domain) (rdf .List),
   tr (rdfs .seeAlso) (rdfs .domain) (rdfs .Resource),
   tr (rdfs .isDefinedBy) (rdfs .domain) (rdfs .Resource),
   tr (rdfs .comment) (rdfs .domain) (rdfs .Resource),
   tr (rdfs .label) (rdfs .domain) (rdfs .Resource),
   tr (rdf .value) (rdfs .domain) (rdfs .Resource),
   tr (rdf .type) (rdfs .range) (rdfs .Class),
   tr (rdfs .domain) (rdfs .range) (rdfs .Class),
   tr (rdfs .range) (rdfs .range) (rdfs .Class),
   tr (rdfs .subPropertyOf) (rdfs .range) (rdf .Property),
   tr (rdfs .subClassOf) (rdfs .range) (rdfs .Class),
   tr (rdf .subject) (rdfs .range) (rdfs .Resource),
   tr (rdf .predicate) (rdfs .range) (rdfs .Resource),
   tr (rdf .object) (rdfs .range) (rdfs .Resource),
   tr (rdfs .member) (rdfs .range) (rdfs .Resource),
   tr (rdf .first) (rdfs .range) (rdfs .Resource),
   tr (rdf .rest) (rdfs .range) (rdf .List),
   tr (rdfs .seeAlso) (rdfs .range) (rdfs .Resource),
   tr (rdfs .isDefinedBy) (rdfs .range) (rdfs .Resource),
   tr (rdfs .comment) (rdfs .range) (rdfs .Literal),
   tr (rdfs .label) (rdfs .range) (rdfs .Literal),
   tr (rdf .value) (rdfs .range) (rdfs .Resource),
   tr (rdf .Alt) (rdfs .subClassOf) (rdfs .Container),
   tr (rdf .Bag) (rdfs .subClassOf) (rdfs .Container),
   tr (rdf .Seq) (rdfs .subClassOf) (rdfs .Container),
   tr (rdfs .ContainerMembershipProperty) (rdfs .subClassOf) (rdf .Property),
   tr (rdfs .isDefinedBy) (rdfs .subPropertyOf) (rdfs .seeAlso),
   tr (xsd .XMLLiteral) (rdf .type) (rdfs .Datatype),
   tr (xsd .XMLLiteral) (rdfs .subClassOf) (rdfs .Literal),
   tr (rdfs .Datatype) (rdfs .subClassOf) (rdfs .Class)]

/-- RDFS axiomatic triples for `rdf:_n`. -/
def rdfsAxiomsCmp (n : Nat) : List Triple :=
  [tr (.cmp n) (rdf .type) (rdfs .ContainerMembershipProperty),
   tr (.cmp n) (rdfs .domain) (rdfs .Resource),
   tr (.cmp n) (rdfs .range) (rdfs .Resource)]

/-! ### Checks on Section 3 -/

/-- Table 3.2 has 77 entries, Table 3.3 33, Table 3.4 9, all distinct. -/
theorem table3_sizes :
    OwlV.all.length = 77 ∧ DtName.all.length = 33 ∧ FacetName.all.length = 9 ∧
    OwlV.all.Nodup ∧ DtName.all.Nodup ∧ FacetName.all.Nodup := by decide

/-- The enumerations are complete (every constructor is listed). -/
theorem owlV_all_complete (v : OwlV) : v ∈ OwlV.all := by cases v <;> decide
theorem dtName_all_complete (v : DtName) : v ∈ DtName.all := by cases v <;> decide
theorem facetName_all_complete (v : FacetName) : v ∈ FacetName.all := by cases v <;> decide

/-- Every prefixed name of Tables 3.2 - 3.4 uses a standard prefix of Table 3.1. -/
theorem table3_prefixes_standard :
    OwlV.all.all (fun v => v.pfx.isStandard) = true ∧
    DtName.all.all (fun v => v.pfx.isStandard) = true ∧
    FacetName.all.all (fun v => v.pfx.isStandard) = true := by decide

/-- Spot checks of names against the specification text. -/
example : (owl .withRestrictions).name = "owl:withRestrictions" := rfl
example : (xsd .PlainLiteral).name = "rdf:PlainLiteral" := rfl
example : (IRI.facet .langRange).name = "rdf:langRange" := rfl
example : (IRI.cmp 0).name = "rdf:_1" := rfl

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
