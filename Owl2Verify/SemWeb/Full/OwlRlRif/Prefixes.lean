import Owl2Verify.SemWeb.Full.OwlRlRif.Rif

/-!
  Owl2Verify.SemWeb.Full.OwlRlRif.Prefixes

  The prefix definitions of RIF OWL 2 RL Section 4 ("all rules given in RIF Core presentation
  syntax will assume the following prefix definitions") and the IRIs they give to the constants
  of the translation: each vocabulary constructor, datatype and built-in has its full IRI.
-/

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-- Section 4: the eight prefix definitions, in the order of the document. -/
def prefixDefs : List (String × String) :=
  [("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("owl", "http://www.w3.org/2002/07/owl#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("rif", "http://www.w3.org/2007/rif#"),
   ("func", "http://www.w3.org/2007/rif-builtin-function#"),
   ("pred", "http://www.w3.org/2007/rif-builtin-predicate#"),
   ("dc", "http://purl.org/dc/terms/")]

/-- Expand a prefixed name `p:l`, given as the pair (`p`, `l`), with the prefix definitions. -/
def expandCurie (p l : String) : Option String := (prefixDefs.lookup p).map (· ++ l)

def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
def owlNs : String := "http://www.w3.org/2002/07/owl#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
def funcNs : String := "http://www.w3.org/2007/rif-builtin-function#"
def predNs : String := "http://www.w3.org/2007/rif-builtin-predicate#"

/-- The full IRI of each rdf:, rdfs: and owl: constant. -/
def V.iri : V → String
  | .rdf_type => rdfNs ++ "type"
  | .rdf_first => rdfNs ++ "first"
  | .rdf_rest => rdfNs ++ "rest"
  | .rdf_nil => rdfNs ++ "nil"
  | .rdfs_subClassOf => rdfsNs ++ "subClassOf"
  | .rdfs_subPropertyOf => rdfsNs ++ "subPropertyOf"
  | .rdfs_domain => rdfsNs ++ "domain"
  | .rdfs_range => rdfsNs ++ "range"
  | .rdfs_label => rdfsNs ++ "label"
  | .rdfs_comment => rdfsNs ++ "comment"
  | .rdfs_seeAlso => rdfsNs ++ "seeAlso"
  | .rdfs_isDefinedBy => rdfsNs ++ "isDefinedBy"
  | .rdfs_Datatype => rdfsNs ++ "Datatype"
  | .owl_sameAs => owlNs ++ "sameAs"
  | .owl_differentFrom => owlNs ++ "differentFrom"
  | .owl_AllDifferent => owlNs ++ "AllDifferent"
  | .owl_members => owlNs ++ "members"
  | .owl_distinctMembers => owlNs ++ "distinctMembers"
  | .owl_AnnotationProperty => owlNs ++ "AnnotationProperty"
  | .owl_deprecated => owlNs ++ "deprecated"
  | .owl_versionInfo => owlNs ++ "versionInfo"
  | .owl_priorVersion => owlNs ++ "priorVersion"
  | .owl_backwardCompatibleWith => owlNs ++ "backwardCompatibleWith"
  | .owl_incompatibleWith => owlNs ++ "incompatibleWith"
  | .owl_FunctionalProperty => owlNs ++ "FunctionalProperty"
  | .owl_InverseFunctionalProperty => owlNs ++ "InverseFunctionalProperty"
  | .owl_IrreflexiveProperty => owlNs ++ "IrreflexiveProperty"
  | .owl_SymmetricProperty => owlNs ++ "SymmetricProperty"
  | .owl_AsymmetricProperty => owlNs ++ "AsymmetricProperty"
  | .owl_TransitiveProperty => owlNs ++ "TransitiveProperty"
  | .owl_propertyChainAxiom => owlNs ++ "propertyChainAxiom"
  | .owl_equivalentProperty => owlNs ++ "equivalentProperty"
  | .owl_propertyDisjointWith => owlNs ++ "propertyDisjointWith"
  | .owl_AllDisjointProperties => owlNs ++ "AllDisjointProperties"
  | .owl_inverseOf => owlNs ++ "inverseOf"
  | .owl_hasKey => owlNs ++ "hasKey"
  | .owl_sourceIndividual => owlNs ++ "sourceIndividual"
  | .owl_assertionProperty => owlNs ++ "assertionProperty"
  | .owl_targetIndividual => owlNs ++ "targetIndividual"
  | .owl_targetValue => owlNs ++ "targetValue"
  | .owl_Thing => owlNs ++ "Thing"
  | .owl_Nothing => owlNs ++ "Nothing"
  | .owl_Class => owlNs ++ "Class"
  | .owl_intersectionOf => owlNs ++ "intersectionOf"
  | .owl_unionOf => owlNs ++ "unionOf"
  | .owl_complementOf => owlNs ++ "complementOf"
  | .owl_someValuesFrom => owlNs ++ "someValuesFrom"
  | .owl_onProperty => owlNs ++ "onProperty"
  | .owl_allValuesFrom => owlNs ++ "allValuesFrom"
  | .owl_hasValue => owlNs ++ "hasValue"
  | .owl_maxCardinality => owlNs ++ "maxCardinality"
  | .owl_maxQualifiedCardinality => owlNs ++ "maxQualifiedCardinality"
  | .owl_onClass => owlNs ++ "onClass"
  | .owl_oneOf => owlNs ++ "oneOf"
  | .owl_equivalentClass => owlNs ++ "equivalentClass"
  | .owl_disjointWith => owlNs ++ "disjointWith"
  | .owl_AllDisjointClasses => owlNs ++ "AllDisjointClasses"
  | .owl_ObjectProperty => owlNs ++ "ObjectProperty"
  | .owl_DatatypeProperty => owlNs ++ "DatatypeProperty"

def allV : List V :=
  [.rdf_type, .rdf_first, .rdf_rest, .rdf_nil, .rdfs_subClassOf, .rdfs_subPropertyOf, .rdfs_domain, .rdfs_range, .rdfs_label, .rdfs_comment, .rdfs_seeAlso, .rdfs_isDefinedBy, .rdfs_Datatype, .owl_sameAs, .owl_differentFrom, .owl_AllDifferent, .owl_members, .owl_distinctMembers, .owl_AnnotationProperty, .owl_deprecated, .owl_versionInfo, .owl_priorVersion, .owl_backwardCompatibleWith, .owl_incompatibleWith, .owl_FunctionalProperty, .owl_InverseFunctionalProperty, .owl_IrreflexiveProperty, .owl_SymmetricProperty, .owl_AsymmetricProperty, .owl_TransitiveProperty, .owl_propertyChainAxiom, .owl_equivalentProperty, .owl_propertyDisjointWith, .owl_AllDisjointProperties, .owl_inverseOf, .owl_hasKey, .owl_sourceIndividual, .owl_assertionProperty, .owl_targetIndividual, .owl_targetValue, .owl_Thing, .owl_Nothing, .owl_Class, .owl_intersectionOf, .owl_unionOf, .owl_complementOf, .owl_someValuesFrom, .owl_onProperty, .owl_allValuesFrom, .owl_hasValue, .owl_maxCardinality, .owl_maxQualifiedCardinality, .owl_onClass, .owl_oneOf, .owl_equivalentClass, .owl_disjointWith, .owl_AllDisjointClasses, .owl_ObjectProperty, .owl_DatatypeProperty]

/-- The full IRI of each datatype of OWL 2 Profiles 4.2.1. -/
def Dt.iri : Dt → String
  | .PlainLiteral => rdfNs ++ "PlainLiteral"
  | .XMLLiteral => rdfNs ++ "XMLLiteral"
  | .Literal => rdfsNs ++ "Literal"
  | .decimal => xsdNs ++ "decimal"
  | .integer => xsdNs ++ "integer"
  | .nonNegativeInteger => xsdNs ++ "nonNegativeInteger"
  | .nonPositiveInteger => xsdNs ++ "nonPositiveInteger"
  | .positiveInteger => xsdNs ++ "positiveInteger"
  | .negativeInteger => xsdNs ++ "negativeInteger"
  | .long => xsdNs ++ "long"
  | .int => xsdNs ++ "int"
  | .short => xsdNs ++ "short"
  | .byte => xsdNs ++ "byte"
  | .unsignedLong => xsdNs ++ "unsignedLong"
  | .unsignedInt => xsdNs ++ "unsignedInt"
  | .unsignedShort => xsdNs ++ "unsignedShort"
  | .unsignedByte => xsdNs ++ "unsignedByte"
  | .float => xsdNs ++ "float"
  | .double => xsdNs ++ "double"
  | .string => xsdNs ++ "string"
  | .normalizedString => xsdNs ++ "normalizedString"
  | .token => xsdNs ++ "token"
  | .language => xsdNs ++ "language"
  | .Name => xsdNs ++ "Name"
  | .NCName => xsdNs ++ "NCName"
  | .NMTOKEN => xsdNs ++ "NMTOKEN"
  | .boolean => xsdNs ++ "boolean"
  | .hexBinary => xsdNs ++ "hexBinary"
  | .base64Binary => xsdNs ++ "base64Binary"
  | .anyURI => xsdNs ++ "anyURI"
  | .dateTime => xsdNs ++ "dateTime"
  | .dateTimeStamp => xsdNs ++ "dateTimeStamp"

def allDt : List Dt :=
  [.PlainLiteral, .XMLLiteral, .Literal, .decimal, .integer, .nonNegativeInteger, .nonPositiveInteger, .positiveInteger, .negativeInteger, .long, .int, .short, .byte, .unsignedLong, .unsignedInt, .unsignedShort, .unsignedByte, .float, .double, .string, .normalizedString, .token, .language, .Name, .NCName, .NMTOKEN, .boolean, .hexBinary, .base64Binary, .anyURI, .dateTime, .dateTimeStamp]

/-- The full IRI of each RIF-DTB built-in predicate the rule sets call. -/
def BPred.iri : BPred → String
  | .listContains => predNs ++ "list-contains"
  | .numericNotEqual => predNs ++ "numeric-not-equal"
  | .isLiteral d => predNs ++ "is-literal-" ++ (d.iri.drop (if d = .PlainLiteral \/ d = .XMLLiteral then rdfNs.length else if d = .Literal then rdfsNs.length else xsdNs.length)).toString
  | .isLiteralNot d => predNs ++ "is-literal-not-" ++ (d.iri.drop (if d = .PlainLiteral \/ d = .XMLLiteral then rdfNs.length else if d = .Literal then rdfsNs.length else xsdNs.length)).toString
  | .literalNotIdentical => predNs ++ "literal-not-identical"

def BFun.iri : BFun → String
  | .indexOf => funcNs ++ "index-of"

/-- The constants of the translation have pairwise distinct IRIs. -/
theorem vocab_iris_nodup : (allV.map V.iri).Nodup := by decide +kernel
theorem dt_iris_nodup : (allDt.map Dt.iri).Nodup := by decide +kernel

/-- The enumerations list every constructor (counts match the declarations). -/
theorem enumerations_counts : allV.length = 59 ∧ allDt.length = 32 := by decide +kernel

/-- Spot checks of the expansion against the prefix definitions. -/
theorem expand_examples :
    expandCurie "owl" "sameAs" = some (V.iri .owl_sameAs) ∧
    expandCurie "rdf" "type" = some (V.iri .rdf_type) ∧
    expandCurie "pred" "list-contains" = some (BPred.iri .listContains) ∧
    expandCurie "func" "index-of" = some (BFun.iri .indexOf) ∧
    expandCurie "xsd" "integer" = some (Dt.iri .integer) ∧
    expandCurie "rdfs" "Literal" = some (Dt.iri .Literal) ∧
    expandCurie "pred" "is-literal-not-XMLLiteral" = some (BPred.iri (.isLiteralNot .XMLLiteral)) ∧
    expandCurie "dc" "isReplacedBy" = some "http://purl.org/dc/terms/isReplacedBy" := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif
