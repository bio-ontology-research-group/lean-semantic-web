/-
OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012,
https://www.w3.org/TR/owl2-profiles/ -- complete Lean translation, part 1: the full OWL 2
abstract syntax over which the three profiles are defined as membership predicates.

The Profiles document defines each profile "by modifying the productions of the functional-style
syntax" of the OWL 2 Structural Specification. To state each profile as a predicate we need the
unrestricted syntax first; it is transcribed here from the Structural Specification
(https://www.w3.org/TR/owl2-syntax/, Sections 5-11), which the Profiles document delegates to.
Modelling conventions (see the coverage file):
* IRIs are strings; reserved vocabulary is written with its usual prefixed name
  ("owl:Thing", "xsd:integer", ...), which is the canonical spelling used throughout.
* `Axiom` and `Ontology` here carry no annotations; the annotated forms (`Annotation`,
  `AnnotatedAxiom`, `AnnotatedOntology`) and profile membership on them are in
  `Completion.lean`. No profile restricts annotations.
* Arity side conditions of the Structural Specification (for example that the data range of an
  n-ary DataSomeValuesFrom has arity n) are not part of these types; they are the separate
  check `ClassExpression.arityOK` / `Axiom.arityOK` in `Completion.lean`. The profile grammars
  state their own operand counts ("C C { C }"), which the profile predicates check.
-/

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-- Structural Specification 2.3: IRIs. Modelled as strings (prefixed names for the reserved
vocabulary). -/
abbrev IRI := String

/-- Structural Specification 5.7: `Literal := typedLiteral | stringLiteralNoLanguage |
stringLiteralWithLanguage`. A literal is a lexical form with a datatype IRI and an optional
language tag (a plain literal "abc" has datatype xsd:string, "abc"@en has rdf:PlainLiteral). -/
structure Literal where
  lex : String
  dt : IRI
  lang : Option String := none
deriving DecidableEq, Repr

/-- `typedLiteral := lexicalForm '^^' Datatype`. -/
def Literal.typed (lex : String) (dt : IRI) : Literal := ⟨lex, dt, none⟩
/-- `stringLiteralNoLanguage := quotedString` (datatype xsd:string). -/
def Literal.plain (lex : String) : Literal := ⟨lex, "xsd:string", none⟩
/-- `stringLiteralWithLanguage := quotedString languageTag` (datatype rdf:PlainLiteral). -/
def Literal.withLang (lex lang : String) : Literal := ⟨lex, "rdf:PlainLiteral", some lang⟩

/-- Structural Specification 5.6: `Individual := NamedIndividual | AnonymousIndividual`,
`NamedIndividual := IRI`, `AnonymousIndividual := nodeID`. -/
inductive Individual where
  | named (i : IRI)
  | anon (nodeID : String)
deriving DecidableEq, Repr

/-- Structural Specification 6.1: `ObjectPropertyExpression := ObjectProperty |
InverseObjectProperty`, `InverseObjectProperty := 'ObjectInverseOf' '(' ObjectProperty ')'`. -/
inductive ObjectPropertyExpression where
  | prop (p : IRI)
  | inverseOf (p : IRI)
deriving DecidableEq, Repr

/-- Structural Specification 6.2: `DataPropertyExpression := DataProperty`. -/
abbrev DataPropertyExpression := IRI

/-- Structural Specification 7: data ranges.
`DataRange := Datatype | DataIntersectionOf | DataUnionOf | DataComplementOf | DataOneOf |
DatatypeRestriction`. -/
inductive DataRange where
  | datatype (d : IRI)
  | dataIntersectionOf (rs : List DataRange)
  | dataUnionOf (rs : List DataRange)
  | dataComplementOf (r : DataRange)
  | dataOneOf (ls : List Literal)
  | datatypeRestriction (d : IRI) (facets : List (IRI × Literal))
deriving Repr

/-- Structural Specification 8: class expressions, all 18 constructors plus `Class`.
Cardinality restrictions carry an optional filler, because the profile grammars distinguish
`[ subClassExpression ]` (absent filler) from an explicit `owl:Thing`. -/
inductive ClassExpression where
  | «class» (c : IRI)
  | objectIntersectionOf (cs : List ClassExpression)
  | objectUnionOf (cs : List ClassExpression)
  | objectComplementOf (c : ClassExpression)
  | objectOneOf (is : List Individual)
  | objectSomeValuesFrom (p : ObjectPropertyExpression) (c : ClassExpression)
  | objectAllValuesFrom (p : ObjectPropertyExpression) (c : ClassExpression)
  | objectHasValue (p : ObjectPropertyExpression) (i : Individual)
  | objectHasSelf (p : ObjectPropertyExpression)
  | objectMinCardinality (n : Nat) (p : ObjectPropertyExpression) (c : Option ClassExpression)
  | objectMaxCardinality (n : Nat) (p : ObjectPropertyExpression) (c : Option ClassExpression)
  | objectExactCardinality (n : Nat) (p : ObjectPropertyExpression) (c : Option ClassExpression)
  | dataSomeValuesFrom (ps : List DataPropertyExpression) (r : DataRange)
  | dataAllValuesFrom (ps : List DataPropertyExpression) (r : DataRange)
  | dataHasValue (p : DataPropertyExpression) (l : Literal)
  | dataMinCardinality (n : Nat) (p : DataPropertyExpression) (r : Option DataRange)
  | dataMaxCardinality (n : Nat) (p : DataPropertyExpression) (r : Option DataRange)
  | dataExactCardinality (n : Nat) (p : DataPropertyExpression) (r : Option DataRange)
deriving Repr

/-- Structural Specification 5.8: `Entity := 'Class' '(' Class ')' | 'Datatype' '(' Datatype ')'
| 'ObjectProperty' ... | 'DataProperty' ... | 'AnnotationProperty' ... | 'NamedIndividual' ...`. -/
inductive Entity where
  | «class» (c : IRI)
  | datatype (d : IRI)
  | objectProperty (p : IRI)
  | dataProperty (p : IRI)
  | annotationProperty (p : IRI)
  | namedIndividual (i : IRI)
deriving DecidableEq, Repr

/-- Structural Specification 10.1: `annotationSubject := IRI | AnonymousIndividual`. -/
inductive AnnotationSubject where
  | iri (i : IRI)
  | anon (nodeID : String)
deriving DecidableEq, Repr

/-- Structural Specification 10.1: `annotationValue := AnonymousIndividual | IRI | Literal`. -/
inductive AnnotationValue where
  | anon (nodeID : String)
  | iri (i : IRI)
  | lit (l : Literal)
deriving DecidableEq, Repr

/-- Structural Specification 9.2: `subObjectPropertyExpression := ObjectPropertyExpression |
propertyExpressionChain`, `propertyExpressionChain := 'ObjectPropertyChain' '('
ObjectPropertyExpression ObjectPropertyExpression { ObjectPropertyExpression } ')'`. -/
inductive SubObjectPropertyExpression where
  | ope (p : ObjectPropertyExpression)
  | chain (ps : List ObjectPropertyExpression)
deriving DecidableEq, Repr

/-- Structural Specification 9: all axioms (Declaration, ClassAxiom, ObjectPropertyAxiom,
DataPropertyAxiom, DatatypeDefinition, HasKey, Assertion, AnnotationAxiom), without their
axiom annotations (those are added by `AnnotatedAxiom` in `Completion.lean`). -/
inductive Axiom where
  -- 5.8 declarations
  | declaration (e : Entity)
  -- 9.1 class expression axioms
  | subClassOf (sub sup : ClassExpression)
  | equivalentClasses (cs : List ClassExpression)
  | disjointClasses (cs : List ClassExpression)
  | disjointUnion (c : IRI) (cs : List ClassExpression)
  -- 9.2 object property axioms
  | subObjectPropertyOf (sub : SubObjectPropertyExpression) (sup : ObjectPropertyExpression)
  | equivalentObjectProperties (ps : List ObjectPropertyExpression)
  | disjointObjectProperties (ps : List ObjectPropertyExpression)
  | inverseObjectProperties (p q : ObjectPropertyExpression)
  | objectPropertyDomain (p : ObjectPropertyExpression) (c : ClassExpression)
  | objectPropertyRange (p : ObjectPropertyExpression) (c : ClassExpression)
  | functionalObjectProperty (p : ObjectPropertyExpression)
  | inverseFunctionalObjectProperty (p : ObjectPropertyExpression)
  | reflexiveObjectProperty (p : ObjectPropertyExpression)
  | irreflexiveObjectProperty (p : ObjectPropertyExpression)
  | symmetricObjectProperty (p : ObjectPropertyExpression)
  | asymmetricObjectProperty (p : ObjectPropertyExpression)
  | transitiveObjectProperty (p : ObjectPropertyExpression)
  -- 9.3 data property axioms
  | subDataPropertyOf (p q : DataPropertyExpression)
  | equivalentDataProperties (ps : List DataPropertyExpression)
  | disjointDataProperties (ps : List DataPropertyExpression)
  | dataPropertyDomain (p : DataPropertyExpression) (c : ClassExpression)
  | dataPropertyRange (p : DataPropertyExpression) (r : DataRange)
  | functionalDataProperty (p : DataPropertyExpression)
  -- 9.4 datatype definitions
  | datatypeDefinition (d : IRI) (r : DataRange)
  -- 9.5 keys
  | hasKey (c : ClassExpression) (ops : List ObjectPropertyExpression)
      (dps : List DataPropertyExpression)
  -- 9.6 assertions
  | sameIndividual (is : List Individual)
  | differentIndividuals (is : List Individual)
  | classAssertion (c : ClassExpression) (i : Individual)
  | objectPropertyAssertion (p : ObjectPropertyExpression) (s t : Individual)
  | negativeObjectPropertyAssertion (p : ObjectPropertyExpression) (s t : Individual)
  | dataPropertyAssertion (p : DataPropertyExpression) (s : Individual) (v : Literal)
  | negativeDataPropertyAssertion (p : DataPropertyExpression) (s : Individual) (v : Literal)
  -- 10.2 annotation axioms
  | annotationAssertion (ap : IRI) (s : AnnotationSubject) (v : AnnotationValue)
  | subAnnotationPropertyOf (p q : IRI)
  | annotationPropertyDomain (p : IRI) (d : IRI)
  | annotationPropertyRange (p : IRI) (r : IRI)
deriving Repr

/-- Structural Specification 3: an ontology (IRI, version IRI, import directives, axioms).
Ontology annotations are added by `AnnotatedOntology` in `Completion.lean`. "The axiom closure Ax" of an ontology (Profiles 2.2.6) is
modelled as `axioms` itself: import resolution is outside this document; callers pass the
already-merged axiom list. -/
structure Ontology where
  iri : Option IRI := none
  versionIRI : Option IRI := none
  imports : List IRI := []
  axioms : List Axiom
deriving Repr

/-! ## Reserved vocabulary used by the profile definitions -/

/-- Structural Specification Section 4 / Profiles 2.2.1, 3.2.1, 4.2.1: the 34 datatypes of the
OWL 2 datatype map (by prefixed name). -/
def owl2DatatypeMap : List IRI :=
  ["owl:real", "owl:rational", "xsd:decimal", "xsd:integer", "xsd:nonNegativeInteger",
   "xsd:nonPositiveInteger", "xsd:positiveInteger", "xsd:negativeInteger", "xsd:long",
   "xsd:int", "xsd:short", "xsd:byte", "xsd:unsignedLong", "xsd:unsignedInt",
   "xsd:unsignedShort", "xsd:unsignedByte", "xsd:double", "xsd:float", "xsd:string",
   "xsd:normalizedString", "xsd:token", "xsd:language", "xsd:Name", "xsd:NCName",
   "xsd:NMTOKEN", "xsd:boolean", "xsd:hexBinary", "xsd:base64Binary", "xsd:anyURI",
   "xsd:dateTime", "xsd:dateTimeStamp", "rdf:PlainLiteral", "rdf:XMLLiteral", "rdfs:Literal"]

/-- Profiles 2.2.1 (and identically 3.2.1): "OWL 2 EL supports the following datatypes:
rdf:PlainLiteral, rdf:XMLLiteral, rdfs:Literal, owl:real, owl:rational, xsd:decimal, ..." -/
def elDatatypes : List IRI :=
  ["rdf:PlainLiteral", "rdf:XMLLiteral", "rdfs:Literal", "owl:real", "owl:rational",
   "xsd:decimal", "xsd:integer", "xsd:nonNegativeInteger", "xsd:string",
   "xsd:normalizedString", "xsd:token", "xsd:Name", "xsd:NCName", "xsd:NMTOKEN",
   "xsd:hexBinary", "xsd:base64Binary", "xsd:anyURI", "xsd:dateTime", "xsd:dateTimeStamp"]

/-- Profiles 2.2.1: "the following datatypes MUST NOT be used in OWL 2 EL: xsd:double,
xsd:float, xsd:nonPositiveInteger, ..., xsd:language, and xsd:boolean." -/
def elForbiddenDatatypes : List IRI :=
  ["xsd:double", "xsd:float", "xsd:nonPositiveInteger", "xsd:positiveInteger",
   "xsd:negativeInteger", "xsd:long", "xsd:int", "xsd:short", "xsd:byte", "xsd:unsignedLong",
   "xsd:unsignedInt", "xsd:unsignedShort", "xsd:unsignedByte", "xsd:language", "xsd:boolean"]

/-- Profiles 3.2.1: the OWL 2 QL datatype list (verbatim the same 19 datatypes as EL). -/
def qlDatatypes : List IRI := elDatatypes

/-- Profiles 3.2.1: the QL "MUST NOT be used" list (the same 15 datatypes as EL). -/
def qlForbiddenDatatypes : List IRI := elForbiddenDatatypes

/-- Profiles 4.2.1: "OWL 2 RL supports the following datatypes: rdf:PlainLiteral, rdf:XMLLiteral,
rdfs:Literal, xsd:decimal, ..." (32 datatypes). -/
def rlDatatypes : List IRI :=
  ["rdf:PlainLiteral", "rdf:XMLLiteral", "rdfs:Literal", "xsd:decimal", "xsd:integer",
   "xsd:nonNegativeInteger", "xsd:nonPositiveInteger", "xsd:positiveInteger",
   "xsd:negativeInteger", "xsd:long", "xsd:int", "xsd:short", "xsd:byte", "xsd:unsignedLong",
   "xsd:unsignedInt", "xsd:unsignedShort", "xsd:unsignedByte", "xsd:float", "xsd:double",
   "xsd:string", "xsd:normalizedString", "xsd:token", "xsd:language", "xsd:Name", "xsd:NCName",
   "xsd:NMTOKEN", "xsd:boolean", "xsd:hexBinary", "xsd:base64Binary", "xsd:anyURI",
   "xsd:dateTime", "xsd:dateTimeStamp"]

/-- Profiles 4.2.1: "The owl:real and owl:rational datatypes MUST NOT be used in OWL 2 RL." -/
def rlForbiddenDatatypes : List IRI := ["owl:real", "owl:rational"]

/-- Profiles 4.2.1: "OWL 2 RL does not support the predefined object and data properties
owl:topObjectProperty, owl:bottomObjectProperty, owl:topDataProperty, and
owl:bottomDataProperty." -/
def rlForbiddenProperties : List IRI :=
  ["owl:topObjectProperty", "owl:bottomObjectProperty", "owl:topDataProperty",
   "owl:bottomDataProperty"]

/-- The datatype lists of 2.2.1 partition the OWL 2 datatype map: every datatype of the map is
either supported or forbidden in EL, and none is both. -/
theorem el_datatype_partition :
    (owl2DatatypeMap.all fun d => elDatatypes.contains d != elForbiddenDatatypes.contains d)
      = true ∧ elDatatypes.length + elForbiddenDatatypes.length = owl2DatatypeMap.length := by
  decide

/-- The datatype lists of 4.2.1 partition the OWL 2 datatype map. -/
theorem rl_datatype_partition :
    (owl2DatatypeMap.all fun d => rlDatatypes.contains d != rlForbiddenDatatypes.contains d)
      = true ∧ rlDatatypes.length + rlForbiddenDatatypes.length = owl2DatatypeMap.length := by
  decide

/-- Every listed datatype is a datatype of the OWL 2 datatype map. -/
theorem profile_datatypes_in_map :
    (elDatatypes.all owl2DatatypeMap.contains && rlDatatypes.all owl2DatatypeMap.contains)
      = true := by decide

end Owl2Verify.SemWeb.Full.OwlProfilesFull
