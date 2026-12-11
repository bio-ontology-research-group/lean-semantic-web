import Owl2Verify.SemWeb.Full.OwlStructuralFull.Semantics
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Parser

/-!
# OWL 2 Structural Specification: validation against the document's own examples

Part 6 of `Owl2Verify.SemWeb.Full.OwlStructuralFull`. Each check states one worked example of
the specification (or one headline finding of the earlier fragment audit
`Owl2Verify/SemWeb/OwlStructural.lean`) against the full model.
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples

open Owl2Verify.SemWeb.Full.OwlStructuralFull

/-- Example IRIs `a:x` (the document's prefix `a:`). -/
def a (x : String) : IRI := ⟨"a:" ++ x⟩

/-- A small datatype map for the examples (all lexical forms and facets accepted). -/
def dmEx : DatatypeMapParam where
  datatypes := [xsd "integer", xsd "string", xsd "nonNegativeInteger", xsd "nonPositiveInteger",
    xsd "positiveInteger", rdfPlainLiteral]
  inLexicalSpace := fun _ _ => true
  inFacetSpace := fun _ _ _ => true

/-- Lexical parameters for the examples: an IRI is absolute if it contains a colon. -/
def lpEx : LexicalParams where
  isAbsoluteIRI := fun s => s.toList.contains ':'
  isLangTag := fun s => !s.isEmpty
  isBlankNodeLabel := fun s => isPrefixOfChars ['_', ':'] s.toList

/-! ## §2.4 Tables 2 and 3 -/

example : table3.length = 58 := by decide
example : (owl "Thing").isReserved = true ∧ (a "Person").isReserved = false := by decide

/-! ## §2.1 Structural equivalence (the document's examples) -/

/-- "ObjectUnionOf( a:Person a:Animal ) is structurally equivalent to ObjectUnionOf( a:Animal
a:Person )". -/
theorem structEq_union_order :
    (ClassExpression.ObjectUnionOf [.Class (a "Person"), .Class (a "Animal")]).structEq
      (.ObjectUnionOf [.Class (a "Animal"), .Class (a "Person")]) = true := by decide

/-- "ObjectUnionOf( a:Person ObjectComplementOf( a:Person ) ) is not structurally equivalent to
owl:Thing". -/
theorem structEq_not_thing :
    (ClassExpression.ObjectUnionOf [.Class (a "Person"), .ObjectComplementOf (.Class (a "Person"))]).structEq
      (.Class owlThing) = false := by decide

/-- "ObjectUnionOf( a:Person a:Animal a:Animal ) should be flattened to ObjectUnionOf( a:Person
a:Animal )": under set semantics they are structurally equivalent. -/
theorem structEq_duplicates :
    (ClassExpression.ObjectUnionOf [.Class (a "Person"), .Class (a "Animal"), .Class (a "Animal")]).structEq
      (.ObjectUnionOf [.Class (a "Person"), .Class (a "Animal")]) = true := by decide

/-- §5.7 "literals "1"^^xsd:integer and "+1"^^xsd:integer ... are not structurally equivalent";
"1"^^xsd:integer and "1"^^xsd:positiveInteger neither. -/
example : (⟨"1", xsd "integer"⟩ : Literal) ≠ ⟨"+1", xsd "integer"⟩ ∧
    (⟨"1", xsd "integer"⟩ : Literal) ≠ ⟨"1", xsd "positiveInteger"⟩ := by decide

/-- §9 "the previous axiom is not structurally equivalent with the following axiom". -/
theorem structEq_axiom_annotations :
    (Axiom.SubClassOf [.mk [] (rdfs "comment") (.literal ⟨"Male people are people.@", rdfPlainLiteral⟩)]
        (.Class (a "Man")) (.Class (a "Person"))).structEq
      (.SubClassOf [] (.Class (a "Man")) (.Class (a "Person"))) = false := by decide

/-! ## §5.7 literal abbreviations -/

example : (LiteralSyntax.stringLiteralNoLanguage "Family Guy").toLiteral =
    ⟨"Family Guy@", rdfPlainLiteral⟩ := by decide
example : (LiteralSyntax.stringLiteralWithLanguage "Padre de familia" "es").toLiteral =
    ⟨"Padre de familia@es", rdfPlainLiteral⟩ := by decide

/-! ## §2.2 Tokenisation examples -/

/-- `" #comment\" " #comment "abc"` is one quoted string followed by a comment. -/
theorem tok_comment : tokenize "\" #comment\\\" \" #comment \"abc\"" =
    some [.quoted " #comment\" "] := by decide

/-- `<#comment>` is a full IRI with value `#comment`. -/
theorem tok_iri_hash : tokenize "<#comment>" = some [.fullIRI "#comment"] := by decide

/-- `SubClassOf:ABC` is an abbreviated IRI. -/
theorem tok_greedy : tokenize "SubClassOf:ABC" = some [.pname "SubClassOf:ABC"] := by decide

/-- `pref: ABC` is rejected. -/
theorem tok_pref_space : tokenize "pref: ABC" = none := by decide

/-- `10abc` is rejected. -/
theorem tok_10abc : tokenize "10abc" = none := by decide

/-- `"10" ^^ xsd:integer` and `"10"^^xsd:integer` are both valid. -/
theorem tok_typed :
    tokenize "\"10\" ^^ xsd:integer" = some [.quoted "10", .caret2, .pname "xsd:integer"] ∧
    tokenize "\"10\"^^xsd:integer" = some [.quoted "10", .caret2, .pname "xsd:integer"] := by
  decide

/-- `"abc" @en` and `"abc"@en` are valid; `"abc"@ en` is rejected. -/
theorem tok_lang :
    tokenize "\"abc\" @en" = some [.quoted "abc", .langTag "en"] ∧
    tokenize "\"abc\"@en" = some [.quoted "abc", .langTag "en"] ∧
    tokenize "\"abc\"@ en" = none := by decide

/-! ## §3.7 The example ontology document -/

/-- The functional-style document of §3.7. -/
def doc37 : String :=
  "Prefix(:=<http://www.example.com/ontology1#>)\n" ++
  "Ontology( <http://www.example.com/ontology1>\n" ++
  "    Import( <http://www.example.com/ontology2> )\n" ++
  "    Annotation( rdfs:label \"An example\" )\n" ++
  "    SubClassOf( :Child owl:Thing )\n" ++
  ")"

/-- "The abbreviated IRI :Child is expanded into the full IRI
<http://www.example.com/ontology1#Child> during parsing. The prefix name owl: occurs in Table 2
and therefore does not need to be explicitly declared". -/
theorem parse_doc37 : parseOntologyDocument lpEx doc37 = some
    ⟨[⟨":", ⟨"http://www.example.com/ontology1#"⟩⟩],
     ⟨some ⟨"http://www.example.com/ontology1"⟩, none, [⟨"http://www.example.com/ontology2"⟩],
      [.mk [] (rdfs "label") (.literal ⟨"An example@", rdfPlainLiteral⟩)],
      [.SubClassOf [] (.Class ⟨"http://www.example.com/ontology1#Child"⟩) (.Class owlThing)]⟩⟩ := by
  decide +kernel

/-- §3.7 "it MUST NOT declare a prefix name listed in Table 2": a document that redeclares `owl:`
(even to its standard IRI) is rejected. -/
theorem parse_rejects_owl_prefix :
    parseOntologyDocument lpEx
      ("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n" ++
       "Ontology( SubClassOf( owl:Nothing owl:Thing ) )") = none := by decide +kernel

/-- The grammar does not allow `ObjectInverseOf( ObjectInverseOf( P ) )` (§6.1.1). -/
theorem parse_no_double_inverse :
    parseOntologyDocument lpEx
      "Prefix(a:=<http://a/>) Ontology( SymmetricObjectProperty( ObjectInverseOf( ObjectInverseOf( a:p ) ) ) )"
      = none ∧
    parseOntologyDocument lpEx
      "Prefix(a:=<http://a/>) Ontology( SymmetricObjectProperty( ObjectInverseOf( a:p ) ) )" =
      some ⟨[⟨"a:", ⟨"http://a/"⟩⟩], ⟨none, none, [], [],
        [.SymmetricObjectProperty [] (.ObjectInverseOf ⟨"http://a/p"⟩)]⟩⟩ := by
  decide +kernel

/-! ## §5.8 Declarations and typing -/

/-- §5.8.2: the ontology with `ClassAssertion( a:Person a:Petre )` fails declaration
consistency; the corrected one satisfies it. -/
theorem consistent_declarations_example :
    consistentDeclarations dmEx
      [.Declaration [] ⟨.Class, a "Person"⟩, .ClassAssertion [] (.Class (a "Person")) (.NamedIndividual (a "Petre"))] = false ∧
    consistentDeclarations dmEx
      [.Declaration [] ⟨.Class, a "Person"⟩, .Declaration [] ⟨.NamedIndividual, a "Peter"⟩,
       .ClassAssertion [] (.Class (a "Person")) (.NamedIndividual (a "Peter"))] = true := by decide

/-- §5.8.1: punning a class and an individual (§5.9 metamodeling) is allowed; an undeclared
object property, or an IRI declared both as object and data property, is not. -/
theorem typing_examples :
    typingConstraints dmEx
      [.Declaration [] ⟨.Class, a "Dog"⟩, .Declaration [] ⟨.Class, a "Species"⟩,
       .ClassAssertion [] (.Class (a "Dog")) (.NamedIndividual (a "Brian")),
       .ClassAssertion [] (.Class (a "Species")) (.NamedIndividual (a "Dog"))] = true ∧
    typingConstraints dmEx
      [.ObjectPropertyAssertion [] (.ObjectProperty (a "p")) (.NamedIndividual (a "x")) (.NamedIndividual (a "y"))] = false ∧
    typingConstraints dmEx
      [.Declaration [] ⟨.ObjectProperty, a "p"⟩, .Declaration [] ⟨.DataProperty, a "p"⟩] = false := by
  decide

/-! ## §7, §8.4, §9.4, §9.5 local restrictions -/

/-- §7.1 "DataIntersectionOf( xsd:nonNegativeInteger xsd:nonPositiveInteger )" has arity one;
§8.4.1: a two-property `DataSomeValuesFrom` can never meet "a data range DR whose arity MUST be
n", since every data range defined by the document is unary. This is intended: §7 and §8.4 say
that n-ary data ranges are a hook for extensions of OWL 2 (Observation 13, refuted by the
review as a defect). -/
theorem arity_examples :
    (DataRange.DataIntersectionOf [.Datatype (xsd "nonNegativeInteger"),
      .Datatype (xsd "nonPositiveInteger")]).arity = some 1 ∧
    (ClassExpression.DataSomeValuesFrom [a "width", a "height"] (.Datatype (xsd "integer"))).dataArityOK
      = false := by decide

/-- §9.5 "m or n (or both) MUST be larger than zero". -/
example : (Axiom.HasKey [] (.Class owlThing) [] []).hasKeyOK = false ∧
    (Axiom.HasKey [] (.Class owlThing) [] [a "hasSSN"]).hasKeyOK = true := by decide

/-- The SSN datatype definition example of §9.4 (with its declaration). -/
def ssnAxioms : List Axiom :=
  [.Declaration [] ⟨.Datatype, a "SSN"⟩,
   .DatatypeDefinition [] (a "SSN") (.DatatypeRestriction (xsd "string")
      [(xsd "pattern", ⟨"[0-9]{3}-[0-9]{2}-[0-9]{4}", xsd "string"⟩)]),
   .DataPropertyRange [] (a "hasSSN") (.Datatype (a "SSN"))]

/-- §9.4: the example satisfies the datatype-definition restrictions; adding a datatype
restriction on the defined datatype, or a literal of it, violates them. -/
theorem datatypeDefinition_examples :
    ssnAxioms.all (Axiom.datatypeDefinitionOK ssnAxioms) = true ∧
    (let Ax := ssnAxioms ++ [.DataPropertyRange [] (a "p")
        (.DatatypeRestriction (a "SSN") [(xsd "length", ⟨"11", xsd "integer"⟩)])]
     Ax.all (Axiom.datatypeDefinitionOK Ax)) = false ∧
    (let Ax := ssnAxioms ++ [.DataPropertyAssertion [] (a "hasSSN") (.NamedIndividual (a "Peter"))
        ⟨"123-45-6789", a "SSN"⟩]
     Ax.all (Axiom.datatypeDefinitionOK Ax)) = false := by decide

end Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples
