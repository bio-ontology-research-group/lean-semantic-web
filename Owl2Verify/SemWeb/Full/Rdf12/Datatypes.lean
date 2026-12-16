import Owl2Verify.SemWeb.Full.Rdf12.Semantics

/-!
  Owl2Verify.SemWeb.Full.Rdf12.Datatypes

  RDF 1.2 Concepts 5.1 and 5.2: the RDF-compatible XSD types and the datatype IRIs, as
  conditions on a datatype environment (`DtEnv`) and on graphs.  The datatypes of XML Schema
  1.1 Part 2 (their lexical-to-value mappings, `doubleLexicalMap`, `floatPtRound`) and the
  three datatypes of Appendix A are arguments.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

/-- Concepts 5.1: "The other built-in XML Schema datatypes are unsuitable for various reasons
and SHOULD NOT be used": xsd:QName, xsd:ENTITY, xsd:ID, xsd:IDREF, xsd:NOTATION, xsd:IDREFS,
xsd:ENTITIES, xsd:NMTOKENS. -/
def unsuitableXsdNames : List String :=
  ["QName", "ENTITY", "ID", "IDREF", "NOTATION", "IDREFS", "ENTITIES", "NMTOKENS"]

/-- Concepts 5.1: "The other built-in XML Schema datatypes ... SHOULD NOT be used": no literal
of the graph has one of them as datatype. -/
def Graph.AvoidsUnsuitableXsd (G : Graph) : Prop :=
  ∀ l, G.TermAppears (.lit l) → ∀ n ∈ unsuitableXsdNames, l.dt ≠ xsdI n

/-- Concepts 5.1: "The XML Schema built-in types listed in the following table are the
RDF-compatible XSD types. Their use is RECOMMENDED": every literal whose datatype is an XSD
built-in one uses a listed type (an unsuitable one is excluded by `AvoidsUnsuitableXsd`). -/
def Graph.UsesCompatibleXsd (G : Graph) : Prop :=
  ∀ l, G.TermAppears (.lit l) → ∀ n, l.dt = xsdI n → n ∈ rdfCompatibleXsdNames

/-- Concepts 5.2: "If any IRI of the form http://www.w3.org/2001/XMLSchema#xxx is handled by an
RDF implementation, it MUST refer to the RDF-compatible XSD type named xsd:xxx for every XSD
type listed in section 5.1", where `xsdType xxx` is that XSD type ([XMLSCHEMA11-2], an
argument), and the three IRIs of Appendix A refer to rdf:XMLLiteral, rdf:HTML and rdf:JSON. -/
def DtEnv.Faithful (env : DtEnv) (xsdType : String → env.Dty)
    (xml html json : env.Dty) : Prop :=
  (∀ n ∈ rdfCompatibleXsdNames,
    env.identifies (xsdI n) = none ∨ env.identifies (xsdI n) = some (xsdType n)) ∧
  (env.identifies rdfXMLLiteral = none ∨ env.identifies rdfXMLLiteral = some xml) ∧
  (env.identifies rdfHTML = none ∨ env.identifies rdfHTML = some html) ∧
  (env.identifies rdfJSON = none ∨ env.identifies rdfJSON = some json)

/-- Concepts 5.1: "The lexical-to-value mapping for xsd:float and xsd:double MUST use a method
consistent with doubleLexicalMap, which MUST strictly conform to the rounding method described
in floatPtRound": `doubleLexicalMap` and `floatLexicalMap` ([XMLSCHEMA11-2]) are arguments. -/
def DtEnv.FloatConsistent (env : DtEnv) (xsdType : String → env.Dty)
    (doubleLexicalMap floatLexicalMap : RdfString → Option env.Val) : Prop :=
  (∀ s, env.L2V (xsdType "double") s = doubleLexicalMap s) ∧
  (∀ s, env.L2V (xsdType "float") s = floatLexicalMap s)

/-- Concepts 5.2: "RDF implementations SHOULD NOT reject a literal with an unknown datatype as
either a syntactic or semantic error": a literal typed with a datatype the environment does not
identify (other than the language-string types) is accepted by the implementation's syntactic
check `accepts`, and a graph with such literals is not thereby inconsistent (`consistent`). -/
def DtEnv.TolerantOfUnknown (env : DtEnv) (accepts : Literal → Prop)
    (consistent : Graph → Prop) : Prop :=
  (∀ l, env.identifies l.dt = none → l.dt ≠ rdfLangString → l.dt ≠ rdfDirLangString → accepts l) ∧
  (∀ G, (∀ l, G.TermAppears (.lit l) → env.identifies l.dt = none) → consistent G)

/-- The recommended list and the discouraged list of Concepts 5.1 are disjoint. -/
theorem compatible_disjoint_unsuitable :
    ∀ n ∈ rdfCompatibleXsdNames, ∀ m ∈ unsuitableXsdNames, n ≠ m := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12
