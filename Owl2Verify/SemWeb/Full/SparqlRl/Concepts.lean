import Owl2Verify.SemWeb.Full.SparqlRl.Syntax

/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Concepts

  SPARQL 1.2 RL 4.1: "The RDF terms, triple terms, literals, triples and graphs are those of
  RDF 1.2 Concepts."  `Syntax` holds the terms; here is the validity that RDF 1.2 Concepts adds:
  IRIs conforming to RFC 3987, language tags conforming to BCP 47 and lexical forms in the lexical
  space of the datatype are arguments (`ConceptsParams`); the structural conditions on literals
  (datatype of language-tagged and direction-tagged strings, base direction values) are stated.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl

/-- What RDF 1.2 Concepts takes from other standards: absolute IRIs (RFC 3987), language tags
(BCP 47), and the lexical space of a datatype IRI (XSD and others). -/
structure ConceptsParams where
  isIri : String → Bool
  isLangTag : String → Bool
  lexicalValid : String → String → Bool

/-- RDF 1.2 literal validity: a literal with a language tag has datatype rdf:langString (no base
direction) or rdf:dirLangString (with a base direction `ltr` or `rtl`); a literal without language
tag has no base direction and a datatype other than those two, an IRI datatype, and a lexical
form in the lexical space of the datatype. -/
def Literal.valid (P : ConceptsParams) (l : Literal) : Bool :=
  P.isIri l.dt &&
  (if l.lang = "" then
    l.dir = "" && l.dt != rdfNs "langString" && l.dt != rdfNs "dirLangString" &&
      P.lexicalValid l.dt l.lex
   else
    P.isLangTag l.lang &&
      ((l.dir = "" && l.dt = rdfNs "langString") ||
       ((l.dir = "ltr" || l.dir = "rtl") && l.dt = rdfNs "dirLangString")))

/-- RDF 1.2 term validity (triple terms recursively; blank nodes are always valid). -/
def Term.valid (P : ConceptsParams) : Term → Bool
  | .iri s => P.isIri s
  | .lit l => l.valid P
  | .bnode _ => true
  | .triple s p o => s.valid P && p.valid P && o.valid P

/-- An RDF 1.2 triple of valid terms: `Triple.wf` plus validity of the terms. -/
def Triple.valid (P : ConceptsParams) (t : Triple) : Bool :=
  t.wf && t.s.valid P && t.p.valid P && t.o.valid P

/-- An RDF 1.2 graph: valid triples. -/
def Graph.valid (P : ConceptsParams) (G : Graph) : Bool := G.all (Triple.valid P)

/-- A toy instance: an IRI contains a colon, any language tag is a non-empty string, every lexical
form is valid. -/
def toyConcepts : ConceptsParams where
  isIri := fun s => s.toList.contains ':'
  isLangTag := fun s => !s.isEmpty
  lexicalValid := fun _ _ => true

theorem concepts_examples :
    Graph.valid toyConcepts [⟨.iri "http://e/s", .iri "http://e/p", .lit ⟨"x", rdfNs "langString", "en", ""⟩⟩,
      ⟨.bnode (.label "b"), .iri "http://e/p",
        .triple (.iri "http://e/a") (.iri "http://e/q") (.lit ⟨"x", rdfNs "dirLangString", "ar", "rtl"⟩)⟩] = true ∧
    Triple.valid toyConcepts ⟨.lit ⟨"x", xsd "string", "", ""⟩, .iri "http://e/p", .iri "http://e/o"⟩ = false ∧
    Literal.valid toyConcepts ⟨"x", rdfNs "langString", "en", "ltr"⟩ = false ∧
    Literal.valid toyConcepts ⟨"x", xsd "string", "", "ltr"⟩ = false ∧
    Term.valid toyConcepts (.iri "relative") = false := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl
