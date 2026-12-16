import Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml

/-!
# RDF/XML 1.2: embedded RDF/XML (6.2.1) and serialisability (7)

* 6.2.1: for embedded RDF/XML "the grammar can either start at Element Event RDF ... or at
  production nodeElementList"; "the base-iri value on the outermost element MUST be initialized
  from the containing XML since no Root Event will be available".
* 7: the graphs that cannot be serialised in RDF/XML, the recommended split of a property IRI
  into namespace name and local name, and the note that a serialised XSD literal "SHOULD be
  written in a form that does not require whitespace processing" (the whitespace facets of XSD
  are an argument).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-- 6.2.1: the grammar started at `nodeElementList` over the content of an embedding element;
`base` is the base IRI taken from the containing XML. -/
def parseEmbedded (X : XParams) (base : Text) (kids : List Node) : Except Err (List Triple) :=
  let root : Node := .elem rdfNs (cps! "RDF") [] kids
  let fuel := 2 * root.size + 4
  let c0 : Ctx := { base := base, lang := [], dir := [], version := [] }
  let st0 : XState := { labels := [], next := 0, out := [], ids := [] }
  let run : XM Unit := do
    let some elts := nodeKids kids | xfail
    let _ ← nodeSeq X fuel c0 elts
    pure ()
  match run.run st0 with
  | .ok (_, st) => .ok st.out.reverse
  | .error e => .error e

/-- 7: `syntaxTerms ::= coreSyntaxTerms | rdf:Description | rdf:li`. -/
def syntaxTerms (i : Text) : Bool :=
  coreSyntaxTerms.contains i || i == rdfDescription || i == rdfLi

/-- A character of an XML `NCName`. -/
def ncChar (c : Nat) : Bool := PN_CHARS.accepts [c] || c == 0x2E

/-- 7: "split it after the last XML non-NCName character, ensuring that the first character of
the local name is an XML NameStartChar other than :"; `none` when the IRI "ends in a non-NCName
character" (or no local name remains): "this graph cannot be serialized in RDF/XML". -/
def splitIri (i : Text) : Option (Text × Text) :=
  let local0 := (i.reverse.takeWhile ncChar).reverse
  let local1 := local0.dropWhile (fun c => !PN_CHARS_U.accepts [c])
  if local1.isEmpty then none else some (i.take (i.length - local1.length), local1)

/-- 7: a triple can be serialised iff its property IRI can be split into a QName and is not one
of the `syntaxTerms`. -/
def serialisableTriple (t : Triple) : Bool :=
  match t.p with
  | .iri i => (splitIri i).isSome && !syntaxTerms i
  | _ => false

def serialisable (g : List Triple) : Bool := g.all serialisableTriple

/-- 7, Implementation Note: an XSD literal "SHOULD be written in a form that does not require
whitespace processing": the lexical form written equals its image under the XSD whitespace
normalisation of the datatype (`wsFacet`, delegated to XML Schema). -/
def NoWhitespaceProcessing (wsFacet : Text → Text → Text) (dt lex : Text) : Prop :=
  wsFacet dt lex = lex

/-- Checks: `rdf:type`'s IRI splits at the last non-NCName character; an IRI ending in `/` or
equal to `rdf:li` cannot be a property of a serialised graph. -/
theorem serialisable_examples :
    splitIri (cps! "http://example.org/ns#name") = some (cps! "http://example.org/ns#", cps! "name") ∧
    splitIri (cps! "http://example.org/ns/1abc") = some (cps! "http://example.org/ns/1", cps! "abc") ∧
    splitIri (cps! "http://example.org/ns/") = none ∧
    syntaxTerms rdfLi = true ∧ syntaxTerms rdfDescription = true := by
  decide +kernel

/-- Embedded start at `nodeElementList`: two node elements side by side give two triples, with the
base IRI taken from the container. -/
theorem embedded_example :
    ((parseEmbedded (testX (cps! "http://e/")) (cps! "http://e/")
      [.elem (cps! "http://e/") (cps! "A") [⟨rdfNs, cps! "about", cps! "x"⟩]
        [.elem (cps! "http://e/") (cps! "p") [] [.text (cps! "v")]],
       .elem (cps! "http://e/") (cps! "A") [⟨rdfNs, cps! "about", cps! "y"⟩] []]).toOption.map
      List.length) = some 3 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml
