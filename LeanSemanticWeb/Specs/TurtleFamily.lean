import LeanSemanticWeb.Specs.TurtleFamily.Base
import LeanSemanticWeb.Specs.TurtleFamily.NTriples
import LeanSemanticWeb.Specs.TurtleFamily.NQuads
import LeanSemanticWeb.Specs.TurtleFamily.Turtle
import LeanSemanticWeb.Specs.TurtleFamily.TriG
import LeanSemanticWeb.Specs.TurtleFamily.Rfc3986
import LeanSemanticWeb.Specs.TurtleFamily.Encoding
import LeanSemanticWeb.Specs.TurtleFamily.Html
import LeanSemanticWeb.Specs.TurtleFamily.TestSuite
import LeanSemanticWeb.Logic.RdfModel

/-!
# RDF 1.1 N-Triples, N-Quads, Turtle, TriG: complete Lean translation (entry module)

Parts:
* `TurtleFamily/Base.lean`: code points, regular-expression engine, shared terminals, escape
  processing, RDF terms/triples/quads/datasets, graph isomorphism, parameters;
* `TurtleFamily/NTriples.lean`, `NQuads.lean`, `Turtle.lean`, `TriG.lean`: grammar (terminals as
  regular expressions, tokeniser, syntax trees, recognisers), the "Parsing" sections as
  executable functions from syntax trees to triples/quads, the documents' examples;
* `TurtleFamily/Rfc3986.lean`: RFC 3986 §5 reference resolution (the algorithm Turtle §6.3 and
  TriG §4.3 name), with the RFC's 42 examples;
* `TurtleFamily/Encoding.lean`: UTF-8 (RFC 3629), the Unicode range sentence, the US-ASCII
  media types (N-Triples §6.1, N-Quads §3.1.1), the Turtle charset rules and the four media type
  registrations;
* `TurtleFamily/Html.lean`: Turtle Appendix A (Turtle in HTML script elements);
* `TurtleFamily/TestSuite.lean`: a hand-transcribed sample of the W3C RDF 1.1 test suites.

This module re-exports the parts and adds checks that relate them to each other and to the
earlier audit module `LeanSemanticWeb.Logic.RdfModel`.  Coverage table:
`coverage/turtle-family.md`.
-/

namespace LeanSemanticWeb.Specs.TurtleFamily

section CrossChecks

/-- Conversion of our terms to the term type of the earlier audit module `RdfModel`. -/
def toRM : Term → Logic.RdfModel.Term
  | .iri i => .iri (String.ofList (i.map Char.ofNat))
  | .lit l d lg => .lit (String.ofList (l.map Char.ofNat)) (String.ofList (d.map Char.ofNat))
      (lg.map fun t => String.ofList (t.map Char.ofNat))
  | .bnode n => .bnode (.id n)

def toRMTriple (t : Triple) : Logic.RdfModel.Triple := ⟨toRM t.s, toRM t.p, toRM t.o⟩

/-- N-Triples documents are Turtle documents with the same triples (N-Triples §1: "When parsed
by a Turtle parser, data in the N-Triples format will produce exactly the same triples as a
parser for the N-triples language"), checked on the N-Triples document's four examples. -/
theorem ntriples_examples_are_turtle :
    (NTriples.parse testParams true NTriples.ex1).toOption = (Turtle.parse testParams NTriples.ex1).toOption ∧
    (NTriples.parse testParams true NTriples.ex2).toOption = (Turtle.parse testParams NTriples.ex2).toOption ∧
    (NTriples.parse testParams true NTriples.ex3).toOption = (Turtle.parse testParams NTriples.ex3).toOption ∧
    (NTriples.parse testParams true NTriples.ex4).toOption = (Turtle.parse testParams NTriples.ex4).toOption := by
  decide +kernel

/-- Turtle documents are TriG documents: the same triples, all in the default graph (TriG §2.1:
"When outside a graph statement, the triples are considered to be part of the default graph"),
checked on Turtle Examples 1, 9, 11, 16, 18, 27. -/
theorem turtle_examples_are_trig :
    (TriG.parseQuads testParams Turtle.ex1).toOption.map (·.map Quad.t) = (Turtle.parse testParams Turtle.ex1).toOption ∧
    (TriG.parseQuads testParams Turtle.ex9).toOption.map (·.map Quad.t) = (Turtle.parse testParams Turtle.ex9).toOption ∧
    (TriG.parseQuads testParams Turtle.ex11).toOption.map (·.map Quad.t) = (Turtle.parse testParams Turtle.ex11).toOption ∧
    (TriG.parseQuads testParams Turtle.ex16).toOption.map (·.map Quad.t) = (Turtle.parse testParams Turtle.ex16).toOption ∧
    (TriG.parseQuads testParams Turtle.ex18).toOption.map (·.map Quad.t) = (Turtle.parse testParams Turtle.ex18).toOption ∧
    (TriG.parseQuads testParams Turtle.ex27).toOption.map (·.map Quad.t) = (Turtle.parse testParams Turtle.ex27).toOption ∧
    (TriG.parseQuads testParams Turtle.ex18).toOption.map (·.all fun q => q.g.isNone) = some true := by
  decide +kernel

/-- RDF 1.1 errata 30 ("Align blank node labels across NT and TTL"): `_:a:b` is a blank node
label in N-Triples/N-Quads (their `PN_CHARS_U` contains `:`) but not in Turtle/TriG. -/
theorem blank_label_colon_differs :
    NTriples.BLANK_NODE_LABEL.accepts (cps! "_:a:b") = true ∧
    NQuads.BLANK_NODE_LABEL.accepts (cps! "_:a:b") = true ∧
    Turtle.BLANK_NODE_LABEL.accepts (cps! "_:a:b") = false ∧
    TriG.BLANK_NODE_LABEL.accepts (cps! "_:a:b") = false := by
  decide +kernel

/-- Everything the parsers produce from the documents' examples is a well-formed RDF triple. -/
theorem example_outputs_wf :
    (Turtle.parse testParams Turtle.ex27).toOption.map (·.all Triple.wf) = some true ∧
    (Turtle.parse testParams Turtle.ex18).toOption.map (·.all Triple.wf) = some true ∧
    (TriG.parseQuads testParams TriG.ex2).toOption.map (·.all Quad.wf) = some true ∧
    (NQuads.parseQuads testParams true NQuads.ex1).toOption.map (·.all Quad.wf) = some true := by
  decide +kernel

/-- Re-statement of the earlier audit's finding RDFMODEL-5 (language tags: `"chat"@fr` and
`"chat"@FR` are different RDF terms when the tag is kept as written): all four parsers keep the tag
as written, so the graph they build from the document below is exactly the witness graph
`Logic.RdfModel.gLang` of the earlier module. -/
theorem lang_tags_witness_turtle :
    (Turtle.parse testParams (cps! "<http://example.org/s> <http://example.org/p> \"chat\"@fr , \"chat\"@FR .")).toOption.map
      (·.map toRMTriple) = some Logic.RdfModel.gLang := by
  decide +kernel

theorem lang_tags_witness_ntriples :
    (NTriples.parse testParams true (cps! "<http://example.org/s> <http://example.org/p> \"chat\"@fr .\n<http://example.org/s> <http://example.org/p> \"chat\"@FR .")).toOption.map
      (·.map toRMTriple) = some Logic.RdfModel.gLang := by
  decide +kernel

theorem lang_tags_witness_nquads :
    (NQuads.parseQuads testParams true (cps! "<http://example.org/s> <http://example.org/p> \"chat\"@fr .\n<http://example.org/s> <http://example.org/p> \"chat\"@FR .")).toOption.map
      (·.map (fun q => toRMTriple q.t)) = some Logic.RdfModel.gLang := by
  decide +kernel

theorem lang_tags_witness_trig :
    (TriG.parseQuads testParams (cps! "<http://example.org/s> <http://example.org/p> \"chat\"@fr , \"chat\"@FR .")).toOption.map
      (·.map (fun q => toRMTriple q.t)) = some Logic.RdfModel.gLang := by
  decide +kernel

/-- Consequence for all four parsers (via the earlier module's theorem): the graph built from
that document is not isomorphic to the graph obtained with the permitted lower-casing of
language tags (RDF 1.1 Concepts §3.3 "MAY"), so two conformant processings of one document give
non-isomorphic graphs. -/
theorem lang_tags_two_processings_differ : ¬ Logic.RdfModel.Iso Logic.RdfModel.gLang (Logic.RdfModel.lowerTags Logic.RdfModel.gLang) :=
  Logic.RdfModel.lang_lowercasing_not_iso

/-- N-Quads §3 Note: "N-Quads documents do not provide a way of serializing empty graphs that may
be part of an RDF dataset": every named graph of the dataset built from quads (§5.2) has at least
one triple. -/
theorem nquads_no_empty_named_graph (qs : List Quad) :
    ∀ p ∈ (Dataset.ofQuads qs).named, p.2 ≠ [] := by
  intro p hp
  simp only [Dataset.ofQuads, List.append_nil, List.mem_map] at hp
  obtain ⟨g, hg, rfl⟩ := hp
  simp at hg
  obtain ⟨q, hq, hqg⟩ := hg
  intro h
  have : q.t ∈ ((qs.filter fun q' => decide (q'.g = some g)).map Quad.t).eraseDups := by
    simp
    exact ⟨q, ⟨hq, hqg⟩, rfl⟩
  simp_all

/-- With the RFC 3986 resolver (instead of the naive test resolver) Turtle Example 9 and TriG
Example 2 give the same triples: their relative references have no dot segments. -/
theorem examples_same_with_rfc3986 :
    (Turtle.parse (rfcParams []) Turtle.ex9).toOption = (Turtle.parse testParams Turtle.ex9).toOption ∧
    (Turtle.parse (rfcParams []) Turtle.ex1).toOption = (Turtle.parse testParams Turtle.ex1).toOption ∧
    (TriG.parseQuads (rfcParams []) TriG.ex2).toOption = (TriG.parseQuads testParams TriG.ex2).toOption := by
  decide +kernel

end CrossChecks

end LeanSemanticWeb.Specs.TurtleFamily
