import Owl2Verify.SemWeb.Full.JsonLdExpand.Json
import Owl2Verify.SemWeb.Full.JsonLdExpand.Iri

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.DataModel

  Part 6 of the JSON-LD 1.1 translation: JSON-LD 1.1 (Syntax) §8 "Data Model".

  The data model is "an extension of the RDF data model": a dataset of one default graph
  and named graphs; graphs of directed arcs labelled with IRIs or blank node identifiers;
  nodes that are IRIs, blank nodes or literals; JSON-LD values; lists; base direction.
  The mapping from JSON-LD documents to this model (Syntax §10, API §8 RDF conversion) is
  done by another agent and is not part of this module.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.DataModel

open Owl2Verify.SemWeb.Full.JsonLdExpand

/-- §8 "A JSON-LD value is a typed value, a string ..., a number ..., true or false ..., or a
language-tagged string."  "A typed value consists of a value, which is a string, and a type,
which is an IRI."  "A language-tagged string consists of a string and a non-empty language
tag".  "Either strings, or language-tagged strings may include a base direction". -/
inductive JsonLdValue where
  | typed (value : String) (type : String)
  | string (s : String) (direction : Option String)
  | number (n : JNum)
  | boolean (b : Bool)
  | langString (s : String) (tag : String) (direction : Option String)
  deriving Repr, BEq

/-- §8 "Every node is an IRI, a blank node, or a literal, although syntactically lists and
native JSON values may be represented directly."  A list is "a sequence of zero or more IRIs,
blank nodes, and JSON-LD values". -/
inductive Node where
  | iri (s : String)
  | blank (id : String)
  | literal (v : JsonLdValue)
  | list (items : List Node)
  deriving Repr

/-- A directed arc ("Every directed-arc is labeled with an IRI or a blank node identifier.
Within the JSON-LD syntax these arc labels are called properties."). -/
structure Arc where
  subject : Node
  property : String
  object : Node

/-- §8 "A graph is a labeled directed graph, i.e., a set of nodes connected by
directed-arcs."  Modelling note: a graph is its list of arcs, and its nodes are exactly the
endpoints of arcs, so "A graph MUST NOT contain unconnected nodes" holds by construction
(`Graph.nodes_connected`). -/
abbrev Graph := List Arc

/-- §8 "A JSON-LD document serializes a RDF Dataset ..., which is a collection of graphs that
comprises exactly one default graph and zero or more named graphs."  "Each named graph is a
pair consisting of an IRI or blank node identifier (the graph name) and a graph." -/
structure Dataset where
  defaultGraph : Graph
  namedGraphs : List (String × Graph)

/-- The nodes of a graph: the endpoints of its arcs. -/
def Graph.nodes (g : Graph) : List Node := g.flatMap (fun a => [a.subject, a.object])

/-- §8 "A graph MUST NOT contain unconnected nodes, i.e., nodes which are not connected by an
property to any other node": every node of a graph is the endpoint of an arc. -/
theorem Graph.nodes_connected (g : Graph) (x : Node) (h : x ∈ g.nodes) :
    ∃ a ∈ g, x = a.subject ∨ x = a.object := by
  unfold Graph.nodes at h
  rw [List.mem_flatMap] at h
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨a, ha, ?_⟩
  simp at hx
  exact hx

/-- The parameters of §8: IRI syntax ([RFC3987]) and BCP47 well-formedness, and the
"too large to represent as integers" bound ([JSON-LD11-API] "Data Round Tripping"). -/
structure DMParams where
  isIRI : String → Bool
  isWellFormedLanguageTag : String → Bool
  fitsInteger : JNum → Bool

/-- §8 "A blank node identifier is a string that can be used as an identifier for a blank node
...  Blank node identifiers begin with _:." -/
def DMParams.isBlankNodeIdentifier (_p : DMParams) (s : String) : Bool := isBlankNodeId s

/-- §8 "A language-tagged string consists of a string and a non-empty language tag ... The
language tag MUST be well-formed according to section 2.2.9"; base directions are "ltr" or
"rtl" (Syntax §9.5).  Typed values carry an IRI. -/
def DMParams.wfValue (p : DMParams) : JsonLdValue → Bool
  | .typed _ t => p.isIRI t
  | .string _ d => d.all (fun x => x == "ltr" || x == "rtl")
  | .langString _ tag d => tag != "" && p.isWellFormedLanguageTag tag &&
      d.all (fun x => x == "ltr" || x == "rtl")
  | _ => true

/-- §8 well-formed nodes: IRIs are IRIs, blank node identifiers begin with `_:`, literals are
well-formed values; list items are well-formed nodes. -/
def DMParams.wfNode (p : DMParams) : Node → Bool
  | .iri s => p.isIRI s
  | .blank b => isBlankNodeId b
  | .literal v => p.wfValue v
  | .list items => items.attach.all (fun ⟨x, _⟩ => p.wfNode x)

/-- §8 "A node having an outgoing edge MUST be an IRI or a blank node." and "Every
directed-arc is labeled with an IRI or a blank node identifier." -/
def DMParams.wfArc (p : DMParams) (a : Arc) : Bool :=
  (match a.subject with
    | .iri s => p.isIRI s
    | .blank b => isBlankNodeId b
    | _ => false) &&
  (p.isIRI a.property || isBlankNodeId a.property) &&
  p.wfNode a.object

/-- §8 "Each named graph is a pair consisting of an IRI or blank node identifier (the graph
name) and a graph."  The SHOULD-level advice ("Whenever practical, the graph name SHOULD be an
IRI", "a directed-arc SHOULD be labeled with an IRI") is not part of the predicate. -/
def DMParams.wfDataset (p : DMParams) (d : Dataset) : Bool :=
  d.defaultGraph.all p.wfArc &&
  d.namedGraphs.all (fun ng => (p.isIRI ng.1 || isBlankNodeId ng.1) && ng.2.all p.wfArc)

/-- The XML Schema namespace (API §3 namespace prefixes). -/
def xsd : String := "http://www.w3.org/2001/XMLSchema#"

/-- §8 the datatype a native JSON-LD value is interpreted with: "a string (which is
interpreted as a typed value with type xsd:string), a number (numbers with a non-zero
fractional part ..., or which are too large to represent as integers ..., are interpreted as
typed values with type xsd:double, all other numbers are interpreted as typed values with
type xsd:integer), true or false (which are interpreted as typed values with type
xsd:boolean)".  `none` for typed values and language-tagged strings. -/
def DMParams.nativeDatatype (p : DMParams) : JsonLdValue → Option String
  | .string _ _ => some (xsd ++ "string")
  | .number n => some (if n.hasNonZeroFraction || !p.fitsInteger n then xsd ++ "double" else xsd ++ "integer")
  | .boolean _ => some (xsd ++ "boolean")
  | _ => none

/-- The standard instance: IRIs by the RFC 3987 `IRI` production and language tags by the
RFC 5646 (BCP 47) `Language-Tag` production, both transcribed in Part 8 (`Iri`).  The integer
bound stays a parameter: the API leaves the integer range to the processor ("too large to
represent as integers" in the processor's native integer type). -/
def DMParams.standard (fitsInteger : JNum → Bool) : DMParams where
  isIRI := rfc3987IsIRI
  isWellFormedLanguageTag := bcp47WellFormed
  fitsInteger := fitsInteger

/-- §8 with the standard instance: an RFC 3987 IRI and a well-formed tag are accepted; a
string with a space is not an IRI, and `en_US` is not a well-formed tag. -/
theorem standard_examples :
    (DMParams.standard (fun _ => true)).isIRI "http://x.example/s" = true ∧
    (DMParams.standard (fun _ => true)).wfValue (.langString "colour" "en-GB" none) = true ∧
    (DMParams.standard (fun _ => true)).wfArc
      ⟨.iri "http://x.example/a b", "http://x.example/p", .iri "http://x.example/o"⟩ = false ∧
    (DMParams.standard (fun _ => true)).wfValue (.langString "x" "en_US" none) = false := by
  decide +kernel

/-- A parameter instance for the checks below. -/
def sampleParams : DMParams where
  isIRI := fun s => strHasChar s ':' && !isBlankNodeId s
  isWellFormedLanguageTag := fun s => s != ""
  fitsInteger := fun n => n.exponent ≤ 20

theorem datatype_examples :
    sampleParams.nativeDatatype (.number ⟨15, -1⟩) = some (xsd ++ "double") ∧
    sampleParams.nativeDatatype (.number ⟨150, -1⟩) = some (xsd ++ "integer") ∧
    sampleParams.nativeDatatype (.boolean true) = some (xsd ++ "boolean") ∧
    sampleParams.nativeDatatype (.string "a" none) = some (xsd ++ "string") := by decide

/-- §8 "A node having an outgoing edge MUST be an IRI or a blank node": an arc from a literal
is rejected. -/
theorem literal_subject_rejected :
    sampleParams.wfArc ⟨.literal (.boolean true), "http://x/p", .iri "http://x/o"⟩ = false := by
  decide

/-- §8 "non-empty language tag". -/
theorem empty_tag_rejected : sampleParams.wfValue (.langString "x" "" none) = false := by decide

end Owl2Verify.SemWeb.Full.JsonLdExpand.DataModel
