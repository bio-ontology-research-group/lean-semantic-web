import Owl2Verify.SemWeb.Full.RdfXml.Grammar

/-!
# RDF 1.1 XML Syntax: test harness

* a sample instance of the XML-literal serialisation parameter;
* builders to hand-transcribe XML documents as Information Sets;
* a graph comparison with an explicit blank-node bijection (an isomorphism certificate);
* every example of sections 2 (Examples 1–20) and a sample of the official RDF/XML test
  suite (<https://www.w3.org/2013/RDFXMLTests/>), positive and negative.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-! ## Sample XML-literal serialiser (test instance of `Params.serializeLiteral`)

An approximation of XPath `fn:serialize` with the XML output method: character data escapes
`&`, `<`, `>`; attribute values escape `&`, `<`, `"`; top-level elements carry declarations of
all in-scope namespaces (the XPath data model gives every element node its in-scope
namespaces), nested elements their own declarations; empty elements as `<x></x>` (as in the
2004 outputs and the test suite). -/

/-- Escape character data. -/
def escText (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if c == '&' then "&amp;".toList else if c == '<' then "&lt;".toList
    else if c == '>' then "&gt;".toList else [c])

/-- Escape an attribute value. -/
def escAttrVal (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if c == '&' then "&amp;".toList else if c == '<' then "&lt;".toList
    else if c == '"' then "&quot;".toList else [c])

/-- Qualified name. -/
def qname (p : Option String) (l : String) : String :=
  match p with
  | some p => p ++ ":" ++ l
  | none => l

/-- A namespace declaration attribute. -/
def nsDeclText (d : Option String × String) : String :=
  match d.1 with
  | some p => " xmlns:" ++ p ++ "=\"" ++ escAttrVal d.2 ++ "\""
  | none => " xmlns=\"" ++ escAttrVal d.2 ++ "\""

mutual
/-- Serialise one item; `decls` are the namespace declarations to write on it. -/
def serItem (decls : List (Option String × String)) : Item → String
  | .element p l _ ds as _ cs =>
    let attrs := (as.map fun a => " " ++ qname a.pfx a.localName ++ "=\"" ++
      escAttrVal a.normalizedValue ++ "\"").foldl (· ++ ·) ""
    let nsText := ((decls ++ ds.filter fun d => !(decls.any fun e => e.1 == d.1)).map
      nsDeclText).foldl (· ++ ·) ""
    "<" ++ qname p l ++ nsText ++ attrs ++ ">" ++ serItems cs ++ "</" ++ qname p l ++ ">"
  | .chars s => escText s
  | .comment c => "<!--" ++ c ++ "-->"
  | .pi t c => "<?" ++ t ++ " " ++ c ++ "?>"
  | .other => ""
/-- Serialise nested content (no extra declarations). -/
def serItems : List Item → String
  | [] => ""
  | i :: is => serItem [] i ++ serItems is
end

/-- Serialise the content of a `rdf:parseType="Literal"` element. -/
def sampleSerialize (inScope : List (Option String × String)) (cs : List Item) : String :=
  (cs.map (serItem (inScope.filter fun d => d.1 != some "xml"))).foldl (· ++ ·) ""

/-- Test parameters: the sample RFC 3986 resolver, every string accepted as an IRI reference,
the sample serialiser. -/
def testParams : Params Item := ⟨rfc3986Resolve, fun _ => true, sampleSerialize⟩

/-! ## Builders for hand transcription -/

/-- An attribute `pfx:local="v"` in namespace `ns`. -/
def nsA (pfx ns ln v : String) : AttrII := ⟨some pfx, ln, some ns, v⟩
/-- `rdf:local="v"`. -/
def rA (ln v : String) : AttrII := nsA "rdf" rdfNS ln v
/-- `xml:local="v"`. -/
def xA (ln v : String) : AttrII := nsA "xml" xmlNS ln v
/-- An unprefixed attribute (no namespace). -/
def bareA (ln v : String) : AttrII := ⟨none, ln, none, v⟩

/-- An element `pfx:local` in namespace `ns`, with namespace declarations `ds`. -/
def nsEd (pfx ns ln : String) (ds : List (Option String × String)) (as : List AttrII)
    (cs : List Item) : Item :=
  .element (some pfx) ln (some ns) ds as "" cs
/-- An element without namespace declarations. -/
def nsE (pfx ns ln : String) (as : List AttrII) (cs : List Item) : Item :=
  nsEd pfx ns ln [] as cs
/-- An element in the default namespace `ns` (no prefix). -/
def dE (ns ln : String) (as : List AttrII) (cs : List Item) : Item :=
  .element none ln (some ns) [] as "" cs
/-- An `rdf:` element. -/
def rE (ln : String) (as : List AttrII) (cs : List Item) : Item := nsE "rdf" rdfNS ln as cs
/-- Character data. -/
def tx (s : String) : Item := .chars s
/-- Indented element content: a newline-and-spaces text item before each child and at the
end (the white space of a pretty-printed document). -/
def ind (cs : List Item) : List Item := cs.flatMap (fun c => [tx "\n  ", c]) ++ [tx "\n"]

/-- Namespaces of the examples. -/
def dcNS : String := "http://purl.org/dc/elements/1.1/"
def exNS : String := "http://example.org/stuff/1.0/"
def egNS : String := "http://example.org/"
/-- `ex:` elements and attributes of section 2. -/
def exE (l : String) (as : List AttrII) (cs : List Item) : Item := nsE "ex" exNS l as cs
def exA (l v : String) : AttrII := nsA "ex" exNS l v
def dcE (l : String) (as : List AttrII) (cs : List Item) : Item := nsE "dc" dcNS l as cs
def dcA (l v : String) : AttrII := nsA "dc" dcNS l v
def egE (l : String) (as : List AttrII) (cs : List Item) : Item := nsE "eg" egNS l as cs
def egA (l v : String) : AttrII := nsA "eg" egNS l v

/-- A document with base URI `base` whose children are `cs`; [base URI] of the elements is
computed with XML Base and the sample resolver. -/
def mkDoc (base : String) (cs : List Item) : DocumentII := DocumentII.mk' rfc3986Resolve base cs

/-- `<rdf:RDF ...> content </rdf:RDF>` as a whole document. -/
def rdfDoc (base : String) (as : List AttrII) (cs : List Item) : DocumentII :=
  mkDoc base [rE "RDF" as (ind cs)]

/-! ## Expected graphs and an isomorphism certificate -/

/-- Expected-graph builders: IRIs, blank nodes with the labels of the test's N-Triples file,
literals. -/
def I (s : String) : Term := .iri s
def B (s : String) : Term := .bnode (.named s)
def L (s : String) : Term := .plain s ""
def LL (s l : String) : Term := .plain s l
def TL (s d : String) : Term := .typed s d
def T (s : Term) (p : String) (o : Term) : Triple := ⟨s, p, o⟩

/-- Rename the blank nodes of an expected term by a finite map (labels of the N-Triples file
to identifiers produced by the parser); unmapped labels are kept. -/
def renameT (m : List (String × BNodeId)) : Term → Term
  | .bnode (.named s) =>
    match m.find? (·.1 == s) with
    | some (_, b) => .bnode b
    | none => .bnode (.named s)
  | t => t

/-- All values of the map are distinct (the renaming is injective). -/
def injectiveMap : List (String × BNodeId) → Bool
  | [] => true
  | (k, v) :: rest => !(rest.any fun p => p.2 == v || p.1 == k) && injectiveMap rest

/-- The blank node labels of an expected term. -/
def bnodeLabels : Term → List String
  | .bnode (.named s) => [s]
  | _ => []

/-- Every blank node label of the expected graph is renamed by `m`. -/
def allMapped (m : List (String × BNodeId)) (expected : List Triple) : Bool :=
  expected.all fun t => (bnodeLabels t.s ++ bnodeLabels t.o).all fun l => m.any (·.1 == l)

/-- Isomorphism certificate: with an injective renaming `m` of all the expected graph's blank
node labels, the renamed expected graph and the produced graph contain the same triples
(graphs are sets; "Software ... MAY eliminate duplicate predicate arcs", §6).  Then `m`
restricted to the expected graph's labels is a bijection onto the produced graph's blank
nodes that maps one graph onto the other. -/
def isoWith (m : List (String × BNodeId)) (expected produced : List Triple) : Bool :=
  let ren := expected.map fun t => (⟨renameT m t.s, t.p, renameT m t.o⟩ : Triple)
  injectiveMap m && allMapped m expected && ren.all (produced.contains ·) &&
    produced.all (ren.contains ·)

/-- The check run by every positive test: the document parses and its graph is isomorphic,
via `m`, to the expected one. -/
def checkPos (d : DocumentII) (m : List (String × BNodeId)) (expected : List Triple) : Bool :=
  match parse testParams d with
  | .ok o => isoWith m expected o.triples
  | .error _ => false

/-- The check run by every negative test: the document is rejected. -/
def checkNeg (d : DocumentII) : Bool :=
  match parse testParams d with
  | .ok _ => false
  | .error _ => true

/-- Generated blank node number `n`. -/
def G (n : Nat) : BNodeId := .gen n

end Owl2Verify.SemWeb.Full.RdfXml
