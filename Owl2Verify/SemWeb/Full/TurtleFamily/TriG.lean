import Owl2Verify.SemWeb.Full.TurtleFamily.Turtle

/-!
# RDF 1.1 TriG (W3C Recommendation 25 February 2014): full translation

Section numbers refer to https://www.w3.org/TR/trig/ .  TriG is Turtle plus graph statements;
its grammar reuses Turtle's productions by number (labels `[n]`) and adds its own (`[ng]`).
Pipeline: text -> `Turtle.lex true` (the Turtle tokeniser with `{`, `}` and "GRAPH") ->
`parseDoc` (syntax tree of `trigDoc`) -> `evalDoc` (§5: parser state with `curGraph`) -> quads and
dataset.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily.TriG

open Turtle (Tok Iri BlankNode Obj Verb Subject Triples Directive pIri pBlankNode pPOL pVerb startsVerb pTriples)

/-! ## §4.5 Grammar: terminals (productions of the Turtle grammar, as in the TriG document) -/

/-- `[19] IRIREF` -/
def IRIREF : Re := TurtleFamily.IRIREF
/-- `[139s] PNAME_NS` -/
def PNAME_NS : Re := Turtle.PNAME_NS
/-- `[140s] PNAME_LN` -/
def PNAME_LN : Re := Turtle.PNAME_LN
/-- `[141s] BLANK_NODE_LABEL` -/
def BLANK_NODE_LABEL : Re := Turtle.BLANK_NODE_LABEL
/-- `[144s] LANGTAG` -/
def LANGTAG : Re := TurtleFamily.LANGTAG
/-- `[20] INTEGER` -/
def INTEGER : Re := Turtle.INTEGER
/-- `[21] DECIMAL ::= [+-]? ([0-9]* '.' [0-9]+)` (TriG writes it with parentheses; same language
as Turtle's `[20] DECIMAL`, checked on samples below). -/
def DECIMAL : Re :=
  Turtle.seqs [.opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)]),
    Turtle.seqs [.star (.cls [rDigit]), .chr 0x2E, .plus (.cls [rDigit])]]
/-- `[22] DOUBLE` -/
def DOUBLE : Re := Turtle.DOUBLE
/-- `[154s] EXPONENT` -/
def EXPONENT : Re := Turtle.EXPONENT
/-- `[23] STRING_LITERAL_QUOTE` -/
def STRING_LITERAL_QUOTE : Re := TurtleFamily.STRING_LITERAL_QUOTE
/-- `[24] STRING_LITERAL_SINGLE_QUOTE` -/
def STRING_LITERAL_SINGLE_QUOTE : Re := Turtle.STRING_LITERAL_SINGLE_QUOTE
/-- `[25] STRING_LITERAL_LONG_SINGLE_QUOTE` -/
def STRING_LITERAL_LONG_SINGLE_QUOTE : Re := Turtle.STRING_LITERAL_LONG_SINGLE_QUOTE
/-- `[26] STRING_LITERAL_LONG_QUOTE` -/
def STRING_LITERAL_LONG_QUOTE : Re := Turtle.STRING_LITERAL_LONG_QUOTE
/-- `[27] UCHAR` -/
def UCHAR : Re := TurtleFamily.UCHAR
/-- `[159s] ECHAR` -/
def ECHAR : Re := TurtleFamily.ECHAR
/-- `[160s] NIL ::= '(' WS* ')'`.  Defined in the TriG grammar but not referenced by any other
production (the grammar uses `collection ::= '(' object* ')'` instead). -/
def NIL : Re := Turtle.seqs [.chr 0x28, .star Turtle.WS, .chr 0x29]
/-- `[161s] WS` -/
def WS : Re := Turtle.WS
/-- `[162s] ANON ::= '[' WS* ']'` -/
def ANON : Re := Turtle.ANON
/-- `[163s] PN_CHARS_BASE` -/
def PN_CHARS_BASE : Re := TurtleFamily.PN_CHARS_BASE
/-- `[164s] PN_CHARS_U` -/
def PN_CHARS_U : Re := Turtle.PN_CHARS_U
/-- `[166s] PN_CHARS` -/
def PN_CHARS : Re := Turtle.PN_CHARS
/-- `[167s] PN_PREFIX` -/
def PN_PREFIX : Re := Turtle.PN_PREFIX
/-- `[168s] PN_LOCAL` -/
def PN_LOCAL : Re := Turtle.PN_LOCAL
/-- `[169s] PLX` -/
def PLX : Re := Turtle.PLX
/-- `[170s] PERCENT` -/
def PERCENT : Re := Turtle.PERCENT
/-- `[171s] HEX` -/
def HEX : Re := TurtleFamily.HEX
/-- `[172s] PN_LOCAL_ESC` -/
def PN_LOCAL_ESC : Re := Turtle.PN_LOCAL_ESC

/-- Tokeniser: Turtle's, with `{`, `}` and case-insensitive "GRAPH". -/
def lex (doc : Text) : Except Err (List Tok) := Turtle.lex true doc

/-! ## §4.5 Grammar: syntax tree -/

/-- `[7g] labelOrSubject ::= iri | BlankNode` -/
inductive LabelOrSubject where
  | iri (i : Iri)
  | blank (b : BlankNode)
  deriving DecidableEq, Repr

/-- `[14] blank ::= BlankNode | collection` (TriG's grouping used in `subject` and `object`). -/
inductive Blank where
  | node (b : BlankNode)
  | collection (items : List Obj)
  deriving BEq

/-- `[10] subject ::= iri | blank` as Turtle's `subject`. -/
def Blank.toSubject : Blank → Subject
  | .node b => .blank b
  | .collection items => .collection items

/-- `[12] object ::= iri | blank | blankNodePropertyList | literal` as Turtle's `object`. -/
def Blank.toObj : Blank → Obj
  | .node b => .blank b
  | .collection items => .collection items

/-- `[6g] triplesBlock ::= triples ('.' triplesBlock?)?`: `one t` is `triples`, `dot t` is
`triples '.'`, `cons t rest` is `triples '.' triplesBlock`. -/
inductive TriplesBlock where
  | one (t : Triples)
  | dot (t : Triples)
  | cons (t : Triples) (rest : TriplesBlock)
  deriving BEq

/-- `[5g] wrappedGraph ::= '{' triplesBlock? '}'` -/
abbrev WrappedGraph := Option TriplesBlock

/-- `[4g] triples2 ::= blankNodePropertyList predicateObjectList? '.' | collection
predicateObjectList '.'` -/
inductive Triples2 where
  | bnpl (pl : List (Verb × List Obj)) (pol : Option (List (Verb × List Obj)))
  | collection (items : List Obj) (pol : List (Verb × List Obj))
  deriving BEq

/-- `[3g] triplesOrGraph ::= labelOrSubject (wrappedGraph | predicateObjectList '.')` -/
inductive TriplesOrGraph where
  | graph (l : LabelOrSubject) (g : WrappedGraph)
  | triples (l : LabelOrSubject) (pol : List (Verb × List Obj))
  deriving BEq

/-- `[2g] block ::= triplesOrGraph | wrappedGraph | triples2 | "GRAPH" labelOrSubject
wrappedGraph` -/
inductive Block where
  | triplesOrGraph (t : TriplesOrGraph)
  | wrappedGraph (g : WrappedGraph)
  | triples2 (t : Triples2)
  | graph (l : LabelOrSubject) (g : WrappedGraph)
  deriving BEq

/-- One item of `[1g] trigDoc ::= (directive | block)*`. -/
inductive Item where
  | directive (d : Directive)
  | block (b : Block)
  deriving BEq

/-- `[1g] trigDoc`. -/
abbrev TrigDoc := List Item

/-! ## §4.5 Grammar: recogniser over tokens -/

/-- Recogniser for `[7g] labelOrSubject`. -/
def pLabelOrSubject (ts : List Tok) : Option (LabelOrSubject × List Tok) :=
  match pBlankNode ts with
  | some (b, ts) => some (.blank b, ts)
  | none => (pIri ts).map fun p => (.iri p.1, p.2)

/-- Recogniser for `[14] blank`. -/
def pBlank (n : Nat) (ts : List Tok) : Option (Blank × List Tok) :=
  match ts with
  | .lparen :: ts => (Turtle.pCollection n ts).map fun p => (.collection p.1, p.2)
  | _ => (pBlankNode ts).map fun p => (.node p.1, p.2)

/-- Recogniser for `[10] subject ::= iri | blank`. -/
def pSubject (n : Nat) (ts : List Tok) : Option (Subject × List Tok) :=
  match pIri ts with
  | some (i, ts) => some (.iri i, ts)
  | none => (pBlank n ts).map fun p => (p.1.toSubject, p.2)

/-- A token that can start a `triples`. -/
def startsTriples : List Tok → Bool
  | .lbrack :: _ => true
  | .lparen :: _ => true
  | .anon :: _ => true
  | .blankLabel _ :: _ => true
  | .iriref _ :: _ => true
  | .pnameLn _ _ :: _ => true
  | .pnameNs _ :: _ => true
  | _ => false

/-- Recogniser for `[6g] triplesBlock ::= triples ('.' triplesBlock?)?` (with fuel). -/
def pTriplesBlock : Nat → List Tok → Option (TriplesBlock × List Tok)
  | 0, _ => none
  | n + 1, ts =>
      match pTriples n ts with
      | some (t, .dot :: ts') =>
          if startsTriples ts' then
            (match pTriplesBlock n ts' with
             | some (tb, r) => some (.cons t tb, r)
             | none => none)
          else some (.dot t, ts')
      | some (t, ts') => some (.one t, ts')
      | none => none

/-- Recogniser for `[5g] wrappedGraph ::= '{' triplesBlock? '}'`. -/
def pWrappedGraph (n : Nat) : List Tok → Option (WrappedGraph × List Tok)
  | .lbrace :: .rbrace :: ts => some (none, ts)
  | .lbrace :: ts =>
      match pTriplesBlock n ts with
      | some (tb, .rbrace :: ts) => some (some tb, ts)
      | _ => none
  | _ => none

/-- Recogniser for `[4g] triples2`. -/
def pTriples2 (n : Nat) (ts : List Tok) : Option (Triples2 × List Tok) :=
  match ts with
  | .lbrack :: ts =>
      match pPOL n ts with
      | some (pl, .rbrack :: ts) =>
          if startsVerb ts then
            (match pPOL n ts with
             | some (pol, .dot :: ts) => some (.bnpl pl (some pol), ts)
             | _ => none)
          else
            (match ts with
             | .dot :: ts => some (.bnpl pl none, ts)
             | _ => none)
      | _ => none
  | .lparen :: ts =>
      match Turtle.pCollection n ts with
      | some (items, ts) =>
          match pPOL n ts with
          | some (pol, .dot :: ts) => some (.collection items pol, ts)
          | _ => none
      | none => none
  | _ => none

/-- Recogniser for `[3g] triplesOrGraph`. -/
def pTriplesOrGraph (n : Nat) (ts : List Tok) : Option (TriplesOrGraph × List Tok) :=
  match pLabelOrSubject ts with
  | none => none
  | some (l, ts) =>
    match ts with
    | .lbrace :: _ =>
        match pWrappedGraph n ts with
        | some (g, ts) => some (.graph l g, ts)
        | none => none
    | _ =>
        match pPOL n ts with
        | some (pol, .dot :: ts) => some (.triples l pol, ts)
        | _ => none

/-- Recogniser for `[2g] block`. -/
def pBlock (n : Nat) (ts : List Tok) : Option (Block × List Tok) :=
  match ts with
  | .kwGraph :: ts =>
      match pLabelOrSubject ts with
      | some (l, ts) =>
          match pWrappedGraph n ts with
          | some (g, ts) => some (.graph l g, ts)
          | none => none
      | none => none
  | .lbrace :: _ => (pWrappedGraph n ts).map fun p => (.wrappedGraph p.1, p.2)
  | .lbrack :: _ => (pTriples2 n ts).map fun p => (.triples2 p.1, p.2)
  | .lparen :: _ => (pTriples2 n ts).map fun p => (.triples2 p.1, p.2)
  | _ => (pTriplesOrGraph n ts).map fun p => (.triplesOrGraph p.1, p.2)

/-- Recogniser for an item of `[1g]`: `directive | block`. -/
def pItem (n : Nat) (ts : List Tok) : Option (Item × List Tok) :=
  match ts with
  | .atPrefix :: .pnameNs p :: .iriref i :: .dot :: ts => some (.directive (.prefixID p i), ts)
  | .atBase :: .iriref i :: .dot :: ts => some (.directive (.base i), ts)
  | .sparqlPrefix :: .pnameNs p :: .iriref i :: ts => some (.directive (.sparqlPrefix p i), ts)
  | .sparqlBase :: .iriref i :: ts => some (.directive (.sparqlBase i), ts)
  | _ => (pBlock n ts).map fun p => (.block p.1, p.2)

/-- `[1g] trigDoc ::= (directive | block)*`. -/
def pDoc (n : Nat) : Nat → List Tok → Option TrigDoc
  | _, [] => some []
  | 0, _ => none
  | m + 1, ts =>
      match pItem n ts with
      | some (it, ts) => (pDoc n m ts).map (it :: ·)
      | none => none

/-- Parse a token list as `trigDoc` (fuel `4 * tokens + 8`, as for Turtle). -/
def parseDoc (ts : List Tok) : Option TrigDoc := pDoc (4 * ts.length + 8) (ts.length + 1) ts

/-- Syntax tree of a TriG document. -/
def parseSyntax (doc : Text) : Except Err TrigDoc :=
  match lex doc with
  | .error e => .error e
  | .ok ts => match parseDoc ts with
      | some d => .ok d
      | none => .error .syntax

/-- §3: the document is in the TriG language. -/
def conforms (doc : Text) : Bool :=
  match parseSyntax doc with | .ok _ => true | .error _ => false

/-! ## §5 Parsing -/

open Turtle (PState M evalIri evalBlank setSubject setGraph evalTriples expandPOL expandObj fresh)

/-- §5.3.1: the term a `labelOrSubject` denotes (it sets both `curGraph` and `curSubject`,
"only one of these will be used"). -/
def evalLabel (P : Params) : LabelOrSubject → M Term
  | .iri i => do pure (.iri (← evalIri P i))
  | .blank b => evalBlank b

/-- Record a graph label (so that empty named graphs are part of the dataset). -/
def declareGraph (t : Term) : M Unit := fun st => .ok ((), { st with graphs := t :: st.graphs })

/-- `[6g] triplesBlock`: the triples are produced into `curGraph`. -/
def evalTriplesBlock (P : Params) : TriplesBlock → M Unit
  | .one t => evalTriples P t
  | .dot t => evalTriples P t
  | .cons t rest => do
      evalTriples P t
      evalTriplesBlock P rest

/-- `[5g] wrappedGraph`. -/
def evalWrapped (P : Params) : WrappedGraph → M Unit
  | none => pure ()
  | some tb => evalTriplesBlock P tb

/-- `[4g] triples2`: "The grammar production in rule triples2" sets `curGraph` undefined (the
default graph); the triples are Turtle's. -/
def evalTriples2 (P : Params) : Triples2 → M Unit
  | .bnpl pl pol => evalTriples P (.bnpl pl pol)
  | .collection items pol => evalTriples P (.subj (.collection items) pol)

/-- `[2g] block`, following §5.3.1:
* `labelOrSubject wrappedGraph` (in `triplesOrGraph`) and `"GRAPH" labelOrSubject wrappedGraph`:
  the label sets `curGraph`;
* `labelOrSubject predicateObjectList '.'`: "unsets curGraph before handling
  predicateObjectLists";
* `wrappedGraph` in rule `block` and `triples2`: `curGraph` undefined (default graph). -/
def evalBlock (P : Params) : Block → M Unit
  | .triplesOrGraph (.graph l g) => do
      let t ← evalLabel P l
      setGraph (some t)
      setSubject t
      declareGraph t
      evalWrapped P g
  | .triplesOrGraph (.triples l pol) => do
      let t ← evalLabel P l
      setGraph (some t)
      setSubject t
      setGraph none
      expandPOL P pol
  | .wrappedGraph g => do
      setGraph none
      evalWrapped P g
  | .triples2 t => do
      setGraph none
      evalTriples2 P t
  | .graph l g => do
      let t ← evalLabel P l
      setGraph (some t)
      declareGraph t
      evalWrapped P g

/-- One item of the document. -/
def evalItem (P : Params) : Item → M Unit
  | .directive d => Turtle.evalDirective P d
  | .block b => evalBlock P b

/-- Run the items from the initial state. -/
def runDoc (P : Params) (d : TrigDoc) : Except Err PState :=
  (d.forM (evalItem P)).run (Turtle.PState.init P) |>.map Prod.snd

/-- The quads of a document in the order produced. -/
def evalQuads (P : Params) (d : TrigDoc) : Except Err (List Quad) :=
  (runDoc P d).map fun st => st.out.reverse

/-- §5.3: "A TriG document defines an RDF Dataset composed of one default graph and zero or more
named graphs."  Graph labels of empty graphs are kept. -/
def evalDoc (P : Params) (d : TrigDoc) : Except Err Dataset :=
  (runDoc P d).map fun st => Dataset.ofQuads st.out.reverse st.graphs.reverse

/-- Parse a TriG document to its quads. -/
def parseQuads (P : Params) (doc : Text) : Except Err (List Quad) :=
  match parseSyntax doc with
  | .error e => .error e
  | .ok d => evalQuads P d

/-- Parse a TriG document to its dataset. -/
def parse (P : Params) (doc : Text) : Except Err Dataset :=
  match parseSyntax doc with
  | .error e => .error e
  | .ok d => evalDoc P d

/-! ## §3 Conformance and media type (constants) -/

/-- §3: "The IRI that identifies the TriG language". -/
def languageIri : String := "http://www.w3.org/ns/formats/TriG"
/-- §3.1: media type. -/
def mediaType : String := "application/trig"
/-- App. B: recommended file extension. -/
def fileExtension : String := ".trig"

/-! ## Validation: the document's own examples -/

section Validation

/-- Quads in a named graph. -/
def inG (g : Text) (t : Triple) : Quad := ⟨some (.iri g), t⟩
/-- Quads in the default graph. -/
def inD (t : Triple) : Quad := ⟨none, t⟩

def runQ (doc : Text) : Option (List Quad) := (parseQuads testParams doc).toOption
def runD (doc : Text) : Option Dataset := (parse testParams doc).toOption

/-- The `rdf:type` predicate as a term. -/
def tType : Term := .iri rdfType
def tFirst : Term := .iri rdfFirst
def tRest : Term := .iri rdfRest
def tNil : Term := .iri rdfNil

/-- Example 1 (§2.2): one named graph. -/
def ex1 : Text := cps! r#"# This document encodes one graph.
@prefix ex: <http://www.example.org/vocabulary#> .
@prefix : <http://www.example.org/exampleDocument#> .

:G1 { :Monica a ex:Person ;
              ex:name "Monica Murphy" ;
              ex:homepage <http://www.monicamurphy.org> ;
              ex:email <mailto:monica@monicamurphy.org> ;
              ex:hasSkill ex:Management ,
                          ex:Programming . }
"#

theorem ex1_quads : runQ ex1 = some
    [inG (cps! "http://www.example.org/exampleDocument#G1") (spo! "http://www.example.org/exampleDocument#Monica" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://www.example.org/vocabulary#Person"),
     inG (cps! "http://www.example.org/exampleDocument#G1") ⟨iri! "http://www.example.org/exampleDocument#Monica", iri! "http://www.example.org/vocabulary#name", str! "Monica Murphy"⟩,
     inG (cps! "http://www.example.org/exampleDocument#G1") (spo! "http://www.example.org/exampleDocument#Monica" "http://www.example.org/vocabulary#homepage" "http://www.monicamurphy.org"),
     inG (cps! "http://www.example.org/exampleDocument#G1") (spo! "http://www.example.org/exampleDocument#Monica" "http://www.example.org/vocabulary#email" "mailto:monica@monicamurphy.org"),
     inG (cps! "http://www.example.org/exampleDocument#G1") (spo! "http://www.example.org/exampleDocument#Monica" "http://www.example.org/vocabulary#hasSkill" "http://www.example.org/vocabulary#Management"),
     inG (cps! "http://www.example.org/exampleDocument#G1") (spo! "http://www.example.org/exampleDocument#Monica" "http://www.example.org/vocabulary#hasSkill" "http://www.example.org/vocabulary#Programming")] := by
  decide +kernel

/-- Example 2 (§2.2): a default graph and two named graphs. -/
def ex2 : Text := cps! r#"# This document contains a default graph and two named graphs.

@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix dc: <http://purl.org/dc/terms/> .
@prefix foaf: <http://xmlns.com/foaf/0.1/> .

# default graph
    {
      <http://example.org/bob> dc:publisher "Bob" .
      <http://example.org/alice> dc:publisher "Alice" .
    }

<http://example.org/bob>
    {
       _:a foaf:name "Bob" .
       _:a foaf:mbox <mailto:bob@oldcorp.example.org> .
       _:a foaf:knows _:b .
    }

<http://example.org/alice>
    {
       _:b foaf:name "Alice" .
       _:b foaf:mbox <mailto:alice@work.example.org> .
    }				"#

theorem ex2_quads : runQ ex2 = some
    [inD ⟨iri! "http://example.org/bob", iri! "http://purl.org/dc/terms/publisher", str! "Bob"⟩,
     inD ⟨iri! "http://example.org/alice", iri! "http://purl.org/dc/terms/publisher", str! "Alice"⟩,
     inG (cps! "http://example.org/bob") ⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/name", str! "Bob"⟩,
     inG (cps! "http://example.org/bob") ⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/mbox", iri! "mailto:bob@oldcorp.example.org"⟩,
     inG (cps! "http://example.org/bob") ⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 1⟩,
     inG (cps! "http://example.org/alice") ⟨.bnode 1, iri! "http://xmlns.com/foaf/0.1/name", str! "Alice"⟩,
     inG (cps! "http://example.org/alice") ⟨.bnode 1, iri! "http://xmlns.com/foaf/0.1/mbox", iri! "mailto:alice@work.example.org"⟩] := by
  decide +kernel

/-- §2.3.1: "BlankNodes sharing the same label in differently labeled graph statements are
considered to be the same BlankNode": `_:b` of the graph `bob` and of the graph `alice` is node 1.
Dataset shape: two triples in the default graph, graphs of 3 and 2 triples. -/
theorem ex2_dataset :
    (runD ex2).map (fun d => (d.defaultGraph.length, d.named.map (fun x => x.2.length))) = some (2, [3, 2]) := by
  decide +kernel

/-- Example 3 (§2.2), exactly as printed: its first comment continues on a second line that is
not a comment (Observation TG-1). -/
def ex3 : Text := cps! r#"# This document contains a same data as the
previous example.

@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix dc: <http://purl.org/dc/terms/> .
@prefix foaf: <http://xmlns.com/foaf/0.1/> .

# default graph - no {} used.
<http://example.org/bob> dc:publisher "Bob" .
<http://example.org/alice> dc:publisher "Alice" .

# GRAPH keyword to highlight a named graph
# Abbreviation of triples using ;
GRAPH <http://example.org/bob>
{
   [] foaf:name "Bob" ;
      foaf:mbox <mailto:bob@oldcorp.example.org> ;
      foaf:knows _:b .
}

GRAPH <http://example.org/alice>
{
    _:b foaf:name "Alice" ;
        foaf:mbox <mailto:alice@work.example.org>
}"#

/-- Example 3 with the second comment line commented. -/
def ex3fixed : Text := cps! r#"# This document contains a same data as the
# previous example.

@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix dc: <http://purl.org/dc/terms/> .
@prefix foaf: <http://xmlns.com/foaf/0.1/> .

# default graph - no {} used.
<http://example.org/bob> dc:publisher "Bob" .
<http://example.org/alice> dc:publisher "Alice" .

# GRAPH keyword to highlight a named graph
# Abbreviation of triples using ;
GRAPH <http://example.org/bob>
{
   [] foaf:name "Bob" ;
      foaf:mbox <mailto:bob@oldcorp.example.org> ;
      foaf:knows _:b .
}

GRAPH <http://example.org/alice>
{
    _:b foaf:name "Alice" ;
        foaf:mbox <mailto:alice@work.example.org>
}"#

/-- Example 3 as printed is not a TriG document; with the comment fixed it is, and it denotes
the same dataset as Example 2 (the `[]` is the `_:a` of Example 2). -/
theorem ex3_as_printed_not_trig : conforms ex3 = false ∧ conforms ex3fixed = true := by
  decide +kernel

theorem ex3_iso_ex2 : isoQuads ((runQ ex3fixed).getD []) ((runQ ex2).getD []) = true ∧
    (runQ ex3fixed).map List.length = some 7 := by
  decide +kernel


/-! Graph statements, graph labels and the grammar's edge cases. -/

/-- §2: a graph label used for several graph statements takes the union. -/
theorem graph_union :
    (runD (cps! "<http://a/g> { <http://a/s> <http://a/p> <http://a/o> }\n<http://a/g> { <http://a/s> <http://a/p> <http://a/o2> }")).map
      (fun d => (d.defaultGraph.length, d.named.map (fun x => x.2.length))) = some (0, [2]) := by
  decide +kernel

/-- §2: "An IRI or blank node label used as a graph label may also reoccur as part of any triple
statement" (a triple statement outside a graph statement is in the default graph); a blank node
may label a graph and the same label denotes the same node. -/
theorem blank_graph_label :
    runQ (cps! "_:g { <http://a/s> <http://a/p> <http://a/o> }\n_:g <http://a/p> <http://a/o2> .") =
      some [⟨some (.bnode 0), spo! "http://a/s" "http://a/p" "http://a/o"⟩,
            ⟨none, ⟨.bnode 0, iri! "http://a/p", iri! "http://a/o2"⟩⟩] := by
  decide +kernel

/-- `labelOrSubject predicateObjectList '.'` unsets `curGraph`: triples after a graph statement
and `[] wrappedGraph`, `GRAPH []` forms. -/
theorem graph_forms :
    runQ (cps! "graph <http://a/g> { <http://a/s> <http://a/p> <http://a/o> }\n[] { <http://a/s> <http://a/p> <http://a/o2> }\nGRAPH [] { <http://a/s> <http://a/p> <http://a/o3> }\n{ <http://a/s> <http://a/p> <http://a/o4> }") =
      some [inG (cps! "http://a/g") (spo! "http://a/s" "http://a/p" "http://a/o"),
            ⟨some (.bnode 0), spo! "http://a/s" "http://a/p" "http://a/o2"⟩,
            ⟨some (.bnode 1), spo! "http://a/s" "http://a/p" "http://a/o3"⟩,
            inD (spo! "http://a/s" "http://a/p" "http://a/o4")] := by
  decide +kernel

/-- Empty graphs: an empty named graph is kept in the dataset (N-Quads cannot say this); named
graphs are listed in order of first non-empty occurrence, then the empty ones. -/
theorem empty_graphs :
    (runD (cps! "<http://a/g> { }\n{ }\n<http://a/h> { <http://a/s> <http://a/p> <http://a/o> . }")).map
      (fun d => (d.defaultGraph.length, d.named.map (fun x => x.2.length))) = some (0, [1, 0]) := by
  decide +kernel

/-- Directives apply to all later blocks, inside graph statements too; `PREFIX`/`BASE` forms. -/
theorem directives_across_blocks :
    runQ (cps! "@prefix p: <http://a/> .\n<http://b/g> { p:s p:p p:o }\nBASE <http://c/d/>\n<g2> { <s> <p> <o> }\nPREFIX q: <e/>\nq:x q:y q:z .") =
      some [inG (cps! "http://b/g") (spo! "http://a/s" "http://a/p" "http://a/o"),
            inG (cps! "http://c/d/g2") (spo! "http://c/d/s" "http://c/d/p" "http://c/d/o"),
            inD (spo! "http://c/d/e/x" "http://c/d/e/y" "http://c/d/e/z")] := by
  decide +kernel

/-- Collections and blank node property lists inside a graph put all their triples into the
graph (`curGraph` is kept while `curSubject`/`curPredicate` are saved and restored); at top level
(`triples2`) they go to the default graph. -/
theorem collections_in_graphs :
    (runQ (cps! "<http://a/g> { ( <http://a/x> ) <http://a/p> [ <http://a/q> <http://a/r> ] }")).map
      (fun qs => (qs.length, qs.all (fun q => q.g == some (.iri (cps! "http://a/g"))))) = some (4, true) ∧
    (runQ (cps! "( <http://a/x> ) <http://a/p> <http://a/o> .\n[ <http://a/q> <http://a/r> ] .")).map
      (fun qs => (qs.length, qs.all (fun q => q.g.isNone))) = some (4, true) := by
  decide +kernel

/-- `triplesBlock`: the last `.` is optional; `{ . }` is not a graph. -/
theorem triples_block_forms :
    conforms (cps! "{ <http://a/s> <http://a/p> <http://a/o> . <http://a/s> <http://a/p> <http://a/o2> }") = true ∧
    conforms (cps! "{ <http://a/s> <http://a/p> <http://a/o> . <http://a/s> <http://a/p> <http://a/o2> . }") = true ∧
    conforms (cps! "{ . }") = false ∧
    conforms (cps! "{ <http://a/s> <http://a/p> <http://a/o> .. }") = false := by
  decide +kernel

/-- Things that are not TriG: nested graphs, a missing label after GRAPH, a collection as a graph
label, directives inside graphs, a triple without the final `.` outside a graph, a label with
nothing after it. -/
theorem nonconforming :
    conforms (cps! "<http://a/g> { <http://a/h> { } }") = false ∧
    conforms (cps! "GRAPH { }") = false ∧
    conforms (cps! "( <http://a/x> ) { }") = false ∧
    conforms (cps! "{ @prefix p: <http://a/> . }") = false ∧
    conforms (cps! "<http://a/s> <http://a/p> <http://a/o>") = false ∧
    conforms (cps! "<http://a/g>") = false ∧
    conforms (cps! "GRAPH <http://a/g> <http://a/s> <http://a/p> <http://a/o> .") = false := by
  decide +kernel

/-- Turtle documents are TriG documents: sample (Turtle Example 27). -/
theorem turtle_is_trig_sample :
    conforms (cps! "@prefix : <http://a/> .\n:s :p :o ; :q [ :r :t ] , ( 1 2.0 3E1 ) .") = true := by
  decide +kernel

/-- §4.5 `[21] DECIMAL` (parenthesised) and Turtle's `[20] DECIMAL` agree on samples. -/
theorem decimal_agrees :
    (["", "5", "5.", ".5", "5.5", "+.5", "-5.5", "+", ".", "1.2.3", "0.0", "-.0"].all fun s =>
      decide (DECIMAL.accepts (cps s) = Turtle.DECIMAL.accepts (cps s))) = true := by
  decide +kernel

/-- `[160s] NIL ::= '(' WS* ')'`. -/
theorem nil_production :
    NIL.accepts (cps! "()") = true ∧ NIL.accepts (cps! "( \n )") = true ∧ NIL.accepts (cps! "(a)") = false := by
  decide +kernel

/-- `[14] blank` maps onto Turtle's `subject` and `object` forms. -/
theorem blank_conversion :
    (Blank.node .anon).toSubject == Turtle.Subject.blank .anon ∧
    (Blank.collection []).toObj == Turtle.Obj.collection [] := by decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily.TriG
