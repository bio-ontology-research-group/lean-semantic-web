import Owl2Verify.SemWeb.Full.TurtleFamily.NTriples

/-!
# RDF 1.1 N-Quads (W3C Recommendation 25 February 2014): full translation

Section numbers refer to https://www.w3.org/TR/n-quads/ .  The tokens, the terminals and the
state of §5 are those of N-Triples (the document says "Escape sequence rules are the same as
Turtle", and its terminal productions are literally those of N-Triples with other numbers); the
statement grammar and the dataset construction are N-Quads' own.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily.NQuads

open NTriples (Tok Subject Predicate Object Literal LitSuffix)

/-! ## §4 Grammar: terminals (same languages as N-Triples; N-Quads production numbers) -/

/-- `[8] EOL ::= [#xD#xA]+` -/
def EOL : Re := NTriples.EOL
/-- `[10] IRIREF` -/
def IRIREF : Re := TurtleFamily.IRIREF
/-- `[11] STRING_LITERAL_QUOTE` -/
def STRING_LITERAL_QUOTE : Re := TurtleFamily.STRING_LITERAL_QUOTE
/-- `[141s] BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?` -/
def BLANK_NODE_LABEL : Re := NTriples.BLANK_NODE_LABEL
/-- `[144s] LANGTAG` -/
def LANGTAG : Re := TurtleFamily.LANGTAG
/-- `[12] UCHAR` -/
def UCHAR : Re := TurtleFamily.UCHAR
/-- `[153s] ECHAR` -/
def ECHAR : Re := TurtleFamily.ECHAR
/-- `[157s] PN_CHARS_BASE` -/
def PN_CHARS_BASE : Re := TurtleFamily.PN_CHARS_BASE
/-- `[158s] PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':'` -/
def PN_CHARS_U : Re := NTriples.PN_CHARS_U
/-- `[160s] PN_CHARS` -/
def PN_CHARS : Re := NTriples.PN_CHARS
/-- `[162s] HEX` -/
def HEX : Re := TurtleFamily.HEX

/-- Tokeniser: white space (tab, space), comments, longest match, as in N-Triples §4. -/
def lex (mergeEol : Bool) (doc : Text) : Except Err (List Tok) := NTriples.lex mergeEol doc

/-! ## §4 Grammar: syntax tree and recogniser -/

/-- `[6] graphLabel ::= IRIREF | BLANK_NODE_LABEL` -/
inductive GraphLabel where
  | iri (raw : Text)
  | blank (label : Text)
  deriving DecidableEq, Repr

/-- `[2] statement ::= subject predicate object graphLabel? '.'`
(`[3] subject`, `[4] predicate`, `[5] object`, `[7] literal` are the N-Triples productions). -/
structure Statement where
  subject : Subject
  predicate : Predicate
  object : Object
  graphLabel : Option GraphLabel
  deriving DecidableEq, Repr

/-- `[1] nquadsDoc ::= statement? (EOL statement)* EOL?` as the list of its statements. -/
abbrev NQuadsDoc := List Statement

/-- Recogniser for `[2] statement`. -/
def pStatement (ts : List Tok) : Option (Statement × List Tok) :=
  match NTriples.pSubject ts with
  | none => none
  | some (s, ts) =>
    match NTriples.pPredicate ts with
    | none => none
    | some (p, ts) =>
      match NTriples.pObject ts with
      | none => none
      | some (o, ts) =>
        match ts with
        | .iriref g :: .dot :: ts => some (⟨s, p, o, some (.iri g)⟩, ts)
        | .blank g :: .dot :: ts => some (⟨s, p, o, some (.blank g)⟩, ts)
        | .dot :: ts => some (⟨s, p, o, none⟩, ts)
        | _ => none

/-- The tail `(EOL statement)* EOL?` of `[1]`.  Fuel: number of tokens. -/
def pRest : Nat → List Tok → Option NQuadsDoc
  | _, [] => some []
  | _, [.eol] => some []
  | 0, _ => none
  | n + 1, .eol :: ts =>
      match pStatement ts with
      | some (t, ts) => (pRest n ts).map (t :: ·)
      | none => none
  | _, _ => none

/-- `[1] nquadsDoc ::= statement? (EOL statement)* EOL?`. -/
def parseDoc (ts : List Tok) : Option NQuadsDoc :=
  match pStatement ts with
  | some (t, ts') => (pRest (ts'.length + 1) ts').map (t :: ·)
  | none => pRest (ts.length + 1) ts

/-- Syntax tree of a document. -/
def parseSyntax (mergeEol : Bool) (doc : Text) : Except Err NQuadsDoc :=
  match lex mergeEol doc with
  | .error e => .error e
  | .ok ts => match parseDoc ts with
      | some d => .ok d
      | none => .error .syntax

/-- The document is in the N-Quads language. -/
def conforms (mergeEol : Bool) (doc : Text) : Bool :=
  match parseSyntax mergeEol doc with | .ok _ => true | .error _ => false

/-! ## §5 Parsing -/

open NTriples (PState M blankOf iriOf literalOf subjectOf objectOf)

/-- §5.1 `graphLabel` terms (IRIREF or BLANK_NODE_LABEL constructors). -/
def graphOf (P : Params) : GraphLabel → M Term
  | .iri r => iriOf P r
  | .blank l => blankOf l

/-- §5.2: "The statement production produces a triple defined by the terms constructed for
subject, predicate and object. This RDF triple is added to the graph labeled by the production
graphLabel, if no graphLabel is present the triple is added to the RDF datasets default
graph." -/
def statementOf (P : Params) (st : Statement) : M Quad := do
  let s ← subjectOf P st.subject
  let p ← iriOf P st.predicate.iri
  let o ← objectOf P st.object
  let g ← match st.graphLabel with
    | none => pure none
    | some gl => (some <$> graphOf P gl)
  pure ⟨g, ⟨s, p, o⟩⟩

/-- The quads of a document, in document order. -/
def evalQuads (P : Params) (d : NQuadsDoc) : Except Err (List Quad) :=
  (d.mapM (statementOf P)).run' PState.init

/-- §5.2: the RDF dataset serialized by a document. -/
def evalDoc (P : Params) (d : NQuadsDoc) : Except Err Dataset :=
  (fun qs => Dataset.ofQuads qs) <$> evalQuads P d

/-- Parse an N-Quads document to its quads. -/
def parseQuads (P : Params) (mergeEol : Bool) (doc : Text) : Except Err (List Quad) :=
  match parseSyntax mergeEol doc with
  | .error e => .error e
  | .ok d => evalQuads P d

/-- Parse an N-Quads document to its dataset. -/
def parse (P : Params) (mergeEol : Bool) (doc : Text) : Except Err Dataset :=
  (fun qs => Dataset.ofQuads qs) <$> parseQuads P mergeEol doc

/-! ## §3 Conformance and media type (constants) -/

/-- §3: "The IRI that identifies the N-Quads language". -/
def languageIri : String := "http://www.w3.org/ns/formats/N-Quads"
/-- §3.1: media type. -/
def mediaType : String := "application/n-quads"
/-- §3.1.1: the historical media type of the original N-Quads proposal. -/
def historicalMediaType : String := "text/x-nquads"
/-- App. B: recommended file extension. -/
def fileExtension : String := ".nq"

/-! ## Validation -/

section Validation

/-- Example 1 (§1). -/
def ex1 : Text := cps! r#"<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> <http://example.org/graph3> . # comments here
# or on a line by themselves
_:subject1 <http://an.example/predicate1> "object1" <http://example.org/graph1> .
_:subject2 <http://an.example/predicate2> "object2" <http://example.org/graph5> .
"#

theorem ex1_literal_reading_rejects : conforms false ex1 = false := by decide +kernel

theorem ex1_quads : (parseQuads testParams true ex1).toOption = some
    [⟨some (iri! "http://example.org/graph3"),
      ⟨iri! "http://one.example/subject1", iri! "http://one.example/predicate1",
        iri! "http://one.example/object1"⟩⟩,
     ⟨some (iri! "http://example.org/graph1"),
      ⟨.bnode 0, iri! "http://an.example/predicate1", str! "object1"⟩⟩,
     ⟨some (iri! "http://example.org/graph5"),
      ⟨.bnode 1, iri! "http://an.example/predicate2", str! "object2"⟩⟩] := by decide +kernel

/-- Example 2 (§2.1). -/
def ex2 : Text := cps! "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> <http://example.org/graphs/spiderman> ."

theorem ex2_quads : (parseQuads testParams true ex2).toOption = some
    [⟨some (iri! "http://example.org/graphs/spiderman"),
      ⟨iri! "http://example.org/#spiderman",
       iri! "http://www.perceive.net/schemas/relationship/enemyOf",
       iri! "http://example.org/#green-goblin"⟩⟩] := by decide +kernel

/-- Example 3 (§2.4): the same label is the same blank node across graphs. -/
def ex3 : Text := cps! "_:alice <http://xmlns.com/foaf/0.1/knows> _:bob <http://example.org/graphs/john> .\n_:bob <http://xmlns.com/foaf/0.1/knows> _:alice <http://example.org/graphs/james> .\n"

theorem ex3_quads : (parseQuads testParams true ex3).toOption = some
    [⟨some (iri! "http://example.org/graphs/john"),
      ⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 1⟩⟩,
     ⟨some (iri! "http://example.org/graphs/james"),
      ⟨.bnode 1, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 0⟩⟩] := by decide +kernel

/-- §2.1: an omitted graph label puts the triple in the default graph; a blank node may
label a graph. -/
theorem default_graph_and_bnode_label :
    (parse testParams true
      (cps! "<http://a/s> <http://a/p> <http://a/o> .\n<http://a/s> <http://a/p> \"x\" _:g .")).toOption.map
        (fun d => (d.defaultGraph.length, d.named.length)) = some (1, 1) := by decide +kernel

/-- §5.2 and the Note of §3: a dataset is built from the statements; two statements with the
same label go to the same graph. -/
theorem same_label_same_graph :
    (parse testParams true
      (cps! "<http://a/s> <http://a/p> <http://a/o> <http://a/g> .\n<http://a/s> <http://a/p> <http://a/o2> <http://a/g> .")).toOption.map
        (fun d => (d.defaultGraph.length, d.named.map (fun x => x.2.length))) = some (0, [2]) := by
  decide +kernel

/-- N-Triples is a syntactic subset of N-Quads (Errata 17): on the examples of the N-Triples
document, the N-Quads reading gives the same triples, all in the default graph. -/
theorem ntriples_examples_are_nquads :
    (parseQuads testParams true NTriples.ex1).toOption.map (·.map Quad.t) =
      (NTriples.parse testParams true NTriples.ex1).toOption ∧
    (parseQuads testParams true NTriples.ex3).toOption.map (·.map Quad.t) =
      (NTriples.parse testParams true NTriples.ex3).toOption ∧
    (parseQuads testParams true NTriples.ex4).toOption.map (·.map Quad.g) =
      some [none, none] := by decide +kernel

/-- A graph label is not allowed to be a literal; a statement needs its final dot. -/
theorem nonconforming :
    conforms true (cps! "<http://a/s> <http://a/p> <http://a/o> \"g\" .") = false ∧
    conforms true (cps! "<http://a/s> <http://a/p> <http://a/o> <http://a/g>") = false := by
  decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily.NQuads
