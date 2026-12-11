import Owl2Verify.SemWeb.Full.TurtleFamily.Base

/-!
# RDF 1.1 N-Triples (W3C Recommendation 25 February 2014): full translation

Section numbers refer to https://www.w3.org/TR/n-triples/ .  Production numbers `[n]` are the
document's own.  Pipeline: text (code points) -> `lex` (tokens, longest match) -> `parseDoc`
(syntax tree for `ntriplesDoc`) -> `evalDoc` (§8 parsing: terms and triples).
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily.NTriples

/-! ## §7 Grammar: terminals -/

/-- `[158s] PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':'`  (N-Triples version, includes ':';
the Turtle production [164s] does not). -/
def PN_CHARS_U : Re := .alt (.alt PN_CHARS_BASE (.chr 0x5F)) (.chr 0x3A)

/-- `[160s] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]` -/
def PN_CHARS : Re := .alt PN_CHARS_U PN_CHARS_EXTRA

/-- `[141s] BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?` -/
def BLANK_NODE_LABEL : Re :=
  .seq (.str "_:")
    (.seq (.alt PN_CHARS_U (.cls [rDigit]))
      (.opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS)))

/-- `[7] EOL ::= [#xD#xA]+` -/
def EOL : Re := .plus (.cls [(0xD, 0xD), (0xA, 0xA)])

/-- `[8] IRIREF` -/
def IRIREF : Re := TurtleFamily.IRIREF
/-- `[9] STRING_LITERAL_QUOTE` -/
def STRING_LITERAL_QUOTE : Re := TurtleFamily.STRING_LITERAL_QUOTE
/-- `[144s] LANGTAG` -/
def LANGTAG : Re := TurtleFamily.LANGTAG
/-- `[10] UCHAR` -/
def UCHAR : Re := TurtleFamily.UCHAR
/-- `[153s] ECHAR` -/
def ECHAR : Re := TurtleFamily.ECHAR
/-- `[157s] PN_CHARS_BASE` -/
def PN_CHARS_BASE : Re := TurtleFamily.PN_CHARS_BASE
/-- `[162s] HEX` -/
def HEX : Re := TurtleFamily.HEX

/-! ## §7 Grammar: tokens and white space

"White space (tab U+0009 or space U+0020) is used to separate two terminals."  "Comments take
the form of '#', outside an IRIREF or STRING_LITERAL_QUOTE, and continue up-to, and excluding,
the end of line (EOL), or end of file ...  Comments are treated as white space." -/

/-- Terminal symbols of the N-Triples grammar, with the data the §8 constructors need. -/
inductive Tok where
  /-- `IRIREF`: the characters between `<` and `>`, escapes not yet processed. -/
  | iriref (raw : Text)
  /-- `BLANK_NODE_LABEL`: the string after `_:`. -/
  | blank (label : Text)
  /-- `STRING_LITERAL_QUOTE`: the characters between the outermost `"`, escapes not processed. -/
  | str (raw : Text)
  /-- `LANGTAG`: the characters after `@`. -/
  | lang (tag : Text)
  /-- the literal `'^^'`. -/
  | hat
  /-- the literal `'.'`. -/
  | dot
  /-- `EOL`. -/
  | eol
  deriving DecidableEq, Repr

/-- Skip space, tab and comments (white space of §7).  `inComment`: inside a comment, which
ends before the next CR or LF. -/
def skipBlanks (inComment : Bool) : Text → Text
  | [] => []
  | c :: s =>
      if inComment then (if c = 0xA ∨ c = 0xD then c :: s else skipBlanks true s)
      else if c = 0x20 ∨ c = 0x9 then skipBlanks false s
      else if c = 0x23 then skipBlanks true s
      else c :: s

/-- Candidate terminals in priority order (ties are impossible: the first characters differ). -/
def candidates : List (Re × (Text → Tok)) :=
  [ (IRIREF, fun t => .iriref ((t.drop 1).dropLast)),
    (BLANK_NODE_LABEL, fun t => .blank (t.drop 2)),
    (STRING_LITERAL_QUOTE, fun t => .str ((t.drop 1).dropLast)),
    (LANGTAG, fun t => .lang (t.drop 1)),
    (Re.str "^^", fun _ => .hat),
    (Re.str ".", fun _ => .dot),
    (EOL, fun _ => .eol) ]

/-- Tokeniser (longest match).  `mergeEol`: consecutive `EOL` tokens separated only by white
space or comments are merged into one (see the coverage file, Observation NT-1: without this
the grammar `triple? (EOL triple)* EOL?` rejects the document's own Example 1; known as RDF 1.1
erratum 24, repaired in RDF 1.2 by allowing blank and comment-only lines).  Fuel: one
unit per token; every token consumes at least one code point. -/
def lexAux (mergeEol : Bool) : Nat → Bool → Text → Except Err (List Tok)
  | 0, _, s => if (skipBlanks false s).isEmpty then .ok [] else .error (.lexical s)
  | n + 1, prevEol, s =>
      let s' := skipBlanks false s
      if s'.isEmpty then .ok []
      else
        match pickLongest candidates s' with
        | none => .error (.lexical s')
        | some (tok, rem) =>
            if mergeEol && prevEol && decide (tok = Tok.eol) then lexAux mergeEol n true rem
            else (lexAux mergeEol n (decide (tok = Tok.eol)) rem).map (tok :: ·)

/-- Tokenise a document. -/
def lex (mergeEol : Bool) (doc : Text) : Except Err (List Tok) :=
  lexAux mergeEol (doc.length + 1) false doc

/-! ## §7 Grammar: syntax tree and recogniser for the non-terminal productions -/

/-- `[3] subject ::= IRIREF | BLANK_NODE_LABEL` -/
inductive Subject where
  | iri (raw : Text)
  | blank (label : Text)
  deriving DecidableEq, Repr

/-- `[4] predicate ::= IRIREF` -/
structure Predicate where
  iri : Text
  deriving DecidableEq, Repr

/-- The optional tail of `[6] literal ::= STRING_LITERAL_QUOTE ('^^' IRIREF | LANGTAG)?`. -/
inductive LitSuffix where
  | none
  | datatype (iri : Text)
  | lang (tag : Text)
  deriving DecidableEq, Repr

/-- `[6] literal ::= STRING_LITERAL_QUOTE ('^^' IRIREF | LANGTAG)?` -/
structure Literal where
  lex : Text
  suffix : LitSuffix
  deriving DecidableEq, Repr

/-- `[5] object ::= IRIREF | BLANK_NODE_LABEL | literal` -/
inductive Object where
  | iri (raw : Text)
  | blank (label : Text)
  | literal (l : Literal)
  deriving DecidableEq, Repr

/-- `[2] triple ::= subject predicate object '.'` -/
structure TripleNode where
  subject : Subject
  predicate : Predicate
  object : Object
  deriving DecidableEq, Repr

/-- `[1] ntriplesDoc ::= triple? (EOL triple)* EOL?`  as the list of its triples. -/
abbrev NTriplesDoc := List TripleNode

/-- Recogniser for `[3] subject`. -/
def pSubject : List Tok → Option (Subject × List Tok)
  | .iriref r :: ts => some (.iri r, ts)
  | .blank l :: ts => some (.blank l, ts)
  | _ => none

/-- Recogniser for `[4] predicate`. -/
def pPredicate : List Tok → Option (Predicate × List Tok)
  | .iriref r :: ts => some (⟨r⟩, ts)
  | _ => none

/-- Recogniser for `[6] literal`. -/
def pLiteral : List Tok → Option (Literal × List Tok)
  | .str r :: .lang t :: ts => some (⟨r, .lang t⟩, ts)
  | .str r :: .hat :: .iriref i :: ts => some (⟨r, .datatype i⟩, ts)
  | .str r :: ts => some (⟨r, .none⟩, ts)
  | _ => none

/-- Recogniser for `[5] object`. -/
def pObject : List Tok → Option (Object × List Tok)
  | .iriref r :: ts => some (.iri r, ts)
  | .blank l :: ts => some (.blank l, ts)
  | ts => (pLiteral ts).map fun p => (.literal p.1, p.2)

/-- Recogniser for `[2] triple`. -/
def pTriple (ts : List Tok) : Option (TripleNode × List Tok) :=
  match pSubject ts with
  | none => none
  | some (s, ts) =>
    match pPredicate ts with
    | none => none
    | some (p, ts) =>
      match pObject ts with
      | none => none
      | some (o, ts) =>
        match ts with
        | .dot :: ts => some (⟨s, p, o⟩, ts)
        | _ => none

/-- The tail `(EOL triple)* EOL?` of `[1]`.  Fuel: number of tokens. -/
def pRest : Nat → List Tok → Option NTriplesDoc
  | _, [] => some []
  | _, [.eol] => some []
  | 0, _ => none
  | n + 1, .eol :: ts =>
      match pTriple ts with
      | some (t, ts) => (pRest n ts).map (t :: ·)
      | none => none
  | _, _ => none

/-- `[1] ntriplesDoc ::= triple? (EOL triple)* EOL?`: parse a token list. -/
def parseDoc (ts : List Tok) : Option NTriplesDoc :=
  match pTriple ts with
  | some (t, ts') => (pRest (ts'.length + 1) ts').map (t :: ·)
  | none => pRest (ts.length + 1) ts

/-- Syntax of a document as text. -/
def parseSyntax (mergeEol : Bool) (doc : Text) : Except Err NTriplesDoc :=
  match lex mergeEol doc with
  | .error e => .error e
  | .ok ts => match parseDoc ts with
      | some d => .ok d
      | none => .error .syntax

/-- The document is in the N-Triples language (conforming N-Triples document, §5). -/
def conforms (mergeEol : Bool) (doc : Text) : Bool :=
  match parseSyntax mergeEol doc with | .ok _ => true | .error _ => false

/-! ## §8 Parsing -/

/-- §8: "Parsing N-Triples requires a state of one item: Map[string -> blank node]
bnodeLabels".  `next` is the allocator for fresh blank nodes (a modelling device: blank nodes
are numbered). -/
structure PState where
  bnodeLabels : List (Text × Nat)
  next : Nat

def PState.init : PState := ⟨[], 0⟩

/-- Monad of the §8 semantic functions. -/
abbrev M := StateT PState (Except Err)

/-- §8.1 `BLANK_NODE_LABEL`: "The string after '_:', is a key in bnodeLabels. If there is no
corresponding blank node in the map, one is allocated." -/
def blankOf (label : Text) : M Term := fun st =>
  match st.bnodeLabels.lookup label with
  | some n => .ok (.bnode n, st)
  | none => .ok (.bnode st.next, ⟨(label, st.next) :: st.bnodeLabels, st.next + 1⟩)

/-- §8.1 `IRIREF`: "The characters between '<' and '>' are taken, with escape sequences
unescaped, to form the unicode string of the IRI."  §2.2: absolute IRIs only (`isAbsolute`
is a parameter). -/
def iriOf (P : Params) (raw : Text) : M Term := fun st =>
  let i := unescapeIri raw
  if P.isAbsolute i then .ok (.iri i, st) else .error (.relativeIri i)

/-- §8.1 `literal`. -/
def literalOf (P : Params) (l : Literal) : M Term :=
  let lexForm := unescapeString l.lex
  match l.suffix with
  | .none => pure (.lit lexForm xsdString none)
  | .lang t => pure (.lit lexForm rdfLangString (some t))
  | .datatype i => do
      let d ← iriOf P i
      match d with
      | .iri dt => pure (.lit lexForm dt none)
      | _ => throw .internal

def subjectOf (P : Params) : Subject → M Term
  | .iri r => iriOf P r
  | .blank l => blankOf l

def objectOf (P : Params) : Object → M Term
  | .iri r => iriOf P r
  | .blank l => blankOf l
  | .literal l => literalOf P l

/-- §8.2: "The triple production produces a triple defined by the terms constructed for
subject, predicate and object." -/
def tripleOf (P : Params) (t : TripleNode) : M Triple := do
  let s ← subjectOf P t.subject
  let p ← iriOf P t.predicate.iri
  let o ← objectOf P t.object
  pure ⟨s, p, o⟩

/-- §8.2: the RDF graph of a document is the set of triples of its `triple` productions. -/
def evalDoc (P : Params) (d : NTriplesDoc) : Except Err (List Triple) :=
  (d.mapM (tripleOf P)).run' PState.init

/-- Parse an N-Triples document to the triples of its graph. -/
def parse (P : Params) (mergeEol : Bool) (doc : Text) : Except Err (List Triple) :=
  match parseSyntax mergeEol doc with
  | .error e => .error e
  | .ok d => evalDoc P d

/-! ## §4 Canonical N-Triples

"The whitespace following subject, predicate, and object MUST be a single space (U+0020).
All other locations that allow whitespace MUST be empty.  There MUST be no comments.  HEX MUST
use only uppercase letters.  Characters MUST NOT be represented by UCHAR.  Within
STRING_LITERAL_QUOTE, only the characters U+0022, U+005C, U+000A, U+000D are encoded using
ECHAR.  ECHAR MUST NOT be used for characters that are allowed directly." -/

/-- `IRIREF` without `UCHAR`. -/
def IRIREF_canon : Re :=
  .seq (.chr 0x3C)
    (.seq (.star (.ncls [(0, 0x20), (0x3C, 0x3C), (0x3E, 0x3E), (0x22, 0x22), (0x7B, 0x7B),
        (0x7D, 0x7D), (0x7C, 0x7C), (0x5E, 0x5E), (0x60, 0x60), (0x5C, 0x5C)]))
      (.chr 0x3E))

/-- `STRING_LITERAL_QUOTE` without `UCHAR`, `ECHAR` only for `" \ LF CR`. -/
def STRING_LITERAL_QUOTE_canon : Re :=
  .seq (.chr 0x22)
    (.seq (.star (.alt (.ncls [(0x22, 0x22), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)])
        (.seq (.chr 0x5C) (.cls [(0x22, 0x22), (0x5C, 0x5C), (0x6E, 0x6E), (0x72, 0x72)]))))
      (.chr 0x22))

def subject_canon : Re := .alt IRIREF_canon BLANK_NODE_LABEL
def object_canon : Re :=
  .alt (.alt IRIREF_canon BLANK_NODE_LABEL)
    (.seq STRING_LITERAL_QUOTE_canon
      (.opt (.alt (.seq (.str "^^") IRIREF_canon) LANGTAG)))

/-- One canonical line: `subject SP predicate SP object SP '.'`. -/
def triple_canon : Re :=
  .seq subject_canon (.seq (.chr 0x20) (.seq IRIREF_canon (.seq (.chr 0x20)
    (.seq object_canon (.str " .")))))

/-- A canonical document: `triple? (EOL triple)* EOL?` over canonical lines, no other white
space, no comments. -/
def doc_canon : Re :=
  .opt (.seq triple_canon (.seq (.star (.seq EOL triple_canon)) (.opt EOL)))

/-- "A conforming Canonical N-Triples document is an N-Triples document that follows the
additional constraints of Canonical N-Triples" (§5). -/
def isCanonical (doc : Text) : Bool := conforms true doc && doc_canon.accepts doc

/-! ## §5-6 Conformance and media type (constants) -/

/-- §5: "The IRI that identifies the N-Triples language". -/
def languageIri : String := "http://www.w3.org/ns/formats/N-Triples"
/-- §6: media type of N-Triples. -/
def mediaType : String := "application/n-triples"
/-- §6.1: other media types ("text/plain", and "text/turtle" for the Turtle-subset reading). -/
def otherMediaTypes : List String := ["text/plain", "text/turtle"]
/-- §6, App. B: recommended file extension. -/
def fileExtension : String := ".nt"


/-! ## Structural facts about §8 -/

/-- §2.4/§8.1: "Repeated use of the same blank node label identifies the same RDF blank node."
After a label has been looked up, looking it up again gives the same node and the same state. -/
theorem blankOf_repeat (label : Text) (st : PState) :
    ∃ b st', blankOf label st = .ok (b, st') ∧ blankOf label st' = .ok (b, st') := by
  unfold blankOf
  cases h : st.bnodeLabels.lookup label with
  | some n => exact ⟨.bnode n, st, by simp [h]⟩
  | none =>
    refine ⟨.bnode st.next, ⟨(label, st.next) :: st.bnodeLabels, st.next + 1⟩, by simp, ?_⟩
    simp [List.lookup]

/-- §2.4/§8.1: "A fresh RDF blank node is allocated for each unique blank node label": an unseen
label gets the allocator's current value. -/
theorem blankOf_fresh (label : Text) (st : PState) (h : st.bnodeLabels.lookup label = none) :
    blankOf label st = .ok (.bnode st.next, ⟨(label, st.next) :: st.bnodeLabels, st.next + 1⟩) := by
  simp [blankOf, h]

theorem iriOf_iri (P : Params) (raw : Text) (st : PState) (t : Term) (st' : PState)
    (h : iriOf P raw st = .ok (t, st')) : ∃ i, t = .iri i := by
  unfold iriOf at h
  by_cases hh : P.isAbsolute (unescapeIri raw) = true
  · simp [hh] at h; exact ⟨_, h.1.symm⟩
  · simp [hh] at h

theorem blankOf_bnode (label : Text) (st : PState) (t : Term) (st' : PState)
    (h : blankOf label st = .ok (t, st')) : ∃ n, t = .bnode n := by
  unfold blankOf at h
  split at h
  · simp at h; exact ⟨_, h.1.symm⟩
  · simp at h; exact ⟨_, h.1.symm⟩

theorem subjectOf_not_lit (P : Params) (s : Subject) (st : PState) (t : Term) (st' : PState)
    (h : subjectOf P s st = .ok (t, st')) : (∃ i, t = .iri i) ∨ (∃ n, t = .bnode n) := by
  cases s with
  | iri r => exact Or.inl (iriOf_iri P r st t st' h)
  | blank l => exact Or.inr (blankOf_bnode l st t st' h)

/-- Every triple built by the §8 constructors is a well-formed RDF triple (subject IRI or blank
node, predicate IRI, RDF 1.1 Concepts §3.1). -/
theorem tripleOf_wf (P : Params) (tr : TripleNode) (st : PState) (r : Triple) (st' : PState)
    (h : tripleOf P tr st = .ok (r, st')) : r.wf = true := by
  unfold tripleOf at h
  simp only [bind, StateT.bind, pure, StateT.pure] at h
  cases h1 : subjectOf P tr.subject st with
  | error e => simp [h1, Except.bind] at h
  | ok p1 =>
    obtain ⟨s, st1⟩ := p1
    cases h2 : iriOf P tr.predicate.iri st1 with
    | error e => simp [h1, h2, Except.bind] at h
    | ok p2 =>
      obtain ⟨p, st2⟩ := p2
      cases h3 : objectOf P tr.object st2 with
      | error e => simp [h1, h2, h3, Except.bind] at h
      | ok p3 =>
        obtain ⟨o, st3⟩ := p3
        simp [h1, h2, h3, Except.bind, Except.pure] at h
        obtain ⟨rfl, _⟩ := h
        have hs := subjectOf_not_lit P tr.subject st s st1 h1
        obtain ⟨j, rfl⟩ := iriOf_iri P _ st1 p st2 h2
        rcases hs with ⟨i, rfl⟩ | ⟨n, rfl⟩ <;> simp [Triple.wf]

theorem mapM_wf (P : Params) : ∀ (d : List TripleNode) (st : PState) (rs : List Triple) (st' : PState),
    (d.mapM (tripleOf P)) st = .ok (rs, st') → ∀ r ∈ rs, r.wf = true := by
  intro d
  induction d with
  | nil => intro st rs st' h r hr; simp [List.mapM] at h; obtain ⟨rfl, _⟩ := h; simp at hr
  | cons a as ih =>
    intro st rs st' h r hr
    simp only [List.mapM_cons, bind, StateT.bind, pure, StateT.pure] at h
    cases h1 : tripleOf P a st with
    | error e => simp [h1, Except.bind] at h
    | ok p1 =>
      obtain ⟨b, st1⟩ := p1
      cases h2 : (as.mapM (tripleOf P)) st1 with
      | error e => simp [h1, h2, Except.bind] at h
      | ok p2 =>
        obtain ⟨bs, st2⟩ := p2
        simp [h1, h2, Except.bind, Except.pure] at h
        obtain ⟨rfl, _⟩ := h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact tripleOf_wf P a st _ st1 h1
        · exact ih st1 bs st2 h2 r hr

/-- Every triple of the graph of an N-Triples document is well formed. -/
theorem evalDoc_wf (P : Params) (d : NTriplesDoc) (g : List Triple)
    (h : evalDoc P d = .ok g) : ∀ r ∈ g, r.wf = true := by
  unfold evalDoc at h
  cases h1 : (d.mapM (tripleOf P)) PState.init with
  | error e => simp [StateT.run', h1, Functor.map, Except.map] at h
  | ok p =>
    obtain ⟨rs, st'⟩ := p
    simp [StateT.run', h1, Functor.map, Except.map] at h
    subst h
    exact mapM_wf P d _ rs st' h1

/-! ## Validation: the document's own examples and terminal checks -/

section Validation

/-- Example 1 (§1), with its comments. -/
def ex1 : Text := cps! r#"<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> . # comments here
# or on a line by themselves
_:subject1 <http://an.example/predicate1> "object1" .
_:subject2 <http://an.example/predicate2> "object2" .
"#

/-- The grammar read literally (no merging of `EOL` tokens separated by a comment line) rejects
the document's own Example 1.  See Observation NT-1.  This is the known RDF 1.1 erratum 24
("Error in the N-Triples Grammar"); RDF 1.2 N-Triples repairs it in prose ("A blank line,
consisting of only white space and/or a comment, may appear wherever a triple production is
allowed"), which is what `mergeEol := true` implements. -/
theorem ex1_literal_reading_rejects : conforms false ex1 = false := by decide +kernel

/-- With adjacent `EOL`s merged, Example 1 is a conforming document. -/
theorem ex1_conforms : conforms true ex1 = true := by decide +kernel

/-- Example 1 denotes three triples; the two blank node labels give two distinct blank nodes. -/
theorem ex1_triples : (parse testParams true ex1).toOption = some
    [⟨iri! "http://one.example/subject1", iri! "http://one.example/predicate1",
        iri! "http://one.example/object1"⟩,
     ⟨.bnode 0, iri! "http://an.example/predicate1", str! "object1"⟩,
     ⟨.bnode 1, iri! "http://an.example/predicate2", str! "object2"⟩] := by decide +kernel

/-- Example 2 (§2.1). -/
def ex2 : Text := cps! "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> ."

theorem ex2_triple : (parse testParams true ex2).toOption = some
    [⟨iri! "http://example.org/#spiderman",
      iri! "http://www.perceive.net/schemas/relationship/enemyOf",
      iri! "http://example.org/#green-goblin"⟩] := by decide +kernel

/-- Example 2 is also in Canonical N-Triples (§4). -/
theorem ex2_canonical : isCanonical ex2 = true := by decide +kernel

/-- Example 1 is not canonical (it has comments and a non-single-space layout). -/
theorem ex1_not_canonical : isCanonical ex1 = false := by decide +kernel

/-- Example 3 (§2.3). -/
def ex3 : Text := cps! r#"<http://example.org/show/218> <http://www.w3.org/2000/01/rdf-schema#label> "That Seventies Show"^^<http://www.w3.org/2001/XMLSchema#string> . # literal with XML Schema string datatype
<http://example.org/show/218> <http://www.w3.org/2000/01/rdf-schema#label> "That Seventies Show" . # same as above
<http://example.org/show/218> <http://example.org/show/localName> "That Seventies Show"@en . # literal with a language tag
<http://example.org/show/218> <http://example.org/show/localName> "Cette Série des Années Septante"@fr-be .  # literal outside of ASCII range with a region subtag
<http://example.org/#spiderman> <http://example.org/text> "This is a multi-line\nliteral with many quotes (\"\"\"\"\")\nand two apostrophes ('')." .
<http://en.wikipedia.org/wiki/Helium> <http://example.org/elements/atomicNumber> "2"^^<http://www.w3.org/2001/XMLSchema#integer> . # xsd:integer
<http://en.wikipedia.org/wiki/Helium> <http://example.org/elements/specificGravity> "1.663E-4"^^<http://www.w3.org/2001/XMLSchema#double> .     # xsd:double
"#

theorem ex3_triples : (parse testParams true ex3).toOption = some
    [⟨iri! "http://example.org/show/218", iri! "http://www.w3.org/2000/01/rdf-schema#label",
        str! "That Seventies Show"⟩,
     ⟨iri! "http://example.org/show/218", iri! "http://www.w3.org/2000/01/rdf-schema#label",
        str! "That Seventies Show"⟩,
     ⟨iri! "http://example.org/show/218", iri! "http://example.org/show/localName",
        lang! "That Seventies Show" "en"⟩,
     ⟨iri! "http://example.org/show/218", iri! "http://example.org/show/localName",
        lang! "Cette Série des Années Septante" "fr-be"⟩,
     ⟨iri! "http://example.org/#spiderman", iri! "http://example.org/text",
        str! "This is a multi-line\nliteral with many quotes (\"\"\"\"\")\nand two apostrophes ('')."⟩,
     ⟨iri! "http://en.wikipedia.org/wiki/Helium", iri! "http://example.org/elements/atomicNumber",
        typed! "2" "http://www.w3.org/2001/XMLSchema#integer"⟩,
     ⟨iri! "http://en.wikipedia.org/wiki/Helium",
        iri! "http://example.org/elements/specificGravity",
        typed! "1.663E-4" "http://www.w3.org/2001/XMLSchema#double"⟩] := by decide +kernel

/-- Example 4 (§2.4): repeated labels give the same blank node. -/
def ex4 : Text := cps! "_:alice <http://xmlns.com/foaf/0.1/knows> _:bob .\n_:bob <http://xmlns.com/foaf/0.1/knows> _:alice .\n"

theorem ex4_triples : (parse testParams true ex4).toOption = some
    [⟨.bnode 0, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 1⟩,
     ⟨.bnode 1, iri! "http://xmlns.com/foaf/0.1/knows", .bnode 0⟩] := by decide +kernel

/-! Terminal checks. -/

/-- §2.4: `.` may not be first or last; `_`, digits first are allowed; `:` is allowed in
N-Triples labels. -/
theorem blank_label_checks :
    BLANK_NODE_LABEL.accepts (cps! "_:a.b") = true ∧
    BLANK_NODE_LABEL.accepts (cps! "_:a.") = false ∧
    BLANK_NODE_LABEL.accepts (cps! "_:0abc") = true ∧
    BLANK_NODE_LABEL.accepts (cps! "_:-a") = false ∧
    BLANK_NODE_LABEL.accepts (cps! "_:a-b") = true ∧
    BLANK_NODE_LABEL.accepts (cps! "_:a:b") = true := by decide +kernel

/-- `IRIREF` rejects forbidden characters and accepts `UCHAR`; `STRING_LITERAL_QUOTE` needs
escapes for `"`, LF, CR and `\`. -/
theorem iri_string_checks :
    IRIREF.accepts (cps! "<http://a/b\\u00E9>") = true ∧
    IRIREF.accepts (cps! "<a b>") = false ∧
    IRIREF.accepts (cps! "<a\\b>") = false ∧
    STRING_LITERAL_QUOTE.accepts (cps! "\"a\\\"b\\n\"") = true ∧
    STRING_LITERAL_QUOTE.accepts (cps! "\"a\nb\"") = false ∧
    STRING_LITERAL_QUOTE.accepts (cps! "\"a\\xb\"") = false := by decide +kernel

/-- `LANGTAG`: `[a-zA-Z]+ ('-' [a-zA-Z0-9]+)*`. -/
theorem langtag_checks :
    LANGTAG.accepts (cps! "@en") = true ∧ LANGTAG.accepts (cps! "@fr-be") = true ∧
    LANGTAG.accepts (cps! "@en-") = false ∧ LANGTAG.accepts (cps! "@1") = false := by
  decide +kernel

/-- Numeric escapes are processed in IRIs and in literals (§8.1). -/
theorem escape_checks :
    (parse testParams true (cps! r#"<http://a/é> <http://a/p> "é\t\U0001F600" ."#)).toOption =
      some [⟨iri! "http://a/é", iri! "http://a/p", str! "é\t😀"⟩] := by decide +kernel

/-- Only absolute IRIs are allowed (§2.2): a relative IRI is rejected by the §2.2 check. -/
theorem relative_iri_rejected :
    (parse testParams true (cps! "<s> <http://a/p> <http://a/o> .")).toOption = none ∧
    conforms true (cps! "<s> <http://a/p> <http://a/o> .") = true := by decide +kernel

/-- A missing final dot, a literal subject and a blank predicate are not N-Triples. -/
theorem nonconforming :
    conforms true (cps! "<http://a/s> <http://a/p> <http://a/o>") = false ∧
    conforms true (cps! "\"x\" <http://a/p> <http://a/o> .") = false ∧
    conforms true (cps! "<http://a/s> _:p <http://a/o> .") = false := by decide +kernel

/-- Several blank lines and a document without final newline are fine; an empty document has
no triples. -/
theorem layout_checks :
    (parse testParams true (cps! "\n\n<http://a/s> <http://a/p> <http://a/o> .\n\n\n")).toOption.map List.length = some 1 ∧
    (parse testParams true []).toOption = some [] ∧
    (parse testParams true (cps! "# only a comment")).toOption = some [] := by decide +kernel

/-- Language tags are kept as written (§8.1: "The characters following the @"); the two
literals are different RDF terms (re-states the earlier audit's RDFMODEL-5 witness). -/
theorem lang_case_kept :
    (parse testParams true (cps! "<http://a/s> <http://a/p> \"chat\"@fr .\n<http://a/s> <http://a/p> \"chat\"@FR .")).toOption =
      some [⟨iri! "http://a/s", iri! "http://a/p", lang! "chat" "fr"⟩,
            ⟨iri! "http://a/s", iri! "http://a/p", lang! "chat" "FR"⟩] ∧
    (lang! "chat" "fr" ≠ lang! "chat" "FR") := by decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily.NTriples
