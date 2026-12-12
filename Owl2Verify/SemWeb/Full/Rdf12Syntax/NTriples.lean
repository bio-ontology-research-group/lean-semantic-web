import Owl2Verify.SemWeb.Full.Rdf12Syntax.Base

/-!
# RDF 1.2 N-Triples and RDF 1.2 N-Quads

W3C Working Drafts of 22 November 2026 (N-Triples) and 20 November 2026 (N-Quads).  The two
grammars differ only in `quad ::= subject predicate object graphLabel? '.'`
(N-Quads [6]) against `triple ::= subject predicate object '.'` (N-Triples [6]), so one
recogniser with a flag `quads` covers both.

Translated:
* 5 grammar: `ntriplesDoc`/`nquadsDoc`, `statement`, `directive`, `versionDirective`,
  `versionSpecifier`, `triple`/`quad`, `subject`, `predicate`, `object`, `graphLabel`, `literal`,
  `tripleTerm`, and the terminals (in `Base`), white space (5.1), comments (5.2), blank lines;
* 6.1 parser state (`bnodeLabels`, `curVersion`), 6.2 term constructors, 6.3 graph (dataset)
  construction;
* 3 canonical form: a serializer and the induced canonicity test;
* 4 conformance, 4.1.1 `text/plain` rule, 4.2 future-proofness (as a proposition).

Modelling choice (as in the RDF 1.1 translation): blank lines are white space ("A blank line,
consisting of only white space and/or a comment ... treated as white space", 5.1), so `EOL`
tokens separated only by white space or comments are merged into one.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-! ## Tokens and lexer (5, 5.1, 5.2) -/

/-- Terminals of the N-Triples / N-Quads grammars, with their matched text (delimiters
removed). -/
inductive Tok where
  | iri (raw : Text)        -- IRIREF, between < and >
  | bnode (label : Text)    -- BLANK_NODE_LABEL, after _:
  | str (raw : Text)        -- STRING_LITERAL_QUOTE, between the quotes
  | langDir (raw : Text)    -- LANG_DIR, after @
  | hats                    -- '^^'
  | dot                     -- '.'
  | ttOpen                  -- '<<('
  | ttClose                 -- ')>>'
  | version                 -- 'VERSION' (case-sensitive, 5.3)
  | eol                     -- EOL
  deriving DecidableEq, Repr

/-- Candidate terminals; the longest match wins. -/
def candidates : List (Re × (Text → Tok)) :=
  [(IRIREF, fun t => .iri ((t.drop 1).dropLast)),
   (BLANK_NODE_LABEL, fun t => .bnode (t.drop 2)),
   (STRING_LITERAL_QUOTE, fun t => .str ((t.drop 1).dropLast)),
   (LANG_DIR, fun t => .langDir (t.drop 1)),
   (.str "^^", fun _ => .hats),
   (.chr 0x2E, fun _ => .dot),
   (.str "<<(", fun _ => .ttOpen),
   (.str ")>>", fun _ => .ttClose),
   (.str "VERSION", fun _ => .version)]

def isCRLF (c : Nat) : Bool := c == 0xD || c == 0xA

/-- 5.1/5.2: skip white space (spaces and tabs) and comments ("start at # outside an IRIREF or
STRING_LITERAL_QUOTE, and continue to the end of line ... or to the end of file"). -/
def skipWs : Text → Text
  | [] => []
  | 0x20 :: r => skipWs r
  | 0x09 :: r => skipWs r
  | 0x23 :: r => r.dropWhile (fun c => !isCRLF c)
  | s => s

/-- Skip white space, comments and line ends: a blank line is white space (5.1).  The flag says
whether we are inside a comment. -/
def skipBlankAux (inComment : Bool) : Text → Text
  | [] => []
  | c :: r =>
      if inComment then (if isCRLF c then skipBlankAux false r else skipBlankAux true r)
      else if c = 0x20 ∨ c = 0x09 ∨ isCRLF c then skipBlankAux false r
      else if c = 0x23 then skipBlankAux true r
      else c :: r

def skipBlank : Text → Text := skipBlankAux false

/-- The lexer.  Fuel: one step per token, at most one token per code point. -/
def lexAux : Nat → Text → Except Err (List Tok)
  | 0, _ => .error .internal
  | n + 1, s =>
      match skipWs s with
      | [] => .ok []
      | c :: r =>
          if isCRLF c then (lexAux n (skipBlank r)).map (Tok.eol :: ·)
          else match pickLongest candidates (c :: r) with
            | none => .error (.lexical (c :: r))
            | some (t, rest) => (lexAux n rest).map (t :: ·)

/-- Lex a document after checking that it contains only Unicode scalar values (5). -/
def lex (d : Text) : Except Err (List Tok) :=
  if allScalar d then lexAux (d.length + 1) d else .error .notScalar

/-! ## Abstract syntax and recogniser (5.3) -/

/-- Literal suffix of `literal ::= STRING_LITERAL_QUOTE (('^^' IRIREF) | LANG_DIR)?`. -/
inductive Sfx where
  | none
  | dt (iriRaw : Text)
  | langDir (raw : Text)
  deriving DecidableEq, Repr

/-- Parsed RDF terms (before the term constructors of 6.2): `subject`, `predicate`, `object`,
`literal`, `tripleTerm ::= '<<(' subject predicate object ')>>'`, `graphLabel`. -/
inductive NTerm where
  | iri (raw : Text)
  | bnode (label : Text)
  | lit (raw : Text) (sfx : Sfx)
  | tt (s p o : NTerm)
  deriving DecidableEq, Repr

/-- `statement ::= directive | triple` (N-Quads: `directive | quad`);
`directive ::= versionDirective`; `versionDirective ::= 'VERSION' versionSpecifier`;
`versionSpecifier ::= STRING_LITERAL_QUOTE`. -/
inductive Statement where
  | version (raw : Text)
  | triple (s p o : NTerm) (g : Option NTerm)
  deriving DecidableEq, Repr

/-- `subject ::= IRIREF | BLANK_NODE_LABEL` (NT [7], NQ [7]). -/
def pSubject : List Tok → Option (NTerm × List Tok)
  | .iri r :: ts => some (.iri r, ts)
  | .bnode l :: ts => some (.bnode l, ts)
  | _ => none

/-- `predicate ::= IRIREF` (NT [8], NQ [8]). -/
def pPredicate : List Tok → Option (NTerm × List Tok)
  | .iri r :: ts => some (.iri r, ts)
  | _ => none

/-- `object ::= IRIREF | BLANK_NODE_LABEL | literal | tripleTerm` (NT [9], NQ [9]);
`literal ::= STRING_LITERAL_QUOTE (('^^' IRIREF) | LANG_DIR)?` (NT [10], NQ [11]);
`tripleTerm ::= '<<(' subject predicate object ')>>'` (NT [11], NQ [12]). -/
def pObject : Nat → List Tok → Option (NTerm × List Tok)
  | 0, _ => none
  | _ + 1, .iri r :: ts => some (.iri r, ts)
  | _ + 1, .bnode l :: ts => some (.bnode l, ts)
  | _ + 1, .str raw :: .hats :: .iri d :: ts => some (.lit raw (.dt d), ts)
  | _ + 1, .str raw :: .langDir t :: ts => some (.lit raw (.langDir t), ts)
  | _ + 1, .str _ :: .hats :: _ => none
  | _ + 1, .str raw :: ts => some (.lit raw .none, ts)
  | n + 1, .ttOpen :: ts =>
      match pSubject ts with
      | none => none
      | some (s, ts) => match pPredicate ts with
        | none => none
        | some (p, ts) => match pObject n ts with
          | some (o, .ttClose :: ts) => some (.tt s p o, ts)
          | _ => none
  | _, _ => none

/-- `graphLabel ::= IRIREF | BLANK_NODE_LABEL` (NQ [10]). -/
def pGraphLabel : List Tok → Option (NTerm × List Tok) := pSubject

/-- `statement` on one line: `triple ::= subject predicate object '.'` (NT [6]) or
`quad ::= subject predicate object graphLabel? '.'` (NQ [6]), or the version directive. -/
def pStatement (quads : Bool) (seg : List Tok) : Option Statement :=
  match seg with
  | [.version, .str raw] => some (.version raw)
  | _ =>
    match pSubject seg with
    | none => none
    | some (s, ts) => match pPredicate ts with
      | none => none
      | some (p, ts) => match pObject (seg.length + 1) ts with
        | some (o, [.dot]) => some (.triple s p o none)
        | some (o, ts) =>
            if quads then
              match pGraphLabel ts with
              | some (g, [.dot]) => some (.triple s p o (some g))
              | _ => none
            else none
        | none => none

/-- Split a token list at `EOL` tokens. -/
def splitEol : List Tok → List (List Tok)
  | [] => [[]]
  | .eol :: ts => [] :: splitEol ts
  | t :: ts => match splitEol ts with
    | [] => [[t]]
    | l :: ls => (t :: l) :: ls

/-- `ntriplesDoc ::= statement? (EOL statement)* EOL?` (NT [1]); `nquadsDoc` (NQ [1]).  With
blank lines merged into one `EOL`, the lines between `EOL`s are non-empty, the first and the
last may be empty, and every non-empty line is exactly one statement. -/
def pDoc (quads : Bool) (ts : List Tok) : Option (List Statement) :=
  let segs := splitEol ts
  let n := segs.length
  (segs.zipIdx.filterMap fun (seg, i) =>
      if seg.isEmpty then
        if i = 0 ∨ i + 1 = n then none else some none
      else some (pStatement quads seg)).mapM id

/-- Syntactic conformance: the document lexes and is derivable from `ntriplesDoc`
(`nquadsDoc` when `quads`). -/
def parseSyntax (quads : Bool) (d : Text) : Except Err (List Statement) :=
  match lex d with
  | .error e => .error e
  | .ok ts => match pDoc quads ts with
    | some ss => .ok ss
    | none => .error .syntax

/-! ## Parsing: state (6.1), term constructors (6.2), graph construction (6.3) -/

/-- 6.1 Parser State: `bnodeLabels` ("Map[string -> blank node]"), `curVersion`; plus the
allocator for fresh blank nodes. -/
structure PState where
  bnodeLabels : List (Text × Nat)
  next : Nat
  curVersion : Option Text
  deriving Repr

def PState.init (P : Params) : PState := ⟨[], 0, P.mediaVersion⟩

abbrev M := StateT PState (Except Err)

/-- `BLANK_NODE_LABEL`: "The string after _:, is a key in bnodeLabels.  If there is no
corresponding blank node in the map, one is allocated." -/
def labelNode (label : Text) : M Term := fun st =>
  match st.bnodeLabels.lookup label with
  | some n => .ok (.bnode n, st)
  | none => .ok (.bnode st.next, { st with bnodeLabels := (label, st.next) :: st.bnodeLabels,
                                           next := st.next + 1 })

/-- `IRIREF`: "The characters between < and > are taken, with escape sequences unescaped, to form
the IRI.  The resulting IRI MUST comply with the syntactic restrictions of generic IRI syntax".
N-Triples does not resolve relative IRI references (2.4). -/
def iriTerm (P : Params) (raw : Text) : M Term := fun st =>
  match unescapeIri raw with
  | none => .error .badEscape
  | some v => if P.isIri v then .ok (.iri v, st) else .error (.badIri v)

/-- `STRING_LITERAL_QUOTE`: "The characters between the outermost quotation marks (") are taken,
with escape sequences unescaped, to form the string of a lexical form." -/
def lexicalForm (raw : Text) : Except Err Text :=
  match unescapeString raw with
  | none => .error .badEscape
  | some v => .ok v

/-- `literal`: lexical form from `STRING_LITERAL_QUOTE`; "If the LANG_DIR rule matched ... If
there is no initial text direction, the datatype is rdf:langString.  If there is an initial
text direction, the datatype is rdf:dirLangString.  If neither LANG_DIR nor datatype IRI
match, the literal has a datatype of xsd:string."  The result must also be a well-formed RDF
1.2 literal (`litWf`, from RDF 1.2 Concepts): `^^rdf:langString` and `^^rdf:dirLangString`
are rejected. -/
def literalTerm (P : Params) (raw : Text) (sfx : Sfx) : M Term := fun st =>
  match lexicalForm raw with
  | .error e => .error e
  | .ok lex =>
    match sfx with
    | .none => .ok (.lit lex xsdString none none, st)
    | .langDir t => match langDirOf P t with
      | .error e => .error e
      | .ok (tag, none) => .ok (.lit lex rdfLangString (some tag) none, st)
      | .ok (tag, some d) => .ok (.lit lex rdfDirLangString (some tag) (some d), st)
    | .dt d => match iriTerm P d st with
      | .error e => .error e
      | .ok (.iri dt, st) =>
          if litWf dt none none then .ok (.lit lex dt none none, st) else .error .badLiteral
      | .ok _ => .error .internal

/-- Term constructors (6.2), including `tripleTerm`: "The triple term is composed of the terms
constructed from the subject, predicate, and object productions." -/
def evalTerm (P : Params) : NTerm → M Term
  | .iri r => iriTerm P r
  | .bnode l => labelNode l
  | .lit raw sfx => literalTerm P raw sfx
  | .tt s p o => do
      let s' ← evalTerm P s
      let p' ← evalTerm P p
      let o' ← evalTerm P o
      pure (.tt s' p' o')

/-- `versionSpecifier`: "The curVersion is taken from a literal using the matched RDF string
lexical form and xsd:string datatype." -/
def setVersion (raw : Text) : M Unit := fun st =>
  match lexicalForm raw with
  | .error e => .error e
  | .ok v => .ok ((), { st with curVersion := some v })

/-- 6.3 (N-Triples): "The triple production emits a triple defined by the terms constructed for
subject, predicate, and object"; 6.2 (N-Quads): "This RDF triple is added to the graph labeled
by the production graphLabel, if no graphLabel is present the triple is added to the RDF
dataset's default graph." -/
def evalStatement (P : Params) : Statement → M (Option Quad)
  | .version raw => do setVersion raw; pure none
  | .triple s p o g => do
      let s' ← evalTerm P s
      let p' ← evalTerm P p
      let o' ← evalTerm P o
      let g' ← match g with
        | none => pure none
        | some g => some <$> evalTerm P g
      pure (some ⟨g', ⟨s', p', o'⟩⟩)

def evalDoc (P : Params) (ss : List Statement) : M (List Quad) := do
  let qs ← ss.mapM (evalStatement P)
  pure (qs.filterMap id)

/-- Parse to quads and the final parser state. -/
def parseState (P : Params) (quads : Bool) (d : Text) : Except Err (List Quad × PState) :=
  match parseSyntax quads d with
  | .error e => .error e
  | .ok ss => (evalDoc P ss).run (PState.init P)

/-- The RDF graph of an N-Triples document (6.3). -/
def parse (P : Params) (d : Text) : Except Err (List Triple) :=
  (parseState P false d).map fun r => r.1.map Quad.t

/-- The RDF dataset (as quads) of an N-Quads document (N-Quads 6.2). -/
def parseQuads (P : Params) (d : Text) : Except Err (List Quad) :=
  (parseState P true d).map Prod.fst

/-! ## Conformance (4) -/

/-- 4: "A conforming N-Triples document is an RDF string that conforms to the grammar and
additional constraints defined in 5. N-Triples Grammar, starting with the ntriplesDoc
production."  The additional constraints are those of the term constructors (IRI syntax,
BCP 47, direction, no surrogates). -/
def conforms (P : Params) (d : Text) : Bool := (parse P d).toBool

/-- N-Quads 4: same, starting with `nquadsDoc`. -/
def conformsQuads (P : Params) (d : Text) : Bool := (parseQuads P d).toBool

/-- 4: "A conforming N-Triples parser is a system capable of reading N-Triples documents on
behalf of an application.  It makes the serialized RDF graph, as defined in 6. Parsing,
available": any function agreeing up to isomorphism with `parse` on conforming documents. -/
def ConformingParser (P : Params) (f : Text → Option (List Triple)) : Prop :=
  ∀ d g, parse P d = .ok g → ∃ g', f d = some g' ∧ isoTriples g g' = true

/-- 4: "The IRI that identifies the N-Triples language". -/
def languageIri : Text := cps! "http://www.w3.org/ns/formats/N-Triples"
/-- N-Quads 4. -/
def languageIriQuads : Text := cps! "http://www.w3.org/ns/formats/N-Quads"
/-- 4.1: media types; Appendix C: optional parameters `version` and `profile`. -/
def mediaType : String := "application/n-triples"
def mediaTypeQuads : String := "application/n-quads"

/-- 4.1.1: "N-Triples may also be provided as text/plain.  When used in this way N-Triples MUST
use the escaped form of any character outside US-ASCII." -/
def textPlainOk (d : Text) : Bool := d.all (fun c => decide (c < 0x80))

/-- Version directives of a parsed document. -/
def versions (ss : List Statement) : List Text :=
  ss.filterMap fun s => match s with
    | .version raw => (unescapeString raw)
    | _ => none

/-- 4.2: "Any future evolution of the N-Triples format, if it reuses the same media type, MUST
require the use of the VERSION directive, with a version label posterior to 1.2, for any document
that is not strictly compliant with N-Triples 1.2."  A requirement on future specifications,
stated as a property of a future recogniser `accepts'` and a test `posterior` on labels. -/
def FutureProof (P : Params) (accepts' : Text → Bool) (posterior : Text → Bool)
    (versionsOf : Text → List Text) : Prop :=
  ∀ d, accepts' d = true → conforms P d = false → ∃ v ∈ versionsOf d, posterior v = true

/-! ## Canonical N-Triples / N-Quads (3) -/

def hexDigitUpper (v : Nat) : Nat := if v < 10 then 0x30 + v else 0x41 + (v - 10)

/-- Four uppercase hexadecimal digits ("HEX MUST use only digits ([0-9]) and uppercase
letters ([A-F])"). -/
def hex4 (v : Nat) : Text :=
  [hexDigitUpper (v / 4096 % 16), hexDigitUpper (v / 256 % 16), hexDigitUpper (v / 16 % 16),
   hexDigitUpper (v % 16)]

/-- XML 1.1 `Char ::= [#x1-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]` (referenced). -/
def xml11Char (c : Nat) : Bool :=
  (decide (1 ≤ c) && decide (c ≤ 0xD7FF)) || (decide (0xE000 ≤ c) && decide (c ≤ 0xFFFD)) ||
  (decide (0x10000 ≤ c) && decide (c ≤ 0x10FFFF))

/-- 3, within `STRING_LITERAL_QUOTE`: "Characters BS, HT, LF, FF, CR, ", and \ MUST be encoded
using ECHAR.  Characters in the range from U+0000 to U+0007, VT, characters in the range from
U+000E to U+001F, DEL, and characters not matching the Char production from [XML11] MUST be
represented by UCHAR using a lowercase \u with 4 HEXes.  All characters not required to be
represented by ECHAR or UCHAR MUST be represented by their native [UNICODE] representation." -/
def canonChar (c : Nat) : Text :=
  if c = 0x08 then cps! "\\b"
  else if c = 0x09 then cps! "\\t"
  else if c = 0x0A then cps! "\\n"
  else if c = 0x0C then cps! "\\f"
  else if c = 0x0D then cps! "\\r"
  else if c = 0x22 then cps! "\\\""
  else if c = 0x5C then cps! "\\\\"
  else if c ≤ 0x07 ∨ c = 0x0B ∨ (0x0E ≤ c ∧ c ≤ 0x1F) ∨ c = 0x7F ∨ xml11Char c = false then
    cps! "\\u" ++ hex4 c
  else [c]

/-- "Alphabetic characters in LANG_DIR MUST use only the lowercase letters ([a-z]) with any
uppercase letters case mapped to lowercase." -/
def lower (t : Text) : Text := t.map fun c => if 0x41 ≤ c ∧ c ≤ 0x5A then c + 32 else c

def dirText : Dir → Text
  | .ltr => cps! "ltr"
  | .rtl => cps! "rtl"

/-- Canonical form of one term.  `labels` gives back the blank node labels of the document.
IRIs are written with native characters (the section gives no rule for IRIREF, see the
coverage file).  "Literals with the datatype http://www.w3.org/2001/XMLSchema#string MUST NOT use
the datatype IRI part of the literal".  "White space MUST NOT be used except after subject,
predicate, object, and the terminal <<(, any of which MUST be a single space." -/
def canonTerm (labels : List (Nat × Text)) : Term → Text
  | .iri i => [0x3C] ++ i ++ [0x3E]
  | .bnode n => cps! "_:" ++ (labels.lookup n).getD []
  | .lit lex dt lang dir =>
      [0x22] ++ lex.flatMap canonChar ++ [0x22] ++
        (match lang with
         | some t => [0x40] ++ lower t ++ (match dir with | some d => cps! "--" ++ dirText d | none => [])
         | none => if dt = xsdString then [] else cps! "^^<" ++ dt ++ [0x3E])
  | .tt s p o =>
      cps! "<<( " ++ canonTerm labels s ++ [0x20] ++ canonTerm labels p ++ [0x20] ++
        canonTerm labels o ++ cps! " )>>"

/-- One canonical line: "Each triple is represented entirely on a single line with specified
white space"; "The token EOL MUST be a single LF"; "The final EOL MUST be provided".  For
N-Quads the graph label is followed by a single space too. -/
def canonQuad (labels : List (Nat × Text)) (q : Quad) : Text :=
  canonTerm labels q.t.s ++ [0x20] ++ canonTerm labels q.t.p ++ [0x20] ++ canonTerm labels q.t.o ++
    [0x20] ++ (match q.g with | some g => canonTerm labels g ++ [0x20] | none => []) ++ [0x2E, 0x0A]

/-- Canonical serialization of a parsed document (no `VERSION` directive: "A Canonical N-Triples
document MUST NOT include a VERSION directive"). -/
def canonDoc (labels : List (Nat × Text)) (qs : List Quad) : Text := qs.flatMap (canonQuad labels)

/-- Canonicalize a document: parse it and serialize the result canonically, keeping the
document's blank node labels. -/
def canonicalize (P : Params) (quads : Bool) (d : Text) : Option Text :=
  match parseState P quads d with
  | .ok (qs, st) => some (canonDoc (st.bnodeLabels.map fun (l, n) => (n, l)) qs)
  | .error _ => none

/-- 4: "A conforming Canonical N-Triples document is an N-Triples document that follows the
additional constraints of Canonical N-Triples": since the canonical form gives "a unique
syntactic representation of any triple", a document is canonical exactly when it is its own
canonicalization. -/
def isCanonical (P : Params) (quads : Bool) (d : Text) : Bool :=
  match canonicalize P quads d with
  | some c => c == d
  | none => false

end Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples
