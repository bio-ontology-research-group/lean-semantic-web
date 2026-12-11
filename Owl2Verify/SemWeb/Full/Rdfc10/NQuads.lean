import Owl2Verify.SemWeb.Full.Rdfc10.Core

/-!
  Owl2Verify.SemWeb.Full.Rdfc10.NQuads

  §4.4.3 step 1: "If the input dataset is an N-Quads document, parse that document into a
  dataset in the canonicalized dataset, retaining any blank node identifiers used within that
  document in the input blank node identifier map".

  RDFC-1.0 delegates the syntax to [N-QUADS] (RDF 1.1 N-Quads, W3C Recommendation 25 February
  2014).  The grammar is small, so it is transcribed here from that document's §4 (productions
  [1]-[7], [8], [10]-[12], [141s]-[162s]) and §5 (term constructors, dataset construction):
  a tokenizer for the terminals, a parser for the productions, and the conversion to the
  `Dataset` of `Core`.  Saved text: semweb-audit-scratch/full/turtle-family/src/n-quads.txt.

  Modelling notes.
  * Blank nodes are represented by their labels (as everywhere in this translation), which is
    exactly N-Quads §5 "A fresh RDF blank node is allocated for each unique blank node label
    in a document" together with RDFC-1.0's input blank node identifier map for N-Quads input.
  * The tokenizer uses fuel (the input length plus one suffices, since every step consumes at
    least one character); running out of fuel is a parse failure.
  * `mergeEol`: the grammar `statement? (EOL statement)* EOL?` with `EOL ::= [#xD#xA]+`, read
    literally, rejects a line holding only white space or a comment (a known RDF 1.1 erratum,
    item 24).  With `mergeEol = true` EOL tokens separated only by white space and comments
    count as one, as all implementations and RDF 1.2 do; `false` is the literal grammar.
  * Values of UCHAR escapes: the grammar does not restrict them; we require a Unicode scalar
    value (an N-Quads document is "a Unicode character string").
-/

namespace Owl2Verify.SemWeb.Full.Rdfc10
namespace NQuads

/-! ## Character classes (productions [162s], [157s], [158s], [160s]) -/

/-- [162s] HEX ::= [0-9] | [A-F] | [a-f] -/
def isHex (c : Nat) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)

def hexVal (c : Nat) : Nat := if c ≤ 57 then c - 48 else if c ≤ 70 then c - 55 else c - 87

def inRange (lo hi c : Nat) : Bool := lo ≤ c && c ≤ hi

/-- [157s] PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
    [#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
    [#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF] -/
def isPnCharsBase (c : Nat) : Bool :=
  inRange 65 90 c || inRange 97 122 c || inRange 0xC0 0xD6 c || inRange 0xD8 0xF6 c ||
  inRange 0xF8 0x2FF c || inRange 0x370 0x37D c || inRange 0x37F 0x1FFF c ||
  inRange 0x200C 0x200D c || inRange 0x2070 0x218F c || inRange 0x2C00 0x2FEF c ||
  inRange 0x3001 0xD7FF c || inRange 0xF900 0xFDCF c || inRange 0xFDF0 0xFFFD c ||
  inRange 0x10000 0xEFFFF c

/-- [158s] PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':' -/
def isPnCharsU (c : Nat) : Bool := isPnCharsBase c || c = 95 || c = 58

/-- [160s] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040] -/
def isPnChars (c : Nat) : Bool :=
  isPnCharsU c || c = 45 || inRange 48 57 c || c = 0xB7 || inRange 0x300 0x36F c ||
  inRange 0x203F 0x2040 c

/-- Characters allowed unescaped in [10] IRIREF: `[^#x00-#x20<>"{}|^`\]`. -/
def isIriChar (c : Nat) : Bool :=
  !(c ≤ 0x20 || c = 60 || c = 62 || c = 34 || c = 123 || c = 125 || c = 124 || c = 94 ||
    c = 96 || c = 92)

/-- Characters allowed unescaped in [11] STRING_LITERAL_QUOTE: `[^#x22#x5C#xA#xD]`. -/
def isStringChar (c : Nat) : Bool := !(c = 0x22 || c = 0x5C || c = 0xA || c = 0xD)

def isAlpha (c : Nat) : Bool := inRange 65 90 c || inRange 97 122 c
def isAlnum (c : Nat) : Bool := isAlpha c || inRange 48 57 c

/-! ## Escapes ([12] UCHAR, [153s] ECHAR) -/

/-- Read `n` HEX digits; their value. -/
def readHex : Nat → Str → Option (Nat × Str)
  | 0, s => some (0, s)
  | n + 1, c :: s =>
    if isHex c then
      match readHex n s with
      | some (v, r) => some (hexVal c * 16 ^ n + v, r)
      | none => none
    else none
  | _ + 1, [] => none

/-- [12] UCHAR ::= '\u' HEX HEX HEX HEX | '\U' HEX HEX HEX HEX HEX HEX HEX HEX, given the input
    after the backslash; the escaped code point must be a Unicode scalar value. -/
def readUchar : Str → Option (Nat × Str)
  | 117 :: s => match readHex 4 s with
    | some (v, r) => if isUnicodeScalar v then some (v, r) else none
    | none => none
  | 85 :: s => match readHex 8 s with
    | some (v, r) => if isUnicodeScalar v then some (v, r) else none
    | none => none
  | _ => none

/-- [153s] ECHAR ::= '\' [tbnrf"'\], given the character after the backslash: the escaped
    character (Turtle §6.4: \t U+0009, \b U+0008, \n U+000A, \r U+000D, \f U+000C, \" U+0022,
    \' U+0027, \\ U+005C). -/
def echarVal : Nat → Option Nat
  | 116 => some 9 | 98 => some 8 | 110 => some 10 | 114 => some 13 | 102 => some 12
  | 34 => some 34 | 39 => some 39 | 92 => some 92 | _ => none

/-! ## Terminals -/

/-- The terminals of the N-Quads grammar. -/
inductive Tok where
  /-- [10] IRIREF, unescaped ("The characters between "<" and ">" are taken, with the escape
      sequences unescaped, to form the unicode string of the IRI", §5.1). -/
  | iri (s : Str)
  /-- [141s] BLANK_NODE_LABEL (the label after `_:`). -/
  | bnode (s : Str)
  /-- [11] STRING_LITERAL_QUOTE, unescaped (§5.1 "lexical form"). -/
  | string (s : Str)
  /-- [144s] LANGTAG (the characters after `@`). -/
  | lang (s : Str)
  /-- The literal `'^^'` of [7]. -/
  | hats
  /-- The literal `'.'` of [2]. -/
  | dot
  /-- [8] EOL ::= [#xD#xA]+ -/
  | eol
  deriving DecidableEq, Repr

/-- The body of an IRIREF after `<`, up to and including `>`. -/
def readIri : Nat → Str → Str → Option (Str × Str)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, acc, c :: s =>
    if c = 62 then some (acc, s)
    else if c = 92 then
      match readUchar s with
      | some (v, r) => readIri fuel (acc ++ [v]) r
      | none => none
    else if isIriChar c then readIri fuel (acc ++ [c]) s
    else none

/-- The body of a STRING_LITERAL_QUOTE after the opening `"`, up to and including the closing `"`. -/
def readString : Nat → Str → Str → Option (Str × Str)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, acc, c :: s =>
    if c = 34 then some (acc, s)
    else if c = 92 then
      match s with
      | d :: r =>
        match echarVal d with
        | some v => readString fuel (acc ++ [v]) r
        | none =>
          match readUchar s with
          | some (v, r') => readString fuel (acc ++ [v]) r'
          | none => none
      | [] => none
    else if isStringChar c then readString fuel (acc ++ [c]) s
    else none

/-- The longest prefix of characters satisfying `p`. -/
def spanWhile (p : Nat → Bool) : Str → Str × Str
  | [] => ([], [])
  | c :: s => if p c then let r := spanWhile p s; (c :: r.1, r.2) else ([], c :: s)

/-- Drop trailing '.' characters from a label, returning them to the input. -/
def splitTrailingDots (label : Str) : Str × Str :=
  let rev := label.reverse
  let dots := (spanWhile (· = 46) rev).1
  ((rev.drop dots.length).reverse, dots)

/-- [141s] BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?, given
    the input after `_:`.  The longest match of `(PN_CHARS | '.')*` is taken and trailing dots
    are given back (a label cannot end with '.'), which yields the longest token. -/
def readBnode : Str → Option (Str × Str)
  | c :: s =>
    if isPnCharsU c || inRange 48 57 c then
      let (more, rest) := spanWhile (fun d => isPnChars d || d = 46) s
      let (body, dots) := splitTrailingDots more
      some (c :: body, dots ++ rest)
    else none
  | [] => none

/-- [144s] LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*, given the input after `@`. -/
def readLangRest : Nat → Str → Str × Str
  | 0, s => ([], s)
  | fuel + 1, 45 :: c :: s =>
    if isAlnum c then
      let (sub, r) := spanWhile isAlnum (c :: s)
      let (more, r') := readLangRest fuel r
      (45 :: sub ++ more, r')
    else ([], 45 :: c :: s)
  | _ + 1, s => ([], s)

def readLang (s : Str) : Option (Str × Str) :=
  match spanWhile isAlpha s with
  | ([], _) => none
  | (primary, r) => let (more, r') := readLangRest r.length r; some (primary ++ more, r')

/-- Skip a comment: "'#', outside an IRIREF or STRING_LITERAL_QUOTE, and continue to the end
    of line (EOL) or end of file" (§4); the EOL itself is not part of the comment. -/
def skipComment : Str → Str
  | [] => []
  | c :: s => if c = 10 || c = 13 then c :: s else skipComment s

/-- The tokenizer.  White space (tab U+0009, space U+0020) and comments ("Comments are treated
    as white space") separate terminals and produce no token. -/
def tokenize : Nat → Str → Option (List Tok)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, c :: s =>
    let cont (t : Tok) (r : Str) : Option (List Tok) :=
      match tokenize fuel r with
      | some ts => some (t :: ts)
      | none => none
    if c = 9 || c = 32 then tokenize fuel s
    else if c = 35 then tokenize fuel (skipComment s)
    else if c = 10 || c = 13 then cont .eol (spanWhile (fun d => d = 10 || d = 13) s).2
    else if c = 60 then
      match readIri s.length [] s with
      | some (i, r) => cont (.iri i) r
      | none => none
    else if c = 34 then
      match readString s.length [] s with
      | some (l, r) => cont (.string l) r
      | none => none
    else if c = 95 then
      match s with
      | 58 :: s' => match readBnode s' with
        | some (b, r) => cont (.bnode b) r
        | none => none
      | _ => none
    else if c = 64 then
      match readLang s with
      | some (l, r) => cont (.lang l) r
      | none => none
    else if c = 94 then
      match s with
      | 94 :: r => cont .hats r
      | _ => none
    else if c = 46 then cont .dot s
    else none

/-! ## Productions [1]-[7] and §5 term construction -/

/-- §2.2 "IRIs may be written only as absolute IRIs": the IRI starts with a scheme followed by
    ':' (RFC 3987 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`).  Only this part of
    absolute-IRI syntax is checked (full RFC 3987 syntax is not transcribed). -/
def hasScheme : Str → Bool
  | c :: s =>
    isAlpha c &&
      (match spanWhile (fun d => isAlnum d || d = 43 || d = 45 || d = 46) s with
       | (_, 58 :: _) => true
       | _ => false)
  | [] => false

/-- [3] subject ::= IRIREF | BLANK_NODE_LABEL;  [6] graphLabel ::= IRIREF | BLANK_NODE_LABEL. -/
def nodeTerm : Tok → Option Term
  | .iri i => if hasScheme i then some (.iri i) else none
  | .bnode b => some (.blank b)
  | _ => none

/-- [4] predicate ::= IRIREF. -/
def predTerm : Tok → Option Term
  | .iri i => if hasScheme i then some (.iri i) else none
  | _ => none

/-- [5] object ::= IRIREF | BLANK_NODE_LABEL | literal;
    [7] literal ::= STRING_LITERAL_QUOTE ('^^' IRIREF | LANGTAG)?
    §5.1: "If the LANGTAG rule matched, the datatype is rdf:langString and the language tag is
    LANGTAG. If neither a language tag nor a datatype IRI is provided, the literal has a
    datatype of xsd:string."  Returns the term and the remaining tokens. -/
def objectTerm : List Tok → Option (Term × List Tok)
  | .string l :: .hats :: .iri d :: r =>
    if hasScheme d then some (.literal l d none, r) else none
  | .string l :: .lang t :: r => some (.literal l rdfLangString (some t), r)
  | .string l :: r => some (.literal l xsdString none, r)
  | t :: r => (nodeTerm t).map (·, r)
  | [] => none

/-- [2] statement ::= subject predicate object graphLabel? '.'  (§5.2: the triple "is added to
    the graph labeled by the production graphLabel, if no graphLabel is present the triple is
    added to the RDF datasets default graph"). -/
def statement : List Tok → Option (Quad × List Tok)
  | ts =>
    match ts with
    | st :: pt :: rest =>
      match nodeTerm st, predTerm pt, objectTerm rest with
      | some s, some p, some (o, .dot :: r) => some (⟨s, p, o, none⟩, r)
      | some s, some p, some (o, gt :: .dot :: r) =>
        match nodeTerm gt with
        | some g => some (⟨s, p, o, some g⟩, r)
        | none => none
      | _, _, _ => none
    | _ => none

/-- Merge EOL tokens that are separated only by white space or comments (see `mergeEol`). -/
def mergeEols : List Tok → List Tok
  | .eol :: .eol :: r => mergeEols (.eol :: r)
  | t :: r => t :: mergeEols r
  | [] => []

/-- `(EOL statement)* EOL?` -/
def statementsAfter : Nat → List Tok → Option (List Quad)
  | 0, _ => none
  | _ + 1, [] => some []
  | _ + 1, [.eol] => some []
  | fuel + 1, .eol :: r =>
    match statement r with
    | some (q, r') => (statementsAfter fuel r').map (q :: ·)
    | none => none
  | _ + 1, _ => none

/-- [1] nquadsDoc ::= statement? (EOL statement)* EOL? -/
def nquadsDoc (ts : List Tok) : Option (List Quad) :=
  match statement ts with
  | some (q, r) => (statementsAfter (r.length + 1) r).map (q :: ·)
  | none => statementsAfter (ts.length + 1) ts

/-- Parse an N-Quads document (a string of code points) into a dataset (the list of statements
    in document order; read as a set by the algorithm).  §4: "Unicode code points only in the
    range U+0 to U+10FFFF inclusive are allowed." -/
def parseNQuads (mergeEol : Bool) (doc : Str) : Option Dataset :=
  if !doc.all (· ≤ 0x10FFFF) then none else
  match tokenize (doc.length + 1) doc with
  | some ts => nquadsDoc (if mergeEol then mergeEols ts else ts)
  | none => none

/-- Parse a Lean string (convenience). -/
def parse (doc : String) : Option Dataset := parseNQuads true (str doc)

end NQuads

/-! ## §4.4.3 step 1 for N-Quads input -/

/-- Errors of the whole algorithm on an N-Quads document. -/
inductive DocError where
  /-- The input is not an N-Quads document. -/
  | syntaxError
  /-- An error raised by the algorithm (poison guard). -/
  | canon (e : CanonError)
  deriving DecidableEq, Repr

/-- §4.4.3 step 1 for N-Quads input ("parse that document into a dataset in the canonicalized
    dataset, retaining any blank node identifiers used within that document in the input blank
    node identifier map"), then steps 2-6. -/
def canonicalizeDatasetDoc (P : Params) (doc : Str) : Except DocError CanonicalizedDataset :=
  match NQuads.parseNQuads true doc with
  | none => .error .syntaxError
  | some D => match canonicalizeDataset P D with
    | .ok C => .ok C
    | .error e => .error (.canon e)

/-- The whole algorithm on an N-Quads document: steps 1-7, returning the serialized canonical
    form. -/
def canonicalizeDoc (P : Params) (doc : Str) : Except DocError Str :=
  (canonicalizeDatasetDoc P doc).map (serializedCanonicalForm P.lt)

/-! ## Checks of the parser -/

namespace NQuads

/-- N-Quads Example 2 (§2.1, a statement with a graph label). -/
example : parse "<http://example.org/#spiderman> <http://www.perceive.net/schemas/relationship/enemyOf> <http://example.org/#green-goblin> <http://example.org/graphs/spiderman> .\n" =
    some [⟨.iri (str "http://example.org/#spiderman"),
           .iri (str "http://www.perceive.net/schemas/relationship/enemyOf"),
           .iri (str "http://example.org/#green-goblin"),
           some (.iri (str "http://example.org/graphs/spiderman"))⟩] := by decide +kernel

/-- N-Quads Example 3 (§2.4, blank nodes with graph labels). -/
example : parse "_:alice <http://xmlns.com/foaf/0.1/knows> _:bob <http://example.org/graphs/john> .\n_:bob <http://xmlns.com/foaf/0.1/knows> _:alice <http://example.org/graphs/james> .\n" =
    some [⟨.blank (str "alice"), .iri (str "http://xmlns.com/foaf/0.1/knows"), .blank (str "bob"),
           some (.iri (str "http://example.org/graphs/john"))⟩,
          ⟨.blank (str "bob"), .iri (str "http://xmlns.com/foaf/0.1/knows"), .blank (str "alice"),
           some (.iri (str "http://example.org/graphs/james"))⟩] := by decide +kernel

/-- N-Quads Example 1 (§2, with a trailing comment) is accepted with `mergeEol`, and the comment
    line is rejected by the literal grammar (two EOL tokens in a row). -/
theorem example1_comment :
    (parse "<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> <http://example.org/graph3> . # comments here\n# This is a comment line\n").isSome = true ∧
    parseNQuads false (str "<http://one.example/subject1> <http://one.example/predicate1> <http://one.example/object1> <http://example.org/graph3> . # comments here\n# This is a comment line\n") = none := by
  decide +kernel

/-- Literals: language tag, datatype, xsd:string default, escapes (ECHAR and UCHAR). -/
example : parse "<a:s> <a:p> \"x\\ty\\u00E9\\U0001F600\"@en-GB .\n<a:s> <a:p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<a:s> <a:p> \"z\" .\n" =
    some [⟨.iri (str "a:s"), .iri (str "a:p"), .literal [120, 9, 121, 0xE9, 0x1F600] rdfLangString (some (str "en-GB")), none⟩,
          ⟨.iri (str "a:s"), .iri (str "a:p"), .literal (str "1") (str "http://www.w3.org/2001/XMLSchema#integer") none, none⟩,
          ⟨.iri (str "a:s"), .iri (str "a:p"), .literal (str "z") xsdString none, none⟩] := by decide +kernel

/-- Blank node labels: a label may contain '.', but not end with it (`_:b.c.` before the
    terminating '.' with no space); a label cannot start with '-'. -/
example : parse "_:b.c <a:p> _:d.\n" =
    some [⟨.blank (str "b.c"), .iri (str "a:p"), .blank (str "d"), none⟩] := by decide +kernel
example : parse "_:-b <a:p> <a:o> .\n" = none := by decide +kernel

/-- Rejected: relative IRI (§2.2), literal subject, literal predicate, missing '.', two
    statements on one line, an unescaped space in an IRI, a surrogate escape. -/
example : parse "<s> <a:p> <a:o> .\n" = none := by decide +kernel
example : parse "\"s\" <a:p> <a:o> .\n" = none := by decide +kernel
example : parse "<a:s> \"p\" <a:o> .\n" = none := by decide +kernel
example : parse "<a:s> <a:p> <a:o>\n" = none := by decide +kernel
example : parse "<a:s> <a:p> <a:o> . <a:s> <a:p> <a:o> .\n" = none := by decide +kernel
example : parse "<a:s b> <a:p> <a:o> .\n" = none := by decide +kernel
example : parse "<a:s> <a:p> \"\\uD800\" .\n" = none := by decide +kernel

/-- An empty document and a document without a final EOL. -/
example : parse "" = some [] := by decide +kernel
example : parse "<a:s> <a:p> <a:o> ." = some [⟨.iri (str "a:s"), .iri (str "a:p"), .iri (str "a:o"), none⟩] := by decide +kernel

end NQuads

end Owl2Verify.SemWeb.Full.Rdfc10
