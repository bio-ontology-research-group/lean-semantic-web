import Lean.Elab.Term

/-!
# RDF 1.2 concrete syntaxes: shared base

Lean translation of the RDF 1.2 concrete syntaxes (W3C Working Drafts, November-December 2026:
N-Triples, N-Quads, Turtle, TriG, XML Syntax, and RDF 1.2 Schema); see
`audit/semweb/coverage/rdf12-syntax.md`.  This file holds what the documents share:

* code points and texts (documents are lists of Unicode code points, `Nat`);
* a small regular-expression engine (`Re`) with an executable matcher, in which every terminal
  production is written exactly as the EBNF states it.  The engine (`Re`, `Re.run`, `accepts`,
  `longest`, `pickLongest`) is copied, with small changes, from
  `Owl2Verify/SemWeb/Full/TurtleFamily/Base.lean` (not imported, as the brief requires);
* the terminal productions shared by the four text grammars, in their RDF 1.2 form, plus the
  RDF 1.1 forms that changed (for the diff list);
* Unicode scalar values (the "no surrogates" rule, new in 1.2) and escape processing with the
  1.2 rule that a numeric escape "MUST NOT produce a code point value in the range U+D800 to
  U+DFFF";
* BCP 47 well-formedness (RFC 5646 section 2.1 ABNF, the check that the term constructors of all
  four documents demand: "The language tag MUST be well-formed according to section 2.2.9 of
  [BCP47]");
* RDF 1.2 terms (with triple terms and directional language-tagged strings), triples, quads,
  and an isomorphism check that handles blank nodes inside triple terms;
* the parameters the documents delegate (IRI resolution, base IRI, generic-IRI syntax check).

All recursion is structural (on fuel or on the data), so everything reduces in the kernel.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax

/-- A document or a piece of one: a list of Unicode code points. -/
abbrev Text := List Nat

/-- Code points of a Lean string (quadratic in the kernel; examples use `cps!`). -/
def cps (s : String) : Text := s.toList.map Char.toNat

open Lean in
/-- `cps! "text"`: the list of code points of a string literal, computed at elaboration. -/
macro "cps! " s:str : term => do
  let l := s.getString.toList.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$(l.toArray),*] : Text))

/-! ## Regular expressions with an executable matcher (copied from TurtleFamily/Base) -/

/-- Regular expressions over code points: the EBNF operators of the grammars. -/
inductive Re where
  | cls (rs : List (Nat × Nat))
  | ncls (rs : List (Nat × Nat))
  | lit (w : Text)
  | eps
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  | plus (a : Re)
  | opt (a : Re)

namespace Re

def size : Re → Nat
  | .cls _ => 1
  | .ncls _ => 1
  | .lit _ => 1
  | .eps => 1
  | .seq a b => a.size + b.size + 1
  | .alt a b => a.size + b.size + 1
  | .star a => a.size + 1
  | .plus a => a.size + 1
  | .opt a => a.size + 1

def inRanges (rs : List (Nat × Nat)) (c : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ c) && decide (c ≤ r.2)

def dropPrefix : Text → Text → Option Text
  | [], s => some s
  | _ :: _, [] => none
  | a :: w, b :: s => if a = b then dropPrefix w s else none

def nullable : Re → Bool
  | .cls _ => false
  | .ncls _ => false
  | .lit w => w.isEmpty
  | .eps => true
  | .seq a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .star _ => true
  | .plus a => nullable a
  | .opt _ => true

/-- Continuation-passing matcher; structural recursion on the fuel. -/
def run : Nat → Re → Text → (Text → List Text → List Text) → List Text → List Text
  | 0, _, _, _, acc => acc
  | _ + 1, .cls rs, s, k, acc =>
      match s with
      | [] => acc
      | c :: t => if inRanges rs c then k t acc else acc
  | _ + 1, .ncls rs, s, k, acc =>
      match s with
      | [] => acc
      | c :: t => if decide (c ≤ 0x10FFFF) && !inRanges rs c then k t acc else acc
  | _ + 1, .lit w, s, k, acc =>
      match dropPrefix w s with
      | none => acc
      | some t => k t acc
  | _ + 1, .eps, x, k, acc => k x acc
  | n + 1, .seq a b, x, k, acc => run n a x (fun y acc' => run n b y k acc') acc
  | n + 1, .alt a b, x, k, acc => run n a x k (run n b x k acc)
  | n + 1, .star a, x, k, acc =>
      k x (run n a x
        (fun y acc' => if nullable a && decide (y = x) then acc' else run n (.star a) y k acc')
        acc)
  | n + 1, .plus a, x, k, acc => run n (.seq a (.star a)) x k acc
  | n + 1, .opt a, x, k, acc => k x (run n a x k acc)

def collect : Text → List Text → List Text := fun y acc => y :: acc

/-- All remainders after matching `r` against a prefix of `s`.  Fuel
`length s + 2 * size r + 4` suffices since each `star` iteration consumes a code point. -/
def runAll (r : Re) (s : Text) : List Text :=
  run (s.length + 2 * r.size + 4) r s collect []

/-- The whole of `s` is in the language of `r`. -/
def accepts (r : Re) (s : Text) : Bool := (r.runAll s).any List.isEmpty

/-- Remainder after the longest non-empty match ("the longest match is chosen"). -/
def longest (r : Re) (s : Text) : Option Text :=
  let n := s.length
  (r.runAll s).foldl
    (fun best t =>
      if decide (t.length < n) then
        match best with
        | none => some t
        | some b => if decide (t.length < b.length) then some t else best
      else best)
    none

def str (s : String) : Re := .lit (cps s)
def chr (c : Nat) : Re := .lit [c]
/-- Case-insensitive keyword ("VERSION", "PREFIX", "BASE", "GRAPH" in double quotes). -/
def ci (s : String) : Re :=
  (cps s).foldr
    (fun c acc =>
      .seq (.cls (if c ≥ 65 ∧ c ≤ 90 then [(c, c), (c + 32, c + 32)]
                   else if c ≥ 97 ∧ c ≤ 122 then [(c, c), (c - 32, c - 32)] else [(c, c)])) acc)
    .eps

end Re

/-- Sequence and alternation of a list of expressions. -/
def alts (l : List Re) : Re := l.foldr Re.alt (Re.cls [])
def seqs (l : List Re) : Re := l.foldr Re.seq Re.eps
/-- `n` copies of `r` in sequence. -/
def rep : Nat → Re → Re
  | 0, _ => .eps
  | n + 1, r => .seq r (rep n r)
/-- Between `m` and `m + k` copies of `r` (the ABNF `m*n` repetition with `n = m + k`). -/
def repRange (m k : Nat) (r : Re) : Re := .seq (rep m r) (rep k (.opt r))

/-- Longest match among candidate terminals; on a tie the earlier candidate wins. -/
def pickLongest {α : Type} (cands : List (Re × (Text → α))) (s : Text) : Option (α × Text) :=
  let n := s.length
  (cands.foldl
    (fun (best : Option (α × Text)) c =>
      match c.1.longest s with
      | none => best
      | some rem =>
          match best with
          | none => some (c.2 (s.take (n - rem.length)), rem)
          | some (_, brem) =>
              if decide (rem.length < brem.length) then some (c.2 (s.take (n - rem.length)), rem)
              else best)
    none)

/-! ## Terminal productions shared by the RDF 1.2 grammars -/

def rUpper : Nat × Nat := (0x41, 0x5A)
def rLower : Nat × Nat := (0x61, 0x7A)
def rDigit : Nat × Nat := (0x30, 0x39)

/-- `HEX ::= [0-9] | [A-F] | [a-f]` (NT [22], NQ [23], Turtle [62], TriG [67]). -/
def HEX : Re := .cls [(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]

/-- `UCHAR ::= ('\u' HEX HEX HEX HEX) | ('\U' HEX HEX HEX HEX HEX HEX HEX HEX)`
(NT [17], NQ [18], Turtle [51], TriG [56]). -/
def UCHAR : Re :=
  .alt (.seq (.str "\\u") (rep 4 HEX)) (.seq (.str "\\U") (rep 8 HEX))

/-- `ECHAR ::= '\' [tbnrf\"']` (NT [18], NQ [19], Turtle [52], TriG [57]). -/
def ECHAR : Re :=
  .seq (.chr 0x5C) (.cls [(0x74, 0x74), (0x62, 0x62), (0x6E, 0x6E), (0x72, 0x72), (0x66, 0x66),
    (0x5C, 0x5C), (0x22, 0x22), (0x27, 0x27)])

/-- `IRIREF ::= '<' ([^#x00-#x20<>"{}|^`\] | UCHAR)* '>'` (NT [13], NQ [14], Turtle [38],
TriG [43]). -/
def IRIREF : Re :=
  .seq (.chr 0x3C)
    (.seq (.star (.alt (.ncls [(0, 0x20), (0x3C, 0x3C), (0x3E, 0x3E), (0x22, 0x22), (0x7B, 0x7B),
        (0x7D, 0x7D), (0x7C, 0x7C), (0x5E, 0x5E), (0x60, 0x60), (0x5C, 0x5C)]) UCHAR))
      (.chr 0x3E))

/-- `STRING_LITERAL_QUOTE ::= '"' ([^#x22#x5C#x0A#x0D] | ECHAR | UCHAR)* '"'`
(NT [16], NQ [17], Turtle [47], TriG [52]). -/
def STRING_LITERAL_QUOTE : Re :=
  .seq (.chr 0x22)
    (.seq (.star (.alt (.ncls [(0x22, 0x22), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)])
        (.alt ECHAR UCHAR)))
      (.chr 0x22))

/-- New in RDF 1.2: `LANG_DIR ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)* ('--' [a-zA-Z]+)?`
(NT [15], NQ [16], Turtle [42], TriG [47]); replaces RDF 1.1 `LANGTAG`. -/
def LANG_DIR : Re :=
  seqs [.chr 0x40, .plus (.cls [rUpper, rLower]),
    .star (.seq (.chr 0x2D) (.plus (.cls [rUpper, rLower, rDigit]))),
    .opt (.seq (.str "--") (.plus (.cls [rUpper, rLower])))]

/-- `PN_CHARS_BASE` with the explicit code point ranges (NT [19], NQ [20], Turtle [55],
TriG [60]). -/
def PN_CHARS_BASE : Re :=
  .cls [rUpper, rLower, (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D),
    (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF),
    (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]

/-- `PN_CHARS_U ::= PN_CHARS_BASE | '_'` (NT [20], NQ [21], Turtle [56], TriG [61]).  In RDF 1.1
N-Triples and N-Quads this production also contained `':'`. -/
def PN_CHARS_U : Re := .alt PN_CHARS_BASE (.chr 0x5F)

/-- `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #xB7 | [#x0300-#x036F] | [#x203F-#x2040]`
(NT [21], NQ [22], Turtle [57], TriG [62]). -/
def PN_CHARS : Re :=
  .alt PN_CHARS_U (.cls [(0x2D, 0x2D), rDigit, (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)])

/-- `BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?`
(NT [14], NQ [15], Turtle [41], TriG [46]). -/
def BLANK_NODE_LABEL : Re :=
  seqs [.str "_:", .alt PN_CHARS_U (.cls [rDigit]),
    .opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS)]

/-- `EOL ::= [#x0D#x0A]+` (NT [23], NQ [24]). -/
def EOL : Re := .plus (.cls [(0xD, 0xD), (0xA, 0xA)])

/-- `WS ::= #x20 | #x09 | #x0D | #x0A` (Turtle [53], TriG [58]). -/
def WS : Re := .cls [(0x20, 0x20), (0x9, 0x9), (0xD, 0xD), (0xA, 0xA)]

/-! ### The RDF 1.1 forms that changed (for the diff list) -/

/-- RDF 1.1 `LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*` (all four 1.1 grammars, [144s]). -/
def LANGTAG11 : Re :=
  seqs [.chr 0x40, .plus (.cls [rUpper, rLower]),
    .star (.seq (.chr 0x2D) (.plus (.cls [rUpper, rLower, rDigit])))]

/-- RDF 1.1 N-Triples / N-Quads `PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':'` ([158s]). -/
def PN_CHARS_U_NT11 : Re := alts [PN_CHARS_BASE, .chr 0x5F, .chr 0x3A]

/-- RDF 1.1 N-Triples / N-Quads `PN_CHARS` (built on the 1.1 `PN_CHARS_U`, [160s]). -/
def PN_CHARS_NT11 : Re :=
  .alt PN_CHARS_U_NT11 (.cls [(0x2D, 0x2D), rDigit, (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)])

/-- RDF 1.1 N-Triples / N-Quads `BLANK_NODE_LABEL` ([141s] with the 1.1 `PN_CHARS_U`). -/
def BLANK_NODE_LABEL_NT11 : Re :=
  seqs [.str "_:", .alt PN_CHARS_U_NT11 (.cls [rDigit]),
    .opt (.seq (.star (.alt PN_CHARS_NT11 (.chr 0x2E))) PN_CHARS_NT11)]

/-! ## Unicode scalar values (new in RDF 1.2) -/

/-- "Only Unicode scalar values, in the ranges U+0000 to U+D7FF and U+E000 to U+10FFFF, are
allowed.  This excludes surrogate code points" (NT 5, NQ 5, Turtle 6, TriG 4). -/
def isScalar (c : Nat) : Bool := decide (c ≤ 0xD7FF) || (decide (0xE000 ≤ c) && decide (c ≤ 0x10FFFF))

/-- Every code point of the document is a scalar value. -/
def allScalar (d : Text) : Bool := d.all isScalar

/-! ## Escape processing (Turtle 6.4, TriG 4.4; N-Triples/N-Quads "the same as Turtle") -/

def hexVal (c : Nat) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c - 0x41 + 10)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c - 0x61 + 10)
  else none

def hexNum (cs : Text) : Option Nat :=
  cs.foldl (fun acc c => match acc, hexVal c with
      | some a, some d => some (a * 16 + d)
      | _, _ => none) (some 0)

/-- Turtle 6.4 table "string escape sequences". -/
def echarValue : Nat → Option Nat
  | 0x74 => some 0x09
  | 0x62 => some 0x08
  | 0x6E => some 0x0A
  | 0x72 => some 0x0D
  | 0x66 => some 0x0C
  | 0x22 => some 0x22
  | 0x27 => some 0x27
  | 0x5C => some 0x5C
  | _ => none

/-- Turtle 6.4: reserved character escapes, `\` followed by one of `~.-!$&'()*+,;=/?#@%_`. -/
def reservedChars : Text := cps! "~.-!$&'()*+,;=/?#@%_"

/-- Turtle 6.4 escape processing: "scanned left-to-right for the first matching escape sequence
... substituted ... Scanning ... continues from the code point immediately following".  The
flags say which kinds are allowed in the context (table "Context where each kind of escape
sequence can be used").  Result `none` when a numeric escape denotes a surrogate or a value
above U+10FFFF ("A numeric escape sequence MUST NOT produce a code point value in the range
U+D800 to U+DFFF", new in RDF 1.2). -/
def unescape (numeric strEsc reserved : Bool) : Text → Option Text
  | [] => some []
  | 0x5C :: 0x75 :: a :: b :: c :: d :: rest =>
      match numeric, hexNum [a, b, c, d] with
      | true, some v =>
          if isScalar v then (unescape numeric strEsc reserved rest).map (v :: ·) else none
      | _, _ => (unescape numeric strEsc reserved (a :: b :: c :: d :: rest)).map (0x5C :: 0x75 :: ·)
  | 0x5C :: 0x55 :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      match numeric, hexNum [a, b, c, d, e, f, g, h] with
      | true, some v =>
          if isScalar v then (unescape numeric strEsc reserved rest).map (v :: ·) else none
      | _, _ =>
          (unescape numeric strEsc reserved (a :: b :: c :: d :: e :: f :: g :: h :: rest)).map
            (0x5C :: 0x55 :: ·)
  | 0x5C :: c :: rest =>
      match strEsc, echarValue c with
      | true, some v => (unescape numeric strEsc reserved rest).map (v :: ·)
      | _, _ =>
          if reserved && reservedChars.contains c then
            (unescape numeric strEsc reserved rest).map (c :: ·)
          else (unescape numeric strEsc reserved rest).map (0x5C :: c :: ·)
  | c :: rest => (unescape numeric strEsc reserved rest).map (c :: ·)

/-- IRIs: numeric escapes only. -/
def unescapeIri : Text → Option Text := unescape true false false
/-- Strings: numeric and string escapes. -/
def unescapeString : Text → Option Text := unescape true true false
/-- Local names: reserved character escapes only. -/
def unescapeLocal : Text → Option Text := unescape false false true

/-- Turtle 6.4 table "Examples of processed escape sequences" (input, output, length). -/
theorem escape_examples :
    unescapeString (cps! "abc\\u005Cdef") = some (cps! "abc\\def") ∧
    unescapeString (cps! "abc\\u005Ctuv") = some (cps! "abc\\tuv") ∧
    unescapeString (cps! "\\u005CA") = some (cps! "\\A") ∧
    unescapeString (cps! "\\\\u005C") = some (cps! "\\u005C") ∧
    unescapeString (cps! "\\u005C\\u005C") = some (cps! "\\\\") ∧
    unescapeString (cps! "\\\\\\u005C") = some (cps! "\\\\") ∧
    unescapeString (cps! "\\\\\\\\") = some (cps! "\\\\") ∧
    unescapeString (cps! "\\u005Cn") = some (cps! "\\n") := by
  decide

/-- The 1.2 surrogate rule: `\uD83C` is rejected, `\U0001F0A1` is accepted. -/
theorem escape_surrogates :
    unescapeString (cps! "\\uD83C\\uDCA1") = none ∧
    unescapeString (cps! "\\U0001F0A1") = some [0x1F0A1] ∧
    unescapeString (cps! "\\U00110000") = none := by
  decide

/-! ## BCP 47 well-formedness (RFC 5646 section 2.1, used by "section 2.2.9 of [BCP47]") -/

namespace Bcp47

def ALPHA : Re := .cls [rUpper, rLower]
def DIGIT : Re := .cls [rDigit]
def alphanum : Re := .cls [rUpper, rLower, rDigit]
def dash : Re := .chr 0x2D

/-- `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA`;
`extlang = 3ALPHA *2("-" 3ALPHA)`. -/
def extlang : Re := .seq (rep 3 ALPHA) (rep 2 (.opt (.seq dash (rep 3 ALPHA))))
def language : Re :=
  alts [.seq (repRange 2 1 ALPHA) (.opt (.seq dash extlang)), rep 4 ALPHA, repRange 5 3 ALPHA]
/-- `script = 4ALPHA`. -/
def script : Re := rep 4 ALPHA
/-- `region = 2ALPHA / 3DIGIT`. -/
def region : Re := .alt (rep 2 ALPHA) (rep 3 DIGIT)
/-- `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def variant : Re := .alt (repRange 5 3 alphanum) (.seq DIGIT (rep 3 alphanum))
/-- `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A`. -/
def singleton : Re := .cls [rDigit, (0x41, 0x57), (0x59, 0x5A), (0x61, 0x77), (0x79, 0x7A)]
/-- `extension = singleton 1*("-" (2*8alphanum))`. -/
def extension : Re := .seq singleton (.plus (.seq dash (repRange 2 6 alphanum)))
/-- `privateuse = "x" 1*("-" (1*8alphanum))` (ABNF strings are case-insensitive). -/
def privateuse : Re := .seq (.cls [(0x58, 0x58), (0x78, 0x78)]) (.plus (.seq dash (repRange 1 7 alphanum)))
/-- `langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
["-" privateuse]`. -/
def langtag : Re :=
  seqs [language, .opt (.seq dash script), .opt (.seq dash region), .star (.seq dash variant),
    .star (.seq dash extension), .opt (.seq dash privateuse)]
/-- `irregular` and `regular` grandfathered tags (case-insensitive ABNF strings). -/
def grandfathered : Re :=
  alts (["en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
    "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-BE-FR", "sgn-BE-NL",
    "sgn-CH-DE", "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka",
    "zh-min", "zh-min-nan", "zh-xiang"].map Re.ci)
/-- `Language-Tag = langtag / privateuse / grandfathered`. -/
def LanguageTag : Re := alts [langtag, privateuse, grandfathered]

end Bcp47

/-- RFC 5646 2.2.9: "A tag is considered well-formed if it conforms to the ABNF". -/
def bcp47WellFormed (t : Text) : Bool := Bcp47.LanguageTag.accepts t

theorem bcp47_examples :
    bcp47WellFormed (cps! "en") = true ∧ bcp47WellFormed (cps! "en-US") = true ∧
    bcp47WellFormed (cps! "fr-be") = true ∧ bcp47WellFormed (cps! "zh-Hant-TW") = true ∧
    bcp47WellFormed (cps! "cantbethislong") = false ∧
    bcp47WellFormed (cps! "x-private") = true := by
  decide

/-! ## RDF 1.2 terms -/

/-- Base direction of a directional language-tagged string: `ltr` or `rtl`. -/
inductive Dir where
  | ltr
  | rtl
  deriving DecidableEq, Repr

/-- RDF 1.2 terms as the parsers construct them: IRIs, blank nodes (numbered by the parser's
allocator), literals (lexical form, datatype IRI, language tag, base direction), and triple
terms (new in RDF 1.2). -/
inductive Term where
  | iri (i : Text)
  | bnode (n : Nat)
  | lit (lex : Text) (dt : Text) (lang : Option Text) (dir : Option Dir)
  | tt (s p o : Term)
  deriving DecidableEq, Repr

/-- An RDF triple. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- A triple together with the graph it belongs to (`none` = default graph). -/
structure Quad where
  g : Option Term
  t : Triple
  deriving DecidableEq, Repr

def rdfType : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def rdfFirst : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#first"
def rdfRest : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest"
def rdfNil : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"
def rdfReifies : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies"
def rdfLangString : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
def rdfDirLangString : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#dirLangString"
def xsdString : Text := cps! "http://www.w3.org/2001/XMLSchema#string"
def xsdInteger : Text := cps! "http://www.w3.org/2001/XMLSchema#integer"
def xsdDecimal : Text := cps! "http://www.w3.org/2001/XMLSchema#decimal"
def xsdDouble : Text := cps! "http://www.w3.org/2001/XMLSchema#double"
def xsdBoolean : Text := cps! "http://www.w3.org/2001/XMLSchema#boolean"

/-- RDF 1.2 Concepts (referenced): a literal's datatype is `rdf:langString` exactly when it has
a language tag and no direction, and `rdf:dirLangString` exactly when it has both; a
direction never appears without a language tag. -/
def litWf (dt : Text) (lang : Option Text) (dir : Option Dir) : Bool :=
  match lang, dir with
  | none, none => !(decide (dt = rdfLangString)) && !(decide (dt = rdfDirLangString))
  | some _, none => decide (dt = rdfLangString)
  | some _, some _ => decide (dt = rdfDirLangString)
  | none, some _ => false

/-- RDF 1.2 Concepts (referenced): well-formed terms.  In a triple term the subject is an IRI or
blank node, the predicate an IRI, the object any well-formed term. -/
def Term.wf : Term → Bool
  | .iri _ => true
  | .bnode _ => true
  | .lit _ dt lang dir => litWf dt lang dir
  | .tt s p o =>
      (match s with | .iri _ => true | .bnode _ => true | _ => false) &&
      (match p with | .iri _ => true | _ => false) && o.wf

/-- RDF 1.2 Concepts (referenced): an asserted triple has an IRI or blank node subject, an IRI
predicate, and any term as object. -/
def Triple.wf (t : Triple) : Bool := (Term.tt t.s t.p t.o).wf

def Quad.wf (q : Quad) : Bool :=
  q.t.wf && (match q.g with | some (.iri _) => true | some (.bnode _) => true | none => true | _ => false)

/-! ## Parameters delegated by the documents -/

/-- What the documents delegate elsewhere.
* `resolve base ref`: "Relative IRI references are resolved with base IRIs as per [RFC3986]
  using only the basic algorithm in section 5.2" (Turtle 6.3, TriG 4.3);
* `initialBase`: the base IRI before any `@base`/`BASE` (RFC 3986 5.1.2-5.1.4);
* `isIri`: "The resulting IRI MUST comply with the syntactic restrictions of generic IRI syntax"
  (all term constructor tables) — for N-Triples and N-Quads this is the test that the written IRI
  is a resolved (absolute) IRI;
* `wfLangTag`: "The language tag MUST be well-formed according to section 2.2.9 of [BCP47]"
  (default: `bcp47WellFormed`, the RFC 5646 ABNF);
* `mediaVersion`: the `version` media type parameter, if any ("the default value for curVersion
  is taken from the version parameter"). -/
structure Params where
  resolve : Text → Text → Text
  initialBase : Text
  isIri : Text → Bool
  wfLangTag : Text → Bool := bcp47WellFormed
  mediaVersion : Option Text := none

/-- Errors.  The documents leave error handling to implementations ("the result is not defined
by this specification"); this type only records which requirement failed. -/
inductive Err where
  | notScalar               -- a code point outside the Unicode scalar values
  | lexical (rest : Text)   -- no terminal matches here
  | syntax                  -- token sequence not derivable from the grammar
  | badEscape               -- numeric escape producing a surrogate
  | undefinedPrefix (p : Text)
  | badIri (i : Text)       -- "MUST comply with the syntactic restrictions of generic IRI syntax"
  | badLangTag (t : Text)   -- "MUST be well-formed according to section 2.2.9 of [BCP47]"
  | badDirection (d : Text) -- "the initial text direction MUST be either ltr or rtl"
  | badLiteral              -- literal not well-formed per RDF 1.2 Concepts
  | internal
  deriving Repr

/-- Split the text after `@` at the first `--`: language tag and optional direction. -/
def splitLangDir : Text → Text × Option Text
  | [] => ([], none)
  | 0x2D :: 0x2D :: r => ([], some r)
  | c :: r => let (a, b) := splitLangDir r; (c :: a, b)

/-- `LANG_DIR`: "The characters following the @ form the language tag and optionally the initial
text direction, if the matched characters include --.  The language tag MUST be well-formed
according to section 2.2.9 of [BCP47].  If present, the initial text direction MUST be either
ltr or rtl." -/
def langDirOf (P : Params) (raw : Text) : Except Err (Text × Option Dir) :=
  let (tag, d) := splitLangDir raw
  if !P.wfLangTag tag then .error (.badLangTag tag)
  else match d with
    | none => .ok (tag, none)
    | some d =>
        if d = cps! "ltr" then .ok (tag, some .ltr)
        else if d = cps! "rtl" then .ok (tag, some .rtl)
        else .error (.badDirection d)

/-! ## Isomorphism of triple sets with blank nodes, also inside triple terms -/

/-- Extend a partial blank-node bijection `m` so that `a` maps to `b`. -/
def matchTerm (m : List (Nat × Nat)) : Term → Term → Option (List (Nat × Nat))
  | .bnode a, .bnode b =>
      match m.lookup a with
      | some b' => if b' = b then some m else none
      | none => if m.any (fun p => p.2 == b) then none else some ((a, b) :: m)
  | .iri a, .iri b => if a = b then some m else none
  | .lit l d g r, .lit l' d' g' r' =>
      if l = l' ∧ d = d' ∧ g = g' ∧ r = r' then some m else none
  | .tt s p o, .tt s' p' o' =>
      match matchTerm m s s' with
      | none => none
      | some m1 => match matchTerm m1 p p' with
        | none => none
        | some m2 => matchTerm m2 o o'
  | _, _ => none

def matchTriple (m : List (Nat × Nat)) (t u : Triple) : Option (List (Nat × Nat)) :=
  match matchTerm m t.s u.s with
  | none => none
  | some m1 => match matchTerm m1 t.p u.p with
    | none => none
    | some m2 => matchTerm m2 t.o u.o

def matchGraphOpt (m : List (Nat × Nat)) : Option Term → Option Term → Option (List (Nat × Nat))
  | none, none => some m
  | some a, some b => matchTerm m a b
  | _, _ => none

/-- Backtracking search for a bijection mapping each triple of the first list into the
second. -/
def isoSearch (g2 : List Triple) : List Triple → List (Nat × Nat) → Bool
  | [], _ => true
  | t :: ts, m => g2.any fun u =>
      match matchTriple m t u with
      | some m' => isoSearch g2 ts m'
      | none => false

/-- RDF graph isomorphism (RDF 1.2 Concepts 3.6, referenced): duplicates removed, equal
cardinality, and an injective blank node map sending every triple of `g1` into `g2` (hence onto,
by cardinality). -/
def isoTriples (g1 g2 : List Triple) : Bool :=
  let a := g1.eraseDups
  let b := g2.eraseDups
  decide (a.length = b.length) && isoSearch b a []

def isoQuadSearch (g2 : List Quad) : List Quad → List (Nat × Nat) → Bool
  | [], _ => true
  | q :: qs, m => g2.any fun u =>
      match matchGraphOpt m q.g u.g with
      | none => false
      | some m1 => match matchTriple m1 q.t u.t with
        | some m' => isoQuadSearch g2 qs m'
        | none => false

/-- Dataset isomorphism on quad lists (one blank node bijection for all graphs). -/
def isoQuads (g1 g2 : List Quad) : Bool :=
  let a := g1.eraseDups
  let b := g2.eraseDups
  decide (a.length = b.length) && isoQuadSearch b a []

/-! ## A concrete parameter set for the examples and tests -/

def schemeRest : Text → Bool
  | [] => false
  | c :: r =>
      if c = 0x3A then true
      else if (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨
          c = 0x2B ∨ c = 0x2D ∨ c = 0x2E then schemeRest r
      else false

/-- The text starts with `scheme ':'` (RFC 3986 3.1). -/
def hasScheme : Text → Bool
  | [] => false
  | c :: r => if (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) then schemeRest r else false

/-- A deliberately naive stand-in for RFC 3986 5.2 (copied from TurtleFamily/Base): absolute
references are kept, `#frag` replaces the fragment, anything else is appended to the base up to
its last `/`.  Used only for examples; it is NOT the algorithm the documents call for. -/
def simpleResolve (base ref : Text) : Text :=
  if hasScheme ref then ref
  else match ref with
    | [] => base.takeWhile (fun c => c ≠ 0x23)
    | 0x23 :: _ => base.takeWhile (fun c => c ≠ 0x23) ++ ref
    | _ => (base.reverse.dropWhile (fun c => c ≠ 0x2F)).reverse ++ ref

/-- Test parameters: naive resolution, empty initial base, "has a scheme" as the IRI check. -/
def testParams : Params := { resolve := simpleResolve, initialBase := [], isIri := hasScheme }

/-- Same, with an initial base IRI. -/
def testParamsBase (b : Text) : Params :=
  { resolve := simpleResolve, initialBase := b, isIri := hasScheme }

open Lean in
macro "iri! " s:str : term => `(Term.iri (cps! $s))
open Lean in
macro "str! " s:str : term => `(Term.lit (cps! $s) xsdString none none)
open Lean in
macro "lang! " s:str t:str : term => `(Term.lit (cps! $s) rdfLangString (some (cps! $t)) none)
open Lean in
macro "typed! " s:str d:str : term => `(Term.lit (cps! $s) (cps! $d) none none)

end Owl2Verify.SemWeb.Full.Rdf12Syntax
