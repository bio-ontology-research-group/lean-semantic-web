import Lean.Elab.Term

/-!
# Notation3 (W3C N3 Community Group): code points, regular expressions, terminals

Part of the full Lean translation of the Notation3 Language report (see
`audit/semweb/coverage/n3.md`).  This file holds the lexical layer of the grammar (section
"EBNF Grammar", productions [31]-[39] and the Turtle-derived `[n s]` terminals), as regular
expressions over Unicode code points.

Copied definitions (the wave rules forbid importing another `Full/` module): the code point
type `Text`, the macro `cps!`, the regular-expression type `Re` and its matcher (`run`,
`runAll`, `accepts`, `longest`) and `pickLongest` are copied, with small changes, from
`Owl2Verify/SemWeb/Full/TurtleFamily/Base.lean`.

Modelling notes:
* Matching is by structural recursion on fuel `length input + 2 * size regex + 4`, as in the
  copied engine; every `star` iteration consumes at least one code point.
* All character classes of the N3 grammar are explicit code point ranges, so nothing here had
  to become a parameter.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- A document or a piece of one: a list of Unicode code points. -/
abbrev Text := List Nat

/-- Code points of a Lean string (for short strings). -/
def cps (s : String) : Text := s.toList.map Char.toNat

/-- The string with the given code points. -/
def Text.str (t : Text) : String := String.ofList (t.map Char.ofNat)

open Lean in
/-- `cps! "text"`: the code points of a string literal, computed at elaboration time. -/
macro "cps! " s:str : term => do
  let l := s.getString.toList.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$(l.toArray),*] : Text))

/-! ## Regular expressions (copied engine) -/

/-- Regular expressions over code points: the EBNF operators of the grammar. -/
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

/-- Continuation-passing matcher (copied).  Structural recursion on the fuel. -/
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

/-- All remainders after matching a prefix. -/
def runAll (r : Re) (s : Text) : List Text :=
  run (s.length + 2 * r.size + 4) r s collect []

/-- The whole text is in the language. -/
def accepts (r : Re) (s : Text) : Bool := (r.runAll s).any List.isEmpty

/-- Remainder after the longest non-empty match. -/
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
/-- Case-insensitive keyword. -/
def ci (s : String) : Re :=
  (cps s).foldr
    (fun c acc =>
      .seq (.cls (if c ≥ 65 ∧ c ≤ 90 then [(c, c), (c + 32, c + 32)]
                   else if c ≥ 97 ∧ c ≤ 122 then [(c, c), (c - 32, c - 32)] else [(c, c)])) acc)
    .eps

end Re

/-- Longest match among candidates; ties go to the earlier candidate (copied). -/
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

def alts (l : List Re) : Re := l.foldr Re.alt (Re.cls [])
def seqs (l : List Re) : Re := l.foldr Re.seq Re.eps

def rUpper : Nat × Nat := (0x41, 0x5A)
def rLower : Nat × Nat := (0x61, 0x7A)
def rDigit : Nat × Nat := (0x30, 0x39)

/-! ## Terminal productions (section "Grammar", `@terminals`) -/

/-- `[31] BOOLEAN_LITERAL ::= "true" | "false"` -/
def BOOLEAN_LITERAL : Re := .alt (.str "true") (.str "false")

/-- `[172s] HEX ::= [0-9] | [A-F] | [a-f]` -/
def HEX : Re := .cls [(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]

/-- `[35] UCHAR ::= ( "\u" HEX HEX HEX HEX ) | ( "\U" HEX HEX HEX HEX HEX HEX HEX HEX )` -/
def UCHAR : Re :=
  .alt (seqs [.str "\\u", HEX, HEX, HEX, HEX])
       (seqs [.str "\\U", HEX, HEX, HEX, HEX, HEX, HEX, HEX, HEX])

/-- `[160s] ECHAR ::= "\" [tbnrf\"']` -/
def ECHAR : Re :=
  .seq (.chr 0x5C) (.cls [(0x74, 0x74), (0x62, 0x62), (0x6E, 0x6E), (0x72, 0x72), (0x66, 0x66),
    (0x5C, 0x5C), (0x22, 0x22), (0x27, 0x27)])

/-- `[139s] IRIREF ::= "<" ( ( [^<>"{}|^`\] - [#x00-#x20] ) | UCHAR )* ">"` -/
def IRIREF : Re :=
  .seq (.chr 0x3C)
    (.seq (.star (.alt (.ncls [(0, 0x20), (0x3C, 0x3C), (0x3E, 0x3E), (0x22, 0x22), (0x7B, 0x7B),
        (0x7D, 0x7D), (0x7C, 0x7C), (0x5E, 0x5E), (0x60, 0x60), (0x5C, 0x5C)]) UCHAR))
      (.chr 0x3E))

/-- `[164s] PN_CHARS_BASE` (explicit ranges, including `[#x00010000-#x000EFFFF]`). -/
def PN_CHARS_BASE : Re :=
  .cls [rUpper, rLower, (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D),
    (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF),
    (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]

/-- `[165s] PN_CHARS_U ::= PN_CHARS_BASE | "_"` -/
def PN_CHARS_U : Re := .alt PN_CHARS_BASE (.chr 0x5F)

/-- `[167s] PN_CHARS ::= PN_CHARS_U | "-" | [0-9] | #xB7 | [#x0300-#x036F] | [#x203F-#x2040]` -/
def PN_CHARS : Re :=
  .alt PN_CHARS_U (.cls [(0x2D, 0x2D), rDigit, (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)])

/-- `[168s] PN_PREFIX ::= PN_CHARS_BASE ( ( PN_CHARS | "." )* PN_CHARS )?` -/
def PN_PREFIX : Re :=
  .seq PN_CHARS_BASE (.opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS))

/-- `[171s] PERCENT ::= "%" HEX HEX` -/
def PERCENT : Re := seqs [.chr 0x25, HEX, HEX]

/-- The reserved characters of `[173s] PN_LOCAL_ESC` (also the list in "Escape sequences"):
`_ ~ . - ! $ & ' ( ) * + , ; = / ? # @ %`. -/
def reservedChars : Text := cps! "_~.-!$&'()*+,;=/?#@%"

/-- `[173s] PN_LOCAL_ESC ::= "\" ( "_" | "~" | "." | "-" | "!" | "$" | "&" | "'" | "(" | ")" | "*"
| "+" | "," | ";" | "=" | "/" | "?" | "#" | "@" | "%" )` -/
def PN_LOCAL_ESC : Re := .seq (.chr 0x5C) (.cls (reservedChars.map fun c => (c, c)))

/-- `[170s] PLX ::= PERCENT | PN_LOCAL_ESC` -/
def PLX : Re := .alt PERCENT PN_LOCAL_ESC

/-- `[169s] PN_LOCAL ::= ( PN_CHARS_U | ":" | [0-9] | PLX ) ( ( PN_CHARS | "." | ":" | PLX )*
( PN_CHARS | ":" | PLX ) )?` -/
def PN_LOCAL : Re :=
  .seq (alts [PN_CHARS_U, .chr 0x3A, .cls [rDigit], PLX])
    (.opt (.seq (.star (alts [PN_CHARS, .chr 0x2E, .chr 0x3A, PLX]))
                (alts [PN_CHARS, .chr 0x3A, PLX])))

/-- `[140s] PNAME_NS ::= PN_PREFIX? ":"` -/
def PNAME_NS : Re := .seq (.opt PN_PREFIX) (.chr 0x3A)

/-- `[141s] PNAME_LN ::= PNAME_NS PN_LOCAL` -/
def PNAME_LN : Re := .seq PNAME_NS PN_LOCAL

/-- `[142s] BLANK_NODE_LABEL ::= "_:" ( PN_CHARS_U | [0-9] ) ( ( PN_CHARS | "." )* PN_CHARS )?` -/
def BLANK_NODE_LABEL : Re :=
  .seq (.str "_:")
    (.seq (.alt PN_CHARS_U (.cls [rDigit]))
      (.opt (.seq (.star (.alt PN_CHARS (.chr 0x2E))) PN_CHARS)))

/-- `[145s] LANGTAG ::= "@" ( [a-zA-Z]+ ( "-" [a-zA-Z0-9]+ )* )` -/
def LANGTAG : Re :=
  .seq (.chr 0x40)
    (.seq (.plus (.cls [rUpper, rLower]))
      (.star (.seq (.chr 0x2D) (.plus (.cls [rUpper, rLower, rDigit])))))

/-- `[146s] INTEGER ::= [0-9]+` (as printed: no sign; Turtle's `[+-]?` is absent, Observation 2). -/
def INTEGER : Re := .plus (.cls [rDigit])

/-- `[147s] DECIMAL ::= [0-9]* "." [0-9]+` (as printed: no sign). -/
def DECIMAL : Re := seqs [.star (.cls [rDigit]), .chr 0x2E, .plus (.cls [rDigit])]

/-- `[155s] EXPONENT ::= [eE] [+-]? [0-9]+` -/
def EXPONENT : Re :=
  seqs [.cls [(0x45, 0x45), (0x65, 0x65)], .opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)]), .plus (.cls [rDigit])]

/-- `[148s] DOUBLE ::= ( [0-9]+ "." [0-9]* EXPONENT ) | ( "." [0-9]+ EXPONENT ) | ( [0-9]+ EXPONENT )`
(as printed: no sign). -/
def DOUBLE : Re :=
  alts [seqs [.plus (.cls [rDigit]), .chr 0x2E, .star (.cls [rDigit]), EXPONENT],
        seqs [.chr 0x2E, .plus (.cls [rDigit]), EXPONENT],
        seqs [.plus (.cls [rDigit]), EXPONENT]]

/-- The signed number terminals of the ANTLR grammar `n3.g4` that the specification links as
"a textual version of this grammar" (`INTEGER : [+-]? [0-9]+` etc.).  Used only to show the
difference from the printed grammar (Observation 2). -/
def INTEGER_g4 : Re := .seq (.opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)])) INTEGER

/-- `[156s] STRING_LITERAL_QUOTE ::= '"' ( [^"#x5C#x0A#x0D] | ECHAR | UCHAR )* '"'`.
This is the Turtle production and the one in `n3.g4`; the class the HTML page displays also
contains `>` (`[^>"#x5C#x0A#x0D]`), which `STRING_LITERAL_QUOTE_asPrinted` keeps
(Observation 3). -/
def STRING_LITERAL_QUOTE : Re :=
  seqs [.chr 0x22, .star (alts [.ncls [(0x22, 0x22), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)], ECHAR, UCHAR]),
    .chr 0x22]

/-- `[156s]` exactly as the HTML page displays it: `[^>"#x5C#x0A#x0D]`. -/
def STRING_LITERAL_QUOTE_asPrinted : Re :=
  seqs [.chr 0x22,
    .star (alts [.ncls [(0x3E, 0x3E), (0x22, 0x22), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)], ECHAR, UCHAR]),
    .chr 0x22]

/-- `[157s] STRING_LITERAL_SINGLE_QUOTE ::= "'" ( [^#x27#x5C#x0A#x0D] | ECHAR | UCHAR )* "'"` -/
def STRING_LITERAL_SINGLE_QUOTE : Re :=
  seqs [.chr 0x27, .star (alts [.ncls [(0x27, 0x27), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)], ECHAR, UCHAR]),
    .chr 0x27]

/-- `[158s] STRING_LITERAL_LONG_SINGLE_QUOTE ::= "'''" ( ( "'" | "''" )? ( [^'\] | ECHAR | UCHAR ) )* "'''"` -/
def STRING_LITERAL_LONG_SINGLE_QUOTE : Re :=
  seqs [.str "'''",
    .star (seqs [.opt (.alt (.str "'") (.str "''")), alts [.ncls [(0x27, 0x27), (0x5C, 0x5C)], ECHAR, UCHAR]]),
    .str "'''"]

/-- `[159s] STRING_LITERAL_LONG_QUOTE ::= '"""' ( ( '"' | '""' )? ( [^"\] | ECHAR | UCHAR ) )* '"""'` -/
def STRING_LITERAL_LONG_QUOTE : Re :=
  seqs [.str "\"\"\"",
    .star (seqs [.opt (.alt (.str "\"") (.str "\"\"")), alts [.ncls [(0x22, 0x22), (0x5C, 0x5C)], ECHAR, UCHAR]]),
    .str "\"\"\""]

/-- `[32] STRING ::= STRING_LITERAL_LONG_SINGLE_QUOTE | STRING_LITERAL_LONG_QUOTE |
STRING_LITERAL_QUOTE | STRING_LITERAL_SINGLE_QUOTE` -/
def STRING : Re :=
  alts [STRING_LITERAL_LONG_SINGLE_QUOTE, STRING_LITERAL_LONG_QUOTE, STRING_LITERAL_QUOTE,
    STRING_LITERAL_SINGLE_QUOTE]

/-- `[162s] WS ::= #x20 | #x09 | #x0D | #x0A` -/
def WS : Re := .cls [(0x20, 0x20), (0x9, 0x9), (0xD, 0xD), (0xA, 0xA)]

/-- `[163s] ANON ::= "[" WS* "]"` -/
def ANON : Re := seqs [.chr 0x5B, .star WS, .chr 0x5D]

/-- `[33] IPLSTART ::= "[" WS* "id"` -/
def IPLSTART : Re := seqs [.chr 0x5B, .star WS, .str "id"]

/-- `[36] QUICK_VAR_NAME ::= "?" PN_LOCAL` -/
def QUICK_VAR_NAME : Re := .seq (.chr 0x3F) PN_LOCAL

/-- `[37] BASE ::= ("B"|"b") ("A"|"a") ("S"|"s") ("E"|"e")` -/
def BASE : Re := Re.ci "BASE"

/-- `[38] PREFIX ::= ("P"|"p") ("R"|"r") ("E"|"e") ("F"|"f") ("I"|"i") ("X"|"x")` -/
def PREFIX : Re := Re.ci "PREFIX"

/-- `[39] COMMENT ::= ( "#" - "#x" ) [^#x0A#x0C#x0D]*`.  The subtraction `"#" - "#x"` removes
nothing from the one-character language `"#"`; it is read as `"#"` (Observation 4).  The
section "Comments" says the comment ends at `\r`, `\n` or `\f`, matching the class. -/
def COMMENT : Re := .seq (.chr 0x23) (.star (.ncls [(0xA, 0xA), (0xC, 0xC), (0xD, 0xD)]))

/-! ## Escape sequences (section "Escape sequences") -/

def hexVal (c : Nat) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c - 0x41 + 10)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c - 0x61 + 10)
  else none

def hexNum (cs : Text) : Option Nat :=
  cs.foldl (fun acc c => match acc, hexVal c with
      | some a, some d => some (a * 16 + d)
      | _, _ => none) (some 0)

/-- "Escape sequences in string literals" table: `\t \b \n \r \f \" \' \\` and their code points
(U+0009, U+0008, U+000A, U+000D, U+000C, U+0022, U+0027, U+005C). -/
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

/-- Decoding of the three forms of escapes: numeric (`\uXXXX`, `\UXXXXXXXX`: "the value encoded
by the hexadecimal digits interpreted from most significant to least significant digit"),
string escapes, and reserved-character escapes in local names (backslash dropped). -/
def unescape (numeric strEsc reserved : Bool) : Text → Text
  | [] => []
  | 0x5C :: 0x75 :: a :: b :: c :: d :: rest =>
      match numeric, hexNum [a, b, c, d] with
      | true, some v => v :: unescape numeric strEsc reserved rest
      | _, _ => 0x5C :: 0x75 :: unescape numeric strEsc reserved (a :: b :: c :: d :: rest)
  | 0x5C :: 0x55 :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      match numeric, hexNum [a, b, c, d, e, f, g, h] with
      | true, some v => v :: unescape numeric strEsc reserved rest
      | _, _ => 0x5C :: 0x55 :: unescape numeric strEsc reserved (a :: b :: c :: d :: e :: f :: g :: h :: rest)
  | 0x5C :: c :: rest =>
      match strEsc, echarValue c with
      | true, some v => v :: unescape numeric strEsc reserved rest
      | _, _ =>
          if reserved && reservedChars.contains c then c :: unescape numeric strEsc reserved rest
          else 0x5C :: c :: unescape numeric strEsc reserved rest
  | c :: rest => c :: unescape numeric strEsc reserved rest

/-- IRIREF: numeric escapes only (UCHAR occurs in `[139s]`). -/
def unescapeIri : Text → Text := unescape true false false
/-- Strings: ECHAR and UCHAR. -/
def unescapeString : Text → Text := unescape true true false
/-- Local names: PN_LOCAL_ESC only. -/
def unescapeLocal : Text → Text := unescape false false true

/-! ## Checks -/

example : PNAME_LN.accepts (cps! "leg:3032571") = true := by decide +kernel
example : PNAME_LN.accepts (cps! "isbn13:9780136019701") = true := by decide +kernel
example : PNAME_LN.accepts (cps! "og:video:height") = true := by decide +kernel
example : PNAME_LN.accepts (cps! "wgs:lat\\-long") = true := by decide +kernel
example : unescapeLocal (cps! "lat\\-long") = cps! "lat-long" := by decide +kernel
example : QUICK_VAR_NAME.accepts (cps! "?finalist") = true := by decide +kernel
example : IPLSTART.accepts (cps! "[ id") = true := by decide +kernel
example : ANON.accepts (cps! "[ \n ]") = true := by decide +kernel
example : BASE.accepts (cps! "bAsE") = true ∧ PREFIX.accepts (cps! "Prefix") = true := by decide +kernel
example : DOUBLE.accepts (cps! "1.663E-4") = true ∧ DECIMAL.accepts (cps! "4.002602") = true := by
  decide +kernel
example : unescapeString (cps! "\\\"Bitten\\\" \\u0041") = cps! "\"Bitten\" A" := by decide +kernel
example : COMMENT.accepts (cps! "# xsd:integer") = true := by decide +kernel
example : LANGTAG.accepts (cps! "@ar-EG") = true := by decide +kernel

/-- Observation 2: the printed grammar has no signed numbers, so `-2` (used by the builtins
report's `math:absoluteValue` example) is not an INTEGER, while the linked ANTLR grammar
accepts it. -/
theorem integer_unsigned :
    INTEGER.accepts (cps! "-2") = false ∧ INTEGER_g4.accepts (cps! "-2") = true := by
  decide +kernel

/-- Observation 3: the displayed `[156s]` rejects `"<title>(.*?)</title>"`, a string in the
specification's own `log:content` example; the Turtle/ANTLR production accepts it. -/
theorem string_gt_as_printed :
    STRING_LITERAL_QUOTE_asPrinted.accepts (cps! "\"<title>(.*?)</title>\"") = false ∧
    STRING_LITERAL_QUOTE.accepts (cps! "\"<title>(.*?)</title>\"") = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
