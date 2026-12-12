/-!
# OBO Flat File Format 1.4: texts, characters and escapes (§2.1, §2.2)

Source: "OBO Flat File Format 1.4 Syntax and Semantics [WORKING DRAFT]", Editor's Draft May 2012
(`https://owlcollab.github.io/oboformat/doc/obo-syntax.html`, saved as
`semweb-audit-scratch/full/obo-format/src/obo-syntax.html`).  Secondary: "The OBO Flat File Format
Guide, version 1.4" (`GO.format.obo-1_4.html`), cited below as "the guide".

Modelling notes:
* Texts are lists of Unicode code points (`Text = List Nat`).  Constant texts are written
  `obo! "..."`, which expands at elaboration time into a list of numerals, so the kernel never
  decodes a `String` (§2.1 "Documents in the obo-format consist of sequences of Unicode
  characters").  UTF-8 decoding of octets is delegated (a document is given as code points).
* `Reading.printed` follows the grammar and tables exactly as printed; `Reading.repaired` applies
  the repairs listed in the Observations of the coverage file (`audit/semweb/coverage/obo-format.md`).
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

/-- A text: a list of Unicode code points. -/
abbrev Text := List Nat

open Lean in
/-- `obo! "text"` is the list of code points of the string literal, computed at elaboration. -/
macro "obo! " s:str : term => do
  let l := s.getString.toList.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$(l.toArray),*] : Text))

/-- Render a text as a Lean string (display only, for `#eval`). -/
def Text.toStr (t : Text) : String := String.ofList (t.map Char.ofNat)

/-- Two readings of the document: as printed, and with the repairs of the Observations. -/
inductive Reading
  | printed
  | repaired
  deriving DecidableEq, Repr

/-! ## Character classes -/

/-- §2.2.0 `Alpha-Char ::= a | ... | z | A | ... | Z`. -/
def isAlphaChar (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90)

/-- §2.2.0 `Digit ::= 0 | ... | 9`. -/
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- §2.2.1 `WhiteSpaceChar ::= ' ' | \t | U+0020 | U+0009`. -/
def isWhiteSpaceChar (c : Nat) : Bool := c == 32 || c == 9

/-- §2.2.1 `NewlineChar ::= \r | \n | U+000A | U+000C | U+000D` (U+000C is FORM FEED, see
Observation 3). -/
def isNewlineChar (c : Nat) : Bool := c == 13 || c == 10 || c == 12

/-- Backslash, double quote, colon, exclamation mark and other punctuation used below. -/
def cBackslash : Nat := 92
def cQuote : Nat := 34
def cColon : Nat := 58
def cBang : Nat := 33
def cComma : Nat := 44
def cLBrace : Nat := 123
def cRBrace : Nat := 125
def cLBrack : Nat := 91
def cRBrack : Nat := 93
def cEq : Nat := 61
def cSpace : Nat := 32
def cHash : Nat := 35
def cUnderscore : Nat := 95
def cLF : Nat := 10

/-! ## §2.2.2 OBOChar -/

/-- §2.2.2 `OBOChar ::= '\:' | '\"' | '\!' | '\' Alpha-Char | ( UniCodeChar - (NewLineChar | '\') )`:
an `OBOChar` is a plain character, or an escape (backslash followed by `:`, `"`, `!` or a
letter).  The escape keeps the escaped character. -/
inductive OC
  | plain (c : Nat)
  | esc (c : Nat)
  deriving DecidableEq, Repr

/-- Is `c` a character that may follow a backslash in an `OBOChar` (§2.2.2)? -/
def escapable (c : Nat) : Bool := c == cColon || c == cQuote || c == cBang || isAlphaChar c

/-- Read one `OBOChar` from the front of a text (§2.2.2). -/
def lexOC : Text → Option (OC × Text)
  | [] => none
  | c :: r =>
    if c == cBackslash then
      match r with
      | d :: r' => if escapable d then some (.esc d, r') else none
      | [] => none
    else if isNewlineChar c then none
    else some (.plain c, r)

/-- Read the longest sequence of `OBOChar`s (§2.4 `UnquotedString ::= { OBOChar }` read
maximally, i.e. up to the end of the line or the first character that is not an `OBOChar`). -/
def lexOCs : Text → List OC × Text
  | [] => ([], [])
  | c :: r =>
    if c == cBackslash then
      match r with
      | d :: r' =>
        if escapable d then let p := lexOCs r'; (.esc d :: p.1, p.2) else ([], c :: r)
      | [] => ([], [c])
    else if isNewlineChar c then ([], c :: r)
    else let p := lexOCs r; (.plain c :: p.1, p.2)

/-- The source characters of an `OBOChar`. -/
def OC.raw : OC → Text
  | .plain c => [c]
  | .esc c => [cBackslash, c]

/-- The source text of a list of `OBOChar`s. -/
def ocsRaw : List OC → Text
  | [] => []
  | o :: os => o.raw ++ ocsRaw os

/-- The meaning of an escape.  The specification does not give one beyond "This can be used to
encode newline characters and other special characters" (§2.2.2); the table of the guide
("Escape characters") gives `\n` newline, `\W` single space, `\t` tab, and the guide's second
policy ("any character following a backslash is an escaped character ... translate \a ... to
'a'") for the other letters.  (Observation 4.) -/
def OC.decode : OC → Nat
  | .plain c => c
  | .esc c => if c == 110 then cLF else if c == 116 then 9 else if c == 87 then cSpace else c

/-- Decode a list of `OBOChar`s to the code points it denotes. -/
def ocsDecode (l : List OC) : Text := l.map OC.decode

/-- Is the `OBOChar` the plain (unescaped) character `c`? -/
def OC.isPlain (c : Nat) : OC → Bool
  | .plain d => d == c
  | .esc _ => false

/-- §2.2.2 `NonWsChar ::= ( OBOChar - WhiteSpaceChar - NewlineChar )`. -/
def OC.isNonWs : OC → Bool
  | .plain d => !isWhiteSpaceChar d && !isNewlineChar d
  | .esc _ => true

/-- Lex a whole text into `OBOChar`s; `none` if some part is not an `OBOChar`. -/
def lexAll (t : Text) : Option (List OC) :=
  let p := lexOCs t
  if p.2.isEmpty then some p.1 else none

/-- Decode the raw source text of an identifier or value (escapes resolved; if the text is not
a sequence of `OBOChar`s it is returned unchanged). -/
def unescape (t : Text) : Text :=
  match lexAll t with
  | some l => ocsDecode l
  | none => t

/-! ## Text utilities -/

/-- Strip a prefix. -/
def dropPrefix? : Text → Text → Option Text
  | [], s => some s
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then dropPrefix? ps cs else none

/-- Is `p` a prefix of `s`? -/
def isPrefix (p s : Text) : Bool := (dropPrefix? p s).isSome

/-- Drop leading white space characters (§2.2.1). -/
def dropWs : Text → Text
  | [] => []
  | c :: r => if isWhiteSpaceChar c then dropWs r else c :: r

/-- Drop trailing white space characters. -/
def trimRight (t : Text) : Text := (dropWs t.reverse).reverse

/-- Does the text consist only of white space characters? -/
def allWs (t : Text) : Bool := t.all isWhiteSpaceChar

/-- Split at the first occurrence of `c`. -/
def splitAt1 (c : Nat) : Text → Option (Text × Text)
  | [] => none
  | d :: r => if d == c then some ([], r) else (splitAt1 c r).map fun p => (d :: p.1, p.2)

/-- Split a text into the segments between occurrences of the separator `c`. -/
def splitOn (c : Nat) : Text → List Text
  | [] => [[]]
  | d :: r =>
    if d == c then [] :: splitOn c r
    else match splitOn c r with
      | [] => [[d]]
      | s :: ss => (d :: s) :: ss

/-- Join texts with a separator. -/
def joinWith (sep : Text) : List Text → Text
  | [] => []
  | [t] => t
  | t :: ts => t ++ sep ++ joinWith sep ts

/-- Decimal numeral of a non-empty digit string. -/
def natOfDigits? (t : Text) : Option Nat :=
  if t.isEmpty || !t.all isDigit then none
  else some (t.foldl (fun n d => 10 * n + (d - 48)) 0)

/-- Decimal digits of a number (fuel: the number itself bounds the number of digits). -/
def natDigitsAux : Nat → Nat → Text → Text
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := (48 + n % 10) :: acc
    if n < 10 then acc' else natDigitsAux fuel (n / 10) acc'

/-- Decimal numeral of a number. -/
def natText (n : Nat) : Text := natDigitsAux (n + 1) n []

/-- ASCII lower case. -/
def lowerC (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- Lexicographic order on texts (code point order). -/
def textLt : Text → Text → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else textLt as bs

/-- Insertion of `x` into a list sorted by `lt`. -/
def insertBy {α} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt y x then y :: insertBy lt x ys else x :: y :: ys

/-- Stable insertion sort. -/
def sortBy {α} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

/-- Remove duplicates, keeping first occurrences. -/
def dedup {α} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (dedup xs).filter (fun y => y ≠ x)

/-- Look up a key in an association list. -/
def lookup {β} (k : Text) : List (Text × β) → Option β
  | [] => none
  | (k', v) :: r => if k == k' then some v else lookup k r

/-- Sanity checks for the utilities. -/
example : natText 2012 = obo! "2012" ∧ natOfDigits? (obo! "0042") = some 42 ∧
    splitOn 10 (obo! "a\nb\n") = [obo! "a", obo! "b", []] ∧
    unescape (obo! "a\\nb\\:c\\W") = obo! "a\nb:c " := by decide

end Owl2Verify.SemWeb.Full.OboFormat
