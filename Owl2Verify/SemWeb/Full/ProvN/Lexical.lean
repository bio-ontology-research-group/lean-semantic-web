/-!
  Owl2Verify.SemWeb.Full.ProvN.Lexical

  PROV-N: The Provenance Notation, W3C Recommendation 30 April 2013
  (https://www.w3.org/TR/2013/REC-prov-n-20130430/), the terminal symbols ("productions for
  terminals") of the grammar, as executable recognisers over lists of characters.

  * PROV-N [52]-[58], [60]-[62] are normative (boxed productions of §3.7).
  * PROV-N leaves DATETIME, IRI_REF, LANGTAG, STRING_LITERAL2, STRING_LITERAL_LONG2, ECHAR,
    PN_PREFIX, PN_CHARS_BASE, PN_CHARS_U, PN_CHARS undefined in its normative text.  It says
    "the PROV-N grammar reuses production and terminal names of the SPARQL grammar" (§2.2), so the
    SPARQL 1.0 (2008) productions [70], [76], [88], [90], [91], [93], [95], [96], [98], [99] are
    used, and DATETIME / TIMEZONEOFFSET are taken from PROV-N's informative grammar file
    (`grammar.txt`, productions [63], [64]).  See the coverage file.
  * The character classes PN_CHARS_BASE ... PN_PREFIX are copied (re-typed, not imported) from
    `Owl2Verify/SemWeb/Full/Prov/DmExtra.lean`, as the brief allows.

  Core Lean 4 only.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-! ## Character classes -/

/-- `c` lies in the code point range `[lo-hi]`. -/
def inRange (lo hi : Nat) (c : Char) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- PROV-N [62] DIGIT ::= [0-9] -/
def isDigit (c : Char) : Bool := inRange 0x30 0x39 c

/-- `[a-zA-Z]` (used by SPARQL [76] LANGTAG). -/
def isAlpha (c : Char) : Bool := inRange 0x41 0x5A c || inRange 0x61 0x7A c

/-- SPARQL [95] PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF] -/
def pnCharsBase (c : Char) : Bool :=
  isAlpha c || inRange 0xC0 0xD6 c || inRange 0xD8 0xF6 c ||
  inRange 0xF8 0x2FF c || inRange 0x370 0x37D c || inRange 0x37F 0x1FFF c ||
  inRange 0x200C 0x200D c || inRange 0x2070 0x218F c || inRange 0x2C00 0x2FEF c ||
  inRange 0x3001 0xD7FF c || inRange 0xF900 0xFDCF c || inRange 0xFDF0 0xFFFD c ||
  inRange 0x10000 0xEFFFF c

/-- SPARQL [96] PN_CHARS_U ::= PN_CHARS_BASE | '_' -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'

/-- SPARQL [98] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] |
[#x203F-#x2040] -/
def pnChars (c : Char) : Bool :=
  pnCharsU c || c == '-' || isDigit c || c.toNat == 0xB7 || inRange 0x300 0x36F c ||
  inRange 0x203F 0x2040 c

/-- PROV-N [57] HEX ::= [0-9] | [A-F] | [a-f] -/
def isHex (c : Char) : Bool := isDigit c || inRange 0x41 0x46 c || inRange 0x61 0x66 c

/-- SPARQL [93] WS ::= #x20 | #x9 | #xD | #xA -/
def isWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-! ## PN_PREFIX (SPARQL [99]) -/

/-- Tail of SPARQL [99]: `((PN_CHARS|'.')* PN_CHARS)?` -/
def pnPrefixTail : List Char → Bool
  | [] => true
  | [c] => pnChars c
  | c :: rest => (pnChars c || c == '.') && pnPrefixTail rest

/-- SPARQL [99] PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)? -/
def isPNPrefix : List Char → Bool
  | [] => false
  | c :: rest => pnCharsBase c && pnPrefixTail rest

/-! ## PN_LOCAL and QUALIFIED_NAME (PROV-N [52]-[56]) -/

/-- PROV-N [55] PN_CHARS_ESC ::= "\" ( "=" | "'" | "(" | ")" | "," | "-" | ":" | ";" | "[" |
"]" | "." ): the characters allowed after the backslash. -/
def escChars : List Char := ['=', '\'', '(', ')', ',', '-', ':', ';', '[', ']', '.']

/-- The ten single characters of PROV-N [54] PN_CHARS_OTHERS. -/
def othersChars : List Char := ['/', '@', '~', '&', '+', '*', '?', '#', '$', '!']

/-- A lexical unit of a local name: a character, a PROV-N [56] PERCENT `"%" HEX HEX`, or a
PROV-N [55] PN_CHARS_ESC `"\" c`. -/
inductive LUnit where
  | ch (c : Char)
  | pct (h1 h2 : Char)
  | esc (c : Char)
deriving DecidableEq, Repr

/-- Split a candidate name into units.  `%` and `\` belong to no other class, so the split is
unique; `none` when a `%` is not followed by two HEX or a `\` by an escapable character. -/
def units : List Char → Option (List LUnit)
  | [] => some []
  | '%' :: h1 :: h2 :: rest =>
      if isHex h1 && isHex h2 then (units rest).map (LUnit.pct h1 h2 :: ·) else none
  | '%' :: _ => none
  | '\\' :: c :: rest => if escChars.contains c then (units rest).map (LUnit.esc c :: ·) else none
  | '\\' :: [] => none
  | c :: rest => (units rest).map (LUnit.ch c :: ·)

/-- PROV-N [54] PN_CHARS_OTHERS ::= "/" | "@" | "~" | "&" | "+" | "*" | "?" | "#" | "$" | "!"
| PERCENT | PN_CHARS_ESC -/
def LUnit.isOthers : LUnit → Bool
  | .ch c => othersChars.contains c
  | .pct _ _ => true
  | .esc _ => true

/-- Inner unit of PN_LOCAL: `PN_CHARS | "." | PN_CHARS_OTHERS`. -/
def LUnit.isMiddle (u : LUnit) : Bool :=
  u.isOthers || match u with | .ch c => pnChars c || c == '.' | _ => false

/-- Last unit of PN_LOCAL: `PN_CHARS | PN_CHARS_OTHERS`. -/
def LUnit.isLast (u : LUnit) : Bool :=
  u.isOthers || match u with | .ch c => pnChars c | _ => false

/-- First unit of PN_LOCAL: `PN_CHARS_U | [0-9] | PN_CHARS_OTHERS`. -/
def LUnit.isFirst (u : LUnit) : Bool :=
  u.isOthers || match u with | .ch c => pnCharsU c || isDigit c | _ => false

/-- Tail of PROV-N [53]: `( ( PN_CHARS | "." | PN_CHARS_OTHERS )* ( PN_CHARS | PN_CHARS_OTHERS ) )?` -/
def localTail : List LUnit → Bool
  | [] => true
  | [u] => u.isLast
  | u :: rest => u.isMiddle && localTail rest

/-- PROV-N [53] PN_LOCAL ::= ( PN_CHARS_U | [0-9] | PN_CHARS_OTHERS ) ( ( PN_CHARS | "." |
PN_CHARS_OTHERS )* ( PN_CHARS | PN_CHARS_OTHERS ) )?  (on units) -/
def isPNLocalUnits : List LUnit → Bool
  | [] => false
  | u :: rest => u.isFirst && localTail rest

/-- PN_LOCAL on characters. -/
def isPNLocal (s : List Char) : Bool :=
  match units s with
  | some us => isPNLocalUnits us
  | none => false

/-- A PROV-N qualified name as written: an optional prefix and the local part *as written*
(escapes not yet removed).  §3.7.1 "It consists of a namespace, denoted by an optional prefix,
and a local name." -/
structure QName where
  pfx : Option String
  localPart : String
deriving DecidableEq, Repr

/-- Split a character list at the first unescaped `:`.  (A PN_PREFIX contains no `:` at all,
and a PN_LOCAL contains none unescaped, so a QUALIFIED_NAME is split here if at all.) -/
def splitColon : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: rest => some ([], rest)
  | '\\' :: c :: rest => (splitColon rest).map (fun (a, b) => ('\\' :: c :: a, b))
  | c :: rest => (splitColon rest).map (fun (a, b) => (c :: a, b))

/-- PROV-N [52] QUALIFIED_NAME ::= ( PN_PREFIX ":" )? PN_LOCAL | PN_PREFIX ":"
Returns the parsed qualified name, or `none` if the string does not match. -/
def readQName (s : List Char) : Option QName :=
  match splitColon s with
  | none => if isPNLocal s then some ⟨none, String.ofList s⟩ else none
  | some (p, l) =>
      if isPNPrefix p && (l.isEmpty || isPNLocal l) then
        some ⟨some (String.ofList p), String.ofList l⟩
      else none

/-- Recogniser for PROV-N [52] QUALIFIED_NAME. -/
def isQualifiedName (s : String) : Bool := (readQName s.toList).isSome

/-- §3.7.1 "A PROV-N qualified name QUALIFIED_NAME can be mapped to a valid IRI by concatenating
the namespace denoted [by] its PN_PREFIX to the local name PN_LOCAL, whose \-escaped characters
have been unescaped by dropping the character '\' (backslash)."  Only the backslash of a
PN_CHARS_ESC is dropped (a `\` only occurs in that position). -/
def unescapeLocal : List Char → List Char
  | [] => []
  | '\\' :: c :: rest => c :: unescapeLocal rest
  | c :: rest => c :: unescapeLocal rest

/-! ## IRI_REF (SPARQL [70]) -/

/-- SPARQL [70] IRI_REF ::= '<' ([^<>"{}|^`\]-[#x00-#x20])* '>' : the characters allowed
inside the angle brackets. -/
def iriRefChar (c : Char) : Bool :=
  !(['<', '>', '"', '{', '}', '|', '^', '`', '\\'].contains c) && c.toNat > 0x20

/-! ## LANGTAG (SPARQL [76]) -/

/-- States of the LANGTAG automaton: inside the primary `[a-zA-Z]+` run, just after a `-`,
inside a `[a-zA-Z0-9]+` subtag. -/
inductive LTState where
  | primary | dash | sub
deriving DecidableEq, Repr

/-- The LANGTAG automaton, after at least one primary letter has been read. -/
def langTagAuto : LTState → List Char → Bool
  | .dash, [] => false
  | _, [] => true
  | .primary, '-' :: rest => langTagAuto .dash rest
  | .primary, c :: rest => isAlpha c && langTagAuto .primary rest
  | .dash, c :: rest => (isAlpha c || isDigit c) && langTagAuto .sub rest
  | .sub, '-' :: rest => langTagAuto .dash rest
  | .sub, c :: rest => (isAlpha c || isDigit c) && langTagAuto .sub rest

/-- SPARQL [76] LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*  (whole-string recogniser,
the argument being the text after `@`). -/
def isLangTagBody : List Char → Bool
  | [] => false
  | c :: rest => isAlpha c && langTagAuto .primary rest

/-- Character that may occur in a LANGTAG body (used to delimit it). -/
def langTagChar (c : Char) : Bool := isAlpha c || isDigit c || c == '-'

/-! ## String literals (SPARQL [88], [90], [91]) -/

/-- SPARQL [91] ECHAR ::= '\' [tbnrf\"'] , with the code point it stands for (SPARQL §A.7). -/
def echarValue : Char → Option Char
  | 't' => some '\t'
  | 'b' => some (Char.ofNat 8)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 'f' => some (Char.ofNat 12)
  | '\\' => some '\\'
  | '"' => some '"'
  | '\'' => some '\''
  | _ => none

/-- SPARQL [88] STRING_LITERAL2 ::= '"' ( ([^#x22#x5C#xA#xD]) | ECHAR )* '"' , scanning after
the opening quote: returns the string value (escapes decoded) and the remaining input. -/
def scanString2 : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest =>
      match echarValue c with
      | some v => (scanString2 rest).map (fun (a, b) => (v :: a, b))
      | none => none
  | '\\' :: [] => none
  | '\n' :: _ => none
  | '\r' :: _ => none
  | c :: rest => (scanString2 rest).map (fun (a, b) => (c :: a, b))

/-- SPARQL [90] STRING_LITERAL_LONG2 ::= '"""' ( ( '"' | '""' )? ( [^"\] | ECHAR ) )* '"""' ,
scanning after the opening `"""`.  The closing delimiter is the first `"""` that is not
followed by a further `"` (a run of four or five quotes ends with one or two quotes of
content). -/
def scanStringLong2 : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: '"' :: '"' :: '"' :: rest =>
      (scanStringLong2 ('"' :: '"' :: '"' :: rest)).map (fun (a, b) => ('"' :: a, b))
  | '"' :: '"' :: '"' :: rest => some ([], rest)
  | '\\' :: c :: rest =>
      match echarValue c with
      | some v => (scanStringLong2 rest).map (fun (a, b) => (v :: a, b))
      | none => none
  | '\\' :: [] => none
  | c :: rest => (scanStringLong2 rest).map (fun (a, b) => (c :: a, b))

/-! ## DATETIME (PROV-N informative grammar file [63], [64]) -/

/-- Read exactly `n` digits. -/
def digitsN : Nat → List Char → Option (List Char × List Char)
  | 0, s => some ([], s)
  | n + 1, c :: rest => if isDigit c then (digitsN n rest).map (fun (a, b) => (c :: a, b)) else none
  | _ + 1, [] => none

/-- Expect one character. -/
def expectChar (c : Char) : List Char → Option (List Char)
  | d :: rest => if c == d then some rest else none
  | [] => none

/-- Optional run of at most `n` digits (greedy). -/
def digitsUpTo : Nat → List Char → List Char × List Char
  | 0, s => ([], s)
  | n + 1, c :: rest =>
      if isDigit c then let (a, b) := digitsUpTo n rest; (c :: a, b) else ([], c :: rest)
  | _ + 1, [] => ([], [])

/-- [64] TIMEZONEOFFSET ::= ( "+" | "-" ) DIGIT DIGIT ":" DIGIT DIGIT , and the `"Z"` option of
[63]. -/
def scanTimezone : List Char → Option (List Char × List Char)
  | 'Z' :: rest => some (['Z'], rest)
  | s :: rest =>
      if s == '+' || s == '-' then
        match digitsN 2 rest with
        | some (h, r1) =>
          match expectChar ':' r1 with
          | some r2 => (digitsN 2 r2).map (fun (m, r3) => (s :: h ++ ':' :: m, r3))
          | none => none
        | none => none
      else none
  | [] => none

/-- [63] DATETIME ::= DIGIT DIGIT DIGIT DIGIT "-" DIGIT DIGIT "-" DIGIT DIGIT "T" DIGIT DIGIT ":"
DIGIT DIGIT ":" DIGIT DIGIT ( "." DIGIT (( DIGIT (DIGIT)? )? ))? (( "Z" | TIMEZONEOFFSET ))?
Returns the lexical form and the rest. -/
def scanDateTime (s : List Char) : Option (List Char × List Char) := do
  let (y, r) ← digitsN 4 s
  let r ← expectChar '-' r
  let (mo, r) ← digitsN 2 r
  let r ← expectChar '-' r
  let (d, r) ← digitsN 2 r
  let r ← expectChar 'T' r
  let (h, r) ← digitsN 2 r
  let r ← expectChar ':' r
  let (mi, r) ← digitsN 2 r
  let r ← expectChar ':' r
  let (se, r) ← digitsN 2 r
  let base := y ++ '-' :: mo ++ '-' :: d ++ 'T' :: h ++ ':' :: mi ++ ':' :: se
  let (frac, r) : List Char × List Char :=
    match r with
    | '.' :: c :: rest =>
        if isDigit c then let (more, r') := digitsUpTo 2 rest; ('.' :: c :: more, r')
        else ([], r)
    | _ => ([], r)
  let (tz, r) : List Char × List Char :=
    match scanTimezone r with
    | some p => p
    | none => ([], r)
  pure (base ++ frac ++ tz, r)

/-- Whole-string recogniser for DATETIME. -/
def isDateTime (s : String) : Bool :=
  match scanDateTime s.toList with
  | some (_, []) => true
  | _ => false

/-! ## INT_LITERAL (PROV-N [60]) -/

/-- Greedy run of digits. -/
def scanDigits : List Char → List Char × List Char
  | c :: rest => if isDigit c then let (a, b) := scanDigits rest; (c :: a, b) else ([], c :: rest)
  | [] => ([], [])

/-- PROV-N [60] INT_LITERAL ::= ("-")? (DIGIT)+ -/
def scanInt (s : List Char) : Option (List Char × List Char) :=
  match s with
  | '-' :: rest =>
      let (ds, r) := scanDigits rest
      if ds.isEmpty then none else some ('-' :: ds, r)
  | _ =>
      let (ds, r) := scanDigits s
      if ds.isEmpty then none else some (ds, r)

/-! ## White space and comments (§2.6) -/

/-- Scanner modes for white space: between tokens, inside a `//` comment, inside `/* */`. -/
inductive WSMode where
  | normal | line | block
deriving DecidableEq, Repr

/-- §2.6: "'//' outside an IRI_REF or STRING_LITERAL; such comments continue to the end of line
(marked by characters U+000D or U+000A) or end of file", "'/*' ... '*/'", "Comments are
treated as white space."  Skips WS and comments; `none` for an unterminated `/*` comment. -/
def skipWSMode : WSMode → List Char → Option (List Char)
  | .normal, '/' :: '/' :: rest => skipWSMode .line rest
  | .normal, '/' :: '*' :: rest => skipWSMode .block rest
  | .normal, c :: rest => if isWS c then skipWSMode .normal rest else some (c :: rest)
  | .normal, [] => some []
  | .line, '\n' :: rest => skipWSMode .normal rest
  | .line, '\r' :: rest => skipWSMode .normal rest
  | .line, _ :: rest => skipWSMode .line rest
  | .line, [] => some []
  | .block, '*' :: '/' :: rest => skipWSMode .normal rest
  | .block, _ :: rest => skipWSMode .block rest
  | .block, [] => none

/-- Skip white space and comments between tokens. -/
def skipWS (s : List Char) : Option (List Char) := skipWSMode .normal s

/-! ## Unicode escapes (§6 Media Type, "Encoding considerations") -/

/-- Value of a hexadecimal digit. -/
def hexVal (c : Char) : Nat :=
  if isDigit c then c.toNat - 0x30
  else if inRange 0x41 0x46 c then c.toNat - 0x41 + 10
  else c.toNat - 0x61 + 10

/-- Value of a list of hexadecimal digits. -/
def hexValue (cs : List Char) : Nat := cs.foldl (fun n c => 16 * n + hexVal c) 0

/-- §6 "Unicode code points may also be expressed using an \uXXXX (U+0 to U+FFFF) or
\UXXXXXXXX syntax (for U+10000 onwards) where X is a hexadecimal digit [0-9A-F]".  The document
does not say at which stage they are decoded; as in SPARQL §A.6 (which PROV-N follows for its
terminals) they are decoded before parsing.  `none` if a decoded value is not a Unicode scalar
value. -/
def decodeUEscapes : List Char → Option (List Char)
  | [] => some []
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
      if [a, b, c, d].all isHex then
        let n := hexValue [a, b, c, d]
        if n.isValidChar then (decodeUEscapes rest).map (Char.ofNat n :: ·) else none
      else (decodeUEscapes (b :: c :: d :: rest)).map (fun r => '\\' :: 'u' :: a :: r)
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      if [a, b, c, d, e, f, g, h].all isHex then
        let n := hexValue [a, b, c, d, e, f, g, h]
        if n.isValidChar then (decodeUEscapes rest).map (Char.ofNat n :: ·) else none
      else (decodeUEscapes (b :: c :: d :: e :: f :: g :: h :: rest)).map
        (fun r => '\\' :: 'U' :: a :: r)
  | c :: rest => (decodeUEscapes rest).map (c :: ·)

/-! ## Checks on the terminals -/

/-- PROV-N Example 35/36 qualified names, and the §3.7.1 escape examples (Example 37). -/
theorem qnames_accepted :
    ["bbc:", "bbc:news/", "bbc:news/world-asia-17507976", "bbcNews:", "ex:a", "ex:a/", "ex:a/b",
     "b", "ex:1234", "4567", "c/", "ex:/", "ex:foo?a\\=1", "ex:\\-", "ex:?fred\\=fish%20soup",
     "\\-", "tr:WD-prov-dm-20111215", "ar3:0111", "prov:QUALIFIED_NAME"].all isQualifiedName
      = true := by decide

/-- §3.7.1: the delimiters `=`, `'`, `(`, `)`, `,`, `:`, `;`, `"`, `[`, `]` "are not allowed in
local parts" unescaped; a local part neither starts nor ends with `.`; `%` needs two HEX. -/
theorem qnames_rejected :
    ["ex:a=b", "ex:a(b", "ex:a,b", "ex:a;b", "ex:a\"b", "ex:a[b", "ex:a'b", "ex:a:b",
     "ex:.a", "ex:a.", "ex:a%2", "ex:a%zz", "ex:a\\b", "1ex:a", "", ":a"].all
      (fun s => !isQualifiedName s) = true := by decide

/-- Example 37 unescaping: `foo?a\=1` gives `foo?a=1`, `\-` gives `-`. -/
theorem unescape_example37 :
    String.ofList (unescapeLocal "foo?a\\=1".toList) = "foo?a=1" ∧
    String.ofList (unescapeLocal "\\-".toList) = "-" ∧
    String.ofList (unescapeLocal "?fred\\=fish%20soup".toList) = "?fred=fish%20soup" := by
  decide

/-- The time values used in the PROV-N examples are DATETIME; a date alone or a qualified name
is not. -/
theorem datetime_checks :
    isDateTime "2011-11-16T16:00:00" = true ∧ isDateTime "2011-11-16T16:00:01" = true ∧
    isDateTime "2012-05-24T10:00:01" = true ∧ isDateTime "2011-11-16T16:00:00.123Z" = true ∧
    isDateTime "2011-11-16T16:00:00+01:00" = true ∧ isDateTime "2011-11-16" = false ∧
    isDateTime "tr:WD-prov-dm-20111215" = false := by decide

/-- The number a list of decimal digits denotes. -/
def digitsToNat (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0

/-- Gregorian leap year (XML Schema 1.1 part 2, dateTime). -/
def isLeapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Number of days of month `m` of year `y`. -/
def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- §3.7.3.2 "Time instants are defined according to xsd:dateTime [XMLSCHEMA11-2]": a DATETIME
([63]) that is also a valid `xsd:dateTime` value: month 01-12, day within the month (leap years),
hour 00-23 with minute and second 00-59, or `24:00:00`, and a time-zone offset up to `14:00`. -/
def isXsdDateTime (s : String) : Bool :=
  isDateTime s &&
  match s.toList with
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: 'T' :: h1 :: h2 :: ':'
      :: n1 :: n2 :: ':' :: s1 :: s2 :: rest =>
    let y := digitsToNat [y1, y2, y3, y4]
    let mo := digitsToNat [m1, m2]
    let d := digitsToNat [d1, d2]
    let h := digitsToNat [h1, h2]
    let mi := digitsToNat [n1, n2]
    let se := digitsToNat [s1, s2]
    let fracRest := match rest with
      | '.' :: r => r.dropWhile isDigit
      | r => r
    let fracZero := match rest with
      | '.' :: r => (r.takeWhile isDigit).all (· == '0')
      | _ => true
    let tzOk := match fracRest with
      | [] => true
      | ['Z'] => true
      | [_, t1, t2, ':', t3, t4] =>
          let th := digitsToNat [t1, t2]
          let tm := digitsToNat [t3, t4]
          tm < 60 && (th < 14 || (th == 14 && tm == 0))
      | _ => false
    (1 ≤ mo && mo ≤ 12) && (1 ≤ d && d ≤ daysInMonth y mo) &&
      ((h < 24 && mi < 60 && se < 60) || (h == 24 && mi == 0 && se == 0 && fracZero)) && tzOk
  | _ => false

/-- §3.7.3.2 / Example 41: calendar-valid instants are accepted; month 13, 30 February, 29 February
of a non-leap year, hour 25, `24:30:00` and a 15-hour offset are DATETIMEs by the grammar but not
`xsd:dateTime` values. -/
theorem xsd_datetime_checks :
    isXsdDateTime "2011-11-16T16:00:00" = true ∧ isXsdDateTime "2012-02-29T24:00:00" = true ∧
    isXsdDateTime "2011-11-16T16:00:00.5+14:00" = true ∧
    isDateTime "2011-13-16T16:00:00" = true ∧ isXsdDateTime "2011-13-16T16:00:00" = false ∧
    isXsdDateTime "2011-02-30T16:00:00" = false ∧ isXsdDateTime "2011-02-29T16:00:00" = false ∧
    isXsdDateTime "2011-11-16T25:00:00" = false ∧ isXsdDateTime "2011-11-16T24:30:00" = false ∧
    isXsdDateTime "2011-11-16T16:00:00+15:00" = false := by decide

/-- SPARQL [76] LANGTAG examples (`"bonjour"@fr`, Example 39). -/
theorem langtag_checks :
    isLangTagBody "fr".toList = true ∧ isLangTagBody "en-GB".toList = true ∧
    isLangTagBody "x-1a-b2".toList = true ∧ isLangTagBody "".toList = false ∧
    isLangTagBody "1a".toList = false ∧ isLangTagBody "en-".toList = false := by decide

/-- String literal scanning: escapes are decoded; a newline ends nothing in a short string. -/
theorem string_checks :
    scanString2 "abc\" rest".toList = some ("abc".toList, " rest".toList) ∧
    scanString2 "a\\\"b\"".toList = some ("a\"b".toList, []) ∧
    scanString2 "a\nb\"".toList = none ∧
    scanStringLong2 "a\n\"b\"\"\"".toList = some ("a\n\"b".toList, []) := by decide

/-- Comments are white space (§2.6). -/
theorem comment_checks :
    skipWS "  // c\n /* x */ e".toList = some ['e'] ∧ skipWS "/* open".toList = none := by
  decide

/-- §6 code point escapes. -/
theorem uescape_check :
    decodeUEscapes "a\\u0041b\\U0001F600".toList = some ['a', 'A', 'b', Char.ofNat 0x1F600] := by
  decide

end Owl2Verify.SemWeb.Full.ProvN
