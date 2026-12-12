import Owl2Verify.SemWeb.Full.LdPatch.Syntax

/-!
# LD Patch: terminal productions of Section 6

Every terminal production of the LD Patch grammar (Section 6), written on code points:
character classes as Boolean tests, and each terminal as a function `Text → Option (v × Text)`
that reads the longest match at the start of the text and returns its value (escapes decoded)
and the rest. Productions borrowed from SPARQL 1.1 Query carry their `s` label, those from
Turtle their `t` label, as in the document.

The trailing-dot restriction of `PN_PREFIX`, `PN_LOCAL` and `BLANK_NODE_LABEL` ("( ... | '.')*
PN_CHARS") is implemented by reading the longest run and giving back trailing dots.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- Code point of a character literal. -/
abbrev cp (c : Char) : Nat := c.toNat

def inR (a b n : Nat) : Bool := a ≤ n && n ≤ b

/-- [163s] `PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF]` -/
def isPnCharsBase (n : Nat) : Bool :=
  inR 0x41 0x5A n || inR 0x61 0x7A n || inR 0xC0 0xD6 n || inR 0xD8 0xF6 n ||
  inR 0xF8 0x2FF n || inR 0x370 0x37D n || inR 0x37F 0x1FFF n || inR 0x200C 0x200D n ||
  inR 0x2070 0x218F n || inR 0x2C00 0x2FEF n || inR 0x3001 0xD7FF n || inR 0xF900 0xFDCF n ||
  inR 0xFDF0 0xFFFD n || inR 0x10000 0xEFFFF n

/-- `[0-9]` -/
def isDigit (n : Nat) : Bool := inR 0x30 0x39 n

/-- [164s] `PN_CHARS_U ::= PN_CHARS_BASE | '_'` -/
def isPnCharsU (n : Nat) : Bool := isPnCharsBase n || n == cp '_'

/-- [166s] `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]` -/
def isPnChars (n : Nat) : Bool :=
  isPnCharsU n || n == cp '-' || isDigit n || n == 0xB7 || inR 0x300 0x36F n || inR 0x203F 0x2040 n

/-- The repeated part of [166s] `VARNAME`: `PN_CHARS_U | [0-9] | #x00B7 | [#x0300-#x036F] |
[#x203F-#x2040]` (note: no `-`). -/
def isVarNameChar (n : Nat) : Bool :=
  isPnCharsU n || isDigit n || n == 0xB7 || inR 0x300 0x36F n || inR 0x203F 0x2040 n

/-- [171s] `HEX ::= [0-9] | [A-F] | [a-f]` -/
def isHex (n : Nat) : Bool := isDigit n || inR 0x41 0x46 n || inR 0x61 0x66 n

def hexVal (n : Nat) : Nat :=
  if isDigit n then n - 0x30 else if inR 0x41 0x46 n then n - 0x41 + 10 else n - 0x61 + 10

/-- [161s] `WS ::= #x20 | #x9 | #xD | #xA` -/
def isWS (n : Nat) : Bool := n == 0x20 || n == 0x9 || n == 0xD || n == 0xA

/-- Skip `WS*` (the only white space the grammar defines; no comments, see Observations). -/
def skipWS : Text → Text
  | c :: cs => if isWS c then skipWS cs else c :: cs
  | [] => []

/-- Digits `[0-9]*` at the start: the digits and the rest. -/
def spanDigits : Text → Text × Text
  | c :: cs => if isDigit c then let (d, r) := spanDigits cs; (c :: d, r) else ([], c :: cs)
  | [] => ([], [])

/-- A literal prefix. -/
def lexKw (k : Text) (cs : Text) : Option Text :=
  if k.isPrefixOf cs then some (cs.drop k.length) else none

/-! ## Escapes -/

/-- Value of a list of hex digits. -/
def hexNum (ds : Text) : Nat := ds.foldl (fun a d => 16 * a + hexVal d) 0

/-- [26] `UCHAR ::= '\u' HEX HEX HEX HEX | '\U' HEX HEX HEX HEX HEX HEX HEX HEX`: the code point
and the rest. -/
def lexUCHAR : Text → Option (Nat × Text)
  | 0x5C :: 0x75 :: cs =>
      let h := cs.take 4
      if h.length = 4 && h.all isHex then some (hexNum h, cs.drop 4) else none
  | 0x5C :: 0x55 :: cs =>
      let h := cs.take 8
      if h.length = 8 && h.all isHex then some (hexNum h, cs.drop 8) else none
  | _ => none

/-- [159s] `ECHAR ::= '\' [tbnrf"'\]`: the escaped code point and the rest. -/
def lexECHAR : Text → Option (Nat × Text)
  | 0x5C :: c :: cs =>
      if c == cp 't' then some (0x9, cs) else if c == cp 'b' then some (0x8, cs)
      else if c == cp 'n' then some (0xA, cs) else if c == cp 'r' then some (0xD, cs)
      else if c == cp 'f' then some (0xC, cs) else if c == cp '"' then some (0x22, cs)
      else if c == cp '\'' then some (0x27, cs) else if c == 0x5C then some (0x5C, cs)
      else none
  | _ => none

/-- [172s] `PN_LOCAL_ESC ::= '\' ('_' | '~' | '.' | '-' | '!' | '$' | '&' | "'" | '(' | ')' |
'*' | '+' | ',' | ';' | '=' | '/' | '?' | '#' | '@' | '%')`; the escaped character stands for
itself (Turtle 6.3: "the escaped character"). -/
def pnLocalEscChars : Text := txt "_~.-!$&'()*+,;=/?#@%"

/-! ## IRIREF -/

/-- Characters excluded from [18] `IRIREF`: `[^#x00-#x20<>"{}|^`\]`. -/
def isIriExcluded (n : Nat) : Bool := n ≤ 0x20 || (txt "<>\"{}|^`\\").contains n

/-- Body of an IRIREF after `<`, up to and including `>`: decoded text and rest. -/
def lexIriBody : Nat → Text → Option (Text × Text)
  | 0, _ => none
  | _ + 1, 0x3E :: cs => some ([], cs)
  | f + 1, c :: cs =>
      if c == 0x5C then
        match lexUCHAR (c :: cs) with
        | some (u, r) => (lexIriBody f r).map fun (b, r') => (u :: b, r')
        | none => none
      else if isIriExcluded c then none
      else (lexIriBody f cs).map fun (b, r') => (c :: b, r')
  | _ + 1, [] => none

/-- [18] `IRIREF ::= '<' ([^#x00-#x20<>"{}|^`\] | UCHAR)* '>'`: the (unresolved) IRI
reference, UCHAR escapes decoded. -/
def lexIRIREF : Text → Option (Text × Text)
  | 0x3C :: cs => lexIriBody (cs.length + 1) cs
  | _ => none

/-! ## Names with the trailing-dot rule -/

/-- One unit read by a name scanner: raw length, decoded code points, whether it is a `.`. -/
structure Item where
  len : Nat
  dec : Text
  dot : Bool

/-- Read units while `f` accepts. -/
def scanItems (f : Text → Option Item) : Nat → Text → List Item
  | 0, _ => []
  | n + 1, cs => match f cs with
    | some it => it :: scanItems f n (cs.drop it.len)
    | none => []

/-- Give back trailing dots: `( X | '.')* X` read greedily. -/
def trimDots (its : List Item) : List Item := (its.reverse.dropWhile (·.dot)).reverse

def single (p : Nat → Bool) : Text → Option Item
  | c :: _ => if p c then some ⟨1, [c], c == cp '.'⟩ else none
  | [] => none

/-- `first ((more | '.')* more)?` with single-character units: the name and the rest. -/
def lexDotted (first more : Nat → Bool) : Text → Option (Text × Text)
  | c :: cs =>
      if first c then
        let its := trimDots (scanItems (single (fun n => more n || n == cp '.')) (cs.length) cs)
        let n := its.foldl (fun a i => a + i.len) 0
        some (c :: cs.take n, cs.drop n)
      else none
  | [] => none

/-- [167s] `PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS | '.')* PN_CHARS)?` -/
def lexPN_PREFIX : Text → Option (Text × Text) := lexDotted isPnCharsBase isPnChars

/-- [139s] `PNAME_NS ::= PN_PREFIX? ':'`: the prefix (possibly empty) and the rest. -/
def lexPNAME_NS (cs : Text) : Option (Text × Text) :=
  match lexPN_PREFIX cs with
  | some (p, 0x3A :: r) => some (p, r)
  | some _ => none
  | none => match cs with
    | 0x3A :: r => some ([], r)
    | _ => none

/-- [169s] `PLX ::= PERCENT | PN_LOCAL_ESC`, [170s] `PERCENT ::= '%' HEX HEX` (kept as
written), [172s] `PN_LOCAL_ESC` (the backslash dropped). -/
def lexPLX : Text → Option Item
  | 0x25 :: a :: b :: _ => if isHex a && isHex b then some ⟨3, [0x25, a, b], false⟩ else none
  | 0x5C :: c :: _ => if pnLocalEscChars.contains c then some ⟨2, [c], false⟩ else none
  | _ => none

/-- A unit of the repeated part of `PN_LOCAL`: `PN_CHARS | '.' | ':' | PLX`. -/
def localItem (cs : Text) : Option Item :=
  match cs with
  | c :: _ => if isPnChars c || c == cp '.' || c == cp ':' then some ⟨1, [c], c == cp '.'⟩
              else lexPLX cs
  | [] => none

/-- The first unit of `PN_LOCAL`: `PN_CHARS_U | ':' | [0-9] | PLX`. -/
def localFirst (cs : Text) : Option Item :=
  match cs with
  | c :: _ => if isPnCharsU c || c == cp ':' || isDigit c then some ⟨1, [c], false⟩ else lexPLX cs
  | [] => none

/-- [168s] `PN_LOCAL ::= (PN_CHARS_U | ':' | [0-9] | PLX) ((PN_CHARS | '.' | ':' | PLX)*
(PN_CHARS | ':' | PLX))?`: the decoded local name and the rest. -/
def lexPN_LOCAL (cs : Text) : Option (Text × Text) :=
  match localFirst cs with
  | some it =>
      let r := cs.drop it.len
      let its := trimDots (scanItems localItem r.length r)
      let n := its.foldl (fun a i => a + i.len) 0
      some (it.dec ++ its.flatMap (·.dec), r.drop n)
  | none => none

/-- [140s] `PNAME_LN ::= PNAME_NS PN_LOCAL`, [136s] `PrefixedName ::= PNAME_LN | PNAME_NS`:
prefix, local name (empty for a bare `PNAME_NS`), rest. -/
def lexPrefixedName (cs : Text) : Option (Text × Text × Text) :=
  match lexPNAME_NS cs with
  | some (p, r) => match lexPN_LOCAL r with
    | some (l, r') => some (p, l, r')
    | none => some (p, [], r)
  | none => none

/-- [141s] `BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?`:
the label (after `_:`) and the rest. -/
def lexBLANK_NODE_LABEL : Text → Option (Text × Text)
  | 0x5F :: 0x3A :: cs => lexDotted (fun n => isPnCharsU n || isDigit n) isPnChars cs
  | _ => none

/-- [162s] `ANON ::= '[' WS* ']'` -/
def lexANON : Text → Option Text
  | 0x5B :: cs => match skipWS cs with
    | 0x5D :: r => some r
    | _ => none
  | _ => none

/-- [143s] `VAR1 ::= '?' VARNAME`, [166s] `VARNAME ::= ( PN_CHARS_U | [0-9] ) ( PN_CHARS_U |
[0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040] )*`: the name without `?` (4.3.1 "Variables
are prefixed by the "?" character, which is not part of the variable name") and the rest. -/
def lexVAR1 : Text → Option (Text × Text)
  | 0x3F :: c :: cs =>
      if isPnCharsU c || isDigit c then
        let n := (cs.takeWhile isVarNameChar).length
        some (c :: cs.take n, cs.drop n)
      else none
  | _ => none

/-- [144s] `LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*`: the tag without `@`. -/
def lexLANGTAG : Text → Option (Text × Text)
  | 0x40 :: cs =>
      let isAlpha := fun n => inR 0x41 0x5A n || inR 0x61 0x7A n
      let first := cs.takeWhile isAlpha
      if first.isEmpty then none else
      let rec subtags : Nat → Text → Text × Text
        | 0, r => ([], r)
        | f + 1, 0x2D :: r =>
            let s := r.takeWhile (fun n => isAlpha n || isDigit n)
            if s.isEmpty then ([], 0x2D :: r)
            else let (t, r') := subtags f (r.drop s.length); (0x2D :: s ++ t, r')
        | _ + 1, r => ([], r)
      let (t, r) := subtags cs.length (cs.drop first.length)
      some (first ++ t, r)
  | _ => none

/-! ## Numbers and indexes -/

/-- [17] `INDEX ::= '-'? [0-9]+` -/
def lexINDEX (cs : Text) : Option (Int × Text) :=
  let (neg, r) := match cs with
    | 0x2D :: r => (true, r)
    | r => (false, r)
  let (ds, r') := spanDigits r
  if ds.isEmpty then none else
  let v : Nat := ds.foldl (fun a d => 10 * a + (d - 0x30)) 0
  some (if neg then -(v : Int) else (v : Int), r')

/-- An optional sign `[+-]?`. -/
def lexSign : Text → Text × Text
  | 0x2B :: r => ([0x2B], r)
  | 0x2D :: r => ([0x2D], r)
  | r => ([], r)

/-- [154s] `EXPONENT ::= [eE] [+-]? [0-9]+` -/
def lexEXPONENT : Text → Option (Text × Text)
  | e :: cs =>
      if e == cp 'e' || e == cp 'E' then
        let (s, r) := lexSign cs
        let (ds, r') := spanDigits r
        if ds.isEmpty then none else some (e :: s ++ ds, r')
      else none
  | [] => none

/-- [19] `INTEGER ::= [+-]? [0-9]+` -/
def lexINTEGER (cs : Text) : Option (Text × Text) :=
  let (s, r) := lexSign cs
  let (ds, r') := spanDigits r
  if ds.isEmpty then none else some (s ++ ds, r')

/-- [20] `DECIMAL ::= [+-]? [0-9]* '.' [0-9]+` -/
def lexDECIMAL (cs : Text) : Option (Text × Text) :=
  let (s, r) := lexSign cs
  let (ds, r') := spanDigits r
  match r' with
  | 0x2E :: r'' =>
      let (fs, r3) := spanDigits r''
      if fs.isEmpty then none else some (s ++ ds ++ [0x2E] ++ fs, r3)
  | _ => none

/-- [21] `DOUBLE ::= [+-]? ([0-9]+ '.' [0-9]* EXPONENT | '.' [0-9]+ EXPONENT | [0-9]+
EXPONENT)` -/
def lexDOUBLE (cs : Text) : Option (Text × Text) :=
  let (s, r) := lexSign cs
  let (ds, r') := spanDigits r
  match r' with
  | 0x2E :: r'' =>
      let (fs, r3) := spanDigits r''
      if ds.isEmpty && fs.isEmpty then none else
      match lexEXPONENT r3 with
      | some (e, r4) => some (s ++ ds ++ [0x2E] ++ fs ++ e, r4)
      | none => none
  | _ =>
      if ds.isEmpty then none else
      match lexEXPONENT r' with
      | some (e, r4) => some (s ++ ds ++ e, r4)
      | none => none

/-- [16t] `NumericLiteral ::= INTEGER | DECIMAL | DOUBLE` with the Turtle datatypes
(Turtle 7.2: `xsd:integer`, `xsd:decimal`, `xsd:double`); longest match. -/
def lexNumericLiteral (cs : Text) : Option (Term × Text) :=
  match lexDOUBLE cs with
  | some (l, r) => some (.lit l (.dt xsdDouble), r)
  | none => match lexDECIMAL cs with
    | some (l, r) => some (.lit l (.dt xsdDecimal), r)
    | none => match lexINTEGER cs with
      | some (l, r) => some (.lit l (.dt xsdInteger), r)
      | none => none

/-! ## Strings -/

/-- Body of a short string with delimiter `q`, after the opening quote: [22]
`STRING_LITERAL_QUOTE ::= '"' ([^#x22#x5C#xA#xD] | ECHAR | UCHAR)* '"'` and [23] (with `'`). -/
def lexShortBody (q : Nat) : Nat → Text → Option (Text × Text)
  | 0, _ => none
  | f + 1, c :: cs =>
      if c == q then some ([], cs)
      else if c == 0x5C then
        match lexECHAR (c :: cs) with
        | some (e, r) => (lexShortBody q f r).map fun (b, r') => (e :: b, r')
        | none => match lexUCHAR (c :: cs) with
          | some (u, r) => (lexShortBody q f r).map fun (b, r') => (u :: b, r')
          | none => none
      else if c == 0xA || c == 0xD then none
      else (lexShortBody q f cs).map fun (b, r') => (c :: b, r')
  | _ + 1, [] => none

/-- Body of a long string with delimiter `q` (three times), after the opening delimiter:
[24] `STRING_LITERAL_LONG_SINGLE_QUOTE ::= "'''" (("'" | "''")? ([^'\] | ECHAR | UCHAR))*
"'''"` and [25] (with `"`). -/
def lexLongBody (q : Nat) : Nat → Text → Option (Text × Text)
  | 0, _ => none
  | f + 1, c :: cs =>
      if c == q then
        match cs with
        | c2 :: c3 :: r => if c2 == q && c3 == q then some ([], r)
                           else (lexLongBody q f cs).map fun (b, r') => (c :: b, r')
        | _ => (lexLongBody q f cs).map fun (b, r') => (c :: b, r')
      else if c == 0x5C then
        match lexECHAR (c :: cs) with
        | some (e, r) => (lexLongBody q f r).map fun (b, r') => (e :: b, r')
        | none => match lexUCHAR (c :: cs) with
          | some (u, r) => (lexLongBody q f r).map fun (b, r') => (u :: b, r')
          | none => none
      else (lexLongBody q f cs).map fun (b, r') => (c :: b, r')
  | _ + 1, [] => none

/-- [17] `String ::= STRING_LITERAL_QUOTE | STRING_LITERAL_SINGLE_QUOTE |
STRING_LITERAL_LONG_SINGLE_QUOTE | STRING_LITERAL_LONG_QUOTE`: the lexical form (escapes
decoded) and the rest. Long forms are tried first (longest match). -/
def lexString (cs : Text) : Option (Text × Text) :=
  match cs with
  | 0x22 :: 0x22 :: 0x22 :: r => lexLongBody 0x22 (r.length + 1) r
  | 0x27 :: 0x27 :: 0x27 :: r => lexLongBody 0x27 (r.length + 1) r
  | 0x22 :: r => lexShortBody 0x22 (r.length + 1) r
  | 0x27 :: r => lexShortBody 0x27 (r.length + 1) r
  | _ => none

end Owl2Verify.SemWeb.Full.LdPatch
