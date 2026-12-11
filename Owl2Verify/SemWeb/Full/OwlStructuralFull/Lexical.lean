import Owl2Verify.SemWeb.Full.OwlStructuralFull.Syntax

/-!
# OWL 2 Structural Specification: the terminals borrowed from other specifications

Part 8 of `Owl2Verify.SemWeb.Full.OwlStructuralFull` (completion pass, December 2026). Sections
2.3, 2.4 and 13.1 define four terminals by reference to other documents:

* `nodeID := a finite sequence of characters matching the BLANK_NODE_LABEL production of
  [SPARQL]`, `prefixName := ... PNAME_NS production of [SPARQL]`, `abbreviatedIRI := ...
  PNAME_LN production of [SPARQL]`. [SPARQL] is the reference of the document: "SPARQL Query
  Language for RDF ... W3C Recommendation, 15 January 2008" (saved as
  `src/ext/sparql2008.html`), productions [71]–[100].
* `languageTag := @ (U+40) followed a nonempty sequence of characters matching the langtag
  production from [BCP 47]`. [BCP 47] is "A. Phillips and M. Davis, eds. IETF, September 2006",
  i.e. RFC 4646 (saved as `src/ext/rfc4646.txt`), Section 2.1, Figure 1.
* `fullIRI := an IRI as defined in [RFC3987], enclosed in a pair of < (U+3C) and > (U+3E)
  characters` (RFC 3987 saved as `src/ext/rfc3987.txt`, Section 2.2).

Each production is transcribed literally. ABNF quoted strings are case-insensitive (RFC 4234
Section 2.3), so `"v"` matches `v` and `V`, and `HEXDIG` includes `a`–`f`.

The RFC 3987 grammar is run by a small backtracking matcher (`Matcher`): a matcher maps an
input to the list of all remainders after a match of the production (duplicates removed), so
`IRI` matches `s` exactly when the empty remainder is among the results. Stars use fuel = input
length + 1; a star iteration that consumes nothing is discarded, so no match is lost.
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

/-! ## Character classes -/

/-- `c` is in the code-point range `[lo, hi]`. -/
def inRange (c : Char) (lo hi : Nat) : Bool := decide (lo ≤ c.toNat) && decide (c.toNat ≤ hi)

/-- ABNF `ALPHA = %x41-5A / %x61-7A`. -/
def isALPHA (c : Char) : Bool := inRange c 0x41 0x5A || inRange c 0x61 0x7A
/-- ABNF `DIGIT = %x30-39`. -/
def isDIGIT (c : Char) : Bool := inRange c 0x30 0x39
/-- ABNF `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"` (case-insensitive). -/
def isHEXDIG (c : Char) : Bool := isDIGIT c || inRange c 0x41 0x46 || inRange c 0x61 0x66
/-- RFC 4646 `alphanum = (ALPHA / DIGIT)`. -/
def isAlphanum (c : Char) : Bool := isALPHA c || isDIGIT c

/-! ## SPARQL (15 January 2008), productions [95]–[100], [71]–[73] -/

/-- [95] `PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF]` -/
def isPN_CHARS_BASE (c : Char) : Bool :=
  inRange c 0x41 0x5A || inRange c 0x61 0x7A || inRange c 0xC0 0xD6 || inRange c 0xD8 0xF6 ||
  inRange c 0xF8 0x2FF || inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF ||
  inRange c 0x200C 0x200D || inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF ||
  inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD ||
  inRange c 0x10000 0xEFFFF

/-- [96] `PN_CHARS_U ::= PN_CHARS_BASE | '_'` -/
def isPN_CHARS_U (c : Char) : Bool := isPN_CHARS_BASE c || c == '_'

/-- [98] `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]` -/
def isPN_CHARS (c : Char) : Bool :=
  isPN_CHARS_U c || c == '-' || isDIGIT c || c.toNat == 0xB7 || inRange c 0x300 0x36F ||
  inRange c 0x203F 0x2040

/-- The common tail `((PN_CHARS|'.')* PN_CHARS)?` of [99] and [100]: empty, or a sequence of
`PN_CHARS` and `.` whose last character is a `PN_CHARS`. -/
def matchPNTail (cs : List Char) : Bool :=
  match cs.getLast? with
  | none => true
  | some l => cs.all (fun c => isPN_CHARS c || c == '.') && isPN_CHARS l

/-- [99] `PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)?` -/
def matchPN_PREFIX : List Char → Bool
  | [] => false
  | c :: cs => isPN_CHARS_BASE c && matchPNTail cs

/-- [100] `PN_LOCAL ::= ( PN_CHARS_U | [0-9] ) ((PN_CHARS|'.')* PN_CHARS)?` -/
def matchPN_LOCAL : List Char → Bool
  | [] => false
  | c :: cs => (isPN_CHARS_U c || isDIGIT c) && matchPNTail cs

/-- [71] `PNAME_NS ::= PN_PREFIX? ':'`. `:` is not a `PN_CHARS`, so the split point is the first
colon. -/
def matchPNAME_NS (s : List Char) : Bool :=
  match splitAtFirst ':' s with
  | some (p, []) => p.isEmpty || matchPN_PREFIX p
  | _ => false

/-- [72] `PNAME_LN ::= PNAME_NS PN_LOCAL`. -/
def matchPNAME_LN (s : List Char) : Bool :=
  match splitAtFirst ':' s with
  | some (p, rest) => (p.isEmpty || matchPN_PREFIX p) && matchPN_LOCAL rest
  | none => false

/-- [73] `BLANK_NODE_LABEL ::= '_:' PN_LOCAL`. -/
def matchBLANK_NODE_LABEL : List Char → Bool
  | '_' :: ':' :: rest => matchPN_LOCAL rest
  | _ => false

/-! ## BCP 47 = RFC 4646 (September 2006), Section 2.1, `langtag`

`langtag = (language ["-" script] ["-" region] *("-" variant) *("-" extension)
["-" privateuse])`. The tag is split at `-` into subtags (every production below consumes whole
subtags, and `-` occurs only as a separator), and the productions are matched on the list of
subtags, returning all possible remainders. -/

/-- Split at every `-` (an empty subtag can match no production). -/
def splitSubtags : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitSubtags cs with
    | [] => [[c]]
    | t :: ts => if c = '-' then [] :: t :: ts else (c :: t) :: ts

/-- `n*mALPHA` for one subtag. -/
def alphaLen (lo hi : Nat) (t : List Char) : Bool :=
  decide (lo ≤ t.length) && decide (t.length ≤ hi) && t.all isALPHA

/-- `extlang = *3("-" 3ALPHA)`: all remainders after zero to three 3ALPHA subtags. -/
def extlangR : Nat → List (List Char) → List (List (List Char))
  | 0, s => [s]
  | n + 1, s => s :: (match s with
    | t :: r => if alphaLen 3 3 t then extlangR n r else []
    | [] => [])

/-- `language = (2*3ALPHA [ extlang ]) / 4ALPHA / 5*8ALPHA`. -/
def languageR : List (List Char) → List (List (List Char))
  | t :: r =>
    (if alphaLen 2 3 t then extlangR 3 r else []) ++
    (if alphaLen 4 4 t then [r] else []) ++ (if alphaLen 5 8 t then [r] else [])
  | [] => []

/-- `script = 4ALPHA`. -/
def isScript (t : List Char) : Bool := alphaLen 4 4 t
/-- `region = 2ALPHA / 3DIGIT`. -/
def isRegion (t : List Char) : Bool := alphaLen 2 2 t || (t.length == 3 && t.all isDIGIT)
/-- `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def isVariant (t : List Char) : Bool :=
  (decide (5 ≤ t.length) && decide (t.length ≤ 8) && t.all isAlphanum) ||
  (match t with | d :: r => isDIGIT d && r.length == 3 && r.all isAlphanum | [] => false)
/-- `singleton = %x41-57 / %x59-5A / %x61-77 / %x79-7A / DIGIT` (one character, not x/X). -/
def isSingleton (t : List Char) : Bool :=
  match t with
  | [c] => inRange c 0x41 0x57 || inRange c 0x59 0x5A || inRange c 0x61 0x77 ||
      inRange c 0x79 0x7A || isDIGIT c
  | _ => false
/-- `2*8alphanum` -/
def isAlnum28 (t : List Char) : Bool :=
  decide (2 ≤ t.length) && decide (t.length ≤ 8) && t.all isAlphanum
/-- `1*8alphanum` -/
def isAlnum18 (t : List Char) : Bool :=
  decide (1 ≤ t.length) && decide (t.length ≤ 8) && t.all isAlphanum

/-- `[ X ]` for a one-subtag production `X`. -/
def optSubtag (p : List Char → Bool) (s : List (List Char)) : List (List (List Char)) :=
  s :: (match s with | t :: r => if p t then [r] else [] | [] => [])

/-- `*X` for a one-subtag production `X`. -/
def starSubtag (p : List Char → Bool) : List (List Char) → List (List (List Char))
  | [] => [[]]
  | t :: r => (t :: r) :: (if p t then starSubtag p r else [])

/-- `1*X` for a one-subtag production `X`. -/
def plusSubtag (p : List Char → Bool) : List (List Char) → List (List (List Char))
  | t :: r => if p t then starSubtag p r else []
  | [] => []

/-- `*("-" extension)`, `extension = singleton 1*("-" (2*8alphanum))`. Fuel: number of subtags. -/
def extensionsR : Nat → List (List Char) → List (List (List Char))
  | 0, s => [s]
  | n + 1, s => s :: (match s with
    | t :: r => if isSingleton t then (plusSubtag isAlnum28 r).flatMap (extensionsR n) else []
    | [] => [])

/-- `["-" privateuse]`, `privateuse = ("x"/"X") 1*("-" (1*8alphanum))`. -/
def privateuseOptR (s : List (List Char)) : List (List (List Char)) :=
  s :: (match s with
    | t :: r => if t == ['x'] || t == ['X'] then plusSubtag isAlnum18 r else []
    | [] => [])

/-- RFC 4646 `langtag`, matched on the whole string. -/
def matchLangtag (cs : List Char) : Bool :=
  let s := splitSubtags cs
  let r1 := languageR s
  let r2 := r1.flatMap (optSubtag isScript)
  let r3 := r2.flatMap (optSubtag isRegion)
  let r4 := r3.flatMap (starSubtag isVariant)
  let r5 := r4.flatMap (extensionsR s.length)
  let r6 := r5.flatMap privateuseOptR
  r6.any (·.isEmpty)

/-! ## RFC 3987 (January 2005), Section 2.2: the `IRI` production -/

/-- A matcher: all remainders after a match of a production at the start of the input. -/
abbrev Matcher := List Char → List (List Char)

/-- Remove duplicate remainders. -/
def dedupR (l : List (List Char)) : List (List Char) :=
  l.foldl (fun acc r => if acc.any (fun q => q.length == r.length && q == r) then acc
    else acc ++ [r]) []

namespace Matcher
/-- The empty sequence. -/
def eps : Matcher := fun s => [s]
/-- One character of a class. -/
def chr (p : Char → Bool) : Matcher
  | c :: r => if p c then [r] else []
  | [] => []
/-- A literal string (case-sensitive; used only for non-letters). -/
def lit : List Char → Matcher
  | [], s => [s]
  | c :: cs, d :: r => if c == d then lit cs r else []
  | _ :: _, [] => []
/-- Concatenation. -/
def seq (a b : Matcher) : Matcher := fun s => dedupR ((a s).flatMap b)
/-- Alternative `/`. -/
def alt (a b : Matcher) : Matcher := fun s => dedupR (a s ++ b s)
/-- Optional `[ ]`. -/
def opt (a : Matcher) : Matcher := alt a eps
/-- `*`: fuel-bounded closure; iterations that consume nothing are dropped. -/
def starN (a : Matcher) : Nat → Matcher
  | 0, s => [s]
  | n + 1, s => dedupR (s :: ((a s).filter (fun r => decide (r.length < s.length))).flatMap
      (starN a n))
/-- `*X` with fuel = input length + 1. -/
def star (a : Matcher) : Matcher := fun s => starN a (s.length + 1) s
/-- `1*X`. -/
def plus (a : Matcher) : Matcher := seq a (star a)
/-- Exactly `n` repetitions. -/
def rep : Nat → Matcher → Matcher
  | 0, _ => eps
  | n + 1, a => seq a (rep n a)
/-- At most `n` repetitions. -/
def upTo : Nat → Matcher → Matcher
  | 0, _ => eps
  | n + 1, a => alt eps (seq a (upTo n a))
/-- `lo*hiX`. -/
def range (lo hi : Nat) (a : Matcher) : Matcher := seq (rep lo a) (upTo (hi - lo) a)
end Matcher

open Matcher

/-- `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD / ... / %xE1000-EFFFD`. -/
def isUcschar (c : Char) : Bool :=
  inRange c 0xA0 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFEF ||
  inRange c 0x10000 0x1FFFD || inRange c 0x20000 0x2FFFD || inRange c 0x30000 0x3FFFD ||
  inRange c 0x40000 0x4FFFD || inRange c 0x50000 0x5FFFD || inRange c 0x60000 0x6FFFD ||
  inRange c 0x70000 0x7FFFD || inRange c 0x80000 0x8FFFD || inRange c 0x90000 0x9FFFD ||
  inRange c 0xA0000 0xAFFFD || inRange c 0xB0000 0xBFFFD || inRange c 0xC0000 0xCFFFD ||
  inRange c 0xD0000 0xDFFFD || inRange c 0xE1000 0xEFFFD

/-- `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD`. -/
def isIprivate (c : Char) : Bool :=
  inRange c 0xE000 0xF8FF || inRange c 0xF0000 0xFFFFD || inRange c 0x100000 0x10FFFD

/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreserved (c : Char) : Bool := isALPHA c || isDIGIT c || c == '-' || c == '.' ||
  c == '_' || c == '~'
/-- `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Char) : Bool := isUnreserved c || isUcschar c
/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' ||
  c == '+' || c == ',' || c == ';' || c == '='

/-- `pct-encoded = "%" HEXDIG HEXDIG` -/
def pctEncoded : Matcher := seq (chr (· == '%')) (seq (chr isHEXDIG) (chr isHEXDIG))
/-- `ipchar = iunreserved / pct-encoded / sub-delims / ":" / "@"` -/
def ipchar : Matcher :=
  alt (chr (fun c => isIunreserved c || isSubDelim c || c == ':' || c == '@')) pctEncoded
/-- `isegment = *ipchar` -/
def isegment : Matcher := star ipchar
/-- `isegment-nz = 1*ipchar` -/
def isegmentNz : Matcher := plus ipchar
/-- `ipath-abempty = *( "/" isegment )` -/
def ipathAbempty : Matcher := star (seq (chr (· == '/')) isegment)
/-- `ipath-absolute = "/" [ isegment-nz *( "/" isegment ) ]` -/
def ipathAbsolute : Matcher := seq (chr (· == '/')) (opt (seq isegmentNz ipathAbempty))
/-- `ipath-rootless = isegment-nz *( "/" isegment )` -/
def ipathRootless : Matcher := seq isegmentNz ipathAbempty
/-- `ipath-empty = 0<ipchar>` -/
def ipathEmpty : Matcher := eps
/-- `iuserinfo = *( iunreserved / pct-encoded / sub-delims / ":" )` -/
def iuserinfo : Matcher :=
  star (alt (chr (fun c => isIunreserved c || isSubDelim c || c == ':')) pctEncoded)
/-- `ireg-name = *( iunreserved / pct-encoded / sub-delims )` -/
def iregName : Matcher := star (alt (chr (fun c => isIunreserved c || isSubDelim c)) pctEncoded)
/-- `port = *DIGIT` -/
def port : Matcher := star (chr isDIGIT)
/-- `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35` -/
def decOctet : Matcher :=
  alt (chr isDIGIT) (alt (seq (chr (inRange · 0x31 0x39)) (chr isDIGIT))
    (alt (seq (chr (· == '1')) (rep 2 (chr isDIGIT)))
      (alt (seq (chr (· == '2')) (seq (chr (inRange · 0x30 0x34)) (chr isDIGIT)))
        (seq (lit ['2', '5']) (chr (inRange · 0x30 0x35))))))
/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
def ipv4address : Matcher :=
  seq decOctet (rep 3 (seq (chr (· == '.')) decOctet))
/-- `h16 = 1*4HEXDIG` -/
def h16 : Matcher := range 1 4 (chr isHEXDIG)
/-- `h16 ":"` -/
def h16c : Matcher := seq h16 (chr (· == ':'))
/-- `ls32 = ( h16 ":" h16 ) / IPv4address` -/
def ls32 : Matcher := alt (seq h16c h16) ipv4address
/-- `"::"` -/
def dcolon : Matcher := lit [':', ':']
/-- `[ *k( h16 ":" ) h16 ]` -/
def pre (k : Nat) : Matcher := opt (seq (upTo k h16c) h16)
/-- `IPv6address` (the nine alternatives of RFC 3987 Section 2.2). -/
def ipv6address : Matcher :=
  alt (seq (rep 6 h16c) ls32) <|
  alt (seq dcolon (seq (rep 5 h16c) ls32)) <|
  alt (seq (opt h16) (seq dcolon (seq (rep 4 h16c) ls32))) <|
  alt (seq (pre 1) (seq dcolon (seq (rep 3 h16c) ls32))) <|
  alt (seq (pre 2) (seq dcolon (seq (rep 2 h16c) ls32))) <|
  alt (seq (pre 3) (seq dcolon (seq h16c ls32))) <|
  alt (seq (pre 4) (seq dcolon ls32)) <|
  alt (seq (pre 5) (seq dcolon h16)) <|
  seq (pre 6) dcolon
/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
def ipvFuture : Matcher :=
  seq (chr (fun c => c == 'v' || c == 'V')) (seq (plus (chr isHEXDIG))
    (seq (chr (· == '.')) (plus (chr (fun c => isUnreserved c || isSubDelim c || c == ':')))))
/-- `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
def ipLiteral : Matcher :=
  seq (chr (· == '[')) (seq (alt ipv6address ipvFuture) (chr (· == ']')))
/-- `ihost = IP-literal / IPv4address / ireg-name` -/
def ihost : Matcher := alt ipLiteral (alt ipv4address iregName)
/-- `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]` -/
def iauthority : Matcher :=
  seq (opt (seq iuserinfo (chr (· == '@')))) (seq ihost (opt (seq (chr (· == ':')) port)))
/-- `ihier-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless /
ipath-empty` -/
def ihierPart : Matcher :=
  alt (seq (lit ['/', '/']) (seq iauthority ipathAbempty))
    (alt ipathAbsolute (alt ipathRootless ipathEmpty))
/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def scheme : Matcher :=
  seq (chr isALPHA) (star (chr (fun c => isALPHA c || isDIGIT c || c == '+' || c == '-' ||
    c == '.')))
/-- `iquery = *( ipchar / iprivate / "/" / "?" )` -/
def iquery : Matcher := star (alt ipchar (chr (fun c => isIprivate c || c == '/' || c == '?')))
/-- `ifragment = *( ipchar / "/" / "?" )` -/
def ifragment : Matcher := star (alt ipchar (chr (fun c => c == '/' || c == '?')))
/-- `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]` -/
def iriM : Matcher :=
  seq scheme (seq (chr (· == ':')) (seq ihierPart
    (seq (opt (seq (chr (· == '?')) iquery)) (opt (seq (chr (· == '#')) ifragment)))))

/-- RFC 3987 `IRI` matches the whole string. Every `IRI` is absolute (it has a scheme), as
§2.4 requires ("Each IRI MUST be absolute"). -/
def matchIRI (cs : List Char) : Bool := (iriM cs).any (·.isEmpty)

/-! ## The standard lexical parameters -/

/-- The parameters of `LexicalParams` instantiated with the transcribed productions:
`isAbsoluteIRI` = RFC 3987 `IRI`, `isLangTag` = RFC 4646 `langtag`, `isBlankNodeLabel` =
SPARQL 2008 `BLANK_NODE_LABEL`. -/
def stdLexicalParams : LexicalParams where
  isAbsoluteIRI := fun s => matchIRI s.toList
  isLangTag := fun s => matchLangtag s.toList
  isBlankNodeLabel := fun s => matchBLANK_NODE_LABEL s.toList

end Owl2Verify.SemWeb.Full.OwlStructuralFull
