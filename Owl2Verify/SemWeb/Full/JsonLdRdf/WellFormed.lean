/-
JSON-LD 1.1 API, Part 5c: the well-formedness conditions of §8.1 ("Implementations MUST
generate only well-formed triples and graph names"), transcribed from the grammars they cite:
* "An IRI is well-formed if it matches the ABNF for IRI as described in [RFC3987]":
  RFC 3987 §2.2 (saved as `complete/src/rfc3987.txt`), `isWellFormedIriRfc3987`;
* "A blank node identifier is well-formed if it matches the EBNF for BLANK_NODE_LABEL as
  described in [Turtle]": RDF 1.1 Turtle productions [141s], [163s], [164s], [166s] (saved as
  `complete/src/turtle.html`), `isBlankNodeLabel`;
* "any language tag is well-formed according to section 2.2.9 of [BCP47]": RFC 5646 §2.2.9 "A
  tag is considered "well-formed" if it conforms to the ABNF (Section 2.1)" (saved as
  `complete/src/rfc5646.txt`), `isWellFormedLanguageTag`.
The recognisers work on `List Char`, so the kernel can evaluate them.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Context

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-- `lo ≤ c ≤ hi` on code points. -/
def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- Split a character list at every occurrence of `sep`. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    if c == sep then [] :: splitOn sep r
    else match splitOn sep r with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs

/-! ## Turtle BLANK_NODE_LABEL -/

/-- Turtle [163s] `PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF]`. -/
def isPnCharsBase (c : Char) : Bool :=
  isAsciiAlpha c || inRange c 0xC0 0xD6 || inRange c 0xD8 0xF6 || inRange c 0xF8 0x2FF ||
  inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF || inRange c 0x200C 0x200D ||
  inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF || inRange c 0x3001 0xD7FF ||
  inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD || inRange c 0x10000 0xEFFFF

/-- Turtle [164s] `PN_CHARS_U ::= PN_CHARS_BASE | '_'`. -/
def isPnCharsU (c : Char) : Bool := isPnCharsBase c || c == '_'

/-- Turtle [166s] `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] |
[#x203F-#x2040]`. -/
def isPnChars (c : Char) : Bool :=
  isPnCharsU c || c == '-' || isAsciiDigit c || c.toNat == 0xB7 || inRange c 0x300 0x36F ||
  inRange c 0x203F 0x2040

/-- Turtle [141s] `BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')*
PN_CHARS)?`. -/
def isBlankNodeLabel (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: c :: rest =>
    (isPnCharsU c || isAsciiDigit c) &&
      rest.all (fun d => isPnChars d || d == '.') &&
      (match rest.getLast? with
       | some d => isPnChars d
       | none => true)
  | _ => false

/-! ## BCP 47 (RFC 5646 §2.1) language tags -/

/-- `ALPHA` (case-insensitive) and `alphanum = (ALPHA / DIGIT)`. -/
def isAlphanum (c : Char) : Bool := isAsciiAlpha c || isAsciiDigit c

/-- `n*mALPHA`. -/
def alphaLen (s : List Char) (lo hi : Nat) : Bool :=
  lo ≤ s.length && s.length ≤ hi && s.all isAsciiAlpha

/-- `n*malphanum`. -/
def alnumLen (s : List Char) (lo hi : Nat) : Bool :=
  lo ≤ s.length && s.length ≤ hi && s.all isAlphanum

/-- `script = 4ALPHA`. -/
def isScriptSubtag (s : List Char) : Bool := alphaLen s 4 4

/-- `region = 2ALPHA / 3DIGIT`. -/
def isRegionSubtag (s : List Char) : Bool :=
  alphaLen s 2 2 || (s.length == 3 && s.all isAsciiDigit)

/-- `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def isVariantSubtag (s : List Char) : Bool :=
  alnumLen s 5 8 || (match s with
    | d :: r => isAsciiDigit d && alnumLen r 3 3
    | [] => false)

/-- `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A` (any alphanumeric but x). -/
def isSingletonSubtag (s : List Char) : Bool :=
  match s with
  | [c] => isAlphanum c && c != 'x' && c != 'X'
  | _ => false

/-- `privateuse = "x" 1*("-" (1*8alphanum))`, on subtags. -/
def isPrivateuseSubtags : List (List Char) → Bool
  | x :: rest => (x == ['x'] || x == ['X']) && !rest.isEmpty && rest.all (alnumLen · 1 8)
  | [] => false

/-- `*("-" extension) ["-" privateuse]` on the remaining subtags, with
`extension = singleton 1*("-" (2*8alphanum))` (fuel = number of subtags). -/
def extensionsThenPrivateuse : Nat → List (List Char) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, s :: rest =>
    if isSingletonSubtag s then
      let body := rest.takeWhile (alnumLen · 2 8)
      !body.isEmpty && extensionsThenPrivateuse fuel (rest.drop body.length)
    else isPrivateuseSubtags (s :: rest)

/-- `langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
["-" privateuse]` with `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA` and
`extlang = 3ALPHA *2("-" 3ALPHA)`, on subtags. Every kind of subtag is recognised by its
length and content at its position (§2.1 "each subtag's type can be recognized solely by these
features"), so taking each optional part when the next subtag fits it is exact. -/
def isLangtagSubtags (subtags : List (List Char)) : Bool :=
  match subtags with
  | [] => false
  | lang :: rest =>
    let afterLang : Option (List (List Char)) :=
      if alphaLen lang 2 3 then
        -- up to three extlang subtags
        let ext := (rest.take 3).takeWhile (alphaLen · 3 3)
        some (rest.drop ext.length)
      else if alphaLen lang 4 8 then some rest
      else none
    match afterLang with
    | none => false
    | some r =>
      let r := match r with
        | s :: t => if isScriptSubtag s then t else s :: t
        | [] => []
      let r := match r with
        | s :: t => if isRegionSubtag s then t else s :: t
        | [] => []
      let vars := r.takeWhile isVariantSubtag
      extensionsThenPrivateuse (subtags.length + 1) (r.drop vars.length)

/-- `irregular` and `regular` (the grandfathered tags of RFC 5646 §2.1). -/
def grandfatheredTags : List String :=
  ["en-gb-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
   "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-be-fr", "sgn-be-nl",
   "sgn-ch-de", "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka",
   "zh-min", "zh-min-nan", "zh-xiang"]

/-- RFC 5646 §2.2.9: "A tag is considered "well-formed" if it conforms to the ABNF (Section
2.1)": `Language-Tag = langtag / privateuse / grandfathered`, compared case-insensitively
(§2.1.1 "the uppercase US-ASCII letters ... are always considered equivalent"). -/
def isWellFormedLanguageTag (s : String) : Bool :=
  let subtags := splitOn '-' s.toList
  grandfatheredTags.contains (toLower s) || isPrivateuseSubtags subtags ||
    isLangtagSubtags subtags

/-! ## RFC 3987 IRI -/

/-- `HEXDIG`. -/
def isHexDigC (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD / ... / %xE1000-EFFFD`. -/
def isUcschar (c : Char) : Bool :=
  inRange c 0xA0 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFEF ||
  (let n := c.toNat
   0x10000 ≤ n && n ≤ 0xEFFFD && n % 0x10000 ≤ 0xFFFD && !(0xE0000 ≤ n && n < 0xE1000))

/-- `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD`. -/
def isIprivate (c : Char) : Bool :=
  inRange c 0xE000 0xF8FF || inRange c 0xF0000 0xFFFFD || inRange c 0x100000 0x10FFFD

/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreserved (c : Char) : Bool :=
  isAlphanum c || c == '-' || c == '.' || c == '_' || c == '~'

/-- `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Char) : Bool := isUnreserved c || isUcschar c

/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' ||
  c == '+' || c == ',' || c == ';' || c == '='

/-- A sequence of characters each satisfying `ok` or forming `pct-encoded = "%" HEXDIG
HEXDIG`. -/
def charsOrPct (ok : Char → Bool) : List Char → Bool
  | [] => true
  | '%' :: a :: b :: r => isHexDigC a && isHexDigC b && charsOrPct ok r
  | '%' :: _ => false
  | c :: r => ok c && charsOrPct ok r

/-- `ipchar = iunreserved / pct-encoded / sub-delims / ":" / "@"` (without pct-encoded). -/
def isIpcharBase (c : Char) : Bool := isIunreserved c || isSubDelim c || c == ':' || c == '@'

/-- `h16 = 1*4HEXDIG`. -/
def isH16 (s : List Char) : Bool := 1 ≤ s.length && s.length ≤ 4 && s.all isHexDigC

/-- `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35`. -/
def isDecOctet (s : List Char) : Bool :=
  s.all isAsciiDigit && match s with
    | [_] => true
    | [a, _] => a != '0'
    | ['1', _, _] => true
    | ['2', b, c] => ('0' ≤ b && b ≤ '4') || (b == '5' && '0' ≤ c && c ≤ '5')
    | _ => false

/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet`. -/
def isIPv4address (s : List Char) : Bool :=
  let parts := splitOn '.' s
  parts.length == 4 && parts.all isDecOctet

/-- The position of the first "::" in a character list. -/
def findDoubleColon : List Char → Nat → Option Nat
  | ':' :: ':' :: _, i => some i
  | _ :: r, i => findDoubleColon r (i + 1)
  | [], _ => none

/-- The pieces of one side of an IPv6 address (empty side: no pieces); the number of 16-bit
units they encode, if each is `h16` and only the last may be (when `allowV4`) an IPv4
address (`ls32`, two units). -/
def ipv6Units (side : List Char) (allowV4 : Bool) : Option Nat :=
  if side.isEmpty then some 0 else
  let parts := splitOn ':' side
  let init := parts.dropLast
  match parts.getLast? with
  | none => none
  | some last =>
    if !init.all isH16 then none
    else if isH16 last then some parts.length
    else if allowV4 && isIPv4address last then some (parts.length + 1)
    else none

/-- `IPv6address` (RFC 3986 §3.2.2, nine alternatives): without "::", six `h16 ":"` and
`ls32` (eight units); with one "::", at most seven units on the two sides together, where
`ls32` (two `h16` or an IPv4 address) may only end the right side. -/
def isIPv6address (s : List Char) : Bool :=
  match findDoubleColon s 0 with
  | none => ipv6Units s true == some 8
  | some i =>
    let left := s.take i
    let right := s.drop (i + 2)
    (findDoubleColon right 0).isNone &&
      (match ipv6Units left false, ipv6Units right true with
       | some l, some r => l + r ≤ 7
       | _, _ => false)

/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def isIPvFuture (s : List Char) : Bool :=
  match s with
  | v :: r =>
    (v == 'v' || v == 'V') &&
      (let hex := r.takeWhile isHexDigC
       let r := r.drop hex.length
       !hex.isEmpty && match r with
         | '.' :: t => !t.isEmpty && t.all (fun c => isUnreserved c || isSubDelim c || c == ':')
         | _ => false)
  | [] => false

/-- `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]` with
`iuserinfo = *( iunreserved / pct-encoded / sub-delims / ":" )`,
`ihost = IP-literal / IPv4address / ireg-name`,
`IP-literal = "[" ( IPv6address / IPvFuture ) "]"`,
`ireg-name = *( iunreserved / pct-encoded / sub-delims )` (an IPv4 address is also an
ireg-name), `port = *DIGIT`. Neither iuserinfo nor ihost contains "@", so the authority
splits at its first "@"; ireg-name contains no ":", so the port follows the first ":" after a
non-literal host. -/
def isIauthority (a : List Char) : Bool :=
  let (userOk, hostPort) :=
    if a.contains '@' then
      (charsOrPct (fun c => isIunreserved c || isSubDelim c || c == ':') (a.takeWhile (· ≠ '@')),
       (a.dropWhile (· ≠ '@')).drop 1)
    else (true, a)
  let portOk (p : List Char) : Bool := match p with
    | [] => true
    | ':' :: digits => digits.all isAsciiDigit
    | _ => false
  userOk && match hostPort with
    | '[' :: r =>
      let lit := r.takeWhile (· ≠ ']')
      let after := r.dropWhile (· ≠ ']')
      (match after with
       | ']' :: p => (isIPv6address lit || isIPvFuture lit) && portOk p
       | _ => false)
    | hp =>
      let host := hp.takeWhile (· ≠ ':')
      charsOrPct (fun c => isIunreserved c || isSubDelim c) host &&
        portOk (hp.drop host.length)

/-- RFC 3987 §2.2 `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]` with
`ihier-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless / ipath-empty`,
`iquery = *( ipchar / iprivate / "/" / "?" )`, `ifragment = *( ipchar / "/" / "?" )`. The
first "#" ends the query (neither ihier-part nor iquery contains "#"), and the first "?" ends
the hierarchical part. Paths: after an authority, `ipath-abempty = *( "/" isegment )`; without
one, `ipath-absolute`, `ipath-rootless` or `ipath-empty`, which together are the character
strings of `ipchar` and "/" that do not begin with "//". -/
def isWellFormedIriRfc3987 (s : String) : Bool :=
  let cs := s.toList
  let scheme := cs.takeWhile (· ≠ ':')
  let schemeOk := match scheme with
    | c :: r => isAsciiAlpha c &&
        r.all (fun d => isAsciiAlpha d || isAsciiDigit d || d == '+' || d == '-' || d == '.')
    | [] => false
  let rest := (cs.dropWhile (· ≠ ':')).drop 1
  let beforeFrag := rest.takeWhile (· ≠ '#')
  let fragOk := match rest.dropWhile (· ≠ '#') with
    | '#' :: f => charsOrPct (fun c => isIpcharBase c || c == '/' || c == '?') f
    | _ => true
  let hier := beforeFrag.takeWhile (· ≠ '?')
  let queryOk := match beforeFrag.dropWhile (· ≠ '?') with
    | '?' :: q => charsOrPct (fun c => isIpcharBase c || isIprivate c || c == '/' || c == '?') q
    | _ => true
  let pathChars (p : List Char) : Bool := charsOrPct (fun c => isIpcharBase c || c == '/') p
  let hierOk := match hier with
    | '/' :: '/' :: r =>
      let auth := r.takeWhile (· ≠ '/')
      isIauthority auth && pathChars (r.drop auth.length)
    | p => pathChars p
  cs.contains ':' && schemeOk && hierOk && queryOk && fragOk

end Owl2Verify.SemWeb.Full.JsonLdRdf
