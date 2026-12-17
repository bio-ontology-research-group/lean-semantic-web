/-!
  LeanSemanticWeb.Specs.WebRfcs.Common

  Shared basis for the translations of four small IETF documents (RFC 6570 URI Template,
  RFC 8785 JSON Canonicalization Scheme, RFC 8288 Web Linking, RFC 7240 Prefer and RFC 5789
  PATCH): the ABNF core rules of RFC 5234 that they import, the URI character classes of
  RFC 3986 that RFC 6570 imports (`unreserved`, `reserved`, `pct-encoded`), the IRI classes of
  RFC 3987 (`ucschar`, `iprivate`), UTF-8 encoding and decoding (RFC 3629) and
  percent-encoding of octets.

  Everything is defined on `Char` / `Nat` lists by structural recursion so that `decide +kernel`
  can evaluate the documents' examples.  No other `LeanSemanticWeb` module is imported: the small
  RFC 3986 / 3987 character classes are copied here (the full IRI/URI translation lives in
  another module that this one must not import).
-/

namespace LeanSemanticWeb.Specs.WebRfcs

/-! ## RFC 5234 core rules (as imported by RFC 6570 1.5, RFC 8288 1.1, RFC 7240 1.1) -/

/-- RFC 5234 `ALPHA = %x41-5A / %x61-7A`. -/
def isALPHA (c : Char) : Bool := (0x41 ≤ c.toNat && c.toNat ≤ 0x5A) || (0x61 ≤ c.toNat && c.toNat ≤ 0x7A)

/-- RFC 5234 `DIGIT = %x30-39`. -/
def isDIGIT (c : Char) : Bool := 0x30 ≤ c.toNat && c.toNat ≤ 0x39

/-- RFC 5234 `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`; ABNF strings are
case-insensitive, so `a`-`f` are included (RFC 6570 1.5: "; case-insensitive"). -/
def isHEXDIG (c : Char) : Bool :=
  isDIGIT c || (0x41 ≤ c.toNat && c.toNat ≤ 0x46) || (0x61 ≤ c.toNat && c.toNat ≤ 0x66)

/-- RFC 2616 / RFC 8288 erratum 5319 `LOALPHA = %x61-7A`. -/
def isLOALPHA (c : Char) : Bool := 0x61 ≤ c.toNat && c.toNat ≤ 0x7A

/-- RFC 5234 `SP = %x20`. -/
def isSP (c : Char) : Bool := c.toNat = 0x20

/-- RFC 5234 `HTAB = %x09`. -/
def isHTAB (c : Char) : Bool := c.toNat = 0x09

/-- RFC 5234 `CTL = %x00-1F / %x7F`. -/
def isCTL (c : Char) : Bool := c.toNat ≤ 0x1F || c.toNat = 0x7F

/-- RFC 5234 `DQUOTE = %x22`. -/
def isDQUOTE (c : Char) : Bool := c.toNat = 0x22

/-- RFC 5234 `VCHAR = %x21-7E`. -/
def isVCHAR (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7E

/-- Value of a hexadecimal digit (0 for a non-digit; only used after `isHEXDIG`). -/
def hexVal (c : Char) : Nat :=
  if isDIGIT c then c.toNat - 0x30
  else if 0x41 ≤ c.toNat && c.toNat ≤ 0x46 then c.toNat - 0x41 + 10
  else if 0x61 ≤ c.toNat && c.toNat ≤ 0x66 then c.toNat - 0x61 + 10
  else 0

/-- Upper-case hexadecimal digit for `0 ≤ n < 16` (RFC 3986 2.1: "URI producers ... should use
uppercase hexadecimal digits for all percent-encodings"). -/
def hexDigitU (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x41 + n - 10)

/-- Lower-case hexadecimal digit for `0 ≤ n < 16`. -/
def hexDigitL (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + n - 10)

/-- ASCII lower-casing of a character (`A`-`Z` only). -/
def lowerC (c : Char) : Char :=
  if 0x41 ≤ c.toNat && c.toNat ≤ 0x5A then Char.ofNat (c.toNat + 32) else c

/-- ASCII lower-casing of a character list. -/
def lowerL (l : List Char) : List Char := l.map lowerC

/-- ASCII case-insensitive equality of character lists ("compared character by character in a
case-insensitive fashion"). -/
def ciEq (a b : List Char) : Bool := lowerL a == lowerL b

/-! ## RFC 3986 character classes (copied; imported by RFC 6570 1.5) -/

/-- RFC 3986 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreserved (c : Char) : Bool :=
  isALPHA c || isDIGIT c || c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 3986 `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"`. -/
def isGenDelim (c : Char) : Bool :=
  c == ':' || c == '/' || c == '?' || c == '#' || c == '[' || c == ']' || c == '@'

/-- RFC 3986 `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == ';' || c == '='

/-- RFC 3986 `reserved = gen-delims / sub-delims`. -/
def isReserved (c : Char) : Bool := isGenDelim c || isSubDelim c

/-- RFC 3987 `ucschar` (copied from RFC 6570 1.5). -/
def isUcschar (c : Char) : Bool :=
  let n := c.toNat
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (0x10000 ≤ n && n ≤ 0x1FFFD) || (0x20000 ≤ n && n ≤ 0x2FFFD) || (0x30000 ≤ n && n ≤ 0x3FFFD) ||
  (0x40000 ≤ n && n ≤ 0x4FFFD) || (0x50000 ≤ n && n ≤ 0x5FFFD) || (0x60000 ≤ n && n ≤ 0x6FFFD) ||
  (0x70000 ≤ n && n ≤ 0x7FFFD) || (0x80000 ≤ n && n ≤ 0x8FFFD) || (0x90000 ≤ n && n ≤ 0x9FFFD) ||
  (0xA0000 ≤ n && n ≤ 0xAFFFD) || (0xB0000 ≤ n && n ≤ 0xBFFFD) || (0xC0000 ≤ n && n ≤ 0xCFFFD) ||
  (0xD0000 ≤ n && n ≤ 0xDFFFD) || (0xE1000 ≤ n && n ≤ 0xEFFFD)

/-- RFC 3987 `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD`. -/
def isIprivate (c : Char) : Bool :=
  let n := c.toNat
  (0xE000 ≤ n && n ≤ 0xF8FF) || (0xF0000 ≤ n && n ≤ 0xFFFFD) || (0x100000 ≤ n && n ≤ 0x10FFFD)

/-- Does the list start with a `pct-encoded` triplet `"%" HEXDIG HEXDIG`? -/
def startsPct : List Char → Bool
  | '%' :: a :: b :: _ => isHEXDIG a && isHEXDIG b
  | _ => false

/-! ## UTF-8 (RFC 3629) and percent-encoding -/

/-- RFC 3629 section 3: the UTF-8 octets of a scalar value. -/
def utf8Encode (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- UTF-8 of a list of scalar values. -/
def utf8EncodeList : List Nat → List Nat
  | [] => []
  | n :: ns => utf8Encode n ++ utf8EncodeList ns

/-- Is `b` a UTF-8 continuation octet `10xxxxxx`? -/
def isCont (b : Nat) : Bool := 0x80 ≤ b && b < 0xC0

/-- RFC 3629 section 4 decoding (well-formed sequences only: overlong forms, surrogates and
values above U+10FFFF are rejected).  Returns `none` on any ill-formed input. -/
def utf8Decode : List Nat → Option (List Nat)
  | [] => some []
  | b :: rest =>
    if b < 0x80 then (utf8Decode rest).map (b :: ·)
    else if 0xC2 ≤ b && b < 0xE0 then
      match rest with
      | c :: r => if isCont c then (utf8Decode r).map (((b - 0xC0) * 64 + (c - 0x80)) :: ·) else none
      | _ => none
    else if 0xE0 ≤ b && b < 0xF0 then
      match rest with
      | c :: d :: r =>
        let v := (b - 0xE0) * 4096 + (c - 0x80) * 64 + (d - 0x80)
        if isCont c && isCont d && 0x800 ≤ v && !(0xD800 ≤ v && v ≤ 0xDFFF) then
          (utf8Decode r).map (v :: ·) else none
      | _ => none
    else if 0xF0 ≤ b && b < 0xF5 then
      match rest with
      | c :: d :: e :: r =>
        let v := (b - 0xF0) * 262144 + (c - 0x80) * 4096 + (d - 0x80) * 64 + (e - 0x80)
        if isCont c && isCont d && isCont e && 0x10000 ≤ v && v ≤ 0x10FFFF then
          (utf8Decode r).map (v :: ·) else none
      | _ => none
    else none

/-- A pct-encoded triplet for one octet, upper-case hex (RFC 3986 2.1). -/
def pctOctet (b : Nat) : List Char := ['%', hexDigitU (b / 16 % 16), hexDigitU (b % 16)]

/-- "first encoding the character as its sequence of octets in UTF-8 and then encoding each
such octet as a pct-encoded triplet" (RFC 6570 3.1). -/
def pctEncodeChar (c : Char) : List Char :=
  (utf8Encode c.toNat).flatMap pctOctet

theorem utf8Encode_ascii (n : Nat) (h : n < 0x80) : utf8Encode n = [n] := by
  simp [utf8Encode, h]

example : utf8Encode 0x20AC = [0xE2, 0x82, 0xAC] := by decide
example : utf8Decode [0xE2, 0x82, 0xAC] = some [0x20AC] := by decide
example : utf8Decode [0xC3, 0xA4] = some [0xE4] := by decide
example : utf8Decode [0xC0, 0x80] = none := by decide
example : pctEncodeChar ' ' = ['%', '2', '0'] := by decide

end LeanSemanticWeb.Specs.WebRfcs
