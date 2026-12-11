import Owl2Verify.SemWeb.Full.XsdDatatypes.Core

/-!
# XSD 1.1 Part 2 — hexBinary and base64Binary (3.3.15, 3.3.16, E.4)

Octets are natural numbers below 256 (the value-space predicate checks this). The base64Binary
lexical mapping is delegated by the specification to RFC 2045 / RFC 3548; it is implemented here
as the standard Base64 decoding of the characters left after removing spaces and padding, which
is a modelling choice recorded in the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

open Gram

/-- 3.3.15.1 / 3.3.16.1 "the set of finite-length sequences of zero or more binary octets". -/
abbrev Octets := List Nat

/-- An octet is a number between 0 and 255. -/
def octetsInValueSpace (o : Octets) : Bool := o.all (· < 256)

/-! ## hexBinary -/

/-- [24] `hexDigit ::= [0-9a-fA-F]` -/
def isHexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
/-- [24] -/
def hexDigit : Gram := chr isHexDigit
/-- [25] `hexOctet ::= hexDigit hexDigit` -/
def hexOctet : Gram := seq hexDigit hexDigit
/-- [26] `hexBinary ::= hexOctet*` -/
def hexBinaryRep : Gram := star hexOctet

/-- E.4.1 ·hexDigitMap· (d): "0000 when d = '0', ..., 1110 when d = 'E' or 'e', 1111 when
d = 'F' or 'f'" (the four bits as a number 0–15). -/
def hexDigitMap (d : Char) : Nat :=
  if '0' ≤ d && d ≤ '9' then d.toNat - '0'.toNat
  else if 'a' ≤ d && d ≤ 'f' then d.toNat - 'a'.toNat + 10
  else d.toNat - 'A'.toNat + 10

/-- E.4.1 ·hexOctetMap· (LEX): "the octet whose four high-order bits are ·hexDigitMap·(d0) and
whose four low-order bits are ·hexDigitMap·(d1)". -/
def hexOctetMap (d0 d1 : Char) : Nat := 16 * hexDigitMap d0 + hexDigitMap d1

/-- E.4.1 ·hexBinaryMap· (LEX): "the sequence of octets formed by applying ·hexOctetMap· to each
hexOctet in LEX, in order". -/
def hexBinaryMap : Str → Octets
  | d0 :: d1 :: rest => hexOctetMap d0 d1 :: hexBinaryMap rest
  | _ => []

/-- E.4.1 ·hexDigitCanonical· (d): '0' … '9', 'A' … 'F' ("uses only the uppercase forms"). -/
def hexDigitCanonical (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('A'.toNat + d - 10)

/-- E.4.1 ·hexOctetCanonical· (o): ·hexDigitCanonical·(hi) & ·hexDigitCanonical·(lo). -/
def hexOctetCanonical (o : Nat) : Str := [hexDigitCanonical (o / 16), hexDigitCanonical (o % 16)]

/-- E.4.1 ·hexBinaryCanonical· (o). -/
def hexBinaryCanonical (o : Octets) : Str := o.flatMap hexOctetCanonical

/-- 3.3.15 hexBinary; not ordered (3.3.15.3 "ordered = false"): values are only equal or
incomparable. -/
def hexBinaryDatatype : Datatype Octets :=
  Datatype.ofFunctions octetsInValueSpace hexBinaryRep.accepts
    (fun s => if hexBinaryRep s then some (hexBinaryMap s) else none)
    (fun a b => a == b) (fun a b => if a = b then some .eq else none)
    (some fun o => some (hexBinaryCanonical o))

/-- 3.3.15.2 "'0FB7' is a ·lexical representation· of the two-octet value 00001111 10110111". -/
theorem hexBinary_example :
    hexBinaryRep "0FB7".toList = true ∧ hexBinaryMap "0FB7".toList = [0x0F, 0xB7] ∧
    hexBinaryMap "0fb7".toList = [0x0F, 0xB7] ∧ hexBinaryCanonical [0x0F, 0xB7] = "0FB7".toList ∧
    hexBinaryRep "0FB".toList = false ∧ hexBinaryRep "".toList = true ∧
    hexBinaryRep "0G".toList = false := by
  decide +kernel

/-- The canonical mapping is a right inverse of the lexical mapping on every one-octet value. -/
theorem hexBinary_canonical_right_inverse_octets :
    (List.range 256).all (fun o => hexBinaryRep (hexBinaryCanonical [o]) &&
      hexBinaryMap (hexBinaryCanonical [o]) == [o]) = true := by
  decide +kernel

/-! ## base64Binary -/

/-- [34] `B64char ::= [A-Za-z0-9+/]` -/
def isB64char (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c = '+' || c = '/'
/-- [36] `B16char ::= [AEIMQUYcgkosw048]` -/
def isB16char (c : Char) : Bool := "AEIMQUYcgkosw048".toList.contains c
/-- [38] `B04char ::= [AQgw]` -/
def isB04char (c : Char) : Bool := "AQgw".toList.contains c

/-- [34] -/
def B64char : Gram := chr isB64char
/-- [33] `B64 ::= B64char #x20?` -/
def B64 : Gram := seq B64char (opt (ch ' '))
/-- [35] `B16 ::= B16char #x20?` -/
def B16 : Gram := seq (chr isB16char) (opt (ch ' '))
/-- [37] `B04 ::= B04char #x20?` -/
def B04 : Gram := seq (chr isB04char) (opt (ch ' '))
/-- [28] `B64quad ::= (B64 B64 B64 B64)` -/
def B64quad : Gram := seqs [B64, B64, B64, B64]
/-- [30] `B64finalquad ::= (B64 B64 B64 B64char)` -/
def B64finalquad : Gram := seqs [B64, B64, B64, B64char]
/-- [31] `Padded16 ::= B64 B64 B16 '='` -/
def Padded16 : Gram := seqs [B64, B64, B16, ch '=']
/-- [32] `Padded8 ::= B64 B04 '=' #x20? '='` -/
def Padded8 : Gram := seqs [B64, B04, ch '=', opt (ch ' '), ch '=']
/-- [29] `B64final ::= B64finalquad | Padded16 | Padded8` -/
def B64final : Gram := alts [B64finalquad, Padded16, Padded8]
/-- [27] `Base64Binary ::= (B64quad* B64final)?` -/
def base64BinaryRep : Gram := opt (seq (star B64quad) B64final)

/-- [40] `CanonicalQuad ::= B64char B64char B64char B64char` -/
def CanonicalQuad : Gram := rep B64char 4
/-- [41] `CanonicalPadded ::= B64char B64char B16char '=' | B64char B04char '=='` -/
def CanonicalPadded : Gram :=
  alt (seqs [B64char, B64char, chr isB16char, ch '=']) (seqs [B64char, chr isB04char, lit "==".toList])
/-- [39] `Canonical-base64Binary ::= CanonicalQuad* CanonicalPadded?` -/
def canonicalBase64BinaryRep : Gram := seq (star CanonicalQuad) (opt CanonicalPadded)

/-- RFC 3548 Base64 alphabet value of a character (parameter-free, standard table). -/
def b64Value (c : Char) : Nat :=
  if 'A' ≤ c && c ≤ 'Z' then c.toNat - 'A'.toNat
  else if 'a' ≤ c && c ≤ 'z' then c.toNat - 'a'.toNat + 26
  else if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat + 52
  else if c = '+' then 62 else 63

/-- RFC 3548 Base64 alphabet character of a six-bit value. -/
def b64Char (v : Nat) : Char :=
  if v < 26 then Char.ofNat ('A'.toNat + v) else if v < 52 then Char.ofNat ('a'.toNat + v - 26)
  else if v < 62 then Char.ofNat ('0'.toNat + v - 52) else if v = 62 then '+' else '/'

/-- Decode groups of up to four alphabet characters (padding already removed). -/
def b64DecodeChars : Str → Octets
  | a :: b :: c :: d :: rest =>
    let n := ((b64Value a * 64 + b64Value b) * 64 + b64Value c) * 64 + b64Value d
    [n / 65536, (n / 256) % 256, n % 256] ++ b64DecodeChars rest
  | [a, b, c] =>
    let n := (b64Value a * 64 + b64Value b) * 64 + b64Value c
    [n / 1024, (n / 4) % 256]
  | [a, b] => [(b64Value a * 64 + b64Value b) / 16]
  | _ => []

/-- 3.3.16.2 "The ·lexical mapping· for base64Binary is as given in [RFC 2045] and [RFC 3548]":
remove the spaces and the padding, then decode (modelling choice for the delegated RFC). -/
def base64BinaryMap (s : Str) : Octets :=
  b64DecodeChars ((s.filter (· != ' ')).filter (· != '='))

/-- 3.3.16.2 the canonical mapping, "the encoding algorithm for Base64 data given in [RFC 2045]
and [RFC 3548], with the proviso that no characters except those in the Base64 Alphabet are to be
written out". -/
def base64BinaryCanonical : Octets → Str
  | a :: b :: c :: rest =>
    let n := (a * 256 + b) * 256 + c
    [b64Char (n / 262144), b64Char ((n / 4096) % 64), b64Char ((n / 64) % 64), b64Char (n % 64)] ++
      base64BinaryCanonical rest
  | [a, b] =>
    let n := (a * 256 + b) * 4
    [b64Char (n / 4096), b64Char ((n / 64) % 64), b64Char (n % 64), '=']
  | [a] => [b64Char (a / 4), b64Char ((a % 4) * 16), '=', '=']
  | [] => []

/-- 3.3.16.2 the length pseudo-code: "lex2 := killwhitespace(lexform); lex3 :=
strip_equals(lex2); length := floor (length(lex3) * 3 / 4)". -/
def base64Length (lexform : Str) : Nat :=
  let lex2 := lexform.filter (fun c => !(c = ' ' || c = '\t' || c = '\n' || c = '\r'))
  let lex3 := lex2.filter (· != '=')
  lex3.length * 3 / 4

/-- 3.3.16 base64Binary (not ordered). -/
def base64BinaryDatatype : Datatype Octets :=
  Datatype.ofFunctions octetsInValueSpace base64BinaryRep.accepts
    (fun s => if base64BinaryRep s then some (base64BinaryMap s) else none)
    (fun a b => a == b) (fun a b => if a = b then some .eq else none)
    (some fun o => some (base64BinaryCanonical o))

/-- Lexical space examples: "the number of non-whitespace characters ... a multiple of four,
and ... equals signs ... only at the end"; single spaces are allowed after each character. -/
theorem base64Binary_lexical_examples :
    base64BinaryRep "".toList = true ∧ base64BinaryRep "TWFu".toList = true ∧
    base64BinaryRep "TW Fu".toList = true ∧ base64BinaryRep "TWE=".toList = true ∧
    base64BinaryRep "TQ==".toList = true ∧ base64BinaryRep "TQ= =".toList = true ∧
    base64BinaryRep "TWF".toList = false ∧ base64BinaryRep "TWFu ".toList = false ∧
    base64BinaryRep "TR==".toList = false ∧ base64BinaryRep "TWF=".toList = false ∧
    base64BinaryRep "T===".toList = false ∧ base64BinaryRep "TW  Fu".toList = false := by
  decide +kernel

/-- RFC 3548 test vectors ("Man", "Ma", "M"), the canonical grammar, and the length formula. -/
theorem base64Binary_mapping_examples :
    base64BinaryMap "TWFu".toList = [77, 97, 110] ∧ base64BinaryMap "TWE=".toList = [77, 97] ∧
    base64BinaryMap "TQ==".toList = [77] ∧ base64BinaryMap "TW Fu".toList = [77, 97, 110] ∧
    base64BinaryCanonical [77, 97, 110] = "TWFu".toList ∧
    base64BinaryCanonical [77, 97] = "TWE=".toList ∧ base64BinaryCanonical [77] = "TQ==".toList ∧
    canonicalBase64BinaryRep "TWFuTQ==".toList = true ∧ canonicalBase64BinaryRep "TW Fu".toList = false ∧
    base64Length "TW Fu TQ= =".toList = 4 := by
  decide +kernel

/-- Canonical mapping is a right inverse of the lexical mapping, on sample values of lengths 0–5;
every canonical form matches both [27] and [39], and the length formula agrees. -/
theorem base64Binary_canonical_right_inverse_sample :
    ([[], [0], [255], [1, 2], [250, 251], [0, 0, 0], [255, 255, 255], [1, 2, 3, 4], [9, 8, 7, 6, 5],
      [128, 64, 32, 16, 8]] : List Octets).all (fun o =>
        base64BinaryRep (base64BinaryCanonical o) && canonicalBase64BinaryRep (base64BinaryCanonical o) &&
        base64BinaryMap (base64BinaryCanonical o) == o &&
        base64Length (base64BinaryCanonical o) == o.length) = true := by
  decide +kernel

/-- Every one-octet value round-trips. -/
theorem base64Binary_canonical_right_inverse_octets :
    (List.range 256).all (fun o => base64BinaryMap (base64BinaryCanonical [o]) == [o]) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
