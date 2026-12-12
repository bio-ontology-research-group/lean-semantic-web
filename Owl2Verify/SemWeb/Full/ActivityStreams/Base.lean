/-!
# Activity Streams 2.0: base definitions

Part of the complete Lean translation of the W3C Recommendations "Activity Streams 2.0"
(https://www.w3.org/TR/activitystreams-core/, 23 May 2017, cited as Core) and "Activity
Vocabulary" (https://www.w3.org/TR/activitystreams-vocabulary/, 23 May 2017, cited as Vocab).

This file holds the JSON value type (Core 2: "a JSON-based [RFC7159] serialization syntax"),
decimal numbers, character and list helpers, the UTF-8 well-formedness check (Core 2: "MUST be
serialized using the UTF-8 character encoding"), the UTF-8 encoder of a character, the scheme test
that separates absolute IRIs from relative references, and the IRI to URI mapping of RFC 3987
Section 3.1 (Core 2.2).

Modelling notes:
* JSON numbers are decimals `m × 10^(-e)`; exponent notation is not used by any example.
* JSON objects are association lists in document order; a repeated key is representable.
* Every function is structurally recursive (on lists or on an explicit fuel argument) so that
  the kernel can evaluate it in `decide` checks.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- A decimal number `m × 10^(-e)` (JSON numbers of the examples, e.g. `12.34` is `⟨1234, 2⟩`). -/
structure Dec where
  m : Int
  e : Nat
deriving DecidableEq, Repr

/-- `10 ^ n` by structural recursion. -/
def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- `a ≤ b` for decimals, by cross-multiplication. -/
def Dec.le (a b : Dec) : Bool :=
  decide (a.m * (pow10 b.e : Int) ≤ b.m * (pow10 a.e : Int))

/-- Is the decimal an integer value? -/
def Dec.isInt (a : Dec) : Bool := a.m % (pow10 a.e : Int) == 0

/-- Is the decimal non-negative? -/
def Dec.nonneg (a : Dec) : Bool := decide (0 ≤ a.m)

/-- JSON values (Core 2, [RFC7159]). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (d : Dec)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
deriving Repr

namespace Json

/-- The first value of key `k` in an object. -/
def get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

/-- Keys of an object, in order. -/
def keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- Does the object have the key with a value other than `null`? (Core 2: "absent properties
are represented by either (a) setting the property value to null, or (b) by omitting the
property declaration altogether ... These representations are semantically equivalent.") -/
def has (j : Json) (k : String) : Bool :=
  match j.get? k with
  | none => false
  | some .null => false
  | some _ => true

/-- One level of array flattening; `null` stands for no value (Core 2). -/
def flat : Json → List Json
  | .null => []
  | .arr xs => xs.filter (fun x => match x with | .null => false | _ => true)
  | j => [j]

/-- All values of key `k` of an object, arrays flattened one level, `null` dropped. -/
def vals (j : Json) (k : String) : List Json :=
  match j with
  | .obj kvs => (kvs.filter (fun p => p.1 == k)).flatMap (fun p => flat p.2)
  | _ => []

/-- The string values among `vals`. -/
def strs (j : Json) (k : String) : List String :=
  (j.vals k).filterMap (fun v => match v with | .str s => some s | _ => none)

/-- Is the value a JSON object? -/
def isObj : Json → Bool
  | .obj _ => true
  | _ => false

/-- The `id` of a node: a string value, or the string itself for a bare IRI reference. -/
def idOf : Json → Option String
  | .str s => some s
  | j => match j.get? "id" with
    | some (.str s) => some s
    | _ => match j.get? "@id" with
      | some (.str s) => some s
      | _ => none

end Json

/-! ## Characters -/

/-- ASCII letter. -/
def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
/-- ASCII digit. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/-- ASCII letter or digit. -/
def isAlnum (c : Char) : Bool := isAlpha c || isDigit c
/-- ASCII lower-case letter. -/
def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
/-- ASCII lower-casing. -/
def lowerChar (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
/-- ASCII lower-casing of a character list. -/
def lowerList (cs : List Char) : List Char := cs.map lowerChar
/-- Value of a decimal digit. -/
def digitVal (c : Char) : Nat := c.toNat - 48
/-- Value of a list of decimal digits. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun a c => 10 * a + digitVal c) 0
/-- Are all characters digits (and is the list non-empty)? -/
def allDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all isDigit

/-- Split a character list at every occurrence of `sep`. -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitOnChar sep cs
    else match splitOnChar sep cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- Split at the first occurrence of `sep`: the part before and, if `sep` occurs, the part after. -/
def splitFirst (sep : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: cs =>
    if c == sep then ([], some cs)
    else let r := splitFirst sep cs; (c :: r.1, r.2)

/-- Remove leading and trailing spaces. -/
def trimSpaces (cs : List Char) : List Char :=
  ((cs.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- Is `p` a prefix of `s`? (On character lists, so that the kernel can evaluate it.) -/
def hasPrefix (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- `s` without the prefix `p`, if `p` is a prefix. -/
def dropPrefix? (p s : String) : Option String :=
  if hasPrefix p s then some (String.ofList (s.toList.drop p.length)) else none

/-- Does the character occur in the string? -/
def hasChar (s : String) (c : Char) : Bool := s.toList.contains c

/-! ## UTF-8 (Core 2: "Activity Streams 2.0 documents MUST be serialized using the UTF-8
character encoding"; the byte patterns are those of RFC 3629, Section 4) -/

/-- Continuation byte `80..BF`. -/
def cont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- Well-formed UTF-8 byte sequence (RFC 3629 Section 4, `UTF8-octets`), with fuel. -/
def utf8Go : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f + 1, b :: rest =>
    if b ≤ 0x7F then utf8Go f rest
    else if 0xC2 ≤ b && b ≤ 0xDF then
      match rest with
      | c :: r => cont c && utf8Go f r
      | _ => false
    else if 0xE0 ≤ b && b ≤ 0xEF then
      match rest with
      | c :: d :: r =>
        (if b == 0xE0 then 0xA0 ≤ c && c ≤ 0xBF
         else if b == 0xED then 0x80 ≤ c && c ≤ 0x9F
         else cont c) && cont d && utf8Go f r
      | _ => false
    else if 0xF0 ≤ b && b ≤ 0xF4 then
      match rest with
      | c :: d :: e :: r =>
        (if b == 0xF0 then 0x90 ≤ c && c ≤ 0xBF
         else if b == 0xF4 then 0x80 ≤ c && c ≤ 0x8F
         else cont c) && cont d && cont e && utf8Go f r
      | _ => false
    else false

/-- Core 2: is the byte sequence UTF-8? -/
def isUtf8 (bs : List Nat) : Bool := utf8Go (bs.length + 1) bs

/-- UTF-8 encoding of one character (RFC 3629 Section 3). -/
def utf8Encode (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- `%XX` for one byte. -/
def pctByte (b : Nat) : List Char := ['%', hexDigit (b / 16), hexDigit (b % 16)]

/-! ## IRIs (Core 2.2) -/

/-- RFC 3986 Section 3.1 / RFC 3987: `scheme ":"`, with
`scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. A string with a scheme is an absolute
IRI (possibly with a fragment); a string without one is a relative reference. -/
def schemeOk : List Char → Bool
  | [] => false
  | c :: cs =>
    isAlpha c &&
      (match splitFirst ':' cs with
       | (pre, some _) => pre.all (fun d => isAlnum d || d == '+' || d == '-' || d == '.')
       | (_, none) => false)

/-- Does the string start with a scheme (an absolute IRI rather than a relative reference)? -/
def hasScheme (s : String) : Bool := schemeOk s.toList

/-- RFC 3987 Section 3.1, step 2 (Core 2.2: "when an IRI that is not also a URI is given for
dereferencing, it MUST be mapped to a URI using the steps in Section 3.1 of [RFC3987]"): every
non-ASCII character (`ucschar` or `iprivate`) is replaced by the percent-encoding of its UTF-8
bytes; ASCII characters are kept. Step 1 (conversion to UCS, normalisation) is the identity on
Lean strings, which are already sequences of Unicode scalar values. -/
def iriToUri (s : String) : String :=
  String.ofList (s.toList.flatMap (fun c =>
    if c.toNat < 0x80 then [c] else (utf8Encode c).flatMap pctByte))

/-- Core 2.2: the IRI used for dereferencing a value is mapped to a URI. -/
def dereferenceTarget (iri : String) : String := iriToUri iri

/-- Core 2.2: "when an IRI is serving as an "id" value, it MUST NOT be so mapped": the
identifier of a node is the string as written. -/
def idValue (iri : String) : String := iri

/-- Is the string a URI (only ASCII characters) as well as an IRI? -/
def isAsciiOnly (s : String) : Bool := s.toList.all (fun c => c.toNat < 0x80)

/-- The mapping is the identity on strings that are already URIs (RFC 3987 Section 3.1: every
URI is an IRI and maps to itself). -/
theorem iriToUri_ascii (s : String) (h : isAsciiOnly s = true) : iriToUri s = s := by
  unfold iriToUri
  unfold isAsciiOnly at h
  have : s.toList.flatMap (fun c => if c.toNat < 0x80 then [c]
      else (utf8Encode c).flatMap pctByte) = s.toList := by
    generalize s.toList = l at h ⊢
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [List.flatMap_cons, h.1, ih h.2]
  rw [this]; exact String.ofList_toList

/-- RFC 3987 Section 3.1 example: `http://www.example.org/red%09ros\u00E9#red` maps to
`http://www.example.org/red%09ros%C3%A9#red`. -/
theorem iriToUri_rfc3987_example :
    iriToUri "http://www.example.org/red%09ros\u00E9#red" =
      "http://www.example.org/red%09ros%C3%A9#red" := by decide

/-- Core Example 6 uses the identifier `http://example.org/album/máiréad.jpg`; dereferencing maps
it, the `id` value keeps it (Core 2.2). -/
theorem example6_iri_mapping :
    dereferenceTarget "http://example.org/album/máiréad.jpg" =
        "http://example.org/album/m%C3%A1ir%C3%A9ad.jpg" ∧
      idValue "http://example.org/album/máiréad.jpg" = "http://example.org/album/máiréad.jpg" := by
  decide

/-- RFC 3629 Section 7 examples: "A≢Α." is `41 E2 89 A2 CE 91 2E`. -/
theorem utf8_rfc3629_example :
    "A\u2262\u0391.".toList.flatMap utf8Encode = [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] ∧
      isUtf8 [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] = true := by decide

/-- A lone Latin-1 byte `0xE9` (é) is not UTF-8; overlong `C0 80` is rejected. -/
theorem utf8_rejects : isUtf8 [0x6C, 0x61, 0xE9, 0x20] = false ∧ isUtf8 [0xC0, 0x80] = false := by
  decide

end Owl2Verify.SemWeb.Full.ActivityStreams
