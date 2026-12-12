import Owl2Verify.SemWeb.Full.WebRfcs.JcsNumber
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.Jcs

  RFC 8785 "JSON Canonicalization Scheme (JCS)" (Independent Submission, Informational, June
  2020), with its two verified errata (7920: a parser SHOULD reject -0; 6292: the string rules
  are ECMA-262 24.5.2.2, not 24.3.2.2):

  * 3.1 input data: JSON values as ECMAScript sees them (strings are UTF-16 code-unit sequences,
    numbers are binary64 patterns), and the I-JSON constraints (`IJson`).
  * 3.2.1 no whitespace; 3.2.2.1 literals; 3.2.2.2 strings (the escape table, lone surrogates are
    an error); 3.2.2.3 numbers (`JcsNumber`, NaN and Infinity are an error); 3.2.3 property
    sorting on UTF-16 code units, recursive, array order kept; 3.2.4 UTF-8.
  * A reference JSON text parser (RFC 8259, delegated by the RFC; used to state the document's
    examples from their source text): strings to UTF-16 code units, numbers by "the Number value
    for" their exact decimal value, optional rejection of -0 (erratum 7920).
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Jcs

open Owl2Verify.SemWeb.Full.WebRfcs

/-! ## 3.1 Input data -/

/-- A JSON value as held by an ECMAScript engine: string data are UTF-16 code units (so lone
surrogates can occur, 3.2.2.2 Note), numbers are binary64 bit patterns (3.1: "MUST be
expressible as IEEE 754 double-precision values"), objects keep their properties in order. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | number (bits : Nat)
  | string (units : List Nat)
  | array (xs : List JValue)
  | object (props : List (List Nat × JValue))
  deriving Repr, Inhabited

/-- Errors a JCS implementation must raise. -/
inductive JcsError where
  /-- 3.2.2.2 Note: "lone surrogates ... MUST cause a compliant JCS implementation to terminate
  with an appropriate error". -/
  | loneSurrogate
  /-- 3.2.2.3 Note: "NaN or Infinity MUST cause ... an appropriate error". -/
  | nanOrInfinity
  /-- 3.1: "JSON objects MUST NOT exhibit duplicate property names". -/
  | duplicateProperty
  /-- The number search ran out of fuel (does not happen for binary64; unproved). -/
  | numberFuel
  deriving DecidableEq, Repr

/-- UTF-16 decoding of code units to code points (`none` on a lone surrogate). -/
def utf16Decode : List Nat → Option (List Nat)
  | [] => some []
  | u :: r =>
    if 0xD800 ≤ u && u ≤ 0xDBFF then
      match r with
      | v :: r' =>
        if 0xDC00 ≤ v && v ≤ 0xDFFF then
          (utf16Decode r').map ((0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: ·)
        else none
      | [] => none
    else if 0xDC00 ≤ u && u ≤ 0xDFFF then none
    else (utf16Decode r).map (u :: ·)

/-- UTF-16 encoding of one code point. -/
def utf16Encode (c : Nat) : List Nat :=
  if c < 0x10000 then [c]
  else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

/-- 3.1 "JSON string data MUST be expressible as Unicode": no lone surrogates. -/
def validUnicode (u : List Nat) : Bool := (utf16Decode u).isSome

/-- Exact equality of code-unit lists. -/
def unitsEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: r, b :: s => a == b && unitsEq r s
  | _, _ => false

/-- No property name occurs twice in a list of names. -/
def noDupNames : List (List Nat) → Bool
  | [] => true
  | n :: r => !(r.any (unitsEq n)) && noDupNames r

mutual
/-- 3.1 I-JSON constraints, recursively: no duplicate property names, strings expressible as
Unicode, numbers finite binary64 values. -/
def IJson : JValue → Bool
  | .null | .bool _ => true
  | .number b => match decode b with | .finite _ _ _ => true | _ => false
  | .string u => validUnicode u
  | .array xs => IJsonList xs
  | .object ps => noDupNames (ps.map (·.1)) && IJsonProps ps
def IJsonList : List JValue → Bool
  | [] => true
  | x :: r => IJson x && IJsonList r
def IJsonProps : List (List Nat × JValue) → Bool
  | [] => true
  | (n, v) :: r => validUnicode n && IJson v && IJsonProps r
end

/-! ## 3.2.2 Serialization of primitive data types -/

/-- 3.2.2.1 "the literals "null", "true", and "false" MUST be serialized as null, true, and
false". -/
def serializeLiteral : JValue → Option (List Char)
  | .null => some "null".toList
  | .bool true => some "true".toList
  | .bool false => some "false".toList
  | _ => none

/-- Four lowercase hex digits ("lowercase hexadecimal Unicode notation (\uhhhh)"). -/
def hex4 (n : Nat) : List Nat :=
  [n / 4096 % 16, n / 256 % 16, n / 16 % 16, n % 16].map fun d => (hexDigitL d).toNat

/-- 3.2.2.2 one code point: U+0008, U+0009, U+000A, U+000C, U+000D as \b \t \n \f \r; other
U+0000 - U+001F as \u00hh (lowercase); U+005C and U+0022 as \\ and \"; everything else "as
is". -/
def escapeCodePoint (c : Nat) : List Nat :=
  let bs := 0x5C
  if c = 0x08 then [bs, 0x62]
  else if c = 0x09 then [bs, 0x74]
  else if c = 0x0A then [bs, 0x6E]
  else if c = 0x0C then [bs, 0x66]
  else if c = 0x0D then [bs, 0x72]
  else if c < 0x20 then [bs, 0x75] ++ hex4 c
  else if c = 0x5C then [bs, bs]
  else if c = 0x22 then [bs, 0x22]
  else [c]

/-- 3.2.2.2 "Finally, the resulting sequence of Unicode code points MUST be enclosed in double
quotes"; output as code points; a lone surrogate is an error. -/
def serializeString (u : List Nat) : Except JcsError (List Nat) :=
  match utf16Decode u with
  | some cps => .ok (0x22 :: cps.flatMap escapeCodePoint ++ [0x22])
  | none => .error .loneSurrogate

/-- 3.2.2.3 numbers: ECMA-262 7.1.12.1 with Note 2; NaN and Infinity are errors. -/
def serializeNumber (b : Nat) : Except JcsError (List Nat) :=
  match decode b with
  | .nan | .inf _ => .error .nanOrInfinity
  | .finite _ _ _ =>
    match numberToString b with
    | some cs => .ok (cs.map Char.toNat)
    | none => .error .numberFuel

/-! ## 3.2.3 Sorting of object properties -/

/-- 3.2.3: "Property name strings ... are formatted as arrays of UTF-16 code units ... If they
have different values at one or more index positions, let k be the smallest such index; then,
the string whose value at position k has the smaller value ... lexicographically precedes the
other string.  If there is no index position at which they differ, then the shorter string
lexicographically precedes the longer string." -/
def precedes : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a < b then true else if b < a then false else precedes r s

theorem precedes_irrefl (a : List Nat) : precedes a a = false := by
  induction a with
  | nil => rfl
  | cons x r ih => simp [precedes, ih]

theorem precedes_asymm : ∀ (a b : List Nat), precedes a b = true → precedes b a = false := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [precedes]
  | cons x r ih =>
    intro b h
    cases b with
    | nil => simp [precedes] at h
    | cons y s =>
      simp only [precedes] at h ⊢
      by_cases h1 : x < y
      · have : ¬ y < x := by omega
        simp [h1, this]
      · by_cases h2 : y < x
        · simp [h1, h2] at h
        · have hxy : x = y := by omega
          subst hxy; simp_all

theorem precedes_trans : ∀ (a b c : List Nat), precedes a b = true → precedes b c = true →
    precedes a c = true := by
  intro a
  induction a with
  | nil => intro b c h1 h2; cases b <;> cases c <;> simp_all [precedes]
  | cons x r ih =>
    intro b c h1 h2
    cases b with
    | nil => simp [precedes] at h1
    | cons y s =>
      cases c with
      | nil => simp [precedes] at h2
      | cons z t =>
        simp only [precedes] at h1 h2 ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have : x < z := by omega
            simp [this]
          · by_cases hzy : z < y
            · simp [hyz, hzy] at h2
            · have : x < z := by omega
              simp [this]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at h1
          · have hxy' : x = y := by omega
            subst hxy'
            simp [hxy] at h1
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hzx : z < x
              · simp [hxz, hzx] at h2
              · have : x = z := by omega
                subst this; simp_all
                exact ih _ _ h1 h2

/-- Insertion of a property into a sorted list. -/
def insertProp {α : Type} (p : List Nat × α) : List (List Nat × α) → List (List Nat × α)
  | [] => [p]
  | q :: r => if precedes q.1 p.1 then q :: insertProp p r else p :: q :: r

/-- 3.2.3 sorting of the properties of one object (insertion sort with `precedes`). -/
def sortProps {α : Type} : List (List Nat × α) → List (List Nat × α)
  | [] => []
  | p :: r => insertProp p (sortProps r)

/-- A list of names is in ascending `precedes` order. -/
def sortedNames : List (List Nat) → Bool
  | [] | [_] => true
  | a :: b :: r => precedes a b && sortedNames (b :: r)

theorem insertProp_length {α : Type} (p : List Nat × α) (l : List (List Nat × α)) :
    (insertProp p l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons q r ih => unfold insertProp; split <;> simp [ih]

theorem sortProps_length {α : Type} (l : List (List Nat × α)) : (sortProps l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p r ih => simp [sortProps, insertProp_length, ih]

/-! ## Canonical serialisation (3.2.1 - 3.2.3) -/

/-- Join serialised parts with "," (3.2.1 "Whitespace between JSON tokens MUST NOT be
emitted"). -/
def joinComma : List (List Nat) → List Nat
  | [] => []
  | [x] => x
  | x :: r => x ++ 0x2C :: joinComma r

mutual
/-- The canonical form of a value as a sequence of code points.  With `sort = false` this is
ECMAScript `JSON.stringify` without whitespace (properties in their given order), which 3.2.2
uses for comparison.  "JSON object properties MUST be sorted recursively"; "JSON array data
MUST also be scanned for the presence of JSON objects ... but array element order MUST NOT be
changed".  The members are serialised first and then sorted by their raw (unescaped) names:
"The sorting process is applied to property name strings in their "raw" (unescaped) form". -/
def serialize (sort : Bool) : JValue → Except JcsError (List Nat)
  | .null => .ok ("null".toList.map Char.toNat)
  | .bool true => .ok ("true".toList.map Char.toNat)
  | .bool false => .ok ("false".toList.map Char.toNat)
  | .number b => serializeNumber b
  | .string u => serializeString u
  | .array xs => do
    let parts ← serializeList sort xs
    pure (0x5B :: joinComma parts ++ [0x5D])
  | .object ps => do
    if !noDupNames (ps.map (·.1)) then throw .duplicateProperty
    let parts ← serializeProps sort ps
    let ordered := if sort then sortProps parts else parts
    pure (0x7B :: joinComma (ordered.map (·.2)) ++ [0x7D])
def serializeList (sort : Bool) : List JValue → Except JcsError (List (List Nat))
  | [] => .ok []
  | x :: r => do
    let a ← serialize sort x
    let b ← serializeList sort r
    pure (a :: b)
def serializeProps (sort : Bool) :
    List (List Nat × JValue) → Except JcsError (List (List Nat × List Nat))
  | [] => .ok []
  | (n, v) :: r => do
    let k ← serializeString n
    let a ← serialize sort v
    let b ← serializeProps sort r
    pure ((n, k ++ 0x3A :: a) :: b)
end

/-- JCS canonical form as code points (3.2.1 - 3.2.3). -/
def canonicalCodePoints (v : JValue) : Except JcsError (List Nat) := serialize true v

/-- 3.2.4 "the result of the preceding step MUST be encoded in UTF-8". -/
def canonicalize (v : JValue) : Except JcsError (List Nat) :=
  (canonicalCodePoints v).map utf8EncodeList

/-- Canonical form as a Lean string (for stating examples). -/
def canonicalString (v : JValue) : Option String :=
  match canonicalCodePoints v with
  | .ok cps => some (String.ofList (cps.map Char.ofNat))
  | .error _ => none

/-- ECMAScript `JSON.stringify` (no sorting), as a string. -/
def stringifyString (v : JValue) : Option String :=
  match serialize false v with
  | .ok cps => some (String.ofList (cps.map Char.ofNat))
  | .error _ => none

/-! ## A reference JSON text parser (RFC 8259; delegated, used for the examples) -/

/-- RFC 8259 `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def skipWs : List Char → List Char
  | c :: r => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then skipWs r else c :: r
  | [] => []

/-- `1*DIGIT` (possibly empty here; callers check). -/
def spanDigits : List Char → List Char × List Char
  | c :: r => if isDIGIT c then let p := spanDigits r; (c :: p.1, p.2) else ([], c :: r)
  | [] => ([], [])

/-- Value of a digit list. -/
def digitsValue (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0

/-- RFC 8259 number `[ minus ] int [ frac ] [ exp ]`, as (negative?, exact value D * 10^E as
digit value D and exponent E). -/
def parseNumberText (l : List Char) : Option ((Bool × Nat × Int) × List Char) :=
  let (neg, l1) := match l with | '-' :: r => (true, r) | _ => (false, l)
  let (intDs, l2) := spanDigits l1
  let intOk := match intDs with
    | [] => false
    | ['0'] => true
    | '0' :: _ => false
    | _ => true
  if !intOk then none else
  let (fracDs, l3, fracOk) := match l2 with
    | '.' :: r => let p := spanDigits r; (p.1, p.2, !p.1.isEmpty)
    | _ => ([], l2, true)
  if !fracOk then none else
  let (expV, l4, expOk) : Int × List Char × Bool := match l3 with
    | e :: r =>
      if e == 'e' || e == 'E' then
        let (sgn, r1) : Int × List Char := match r with
          | '+' :: r' => (1, r') | '-' :: r' => (-1, r') | _ => (1, r)
        let p := spanDigits r1
        (sgn * (digitsValue p.1 : Int), p.2, !p.1.isEmpty)
      else (0, l3, true)
    | [] => (0, [], true)
  if !expOk then none else
  some ((neg, digitsValue (intDs ++ fracDs), expV - fracDs.length), l4)

/-- "the Number value for" a parsed decimal (ECMAScript `JSON.parse`); returns the pattern. -/
def numberOfDecimal (neg : Bool) (d : Nat) (e : Int) : Nat :=
  let r := ratPow10 d e
  numberValueForSigned neg r.1 r.2

/-- Four hex digits of `\uXXXX`. -/
def parseHex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: r =>
    if isHEXDIG a && isHEXDIG b && isHEXDIG c && isHEXDIG d then
      some (((hexVal a * 16 + hexVal b) * 16 + hexVal c) * 16 + hexVal d, r)
    else none
  | _ => none

/-- RFC 8259 string body after the opening quote, to UTF-16 code units (fuel = length). -/
def parseStringBody : Nat → List Char → Option (List Nat × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: r => some ([], r)
  | f + 1, '\\' :: e :: r =>
    let simple : Option Nat := match e with
      | '"' => some 0x22 | '\\' => some 0x5C | '/' => some 0x2F | 'b' => some 0x08
      | 'f' => some 0x0C | 'n' => some 0x0A | 'r' => some 0x0D | 't' => some 0x09
      | _ => none
    match simple with
    | some u => (parseStringBody f r).map fun p => (u :: p.1, p.2)
    | none =>
      if e == 'u' then
        match parseHex4 r with
        | some (u, r') => (parseStringBody f r').map fun p => (u :: p.1, p.2)
        | none => none
      else none
  | f + 1, c :: r =>
    if c.toNat < 0x20 then none
    else (parseStringBody f r).map fun p => (utf16Encode c.toNat ++ p.1, p.2)

mutual
/-- RFC 8259 `value` (fuel = nesting/length bound); `rejectNegZero` implements erratum 7920
("a JSON parser following this specification SHOULD generate an error condition ... when it
encounters -0"). -/
def parseValue (rejectNegZero : Bool) : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | f + 1, l =>
    match skipWs l with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, skipWs r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, skipWs r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, skipWs r)
    | '"' :: r => (parseStringBody (r.length + 1) r).map fun p => (.string p.1, skipWs p.2)
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.array [], skipWs r')
      | r' => (parseElements rejectNegZero f r').map fun p => (.array p.1, p.2)
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.object [], skipWs r')
      | r' => (parseMembers rejectNegZero f r').map fun p => (.object p.1, p.2)
    | l' =>
      match parseNumberText l' with
      | some ((neg, d, e), r) =>
        if rejectNegZero && neg && d == 0 then none
        else some (.number (numberOfDecimal neg d e), skipWs r)
      | none => none
/-- Array elements after `[` (and at least one element). -/
def parseElements (rejectNegZero : Bool) : Nat → List Char → Option (List JValue × List Char)
  | 0, _ => none
  | f + 1, l =>
    match parseValue rejectNegZero f l with
    | some (v, ',' :: r) => (parseElements rejectNegZero f r).map fun p => (v :: p.1, p.2)
    | some (v, ']' :: r) => some ([v], skipWs r)
    | _ => none
/-- Object members after `{` (at least one). -/
def parseMembers (rejectNegZero : Bool) : Nat → List Char →
    Option (List (List Nat × JValue) × List Char)
  | 0, _ => none
  | f + 1, l =>
    match skipWs l with
    | '"' :: r =>
      match parseStringBody (r.length + 1) r with
      | some (k, r1) =>
        match skipWs r1 with
        | ':' :: r2 =>
          match parseValue rejectNegZero f r2 with
          | some (v, ',' :: r3) => (parseMembers rejectNegZero f r3).map fun p => ((k, v) :: p.1, p.2)
          | some (v, '}' :: r3) => some ([(k, v)], skipWs r3)
          | _ => none
        | _ => none
      | none => none
    | _ => none
end

/-- Parse a complete JSON text (RFC 8259 `JSON-text = ws value ws`). -/
def parseJson (t : String) (rejectNegZero : Bool := false) : Option JValue :=
  match parseValue rejectNegZero (t.length + 1) t.toList with
  | some (v, []) => some v
  | _ => none

/-- Parse and canonicalise, as a string. -/
def jcsOfText (t : String) : Option String :=
  match parseJson t with
  | some v => canonicalString v
  | none => none

/-! ## 5 Security considerations: the verification sequence -/

/-- 5: "applications MUST perform the following operations before acting upon received data:
1. Parse the JSON data and verify that it adheres to I-JSON.  2. Verify the data for
correctness according to the conventions defined by the ecosystem ...  3. Verify the
signature.  If any of these steps fail, the operation in progress MUST be aborted."  The
ecosystem check and the signature check are parameters. -/
def verifyReceived (ecosystemOk : JValue → Bool) (signatureOk : JValue → List Nat → Bool)
    (text : String) : Bool :=
  match parseJson text with
  | none => false
  | some v =>
    IJson v && ecosystemOk v &&
    match canonicalize v with
    | .ok bytes => signatureOk v bytes
    | .error _ => false

end Owl2Verify.SemWeb.Full.WebRfcs.Jcs
