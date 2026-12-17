/-!
  LeanSemanticWeb.Specs.VcExtras.Common

  Shared basis for the translation of three documents of the Verifiable Credentials / DID
  family (Bitstring Status List v1.0, DID Resolution, Securing Verifiable Credentials using
  JOSE and COSE):

  * a small JSON value type (`Json`), used for credentials, DID documents, metadata structures
    and JOSE headers.  Numbers are integers only (the documents never need fractions; the DID
    Resolution note in section 6 even advises against non-integers);
  * bytes as `List Nat` (each element below 256), bits as `List Bool`, and the bit layout of
    Bitstring Status List section 2.2 / 7.1 (index 0 is the left-most, i.e. most significant,
    bit of the first byte);
  * base64url without padding (RFC 4648 section 5), hexadecimal, and the `u` prefix of
    Multibase, as executable reference functions on character lists;
  * Problem Details objects (RFC 9457), used by all three documents for errors.

  Everything is structurally recursive on lists so that `decide` can evaluate it.
  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.VcExtras

/-! ## Decidable equality of `Except` (for the checks) -/

instance instDecEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .error x, .error y =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-! ## JSON values -/

/-- A JSON value (RFC 8259 / Infra), with integer numbers only. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json

/-- Look up a member of an object (first occurrence). -/
def get? : Json → String → Option Json
  | obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

/-- Does the object have member `k`? -/
def has (j : Json) (k : String) : Bool := (j.get? k).isSome

/-- The string inside a `str`. -/
def asStr? : Json → Option String
  | str s => some s
  | _ => none

/-- The integer inside a `num`. -/
def asInt? : Json → Option Int
  | num n => some n
  | _ => none

/-- The elements of an `arr`. -/
def asArr? : Json → Option (List Json)
  | arr xs => some xs
  | _ => none

/-- The boolean inside a `bool`. -/
def asBool? : Json → Option Bool
  | bool b => some b
  | _ => none

/-- Is it an object? -/
def isObj : Json → Bool
  | obj _ => true
  | _ => false

/-- A string member. -/
def getStr? (j : Json) (k : String) : Option String := (j.get? k).bind asStr?

/-- Set (replace or append) a member of an object; other values are returned unchanged. -/
def set (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | obj kvs =>
      if kvs.any (fun p => p.1 == k) then
        obj (kvs.map (fun p => if p.1 == k then (k, v) else p))
      else obj (kvs ++ [(k, v)])
  | other => other

/-- Remove a member of an object. -/
def erase (j : Json) (k : String) : Json :=
  match j with
  | obj kvs => obj (kvs.filter (fun p => !(p.1 == k)))
  | other => other

/-- A value that is "a string or an array of strings", read as a list of strings
(`none` if it is neither, or if an array element is not a string). -/
def strOrStrs? : Json → Option (List String)
  | str s => some [s]
  | arr xs => xs.mapM asStr?
  | _ => none

/-- The `type` of an object read as a list of strings (a string or an array of strings). -/
def types (j : Json) : List String :=
  match j.get? "type" with
  | some t => (strOrStrs? t).getD []
  | none => []

mutual
/-- Structural Boolean equality of JSON values (member order matters). -/
def beq : Json → Json → Bool
  | null, null => true
  | bool a, bool b => a == b
  | num a, num b => a == b
  | str a, str b => a == b
  | arr xs, arr ys => beqL xs ys
  | obj xs, obj ys => beqO xs ys
  | _, _ => false
/-- Equality of lists of values. -/
def beqL : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqL xs ys
  | _, _ => false
/-- Equality of member lists. -/
def beqO : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => k == l && beq x y && beqO xs ys
  | _, _ => false
end

theorem has_obj (kvs : List (String × Json)) (e : String) :
    (obj kvs).has e = kvs.any (fun p => p.1 == e) := by
  induction kvs with
  | nil => rfl
  | cons p ps ih =>
      simp only [has, get?, List.find?_cons, List.any_cons] at ih ⊢
      by_cases hp : (p.1 == e) = true
      · simp [hp]
      · simp only [hp, Bool.false_or]; simpa using ih

theorem any_map_set (kvs : List (String × Json)) (k e : String) (v : Json) (h : k ≠ e) :
    (kvs.map (fun p => if p.1 == k then (k, v) else p)).any (fun p => p.1 == e)
      = kvs.any (fun p => p.1 == e) := by
  induction kvs with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.any_cons, ih]
      by_cases hk : (p.1 == k) = true
      · have : p.1 = k := by simpa using hk
        simp [hk, this, h]
      · simp [hk]

/-- Setting member `k` does not change whether member `e ≠ k` is present. -/
theorem has_set_ne (j : Json) (k e : String) (v : Json) (h : k ≠ e) :
    (j.set k v).has e = j.has e := by
  cases j with
  | obj kvs =>
      simp only [set]
      split
      · rw [has_obj, has_obj, any_map_set _ _ _ _ h]
      · rw [has_obj, has_obj, List.any_append]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        have : (k == e) = false := by simp [h]
        rw [this, Bool.or_false]
  | _ => rfl

/-- The member names of an object. -/
def keys : Json → List String
  | obj kvs => kvs.map (·.1)
  | _ => []

end Json

/-! ## Character-list helpers -/

/-- Split a character list at every occurrence of `sep`. -/
def splitL (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c = sep then [] :: splitL sep cs
      else match splitL sep cs with
        | [] => [[c]]
        | w :: ws => (c :: w) :: ws

/-- Split a string at every occurrence of `sep`. -/
def splitS (sep : Char) (s : String) : List String :=
  (splitL sep s.toList).map String.ofList

/-- Split at the first character satisfying `p`. -/
def breakAt (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then ([], c :: cs) else
      let r := breakAt p cs
      (c :: r.1, r.2)

/-- Is `p` a prefix of `l`? -/
def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

/-- String prefix test on character lists. -/
def startsWithS (s p : String) : Bool := isPrefixL p.toList s.toList

/-- Is every character ASCII (code below 128)? -/
def isAsciiS (s : String) : Bool := s.toList.all (fun c => c.toNat < 128)

/-- Decimal digit value. -/
def decDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Parse a non-empty string of decimal digits (helper, accumulating). -/
def parseDecAux : Nat → List Char → Option Nat
  | acc, [] => some acc
  | acc, c :: cs => match decDigit? c with
    | some d => parseDecAux (acc * 10 + d) cs
    | none => none

/-- Parse "an arbitrary size integer greater than or equal to 0, expressed as a string in base
10" (Bitstring Status List 2.1): a non-empty string of ASCII digits. -/
def parseDec (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseDecAux 0 cs

/-- Hexadecimal digit value (either case). -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse hexadecimal digits (helper). -/
def parseHexAux : Nat → List Char → Option Nat
  | acc, [] => some acc
  | acc, c :: cs => match hexDigit? c with
    | some d => parseHexAux (acc * 16 + d) cs
    | none => none

/-- "a string representing the hexadecimal value of the status prefixed with 0x"
(Bitstring Status List 2.1, `statusMessage`): `0x` followed by at least one hex digit. -/
def parseHex0x (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: d :: ds => parseHexAux 0 (d :: ds)
  | _ => none

/-- Hex byte string (two digits per byte) to bytes. -/
def hexBytes : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: rest => do
      let x ← hexDigit? a
      let y ← hexDigit? b
      let r ← hexBytes rest
      pure ((x * 16 + y) :: r)
  | [_] => none

/-! ## Bytes and bits -/

/-- Bytes: natural numbers below 256. -/
abbrev Bytes := List Nat

/-- The 8 bits of a byte, most significant first (Bitstring Status List 7.1: index 0 is the
left-most bit of the first byte). -/
def byteBits (b : Nat) : List Bool :=
  [b / 128 % 2 == 1, b / 64 % 2 == 1, b / 32 % 2 == 1, b / 16 % 2 == 1,
   b / 8 % 2 == 1, b / 4 % 2 == 1, b / 2 % 2 == 1, b % 2 == 1]

/-- The byte made of 8 bits, most significant first. -/
def bitsByte (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 128 else 0) + (if b1 then 64 else 0) + (if b2 then 32 else 0) +
  (if b3 then 16 else 0) + (if b4 then 8 else 0) + (if b5 then 4 else 0) +
  (if b6 then 2 else 0) + (if b7 then 1 else 0)

/-- Unpack bytes to a bitstring (left-most bit first). -/
def unpack : Bytes → List Bool
  | [] => []
  | b :: bs => byteBits b ++ unpack bs

/-- Pack a bitstring into bytes, 8 bits at a time; an incomplete final group is dropped
(the bitstrings of the documents are whole bytes). -/
def pack : List Bool → Bytes
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      bitsByte b0 b1 b2 b3 b4 b5 b6 b7 :: pack rest
  | _ => []

theorem byteBits_bitsByte (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    byteBits (bitsByte b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> decide

theorem length_unpack (bs : Bytes) : (unpack bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [unpack, byteBits, ih]; omega

/-- Unpacking a packed bitstring whose length is a multiple of 8 gives it back. -/
theorem unpack_pack : ∀ (l : List Bool), l.length % 8 = 0 → unpack (pack l) = l
  | [], _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h => by
      have h' : rest.length % 8 = 0 := by simp at h; omega
      simp only [pack, unpack, byteBits_bitsByte, unpack_pack rest h']
      rfl
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => by simp at h

theorem length_pack : ∀ (l : List Bool), l.length % 8 = 0 → (pack l).length * 8 = l.length
  | [], _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h => by
      have h' : rest.length % 8 = 0 := by simp at h; omega
      have := length_pack rest h'
      simp only [pack, List.length_cons]
      omega
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => by simp at h

theorem bitsByte_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : bitsByte b0 b1 b2 b3 b4 b5 b6 b7 < 256 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> decide

/-- Packed bitstrings are bytes. -/
theorem pack_bytes : ∀ (l : List Bool), ∀ x ∈ pack l, x < 256
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, x, hx => by
      simp only [pack, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx; exact bitsByte_lt ..
      · exact pack_bytes rest x hx
  | [], _, hx | [_], _, hx | [_, _], _, hx | [_, _, _], _, hx | [_, _, _, _], _, hx
  | [_, _, _, _, _], _, hx | [_, _, _, _, _, _], _, hx | [_, _, _, _, _, _, _], _, hx => by
      simp [pack] at hx

/-! ## base64url without padding (RFC 4648 section 5) -/

/-- The base64url alphabet. -/
def b64uAlphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- Value of a base64url character. -/
def b64uVal (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '-' then some 62
  else if c = '_' then some 63
  else none

/-- Character of a 6-bit value. -/
def b64uChar (n : Nat) : Char := b64uAlphabet.getD n 'A'

/-- Decode base64url without padding.  A final group of 2 or 3 characters gives 1 or 2
bytes; a final group of 1 character is invalid.  (Non-zero trailing bits are accepted; RFC
4648 section 3.5 lets decoders reject them.) -/
def b64uDecode : List Char → Option Bytes
  | [] => some []
  | [_] => none
  | [a, b] => do
      let x ← b64uVal a; let y ← b64uVal b
      pure [(x * 4 + y / 16) % 256]
  | [a, b, c] => do
      let x ← b64uVal a; let y ← b64uVal b; let z ← b64uVal c
      pure [(x * 4 + y / 16) % 256, (y % 16 * 16 + z / 4) % 256]
  | a :: b :: c :: d :: rest => do
      let x ← b64uVal a; let y ← b64uVal b; let z ← b64uVal c; let w ← b64uVal d
      let r ← b64uDecode rest
      pure ((x * 4 + y / 16) % 256 :: (y % 16 * 16 + z / 4) % 256 :: (z % 4 * 64 + w) % 256 :: r)

/-- Encode bytes as base64url without padding. -/
def b64uEncode : Bytes → List Char
  | [] => []
  | [x] => [b64uChar (x / 4), b64uChar (x % 4 * 16)]
  | [x, y] => [b64uChar (x / 4), b64uChar (x % 4 * 16 + y / 16), b64uChar (y % 16 * 4)]
  | x :: y :: z :: rest =>
      b64uChar (x / 4) :: b64uChar (x % 4 * 16 + y / 16) :: b64uChar (y % 16 * 4 + z / 64) ::
        b64uChar (z % 64) :: b64uEncode rest

/-- UTF-8 bytes of an ASCII string (enough for the base64url examples, all ASCII JSON). -/
def asciiBytes (s : String) : Bytes := s.toList.map Char.toNat

theorem b64uVal_b64uChar_fin : ∀ n : Fin 64, b64uVal (b64uChar n.val) = some n.val := by
  decide +kernel

theorem b64uVal_b64uChar (n : Nat) (h : n < 64) : b64uVal (b64uChar n) = some n :=
  b64uVal_b64uChar_fin ⟨n, h⟩

/-- base64url decoding undoes encoding (RFC 4648 section 5, no padding). -/
theorem b64uDecode_b64uEncode : ∀ b : Bytes, (∀ x ∈ b, x < 256) →
    b64uDecode (b64uEncode b) = some b
  | [], _ => rfl
  | [x], h => by
      have hx := h x (by simp)
      simp only [b64uEncode, b64uDecode, b64uVal_b64uChar (x / 4) (by omega),
        b64uVal_b64uChar (x % 4 * 16) (by omega)]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        List.cons.injEq, and_true]
      omega
  | [x, y], h => by
      have hx := h x (by simp); have hy := h y (by simp)
      simp only [b64uEncode, b64uDecode, b64uVal_b64uChar (x / 4) (by omega),
        b64uVal_b64uChar (x % 4 * 16 + y / 16) (by omega),
        b64uVal_b64uChar (y % 16 * 4) (by omega)]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        List.cons.injEq, and_true]
      omega
  | x :: y :: z :: rest, h => by
      have hx := h x (by simp); have hy := h y (by simp); have hz := h z (by simp)
      have hr : ∀ w ∈ rest, w < 256 := fun w hw => h w (by simp [hw])
      simp only [b64uEncode, b64uDecode, b64uVal_b64uChar (x / 4) (by omega),
        b64uVal_b64uChar (x % 4 * 16 + y / 16) (by omega),
        b64uVal_b64uChar (y % 16 * 4 + z / 64) (by omega),
        b64uVal_b64uChar (z % 64) (by omega), b64uDecode_b64uEncode rest hr]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        List.cons.injEq, and_true]
      omega

/-! ## Multibase and GZIP as parameters -/

/-- Multibase (draft-multiformats-multibase), the encoding Bitstring Status List 2.2 uses for
`encodedList`: "Multibase-encoded base64url (with no padding)".  Only the two operations the
document uses are fields; `decode_encode` is the property the Bitstring Expansion algorithm
relies on to undo the Bitstring Generation algorithm. -/
structure Multibase where
  encode : Bytes → String
  decode : String → Option Bytes
  decode_encode : ∀ b : Bytes, (∀ x ∈ b, x < 256) → decode (encode b) = some b

/-- Reference Multibase base64url decoding: the prefix character `u` followed by base64url
without padding (the multibase table entry for `base64url`). -/
def mbDecodeRef (s : String) : Option Bytes :=
  match s.toList with
  | 'u' :: rest => b64uDecode rest
  | _ => none

/-- Reference Multibase base64url encoding. -/
def mbEncodeRef (b : Bytes) : String := String.ofList ('u' :: b64uEncode b)

/-- The reference Multibase base64url codec as an instance of the parameter. -/
def mbRef : Multibase where
  encode := mbEncodeRef
  decode := mbDecodeRef
  decode_encode := by
    intro b hb
    simp only [mbEncodeRef, mbDecodeRef, String.toList_ofList]
    exact b64uDecode_b64uEncode b hb

/-- GZIP (RFC 1952) as a parameter: compression and decompression of byte strings, with the
round-trip law the Bitstring Expansion algorithm relies on. -/
structure Gzip where
  compress : Bytes → Bytes
  decompress : Bytes → Option Bytes
  compress_bytes : ∀ b : Bytes, ∀ x ∈ compress b, x < 256
  decompress_compress : ∀ b : Bytes, (∀ x ∈ b, x < 256) → decompress (compress b) = some b

/-- RFC 1952 section 2.3: a member starts with ID1 = 31, ID2 = 139 and CM = 8 (deflate). -/
def gzipHeaderOk : Bytes → Bool
  | 31 :: 139 :: 8 :: _ => true
  | _ => false

/-- RFC 1952 section 2.3.1: ISIZE, the last four bytes, little-endian, is the size of the
original input modulo 2^32. -/
def gzipISize (b : Bytes) : Option Nat :=
  match b.reverse with
  | d :: c :: b' :: a :: _ => some (a + 256 * b' + 65536 * c + 16777216 * d)
  | _ => none

/-! ## Problem Details (RFC 9457) -/

/-- A Problem Details object; only the members the three documents constrain. -/
structure ProblemDetails where
  type : String
  title : Option String := none
  detail : Option String := none
  deriving DecidableEq, Repr

/-- As a JSON object. -/
def ProblemDetails.toJson (p : ProblemDetails) : Json :=
  .obj ([("type", .str p.type)] ++
    (match p.title with | some t => [("title", .str t)] | none => []) ++
    (match p.detail with | some d => [("detail", .str d)] | none => []))

end LeanSemanticWeb.Specs.VcExtras
