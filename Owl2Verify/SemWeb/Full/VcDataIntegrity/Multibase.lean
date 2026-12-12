import Owl2Verify.SemWeb.Full.VcDataIntegrity.Basic

/-!
# Controlled Identifiers v1.0: Multibase, Multihash, Multikey, base encoding

The Data Integrity specification delegates these to Controlled Identifiers v1.0 [CID]
("The value MUST use a header and encoding as described in Section 2.4 Multibase of the
Controlled Identifiers v1.0 specification", DI 2.1 `proofValue`; `digestMultibase`, DI 2.3).

* CID 3.1 Base Encode and 3.2 Base Decode, transcribed step by step (integer arithmetic,
  arrays as lists, loops as structural recursion).
* CID 2.4 Multibase header table (`u`, `z`), encode and decode.
* RFC 4648 section 5 base64url without padding (bit-grouping), which the ECDSA-SD algorithms
  and their test vectors use; it differs from CID 3.1 applied to base 64 (Observation).
* CID 2.5 Multihash table, unsigned varints, encode and decode.
* CID 2.2.2 Multikey public and secret key header tables.
* CID 4.3.1 the `multibase` datatype.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-! ## CID 3.1 Base Encode -/

/-- Number of base-`b` digits of `x` (`x ≥ 1`), i.e. `⌊log_b x⌋ + 1`; fuel `x` (each step
divides by `b ≥ 2`). -/
def digitCount (b : Nat) (x : Nat) : Nat :=
  go x x
where
  go : Nat → Nat → Nat
    | 0, _ => 1
    | f + 1, y => if Nat.blt y b then 1 else 1 + go f (y / b)

/-- CID 3.1 step 3 / 3.2 step 4: "dividing log(256) by log(targetBase) and then multiplying
the length of bytes minus the leading zeroes. Add 1".  Computed exactly as the number of
base-`to` digits of `from ^ n` (which is `⌊n · log from / log to⌋ + 1`), since the section
requires integer arithmetic (Observation 9). -/
def expandedSize (fromBase toBase n : Nat) : Nat := digitCount toBase (fromBase ^ n)

/-- CID 3.1 step 4.2, the base-expansion loop for one input byte: "Perform the following loop
as long as carry does not equal 0 or i is less than length, and basePosition does not equal
-1".  `pos1` is `basePosition + 1` (so `0` stands for `-1`); returns the array and `i`. -/
def baseExpand (targetBase length : Nat) : List Nat → Nat → Nat → Nat → List Nat × Nat
  | bv, _, i, 0 => (bv, i)
  | bv, carry, i, p + 1 =>
    if carry != 0 || Nat.blt i length then
      -- 4.2.1 "Multiply the value in baseValue[basePosition] by 256 and add it to carry."
      let c := carry + 256 * bv.getD p 0
      -- 4.2.2, 4.2.3, 4.2.4
      baseExpand targetBase length (bv.set p (c % targetBase)) (c / targetBase) (i + 1) p
    else (bv, i)

/-- CID 3.1 step 4: process each byte from offset `begin`, carrying `baseValue` and
`length`. -/
def baseEncodeLoop (targetBase size : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | [], bv, length => (bv, length)
  | byte :: rest, bv, length =>
    let (bv', i) := baseExpand targetBase length bv byte 0 size
    baseEncodeLoop targetBase size rest bv' i

/-- CID 3.1 step 5: skip leading zeros of `baseValue` from `pos`. -/
def skipZeros (bv : List Nat) (size : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | f + 1, pos => if pos != size && bv.getD pos 0 == 0 then skipZeros bv size f (pos + 1) else pos

/-- CID 3.1 Base Encode: inputs `bytes`, `targetBase`, `baseAlphabet`; output the
base-encoded string (as characters). -/
def baseEncode (bytes : Bytes) (targetBase : Nat) (baseAlphabet : List Char) : List Char :=
  -- steps 1-2
  let zeroes := (bytes.takeWhile (· == 0)).length
  let rest := bytes.drop zeroes
  -- step 3
  let size := expandedSize 256 targetBase rest.length
  let baseValue := List.replicate size 0
  -- step 4
  let (bv, length) := baseEncodeLoop targetBase size rest baseValue 0
  -- step 5
  let pos := skipZeros bv size size (size - length)
  -- step 6
  let first := baseAlphabet.headD ' '
  -- step 7
  List.replicate zeroes first ++ ((bv.drop pos).take (size - pos)).map (fun d => baseAlphabet.getD d ' ')

/-! ## CID 3.2 Base Decode -/

/-- CID 3.2 step 5.2, the base-decoding loop for one character (`pos1` is `byteOffset+1`). -/
def baseContract (sourceBase decodedLength : Nat) : List Nat → Nat → Nat → Nat → List Nat × Nat
  | db, _, i, 0 => (db, i)
  | db, carry, i, p + 1 =>
    if carry != 0 || Nat.blt i decodedLength then
      -- 5.2.1 "Add the result of multiplying sourceBase by decodedBytes[byteOffset] to carry."
      let c := carry + sourceBase * db.getD p 0
      baseContract sourceBase decodedLength (db.set p (c % 256)) (c / 256) (i + 1) p
    else (db, i)

/-- CID 3.2 step 1: `baseMap`, the position of a character in the alphabet.  Modelling note:
a character outside the alphabet makes decoding fail (`none`); the algorithm does not say what
happens then (the JavaScript of Example 19 would compute with `undefined`). -/
def baseMapLookup (alphabet : List Char) (c : Char) : Option Nat :=
  let i := alphabet.idxOf c
  if Nat.blt i alphabet.length then some i else none

def baseDecodeLoop (sourceBase size : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | [], db, len => (db, len)
  | v :: rest, db, len =>
    let (db', i) := baseContract sourceBase len db v 0 size
    baseDecodeLoop sourceBase size rest db' i

/-- CID 3.2 Base Decode: inputs `sourceEncoding`, `sourceBase`, `baseAlphabet`; output the
decoded bytes.  Step 8 is read as in the JavaScript of Example 19 (copy starting at offset
`zeroes`), not "plus 1" (Observation 10). -/
def baseDecode (sourceEncoding : List Char) (sourceBase : Nat) (baseAlphabet : List Char) :
    Option Bytes := do
  -- steps 1-3
  let z := baseAlphabet.headD ' '
  let zeroes := (sourceEncoding.takeWhile (· == z)).length
  let rest := sourceEncoding.drop zeroes
  let vals ← rest.mapM (baseMapLookup baseAlphabet)
  -- step 4
  let size := expandedSize sourceBase 256 rest.length
  -- step 5
  let (db, decodedLength) := baseDecodeLoop sourceBase size vals (List.replicate size 0) 0
  -- step 6
  let off := skipZeros db size size (size - decodedLength)
  -- steps 7-8
  pure (List.replicate zeroes 0 ++ (db.drop off).take (size - off))

/-! ## CID 2.4 Multibase -/

/-- "The base-64-url-no-pad alphabet ... ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_" -/
def base64urlAlphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- "The base-58-btc alphabet ... 123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz" -/
def base58btcAlphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- The normative rows of the Multibase header table. -/
inductive MultibaseHeader where
  | u  -- base-64-url-no-pad
  | z  -- base-58-btc
  deriving DecidableEq, Repr

def MultibaseHeader.char : MultibaseHeader → Char | .u => 'u' | .z => 'z'
def MultibaseHeader.base : MultibaseHeader → Nat | .u => 64 | .z => 58
def MultibaseHeader.alphabet : MultibaseHeader → List Char
  | .u => base64urlAlphabet | .z => base58btcAlphabet

def MultibaseHeader.ofChar? : Char → Option MultibaseHeader
  | 'u' => some .u | 'z' => some .z | _ => none

/-- CID 2.4: "To base-encode a binary value into a Multibase string, an implementation MUST
apply the algorithm in Section 3.1 Base Encode ... ensuring to prepend the associated
Multibase header". -/
def multibaseEncode (h : MultibaseHeader) (b : Bytes) : String :=
  String.ofList (h.char :: baseEncode b h.base h.alphabet)

/-- CID 2.4: "To base-decode a Multibase string, an implementation MUST apply the algorithm in
Section 3.2 Base Decode to the string following the first character". -/
def multibaseDecode (s : String) : Option (MultibaseHeader × Bytes) :=
  match s.toList with
  | c :: rest => do
    let h ← MultibaseHeader.ofChar? c
    let b ← baseDecode rest h.base h.alphabet
    pure (h, b)
  | [] => none

/-- base58-btc Multibase decoding (the `z` header is required). -/
def base58MultibaseDecode (s : String) : Option Bytes :=
  match multibaseDecode s with
  | some (.z, b) => some b
  | _ => none

/-- The lexical check of a Multibase string: a known header and alphabet characters. -/
def isMultibase (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    match MultibaseHeader.ofChar? c with
    | some h => rest.all (fun x => h.alphabet.contains x)
    | none => false
  | [] => false

/-! ## RFC 4648 base64url without padding (bit grouping) -/

def b64Groups : Bytes → List Char
  | a :: b :: c :: r =>
    let n := a * 65536 + b * 256 + c
    [n / 262144, (n / 4096) % 64, (n / 64) % 64, n % 64].map (base64urlAlphabet.getD · ' ')
      ++ b64Groups r
  | [a, b] =>
    let n := a * 1024 + b * 4
    [n / 4096, (n / 64) % 64, n % 64].map (base64urlAlphabet.getD · ' ')
  | [a] =>
    let n := a * 16
    [n / 64, n % 64].map (base64urlAlphabet.getD · ' ')
  | _ => []
termination_by b => b.length

/-- RFC 4648 section 5 base64url encoding without `=` padding. -/
def base64urlNoPadEncode (b : Bytes) : String := String.ofList (b64Groups b)

def b64Ungroup : List Nat → Option Bytes
  | a :: b :: c :: d :: r => do
    let n := ((a * 64 + b) * 64 + c) * 64 + d
    let t ← b64Ungroup r
    pure ([n / 65536, (n / 256) % 256, n % 256] ++ t)
  | [a, b, c] =>
    let n := (a * 64 + b) * 64 + c
    if n % 4 == 0 then some [n / 1024, (n / 4) % 256] else none
  | [a, b] =>
    let n := a * 64 + b
    if n % 16 == 0 then some [n / 16] else none
  | [] => some []
  | _ => none
termination_by l => l.length

/-- RFC 4648 section 5 base64url decoding without padding (non-canonical trailing bits and a
length of 1 modulo 4 are rejected). -/
def base64urlNoPadDecode (s : List Char) : Option Bytes := do
  let vs ← s.mapM (baseMapLookup base64urlAlphabet)
  b64Ungroup vs

/-! ## Unsigned varints (multiformats unsigned-varint, used by Multihash and Multikey) -/

def varintEncode (n : Nat) : Bytes :=
  go n n
where
  go : Nat → Nat → Bytes
    | 0, m => [m % 128]
    | f + 1, m => if Nat.blt m 128 then [m] else (m % 128 + 128) :: go f (m / 128)

/-- Decode one varint at the front of a byte sequence; returns the value and the rest. -/
def varintDecode : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: r =>
    if Nat.blt b 128 then some (b, r)
    else do
      let (v, r') ← varintDecode r
      pure (b - 128 + 128 * v, r')

/-! ## CID 2.5 Multihash -/

/-- The normative rows of the Multihash table. -/
inductive MultihashAlg where
  | sha2_256 | sha2_384 | sha3_256 | sha3_384
  deriving DecidableEq, Repr

/-- "Multihash Header" column. -/
def MultihashAlg.header : MultihashAlg → Nat
  | .sha2_256 => 0x12 | .sha2_384 => 0x20 | .sha3_256 => 0x16 | .sha3_384 => 0x15

/-- Output size in bytes ("SHA-2 with 256 bits (32 bytes) of output" etc.). -/
def MultihashAlg.size : MultihashAlg → Nat
  | .sha2_256 => 32 | .sha2_384 => 48 | .sha3_256 => 32 | .sha3_384 => 48

def MultihashAlg.all : List MultihashAlg := [.sha2_256, .sha2_384, .sha3_256, .sha3_384]

def MultihashAlg.ofHeader? (h : Nat) : Option MultihashAlg :=
  MultihashAlg.all.find? (·.header == h)

/-- CID 2.5: "concatenate the associated Multihash header (encoded as a varint), the
cryptographic digest length in bytes (encoded as a varint), and the cryptographic digest
value, in that order." -/
def multihashEncode (alg : MultihashAlg) (digest : Bytes) : Bytes :=
  varintEncode alg.header ++ varintEncode digest.length ++ digest

/-- CID 2.5 decoding: remove the header, remove the length, and extract the digest "which
MUST match the expected output length associated with the Multihash header as well as the
output length provided in the Multihash value itself".  Modelling note: only the four
normative headers are accepted ("Other Multihash encoding values MAY be used"). -/
def multihashDecode (b : Bytes) : Option (MultihashAlg × Bytes) := do
  let (h, r) ← varintDecode b
  let alg ← MultihashAlg.ofHeader? h
  let (len, d) ← varintDecode r
  if d.length == len && len == alg.size then some (alg, d) else none

/-- DI 2.3: "each of which is a Multibase-encoded Multihash value". -/
def isMultibaseMultihash (s : String) : Bool :=
  match multibaseDecode s with
  | some (_, b) => (multihashDecode b).isSome
  | none => false

/-! ## CID 2.2.2 Multikey -/

/-- Key types of the two Multikey tables. -/
inductive KeyType where
  | p256 | p384 | ed25519 | bls12_381_g2 | sm2
  deriving DecidableEq, Repr

def KeyType.all : List KeyType := [.p256, .p384, .ed25519, .bls12_381_g2, .sm2]

/-- Public key table: multicodec value (whose varint is the two-byte prefix) and key length.
"0x8024 (the varint expression of 0x1200) followed by the 33-byte compressed public key" etc. -/
def KeyType.publicCodec : KeyType → Nat
  | .p256 => 0x1200 | .p384 => 0x1201 | .ed25519 => 0xed | .bls12_381_g2 => 0xeb | .sm2 => 0x1206

/-- The two-byte prefixes exactly as written in the public key table. -/
def KeyType.publicPrefix : KeyType → Bytes
  | .p256 => [0x80, 0x24] | .p384 => [0x81, 0x24] | .ed25519 => [0xed, 0x01]
  | .bls12_381_g2 => [0xeb, 0x01] | .sm2 => [0x86, 0x24]

def KeyType.publicLen : KeyType → Nat
  | .p256 => 33 | .p384 => 49 | .ed25519 => 32 | .bls12_381_g2 => 96 | .sm2 => 33

/-- Secret key table: multicodec value and data length ("0x8626 (the varint expression of
0x1306) followed by the 32-byte secret key data" etc.).  The BLS12-381 row is transcribed as
written: "followed by the 96-byte compressed public key data" (Observation 11). -/
def KeyType.secretCodec : KeyType → Nat
  | .p256 => 0x1306 | .p384 => 0x1307 | .ed25519 => 0x1300 | .bls12_381_g2 => 0x130a | .sm2 => 0x1310

def KeyType.secretPrefix : KeyType → Bytes
  | .p256 => [0x86, 0x26] | .p384 => [0x87, 0x26] | .ed25519 => [0x80, 0x26]
  | .bls12_381_g2 => [0x80, 0x30] | .sm2 => [0x90, 0x26]

def KeyType.secretLen : KeyType → Nat
  | .p256 => 32 | .p384 => 48 | .ed25519 => 32 | .bls12_381_g2 => 96 | .sm2 => 32

/-- The total lengths stated in the tables ("The resulting 35-byte value" etc.). -/
def KeyType.publicTotal : KeyType → Nat
  | .p256 => 35 | .p384 => 51 | .ed25519 => 34 | .bls12_381_g2 => 98 | .sm2 => 35

def KeyType.secretTotal : KeyType → Nat
  | .p256 => 34 | .p384 => 50 | .ed25519 => 34 | .bls12_381_g2 => 98 | .sm2 => 34

/-- Encode a public key as a Multikey `publicKeyMultibase` value. -/
def multikeyEncodePublic (k : KeyType) (key : Bytes) : String :=
  multibaseEncode .z (k.publicPrefix ++ key)

def multikeyEncodeSecret (k : KeyType) (key : Bytes) : String :=
  multibaseEncode .z (k.secretPrefix ++ key)

/-- Errors of Multikey decoding.  "Implementations that adhere to this specification will
raise errors in the event of a Multikey header value that is not in the public key header
table above, or when reading a Multikey value that is expected to be a public key ... that
does not start with a known public key header." -/
inductive MultikeyError where
  | notBase58
  | unknownHeader
  | secretKeyHeader
  | wrongLength
  deriving DecidableEq, Repr

/-- Decode a `publicKeyMultibase` value expected to be a public key. -/
def multikeyDecodePublic (s : String) : Except MultikeyError (KeyType × Bytes) :=
  match base58MultibaseDecode s with
  | none => .error .notBase58
  | some b =>
    match KeyType.all.find? (fun k => k.publicPrefix.isPrefixOf b) with
    | some k =>
      if b.length == k.publicPrefix.length + k.publicLen then .ok (k, b.drop 2)
      else .error .wrongLength
    | none =>
      if KeyType.all.any (fun k => k.secretPrefix.isPrefixOf b) then .error .secretKeyHeader
      else .error .unknownHeader

/-- Decode a `secretKeyMultibase` value. -/
def multikeyDecodeSecret (s : String) : Except MultikeyError (KeyType × Bytes) :=
  match base58MultibaseDecode s with
  | none => .error .notBase58
  | some b =>
    match KeyType.all.find? (fun k => k.secretPrefix.isPrefixOf b) with
    | some k =>
      if b.length == k.secretPrefix.length + k.secretLen then .ok (k, b.drop 2)
      else .error .wrongLength
    | none => .error .unknownHeader

/-! ## CID 4.3.1 The `multibase` datatype -/

/-- "https://w3id.org/security#multibase" -/
def multibaseDatatypeIri : String := "https://w3id.org/security#multibase"

/-- Lexical space: "Any string that starts with a Multibase header and the rest of the
characters consist of allowable characters in the respective base-encoding alphabet." -/
def multibaseLexical (s : String) : Bool := isMultibase s

/-- Value space "The standard mathematical concept of all integer numbers"; the
lexical-to-value mapping base-decodes and reads the bytes as a (big-endian) number.
Modelling note: the decoded bytes are read big-endian; leading zero bytes are lost in the
value space (Observation 12). -/
def multibaseLexToValue (s : String) : Option Int :=
  (multibaseDecode s).map (fun p => Int.ofNat p.2.toNat)

/-! ## Checks -/

/-- Each two-byte public prefix is the varint expression of its multicodec value. -/
theorem publicPrefix_is_varint :
    KeyType.all.all (fun k => k.publicPrefix == varintEncode k.publicCodec) = true := by decide

/-- Each two-byte secret prefix is the varint expression of its multicodec value, except the
BLS12-381 row. -/
theorem secretPrefix_is_varint :
    [KeyType.p256, .p384, .ed25519, .sm2].all
      (fun k => k.secretPrefix == varintEncode k.secretCodec) = true := by decide

/-- The BLS12-381 secret key row says "0x8030 (the varint expression of 0x130a)", but the
varint expression of `0x130a` is `0x8a26`; `0x8030` is the varint of `0x1800`
(Observation 11). -/
theorem bls_secret_prefix_not_varint :
    varintEncode KeyType.bls12_381_g2.secretCodec = [0x8a, 0x26] ∧
    varintEncode 0x1800 = KeyType.bls12_381_g2.secretPrefix := by decide

/-- The stated total lengths are prefix plus key data. -/
theorem multikey_totals :
    KeyType.all.all (fun k => k.publicTotal == 2 + k.publicLen && k.secretTotal == 2 + k.secretLen)
      = true := by decide

/-- No public prefix is a secret prefix. -/
theorem multikey_prefixes_disjoint :
    KeyType.all.all (fun k => KeyType.all.all (fun k' => k.publicPrefix != k'.secretPrefix)) = true := by
  decide

end Owl2Verify.SemWeb.Full.VcDataIntegrity
