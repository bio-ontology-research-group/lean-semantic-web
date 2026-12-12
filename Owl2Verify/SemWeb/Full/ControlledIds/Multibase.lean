/-!
# Controlled Identifiers v1.0: Multiformats (Sections 2.2.2, 2.4, 2.5, 3.1, 3.2, 4.3.1)

* 2.4 Multibase: the header table (`MultibaseHeader`), the two alphabets.
* 3.1 Base Encode (`baseEncode`) and 3.2 Base Decode (`baseDecode`), step by step.
* 2.4 Multibase encoding and decoding (`multibaseEncode`, `multibaseDecode`).
* varint (the multiformats unsigned varint, used but not defined by the document: "the varint
  expression of 0x1200"), `varint`, `varintDecode`.
* 2.5 Multihash: the header table, encoding and decoding (`multihashEncode`,
  `multihashDecode`); the hash functions themselves are a parameter (`HashFns`).
* 2.2.2 Multikey: the public and secret key header tables (`publicKeyTable`,
  `secretKeyTable`), encoding (`encodeMultikey`) and the public key check
  (`checkMultikeyPublic`).
* 4.3.1 the `multibase` datatype: lexical space and lexical-to-value mapping.

Byte arrays are `List Nat` (each entry a value below 256); strings handled by the
algorithms are `List Char`.
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds

/-! ## 2.4 Multibase header table -/

/-- 2.4 "u: The base-64-url-no-pad alphabet ... ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_" -/
def base64UrlNoPadAlphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- 2.4 "z: The base-58-btc alphabet ... 123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz" -/
def base58BtcAlphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- 2.4 "The common Multibase header values and their associated base encoding alphabets, as
provided below, are normative": the two rows `u` and `z`. -/
inductive MultibaseHeader where
  | u
  | z
  deriving DecidableEq, Repr

namespace MultibaseHeader

/-- The single header character. -/
def char : MultibaseHeader → Char
  | .u => 'u'
  | .z => 'z'

/-- The base of the encoding (the length of the alphabet). -/
def base : MultibaseHeader → Nat
  | .u => 64
  | .z => 58

/-- The base-alphabet of the row. -/
def alphabet : MultibaseHeader → List Char
  | .u => base64UrlNoPadAlphabet
  | .z => base58BtcAlphabet

/-- Read a header character. -/
def ofChar? (c : Char) : Option MultibaseHeader :=
  if c = 'u' then some .u else if c = 'z' then some .z else none

end MultibaseHeader

theorem alphabet_lengths :
    base64UrlNoPadAlphabet.length = 64 ∧ base58BtcAlphabet.length = 58 := by decide

/-- "Other Multibase encoding values MAY be used, but interoperability is not guaranteed":
further header characters with a base and an alphabet (a parameter; empty by default). -/
abbrev OtherBases := Char → Option (Nat × List Char)

/-! ## 3.1 Base Encode -/

/-- 3.1 step 2 / 3.2 step 3: the number of leading entries equal to `z` ("the number of
leading 0 byte values in bytes"). -/
def leadingCount {α : Type} [DecidableEq α] (z : α) : List α → Nat
  | x :: r => if x = z then leadingCount z r + 1 else 0
  | [] => 0

/-- The least `k` (searching from `k` with `fuel` steps) with `b ^ k > target`. -/
def leastExpAbove (b target : Nat) : (fuel k : Nat) → Nat
  | 0, k => k
  | fuel + 1, k => if b ^ k > target then k else leastExpAbove b target fuel (k + 1)

/-- 3.1 step 3: "Calculate the final size of baseValue by dividing log(256) by
log(targetBase) and then multiplying the length of bytes minus the leading zeroes. Add 1 to
the value of size."  The example code takes the floor, so the size is
`⌊n · log 256 / log b⌋ + 1`, which is the least `k` with `b ^ k > 256 ^ n`; that integer form
is used here (modelling note: the document asks both for logarithms and for "integer
arithmetic"; see Observations).  For `b ≥ 2` the search ends within `8n + 1` steps. -/
def encodeSize (targetBase n : Nat) : Nat :=
  leastExpAbove targetBase (256 ^ n) (8 * n + 2) 0

/-- 3.1 step 4.2: the inner base-expansion loop.  `baseValue` is stored reversed (its last
position, `size - 1`, first), so that the loop, which "starts at the end of the baseValue
array" and decrements basePosition, walks the list from its head; the empty rest is
"basePosition equals -1".  Loop "as long as carry does not equal 0 or i is less than
length, and basePosition does not equal -1":
1. "Multiply the value in baseValue[basePosition] by 256 and add it to carry."
2. "Set the value at baseValue[basePosition] to the remainder after dividing carry by
   targetBase."
3. "Set the value of carry to carry divided by targetBase" (integer division).
4. "Decrement basePosition by 1 and increment i by 1."
Returns the new (reversed) `baseValue` and the final `i`. -/
def expandLoop (targetBase length : Nat) : (carry i : Nat) → (revBaseValue : List Nat) →
    List Nat × Nat
  | _, i, [] => ([], i)
  | carry, i, d :: r =>
    if carry != 0 || decide (i < length) then
      let carry := carry + 256 * d
      let (r', i') := expandLoop targetBase length (carry / targetBase) (i + 1) r
      ((carry % targetBase) :: r', i')
    else (d :: r, i)

/-- 3.1 step 4: "Process each byte in bytes as byte starting at offset begin": 4.1 "Set the
carry value to byte", 4.2 the inner loop (started at `basePosition = size - 1`, `i = 0`),
4.3 "Set length to i and increment begin by 1".  Returns the reversed `baseValue` and
`length`. -/
def encodeOuter (targetBase : Nat) : (bytes : List Nat) → (length : Nat) →
    (revBaseValue : List Nat) → List Nat × Nat
  | [], length, bv => (bv, length)
  | byte :: rest, length, bv =>
    let (bv, i) := expandLoop targetBase length byte 0 bv
    encodeOuter targetBase rest i bv

/-- 3.1 Base Encode, inputs `bytes`, `targetBase`, `baseAlphabet`:
1. zeroes, length, begin := 0, end := length of bytes;
2. begin, zeroes := number of leading 0 bytes;
3. baseValue := `size` zeroes (`encodeSize`);
4. the expansion loop (`encodeOuter`) over the bytes from `begin`;
5. baseEncodingPosition := size - length, then skip the zero entries ("While the
   baseEncodingPosition does not equal size and the baseValue[baseEncodingPosition] does not
   equal 0, increment" — the "does not equal 0" is read as "equals 0", as the step's own
   last sentence and the example code say; see Observations);
6. baseEncoding := the first alphabet character repeated `zeroes` times;
7. append `baseAlphabet[baseValue[p]]` for each remaining position `p < size` (in the order
   of the example code: read, then increment);
8. return baseEncoding. -/
def baseEncode (bytes : List Nat) (targetBase : Nat) (baseAlphabet : List Char) : List Char :=
  let zeroes := leadingCount 0 bytes
  let rest := bytes.drop zeroes
  let size := encodeSize targetBase rest.length
  let (revBaseValue, length) := encodeOuter targetBase rest 0 (List.replicate size 0)
  let baseValue := revBaseValue.reverse
  let start := size - length
  let pos := start + leadingCount 0 (baseValue.drop start)
  let first := baseAlphabet.headD ' '
  List.replicate zeroes first ++ (baseValue.drop pos).map (fun d => baseAlphabet.getD d ' ')

/-! ## 3.2 Base Decode -/

/-- Position of `c` in a list. -/
def indexIn (c : Char) : List Char → Option Nat
  | [] => none
  | d :: r => if c = d then some 0 else (indexIn c r).map (· + 1)

/-- 3.2 step 1: "Initialize a baseMap mapping by associating each character in baseAlphabet
to its integer position in the baseAlphabet string." -/
def baseMap (baseAlphabet : List Char) (c : Char) : Option Nat := indexIn c baseAlphabet

/-- 3.2 step 4: size of decodedBytes, `⌊m · log(sourceBase) / log 256⌋ + 1`, i.e. the least
`k` with `256 ^ k > sourceBase ^ m` (same modelling note as `encodeSize`; for
`sourceBase ≤ 256` the search ends within `m + 1` steps). -/
def decodeSize (sourceBase m : Nat) : Nat :=
  leastExpAbove 256 (sourceBase ^ m) (m + 2) 0

/-- 3.2 step 5.2: the inner loop, with `decodedBytes` stored reversed as in `expandLoop`:
1. "Add the result of multiplying sourceBase by decodedBytes[byteOffset] to carry."
2. "Set decodedBytes[byteOffset] to the remainder of dividing carry by 256."
3. "Set carry to carry divided by 256."
4. "Decrement byteOffset by 1 and increment i by 1." -/
def contractLoop (sourceBase decodedLength : Nat) : (carry i : Nat) →
    (revDecodedBytes : List Nat) → List Nat × Nat
  | _, i, [] => ([], i)
  | carry, i, d :: r =>
    if carry != 0 || decide (i < decodedLength) then
      let carry := carry + sourceBase * d
      let (r', i') := contractLoop sourceBase decodedLength (carry / 256) (i + 1) r
      ((carry % 256) :: r', i')
    else (d :: r, i)

/-- 3.2 step 5: "Process each character in sourceEncoding as character starting at offset
sourceOffset": 5.1 "Set the carry value to the integer value in the baseMap that is
associated with character" (`none` when the character is not in the alphabet: the document
does not say what happens then; see Observations), 5.2 the inner loop, 5.3 "Set
decodedLength to i". -/
def decodeOuter (sourceBase : Nat) (baseAlphabet : List Char) :
    (chars : List Char) → (decodedLength : Nat) → (revDecodedBytes : List Nat) →
    Option (List Nat × Nat)
  | [], dl, db => some (db, dl)
  | c :: rest, dl, db =>
    match baseMap baseAlphabet c with
    | none => none
    | some carry =>
      let (db, i) := contractLoop sourceBase dl carry 0 db
      decodeOuter sourceBase baseAlphabet rest i db

/-- 3.2 Base Decode, inputs `sourceEncoding`, `sourceBase`, `baseAlphabet`:
steps 1-2 initialise; 3 zeroes, sourceOffset := number of leading `baseAlphabet[0]`;
4 decodedBytes := `decodedSize` zeroes; 5 the conversion loop; 6 decodedOffset :=
decodedSize - decodedLength, skipping zero bytes; 7 finalBytes := `zeroes` zero bytes;
8 copy decodedBytes from decodedOffset (copied to position `zeroes`, as the example code
does; the prose says "the number of zeroes in finalBytes plus 1", see Observations). -/
def baseDecode (sourceEncoding : List Char) (sourceBase : Nat) (baseAlphabet : List Char) :
    Option (List Nat) :=
  let zeroes := leadingCount (baseAlphabet.headD ' ') sourceEncoding
  let rest := sourceEncoding.drop zeroes
  let decodedSize := decodeSize sourceBase rest.length
  match decodeOuter sourceBase baseAlphabet rest 0 (List.replicate decodedSize 0) with
  | none => none
  | some (revDecodedBytes, decodedLength) =>
    let decodedBytes := revDecodedBytes.reverse
    let start := decodedSize - decodedLength
    let decodedOffset := start + leadingCount 0 (decodedBytes.drop start)
    some (List.replicate zeroes 0 ++ decodedBytes.drop decodedOffset)

/-! ## 2.4 Multibase encoding and decoding -/

/-- 2.4 "To base-encode a binary value into a Multibase string, an implementation MUST apply
the algorithm in Section 3.1 Base Encode to the binary value, with the desired base encoding
and alphabet from the table above, ensuring to prepend the associated Multibase header". -/
def multibaseEncode (h : MultibaseHeader) (bytes : List Nat) : String :=
  String.ofList (h.char :: baseEncode bytes h.base h.alphabet)

/-- 2.4 "To base-decode a Multibase string, an implementation MUST apply the algorithm in
Section 3.2 Base Decode to the string following the first character (Multibase header),
with the alphabet associated with the Multibase header."  Headers outside the table are
looked up in `other` ("Other Multibase encoding values MAY be used"). -/
def multibaseDecodeWith (other : OtherBases) (s : String) : Option (List Nat) :=
  match s.toList with
  | [] => none
  | c :: rest =>
    match MultibaseHeader.ofChar? c with
    | some h => baseDecode rest h.base h.alphabet
    | none =>
      match other c with
      | some (b, alpha) => baseDecode rest b alpha
      | none => none

/-- Multibase decoding with the normative table only. -/
def multibaseDecode (s : String) : Option (List Nat) := multibaseDecodeWith (fun _ => none) s

/-- The header of a Multibase string, if it is in the normative table. -/
def multibaseHeaderOf (s : String) : Option MultibaseHeader :=
  match s.toList with
  | c :: _ => MultibaseHeader.ofChar? c
  | [] => none

/-! ## varint (multiformats unsigned varint) -/

/-- Unsigned varint: seven bits per byte, least significant group first, high bit set on all
but the last byte.  The document uses it ("the varint expression of 0x1200") without
defining it; it is written out here.  `fuel` bounds the number of bytes. -/
def varintAux : (fuel n : Nat) → List Nat
  | 0, n => [n % 128]
  | fuel + 1, n => if n < 128 then [n] else (n % 128 + 128) :: varintAux fuel (n / 128)

/-- The varint of `n` (fuel `n + 1` always suffices, since `n / 128 < n` for `n ≥ 128`). -/
def varint (n : Nat) : List Nat := varintAux (n + 1) n

/-- Read one varint from the front of a byte list; returns the value and the rest. -/
def varintDecode : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: r =>
    if b < 128 then some (b, r)
    else
      match varintDecode r with
      | none => none
      | some (v, r') => some (b % 128 + 128 * v, r')

/-! ## 2.5 Multihash -/

/-- 2.5 Multihash identifiers of the normative table. -/
inductive MultihashAlg where
  | sha2_256
  | sha2_384
  | sha3_256
  | sha3_384
  deriving DecidableEq, Repr

namespace MultihashAlg

/-- 2.5 table, column "Multihash Header": 0x12, 0x20, 0x16, 0x15. -/
def header : MultihashAlg → Nat
  | .sha2_256 => 0x12
  | .sha2_384 => 0x20
  | .sha3_256 => 0x16
  | .sha3_384 => 0x15

/-- 2.5 table, column "Description": 256 bits (32 bytes), 384 bits (48 bytes) of output. -/
def outputBytes : MultihashAlg → Nat
  | .sha2_256 => 32
  | .sha2_384 => 48
  | .sha3_256 => 32
  | .sha3_384 => 48

/-- Identifier column of the table. -/
def identifier : MultihashAlg → String
  | .sha2_256 => "sha2-256"
  | .sha2_384 => "sha2-384"
  | .sha3_256 => "sha3-256"
  | .sha3_384 => "sha3-384"

def all : List MultihashAlg := [.sha2_256, .sha2_384, .sha3_256, .sha3_384]

/-- Look up a header value in the table. -/
def ofHeader? (h : Nat) : Option MultihashAlg := all.find? (fun a => a.header == h)

end MultihashAlg

/-- The hash functions of the table ([RFC6234] SHA-2, [SHA3]) are delegated: a parameter,
with the output length the table states. -/
structure HashFns where
  hash : MultihashAlg → List Nat → List Nat
  hash_length : ∀ a bs, (hash a bs).length = a.outputBytes

/-- 2.5 "To encode to a Multihash value, an implementation MUST concatenate the associated
Multihash header (encoded as a varint), the cryptographic digest length in bytes (encoded as
a varint), and the cryptographic digest value, in that order." -/
def multihashEncode (a : MultihashAlg) (digest : List Nat) : List Nat :=
  varint a.header ++ varint digest.length ++ digest

/-- Multihash of some data, with the delegated hash function. -/
def multihashOf (H : HashFns) (a : MultihashAlg) (data : List Nat) : List Nat :=
  multihashEncode a (H.hash a data)

/-- 2.5 "To decode a Multihash value, an implementation MUST 1) remove the prepended
Multihash header value ..., 2) remove the cryptographic digest length in bytes, and 3)
extract the raw cryptographic digest value which MUST match the expected output length
associated with the Multihash header as well as the output length provided in the Multihash
value itself."  Headers outside the table give `none` (the "Other Multihash encoding
values MAY be used" clause is not modelled). -/
def multihashDecode (bytes : List Nat) : Option (MultihashAlg × List Nat) :=
  match varintDecode bytes with
  | none => none
  | some (h, r) =>
    match MultihashAlg.ofHeader? h, varintDecode r with
    | some a, some (len, digest) =>
      if digest.length == a.outputBytes && len == a.outputBytes then some (a, digest) else none
    | _, _ => none

/-- Decoding inverts encoding for digests of the right length. -/
theorem multihash_roundtrip_sha2_256 (d : List Nat) (h : d.length = 32) :
    multihashDecode (multihashEncode .sha2_256 d) = some (.sha2_256, d) := by
  simp [multihashEncode, multihashDecode, h, varint, varintAux, varintDecode,
    MultihashAlg.ofHeader?, MultihashAlg.all, MultihashAlg.header, MultihashAlg.outputBytes]

/-! ## 2.2.2 Multikey header tables -/

/-- The key types of the two Multikey tables. -/
inductive KeyType where
  | p256
  | p384
  | ed25519
  | bls12381g2
  | sm2
  deriving DecidableEq, Repr

/-- One row of a Multikey table: the key type, the code whose varint is the prefix ("the
varint expression of ..."), the prefix bytes as written, the length of the key data and the
stated total length. -/
structure KeyHeaderRow where
  keyType : KeyType
  code : Nat
  pfx : List Nat
  dataBytes : Nat
  totalBytes : Nat
  deriving DecidableEq, Repr

/-- 2.2.2 public key table:
* P-256: "two-byte prefix 0x8024 (the varint expression of 0x1200) followed by the 33-byte
  compressed public key data. The resulting 35-byte value";
* P-384: "0x8124 (the varint expression of 0x1201) followed by the 49-byte ... 51-byte";
* Ed25519: "0xed01 (the varint expression of 0xed), followed by the 32-byte ... 34-byte";
* BLS12-381 G2: "0xeb01 (the varint expression of 0xeb), followed by the 96-byte ...
  98-byte";
* SM2: "0x8624 (the varint expression of 0x1206) followed by the 33-byte ... 35-byte". -/
def publicKeyTable : List KeyHeaderRow :=
  [ ⟨.p256, 0x1200, [0x80, 0x24], 33, 35⟩,
    ⟨.p384, 0x1201, [0x81, 0x24], 49, 51⟩,
    ⟨.ed25519, 0xed, [0xed, 0x01], 32, 34⟩,
    ⟨.bls12381g2, 0xeb, [0xeb, 0x01], 96, 98⟩,
    ⟨.sm2, 0x1206, [0x86, 0x24], 33, 35⟩ ]

/-- 2.2.2 secret key table:
* P-256: "0x8626 (the varint expression of 0x1306) followed by the 32-byte ... 34-byte";
* P-384: "0x8726 (the varint expression of 0x1307) followed by the 48-byte ... 50-byte";
* Ed25519: "0x8026 (the varint expression of 0x1300), followed by the 32-byte ... 34-byte";
* BLS12-381: "0x8030 (the varint expression of 0x130a), followed by the 96-byte compressed
  public key data. The resulting 98-byte value";
* SM2: "0x9026 (the varint expression of 0x1310) followed by the 32-byte ... 34-byte". -/
def secretKeyTable : List KeyHeaderRow :=
  [ ⟨.p256, 0x1306, [0x86, 0x26], 32, 34⟩,
    ⟨.p384, 0x1307, [0x87, 0x26], 48, 50⟩,
    ⟨.ed25519, 0x1300, [0x80, 0x26], 32, 34⟩,
    ⟨.bls12381g2, 0x130a, [0x80, 0x30], 96, 98⟩,
    ⟨.sm2, 0x1310, [0x90, 0x26], 32, 34⟩ ]

/-- A row is internally consistent: the prefix is the varint of the code, and prefix plus
data has the stated total length. -/
def KeyHeaderRow.consistent (r : KeyHeaderRow) : Bool :=
  r.pfx == varint r.code && r.pfx.length + r.dataBytes == r.totalBytes

/-- Every row of the public key table is consistent. -/
theorem publicKeyTable_consistent : publicKeyTable.all KeyHeaderRow.consistent = true := by
  decide

/-- The secret key rows for P-256, P-384, Ed25519 and SM2 are consistent. -/
theorem secretKeyTable_consistent_except_bls :
    (secretKeyTable.filter (fun r => r.keyType != .bls12381g2)).all
      KeyHeaderRow.consistent = true := by
  decide

/-- The BLS12-381 secret key row is not: the varint of 0x130a is 0x8a26, not the stated
prefix 0x8030 (0x8030 is the varint of 0x1800).  See Observations. -/
theorem bls_secret_prefix_not_varint :
    varint 0x130a = [0x8a, 0x26] ∧ varint 0x1800 = [0x80, 0x30] ∧
    (secretKeyTable.find? (fun r => r.keyType == .bls12381g2)).map KeyHeaderRow.consistent =
      some false := by
  decide

/-- 2.2.2 "When defining values for use with publicKeyMultibase and secretKeyMultibase,
specification authors MAY define additional header values for other key types in other
specifications and MUST NOT define alternate encodings for key types already defined by
this specification": an extension table is admissible when it adds no row for a key type of
the base table. -/
def admissibleExtension (base ext : List KeyHeaderRow) : Bool :=
  ext.all (fun r => !(base.any (fun b => b.keyType == r.keyType)))

/-- 2.2.2 encoding of a key with a table row: prefix, then key data, then base-58-btc with
the `z` header ("encoded using the base-58-btc alphabet ... and then prepended with the
base-58-btc Multibase header (z)").  Meaningful when the data has `dataBytes` bytes. -/
def encodeMultikey (r : KeyHeaderRow) (keyData : List Nat) : String :=
  multibaseEncode .z (r.pfx ++ keyData)

/-- Errors of the Multikey check. -/
inductive MultikeyError where
  | notMultibase
  | notBase58Btc
  | unknownHeader
  | wrongLength
  deriving DecidableEq, Repr

/-- Find the row whose prefix starts the bytes. -/
def findRow (table : List KeyHeaderRow) (bytes : List Nat) : Option KeyHeaderRow :=
  table.find? (fun r => r.pfx.isPrefixOf bytes)

/-- 2.2.2 "Implementations that adhere to this specification will raise errors in the event
of a Multikey header value that is not in the public key header table above, or when
reading a Multikey value that is expected to be a public key ... that does not start with a
known public key header", together with the table rows' MUSTs (base-58-btc, `z` header,
total length).  `table` is the public key table plus any extension rows. -/
def checkMultikeyWith (table : List KeyHeaderRow) (s : String) :
    Except MultikeyError (KeyHeaderRow × List Nat) :=
  match multibaseHeaderOf s with
  | some .z =>
    match multibaseDecode s with
    | none => .error .notMultibase
    | some bytes =>
      match findRow table bytes with
      | none => .error .unknownHeader
      | some r =>
        if bytes.length == r.totalBytes then .ok (r, bytes.drop r.pfx.length)
        else .error .wrongLength
  | some .u => .error .notBase58Btc
  | none => .error .notMultibase

/-- Public key Multikey check with the normative table and extension rows `ext`. -/
def checkMultikeyPublic (ext : List KeyHeaderRow) (s : String) : Bool :=
  match checkMultikeyWith (publicKeyTable ++ ext) s with
  | .ok _ => true
  | .error _ => false

/-- Secret key Multikey check with the normative table and extension rows `ext`. -/
def checkMultikeySecret (ext : List KeyHeaderRow) (s : String) : Bool :=
  match checkMultikeyWith (secretKeyTable ++ ext) s with
  | .ok _ => true
  | .error _ => false

/-! ## 4.3.1 The multibase datatype -/

/-- 4.3.1 "The URL denoting this datatype: https://w3id.org/security#multibase" -/
def multibaseDatatypeUrl : String := "https://w3id.org/security#multibase"

/-- 4.3.1 lexical space: "Any string that starts with a Multibase header and the rest of the
characters consist of allowable characters in the respective base-encoding alphabet" (the
headers of the normative table, plus `other`). -/
def inMultibaseLexicalSpaceWith (other : OtherBases) (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    match MultibaseHeader.ofChar? c with
    | some h => rest.all (fun d => h.alphabet.contains d)
    | none =>
      match other c with
      | some (_, alpha) => rest.all (fun d => alpha.contains d)
      | none => false

def inMultibaseLexicalSpace (s : String) : Bool :=
  inMultibaseLexicalSpaceWith (fun _ => none) s

/-- Big-endian reading of a byte array as a natural number. -/
def bytesToNat (bs : List Nat) : Nat := bs.foldl (fun n b => 256 * n + b) 0

/-- 4.3.1 value space "The standard mathematical concept of all integer numbers" and
lexical-to-value mapping "by base-decoding the value based on the base-decoding alphabet
associated with the first Multibase header": the decoded bytes read as a (non-negative)
integer.  The document does not say how the byte array becomes an integer; big-endian is
used (see Observations). -/
def multibaseLexicalToValue (s : String) : Option Int :=
  (multibaseDecode s).map (fun bs => (bytesToNat bs : Int))

/-- Every string in the lexical space decodes (the alphabet check makes every character
known to `baseMap`). -/
theorem lexical_example_decodes :
    inMultibaseLexicalSpace "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu" = true ∧
    inMultibaseLexicalSpace "z0" = false ∧ inMultibaseLexicalSpace "x123" = false := by
  decide

/-- 4.3.1: the lexical-to-value mapping is not injective on byte content: `z`, `z1` and `u`,
`uA` all map to the integer 0, though they decode to different byte arrays (`[]`, `[0]`).
The canonical mapping "consists of using the lexical-to-value mapping", which goes the other
way, so it is not defined (see Observations). -/
theorem multibase_value_collisions :
    multibaseLexicalToValue "z" = some 0 ∧ multibaseLexicalToValue "z1" = some 0 ∧
    multibaseLexicalToValue "uA" = some 0 ∧
    multibaseDecode "z" = some [] ∧ multibaseDecode "z1" = some [0] := by
  decide

end Owl2Verify.SemWeb.Full.ControlledIds
