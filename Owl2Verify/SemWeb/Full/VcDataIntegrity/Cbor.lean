import Owl2Verify.SemWeb.Full.VcDataIntegrity.Basic

/-!
# The CBOR subset used by `ecdsa-sd-2023` (RFC 8949)

ECDSA Cryptosuites 3.5.2 and 3.5.7: "CBOR-encode components per [RFC8949] where CBOR tagging
MUST NOT be used on any of the components."  The components are byte strings, text strings
(the mandatory pointers), unsigned integers, arrays and maps with integer keys.  Encoding uses
the preferred (shortest) head of RFC 8949 4.2.1; decoding accepts any head length, and fails
on tags (major type 6), negative integers, floats and indefinite lengths, none of which the
components contain.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-- CBOR data items of the subset.  Text strings are kept as their UTF-8 bytes. -/
inductive Cbor where
  | uint (n : Nat)
  | bytes (b : Bytes)
  | text (b : Bytes)
  | arr (xs : List Cbor)
  | map (kvs : List (Cbor × Cbor))
  deriving Repr, Inhabited

namespace Cbor

/-- Big-endian `k`-byte encoding of `n`. -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => beBytes k (n / 256) ++ [n % 256]

/-- RFC 8949 3: the initial byte (major type and additional information) and the argument,
in the shortest form. -/
def head (mt n : Nat) : Bytes :=
  if n < 24 then [mt * 32 + n]
  else if n < 256 then [mt * 32 + 24, n]
  else if n < 65536 then (mt * 32 + 25) :: beBytes 2 n
  else if n < 4294967296 then (mt * 32 + 26) :: beBytes 4 n
  else (mt * 32 + 27) :: beBytes 8 n

/-- Encoding (fuel bounds the nesting depth). -/
def encodeF : Nat → Cbor → Bytes
  | 0, _ => []
  | _ + 1, .uint n => head 0 n
  | _ + 1, .bytes b => head 2 b.length ++ b
  | _ + 1, .text b => head 3 b.length ++ b
  | f + 1, .arr xs => head 4 xs.length ++ (xs.map (encodeF f)).flatten
  | f + 1, .map kvs => head 5 kvs.length ++ (kvs.map (fun p => encodeF f p.1 ++ encodeF f p.2)).flatten

def encode (c : Cbor) : Bytes := encodeF 32 c

/-- Reads an initial byte and its argument: `(major type, argument, rest)`. -/
def readHead : Bytes → Option (Nat × Nat × Bytes)
  | [] => none
  | ib :: rest =>
    let mt := ib / 32
    let ai := ib % 32
    if ai < 24 then some (mt, ai, rest)
    else
      let k := if ai = 24 then 1 else if ai = 25 then 2 else if ai = 26 then 4 else if ai = 27 then 8 else 0
      if k = 0 || rest.length < k then none
      else some (mt, Bytes.toNat (rest.take k), rest.drop k)

/-- Pairs up a flat list of map keys and values. -/
def pairUp : List Cbor → List (Cbor × Cbor)
  | k :: v :: r => (k, v) :: pairUp r
  | _ => []

/-- Decodes `count` consecutive data items (fuel bounds the total work). -/
def decodeMany : Nat → Nat → Bytes → Option (List Cbor × Bytes)
  | 0, _, _ => none
  | _ + 1, 0, bs => some ([], bs)
  | f + 1, count + 1, bs => do
    let (mt, n, rest) ← readHead bs
    let (item, rest) ← (match mt with
      | 0 => some (Cbor.uint n, rest)
      | 2 => if rest.length < n then none else some (Cbor.bytes (rest.take n), rest.drop n)
      | 3 => if rest.length < n then none else some (Cbor.text (rest.take n), rest.drop n)
      | 4 => (decodeMany f n rest).map (fun r => (Cbor.arr r.1, r.2))
      | 5 => (decodeMany f (2 * n) rest).map (fun r => (Cbor.map (pairUp r.1), r.2))
      | _ => none : Option (Cbor × Bytes))
    let (more, rest) ← decodeMany f count rest
    pure (item :: more, rest)

/-- Decodes exactly one data item filling the whole input. -/
def decode (bs : Bytes) : Option Cbor :=
  match decodeMany (bs.length + 2) 1 bs with
  | some ([c], []) => some c
  | _ => none

def asBytes? : Cbor → Option Bytes
  | .bytes b => some b
  | _ => none

def asArr? : Cbor → Option (List Cbor)
  | .arr xs => some xs
  | _ => none

def asNat? : Cbor → Option Nat
  | .uint n => some n
  | _ => none

/-- UTF-8 encoding of one code point (RFC 3629). -/
def utf8Char (c : Char) : Bytes :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xc0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xe0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xf0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- The UTF-8 bytes of a string (computed on the characters, so that the kernel can evaluate
it). -/
def utf8 (s : String) : Bytes := s.toList.flatMap utf8Char

def isCont (b : Nat) : Bool := Nat.ble 0x80 b && b < 0xc0

/-- UTF-8 decoding (RFC 3629; overlong forms are not rejected). -/
def utf8Decode : Bytes → Option (List Char)
  | [] => some []
  | a :: r =>
    if a < 0x80 then (Char.ofNat a :: ·) <$> utf8Decode r
    else match r with
      | b :: r2 =>
        if Nat.ble 0xc0 a && a < 0xe0 && isCont b then
          (Char.ofNat ((a - 0xc0) * 64 + (b - 0x80)) :: ·) <$> utf8Decode r2
        else match r2 with
          | c :: r3 =>
            if Nat.ble 0xe0 a && a < 0xf0 && isCont b && isCont c then
              (Char.ofNat ((a - 0xe0) * 4096 + (b - 0x80) * 64 + (c - 0x80)) :: ·) <$> utf8Decode r3
            else match r3 with
              | d :: r4 =>
                if Nat.ble 0xf0 a && a < 0xf8 && isCont b && isCont c && isCont d then
                  (Char.ofNat ((a - 0xf0) * 262144 + (b - 0x80) * 4096 + (c - 0x80) * 64 + (d - 0x80)) :: ·) <$> utf8Decode r4
                else none
              | [] => none
          | [] => none
      | [] => none

/-- A text item as a string (`none` if not valid UTF-8). -/
def asText? : Cbor → Option String
  | .text b => String.ofList <$> utf8Decode b
  | _ => none

end Cbor

end Owl2Verify.SemWeb.Full.VcDataIntegrity
