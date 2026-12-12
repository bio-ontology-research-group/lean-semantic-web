import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Common
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Sha256

  A reference SHA-256 (FIPS 180-4 section 6.2), on natural numbers modulo 2^32, so that the
  kernel can evaluate it (`decide +kernel`) on the short messages of the test vectors.

  In the translations SHA-256 is always a PARAMETER (`hash : Bytes → Bytes`); this function
  is only an instance used to check the documents' test vectors (Barcodes Examples 8, 15, 26,
  34; Forgery Defense examples built here).  Its correctness is checked against the FIPS 180-4
  / RFC 6234 test values for "" and "abc" below; nothing else about it is proved.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Sha256

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes

/-- 2^32. -/
def M32 : Nat := 4294967296

/-- Addition modulo 2^32. -/
def add (a b : Nat) : Nat := (a + b) % M32

/-- Right rotation of a 32-bit word. -/
def rotr (x n : Nat) : Nat := ((x >>> n) ||| (x <<< (32 - n))) % M32

/-- FIPS 180-4 (4.2): Ch. -/
def ch (x y z : Nat) : Nat := (x &&& y) ^^^ ((x ^^^ 0xFFFFFFFF) &&& z)
/-- FIPS 180-4 (4.3): Maj. -/
def maj (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- FIPS 180-4 (4.4): Σ0. -/
def bsig0 (x : Nat) : Nat := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
/-- FIPS 180-4 (4.5): Σ1. -/
def bsig1 (x : Nat) : Nat := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
/-- FIPS 180-4 (4.6): σ0. -/
def ssig0 (x : Nat) : Nat := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
/-- FIPS 180-4 (4.7): σ1. -/
def ssig1 (x : Nat) : Nat := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- FIPS 180-4 section 4.2.2: the 64 constants K. -/
def K : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- FIPS 180-4 section 5.3.3: initial hash value H(0). -/
def H0 : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Working variables a..h. -/
structure St where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

/-- Words of a block, big-endian (FIPS 180-4 5.2.1). -/
def words : Bytes → List Nat
  | a :: b :: c :: d :: rest => (a * 16777216 + b * 65536 + c * 256 + d) :: words rest
  | _ => []

/-- 64 rounds (FIPS 180-4 6.2.2 steps 1 and 3).  `win` is the window
`[W_t, ..., W_{t+15}]` of the message schedule; the next word is
`σ1(W_{t+14}) + W_{t+9} + σ0(W_{t+1}) + W_t`. -/
def rounds : List Nat → List Nat → St → St
  | [], _, s => s
  | k :: ks, win, s =>
      let w := win.getD 0 0
      let t1 := add (add (add (add s.h (bsig1 s.e)) (ch s.e s.f s.g)) k) w
      let t2 := add (bsig0 s.a) (maj s.a s.b s.c)
      let nw := add (add (add (ssig1 (win.getD 14 0)) (win.getD 9 0)) (ssig0 (win.getD 1 0))) w
      rounds ks (win.drop 1 ++ [nw])
        ⟨add t1 t2, s.a, s.b, s.c, add s.d t1, s.e, s.f, s.g⟩

/-- Process one 64-byte block (FIPS 180-4 6.2.2 steps 2 and 4). -/
def block (hv : List Nat) (blk : Bytes) : List Nat :=
  let s0 : St := ⟨hv.getD 0 0, hv.getD 1 0, hv.getD 2 0, hv.getD 3 0,
                  hv.getD 4 0, hv.getD 5 0, hv.getD 6 0, hv.getD 7 0⟩
  let s := rounds K (words blk) s0
  [add s.a (hv.getD 0 0), add s.b (hv.getD 1 0), add s.c (hv.getD 2 0), add s.d (hv.getD 3 0),
   add s.e (hv.getD 4 0), add s.f (hv.getD 5 0), add s.g (hv.getD 6 0), add s.h (hv.getD 7 0)]

/-- FIPS 180-4 5.1.1 padding: append `0x80`, zeros up to 56 mod 64, then the 64-bit length. -/
def pad (msg : Bytes) : Bytes :=
  let l := msg.length
  let k := (119 - l % 64) % 64
  msg ++ [0x80] ++ List.replicate k 0 ++ (natBits 64 (8 * l) |> bitsToBytes)

/-- Split into 64-byte blocks (fuel = number of blocks). -/
def blocks : Nat → Bytes → List Bytes
  | 0, _ => []
  | f+1, bs => if bs = [] then [] else bs.take 64 :: blocks f (bs.drop 64)

/-- A 32-bit word as 4 bytes. -/
def wordBytes (w : Nat) : Bytes := [w / 16777216 % 256, w / 65536 % 256, w / 256 % 256, w % 256]

/-- SHA-256 of a byte string (32 bytes). -/
def sha256 (msg : Bytes) : Bytes :=
  let p := pad msg
  let hv := (blocks (p.length / 64 + 1) p).foldl block H0
  hv.flatMap wordBytes

/-- FIPS 180-4 / RFC 6234 test value: SHA-256("abc"). -/
theorem sha256_abc : sha256 (utf8 "abc") =
    [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
     0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  decide +kernel

/-- Test value: SHA-256 of the empty string. -/
theorem sha256_empty : sha256 [] =
    [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
     0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55] := by
  decide +kernel

/-- Two-block test value (FIPS 180-4 example, 56-byte message
"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"). -/
theorem sha256_two_block :
    sha256 (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
    [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
     0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Sha256
