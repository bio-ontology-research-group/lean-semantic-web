/-!
# The Multibase Data Format (draft-multiformats-multibase-08): full translation

Source: IETF Internet-Draft `draft-multiformats-multibase-08`, J. Benet and M. Sporny,
20 August 2023 (expired 21 February 2024; the latest version on the datatracker on
2026-12-12).  Supporting documents, used where the draft delegates:

* RFC 4648 "The Base16, Base32, and Base64 Data Encodings" (the draft's only normative
  reference): alphabets (Tables 1-5), the bit-grouping algorithm (sections 4-8), padding
  (3.2), rejection of non-alphabet characters (3.3), canonical pad bits (3.5).
* The `multibase.csv` table the draft names as "the most up to date place for developers to
  find the table" (Appendix D.1 NOTE), for the `M` prefix used by test value B.4 and the
  further rows.
* `draft-msporny-base58-03` for the Base58 Bitcoin alphabet (the multibase draft gives no
  reference for "Base58 bitcoin").

Layout:
1. Bytes and bits.
2. RFC 4648 alphabets and the bit-grouping encoder/decoder.
3. Integer (radix-conversion) encoder/decoder for base58btc, base10, base36, base58flickr.
4. Encoding methods, algorithms, the draft registry (Appendix D.1, Table 1) and the csv
   registry.
5. The multibase format (section 2): encode and decode.
6. Validation: the draft's own test values (2.1, B.1-B.4), RFC 4648 section 9-10 vectors,
   base58 draft vectors, round trips, and the identification theorem.

Modelling notes (see `audit/semweb/coverage/multibase.md`):
* Bytes are `Nat`s; validity (`< 256`) is the predicate `Bytes.Valid`.
* A multibase value is a byte string (section 2: "the first byte of the data"); for text
  encodings the text is ASCII and is converted byte-for-byte.
* The z-base-32 and Base58 Flickr alphabets are not given in any saved document: they are
  PARAMETERS (`ExtAlphabets`); unsupplied means the algorithm is unavailable.
-/

namespace Owl2Verify.SemWeb.Full.Multibase

/-! ## 1. Bytes and bits -/

/-- A byte is a natural number below 256 (see `Bytes.Valid`). -/
abbrev Bytes := List Nat

/-- Well-formedness of a byte string: every element is an octet. -/
def Bytes.Valid (bs : Bytes) : Prop := ∀ b ∈ bs, b < 256

instance (bs : Bytes) : Decidable (Bytes.Valid bs) :=
  inferInstanceAs (Decidable (∀ b ∈ bs, b < 256))

/-- The bytes of an ASCII string (each character's code). -/
def asciiBytes (s : String) : Bytes := s.toList.map Char.toNat

/-- RFC 4648 section 6: "the bit stream must be presumed to be ordered with the
most-significant-bit first".  The 8 bits of one octet, MSB first. -/
def byteBits (b : Nat) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map (fun i => b / 2 ^ i % 2 == 1)

/-- The bit stream of a byte string (RFC 4648 section 9, figures). -/
def toBits (bs : Bytes) : List Bool := bs.flatMap byteBits

/-- Value of a bit group read MSB first. -/
def bitsToNat (bits : List Bool) : Nat :=
  bits.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- The `k` bits (MSB first) of a value `v < 2^k`. -/
def natToBits (k v : Nat) : List Bool :=
  (List.range k).reverse.map (fun i => v / 2 ^ i % 2 == 1)

/-- Split a list into groups of `k` (the last group may be shorter); fuel is the list length,
enough because each step consumes `k ≥ 1` elements. -/
def chunks {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  go xs.length xs
where
  go : Nat → List α → List (List α)
    | _, [] => []
    | 0, xs => [xs]
    | f + 1, xs => xs.take k :: go f (xs.drop k)

/-- Index of a character in an alphabet (`none`: not in the alphabet). -/
def alphabetIndex (alphabet : List Char) (c : Char) : Option Nat :=
  let i := alphabet.idxOf c
  if i < alphabet.length then some i else none

/-- No character occurs twice (alphabet well-formedness). -/
def nodupB : List Char → Bool
  | [] => true
  | c :: cs => !cs.contains c && nodupB cs

/-! ## 2. RFC 4648 alphabets and bit-grouping encodings -/

/-- RFC 4648 Table 1, "The Base 64 Alphabet". -/
def base64Alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

/-- RFC 4648 Table 2, "The 'URL and Filename safe' Base 64 Alphabet" (62 `-`, 63 `_`). -/
def base64urlAlphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- RFC 4648 Table 3, "The Base 32 Alphabet" (upper case as printed). -/
def base32Alphabet : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toList

/-- RFC 4648 Table 4, "The 'Extended Hex' Base 32 Alphabet". -/
def base32hexAlphabet : List Char := "0123456789ABCDEFGHIJKLMNOPQRSTUV".toList

/-- RFC 4648 Table 5, "The Base 16 Alphabet". -/
def base16Alphabet : List Char := "0123456789ABCDEF".toList

/-- Lower-case form of an alphabet (multibase `f`, `b`, `c`, `v`, `t`: "Hexadecimal
(lowercase)", and the lower-case prefix of each base32 pair, Observation 5). -/
def lowerAlphabet (a : List Char) : List Char := a.map Char.toLower

/-- RFC 4648 section 3.2: "padding ('=')". -/
def padChar : Char := '='

/-- RFC 4648 sections 4, 6, 8 encoding parameters: `k` bits per character, an alphabet of
`2^k` characters, the output quantum in characters (4 for base 64, 8 for base 32), whether
padding is used, and whether decoding ignores case (base 16 "case-insensitive hex", section 8;
base 32 "case insensitive", section 6 and Table 1 of the draft). -/
structure BitSpec where
  k : Nat
  alphabet : List Char
  quantum : Nat
  pad : Bool
  caseInsensitive : Bool
  deriving DecidableEq, Repr

/-- Well-formedness of a `BitSpec`: `1 ≤ k ≤ 8`, `|alphabet| = 2^k`, no duplicates, the
pad character is not in the alphabet, quantum positive. -/
def BitSpec.WF (s : BitSpec) : Prop :=
  1 ≤ s.k ∧ s.k ≤ 8 ∧ s.alphabet.length = 2 ^ s.k ∧ nodupB s.alphabet = true ∧
  s.alphabet.contains padChar = false ∧ 0 < s.quantum

instance (s : BitSpec) : Decidable s.WF := by unfold BitSpec.WF; exact inferInstance

/-- Number of pad characters after `n` encoded characters: "A full encoding quantum is always
completed at the end of a quantity" (RFC 4648 sections 4 and 6). -/
def padCount (quantum n : Nat) : Nat := (quantum - n % quantum) % quantum

/-- RFC 4648 sections 4, 6, 8 encoding: "Proceeding from left to right ... treated as ...
concatenated k-bit groups, each of which is translated into a single character"; "When fewer
than [a full group of] input bits are available ..., bits with value zero are added (on the
right)"; "Padding at the end of the data is performed using the '=' character".  No line
feeds are ever added (section 3.1 "Implementations MUST NOT add line feeds"). -/
def encodeBits (s : BitSpec) (bs : Bytes) : List Char :=
  let groups := chunks s.k (toBits bs)
  let chars := groups.map (fun g =>
    s.alphabet.getD (bitsToNat (g ++ List.replicate (s.k - g.length) false)) padChar)
  if s.pad then chars ++ List.replicate (padCount s.quantum chars.length) padChar else chars

/-- Case folding for case-insensitive decoding: map to the case of the alphabet. -/
def foldCase (s : BitSpec) (c : Char) : Char :=
  if !s.caseInsensitive then c
  else if s.alphabet.contains c then c
  else if s.alphabet.contains c.toUpper then c.toUpper
  else c.toLower

/-- RFC 4648 decoding (the RFC describes only the encoding direction; decoding is its
inverse, with these checks):
* padded variants: the length is a multiple of the quantum and the trailing `=` count is
  exactly `padCount` of the remaining length (section 3.2); unpadded variants: any `=` is a
  non-alphabet character;
* "Implementations MUST reject the encoded data if it contains characters outside the base
  alphabet" (section 3.3);
* a trailing group of `≥ k` leftover bits is impossible (it would be a superfluous
  character) and is rejected;
* "decoders MAY chose to reject an encoding if the pad bits have not been set to zero"
  (section 3.5): this decoder rejects them (canonical decoding, modelling choice). -/
def decodeBits (s : BitSpec) (cs : List Char) : Option Bytes := do
  let body := if s.pad then cs.reverse.dropWhile (· == padChar) |>.reverse else cs
  if s.pad then
    if cs.length % s.quantum != 0 then none
    if cs.length - body.length != padCount s.quantum body.length then none
  let vals ← body.mapM (fun c => alphabetIndex s.alphabet (foldCase s c))
  let bits := vals.flatMap (natToBits s.k)
  let leftover := bits.length % 8
  if leftover ≥ s.k then none
  if (bits.drop (bits.length - leftover)).any id then none
  pure ((chunks 8 (bits.take (bits.length - leftover))).map bitsToNat)

/-- RFC 4648 section 4, "base64", with padding. -/
def base64Pad : BitSpec := ⟨6, base64Alphabet, 4, true, false⟩
/-- Base 64 without padding (draft Table 1, `m`: "RFC4648 no padding"). -/
def base64NoPad : BitSpec := ⟨6, base64Alphabet, 4, false, false⟩
/-- RFC 4648 section 5, "base64url", without padding (draft Table 1, `u`). -/
def base64urlNoPad : BitSpec := ⟨6, base64urlAlphabet, 4, false, false⟩
/-- RFC 4648 section 5, "base64url", with padding (draft Table 1, `U`). -/
def base64urlPad : BitSpec := ⟨6, base64urlAlphabet, 4, true, false⟩
/-- RFC 4648 section 6, "base32", with the given alphabet case and padding. -/
def base32Spec (upper pad : Bool) : BitSpec :=
  ⟨5, if upper then base32Alphabet else lowerAlphabet base32Alphabet, 8, pad, true⟩
/-- RFC 4648 section 7, "base32hex", with the given alphabet case and padding. -/
def base32hexSpec (upper pad : Bool) : BitSpec :=
  ⟨5, if upper then base32hexAlphabet else lowerAlphabet base32hexAlphabet, 8, pad, true⟩
/-- RFC 4648 section 8, "base16": "no special padding is necessary". -/
def base16Spec (upper : Bool) : BitSpec :=
  ⟨4, if upper then base16Alphabet else lowerAlphabet base16Alphabet, 2, false, true⟩
/-- csv `0` base2 "Binary (01010101)": one bit per character, MSB first (grouping method
inferred, Observation 9). -/
def base2Spec : BitSpec := ⟨1, "01".toList, 8, false, false⟩
/-- csv `7` base8 "Octal": three bits per character, RFC-4648-style grouping without padding
(method inferred, Observation 9). -/
def base8Spec : BitSpec := ⟨3, "01234567".toList, 8, false, false⟩

/-! ## 3. Integer (radix conversion) encodings -/

/-- Big-endian value of a byte string. -/
def bytesToNat (bs : Bytes) : Nat := bs.foldl (fun acc b => 256 * acc + b) 0

/-- Digits of `n` in base `b` (MSB first, `[]` for `0`); fuel bounds the number of digits. -/
def natDigits (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, n, acc => if n = 0 then acc else natDigits b f (n / b) (n % b :: acc)

/-- Integer-encoding parameters: base, alphabet (`|alphabet| = base`), case-insensitive
decoding (csv `k`/`K` base36 "case-insensitive"). -/
structure IntSpec where
  base : Nat
  alphabet : List Char
  caseInsensitive : Bool
  deriving DecidableEq, Repr

/-- Well-formedness: `2 ≤ base ≤ 256`, `|alphabet| = base`, no duplicates. -/
def IntSpec.WF (s : IntSpec) : Prop :=
  2 ≤ s.base ∧ s.base ≤ 256 ∧ s.alphabet.length = s.base ∧ nodupB s.alphabet = true

instance (s : IntSpec) : Decidable s.WF := by unfold IntSpec.WF; exact inferInstance

/-- Radix-conversion encoding, the reading of base58 used by Bitcoin and by
draft-msporny-base58-03 section 3 ("Set the first 'zero_counter' bytes in 'b58_encoding' to
'1'"): each leading zero byte becomes the first alphabet character, the remaining bytes are
read as one big-endian integer and written in base `b`.  Fuel `8·|rest| + 1` suffices since
`b ≥ 2`. -/
def encodeInt (s : IntSpec) (bs : Bytes) : List Char :=
  let zeros := (bs.takeWhile (· == 0)).length
  let rest := bs.drop zeros
  let digits := natDigits s.base (8 * rest.length + 1) (bytesToNat rest) []
  List.replicate zeros (s.alphabet.headD '1') ++ digits.map (fun d => s.alphabet.getD d '1')

/-- Case folding for case-insensitive integer alphabets. -/
def IntSpec.fold (s : IntSpec) (c : Char) : Char :=
  if !s.caseInsensitive then c
  else if s.alphabet.contains c then c
  else if s.alphabet.contains c.toUpper then c.toUpper
  else c.toLower

/-- Radix-conversion decoding (draft-msporny-base58-03 section 4: "If a mapping does not
exist, return an error code"): leading first-alphabet characters become zero bytes, the rest
is read as a base-`b` integer and written as minimal big-endian bytes.  Fuel `|rest| + 1`
suffices for `b ≤ 256`. -/
def decodeInt (s : IntSpec) (cs : List Char) : Option Bytes := do
  let z := s.alphabet.headD '1'
  let cs := cs.map s.fold
  let zeros := (cs.takeWhile (· == z)).length
  let rest := cs.drop zeros
  let vals ← rest.mapM (alphabetIndex s.alphabet)
  let n := vals.foldl (fun acc d => s.base * acc + d) 0
  pure (List.replicate zeros 0 ++ natDigits 256 (rest.length + 1) n [])

/-- draft-msporny-base58-03 section 2, "The Base58 alphabet consists of the following
characters: 123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz" (draft Table 1
`z`, "Base58 bitcoin"). -/
def base58btcAlphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- Base 58 Bitcoin. -/
def base58btcSpec : IntSpec := ⟨58, base58btcAlphabet, false⟩
/-- csv `9` base10 "Decimal" (integer method, Observation 9). -/
def base10Spec : IntSpec := ⟨10, "0123456789".toList, false⟩
/-- csv `k`/`K` base36 "Base36 [0-9a-z] case-insensitive - no padding"; `K` uses the
upper-case alphabet (Observation 10). -/
def base36Spec (upper : Bool) : IntSpec :=
  ⟨36, if upper then "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
       else "0123456789abcdefghijklmnopqrstuvwxyz".toList, true⟩

/-! ## 3b. Base45 (RFC 9285) and proquint (arXiv 0901.4016)

The csv rows `R` (base45, "Base45 RFC9285") and `p` (proquint, "Proquint
(https://arxiv.org/html/0901.4016)") name these two documents; they are translated from the saved
texts `src/rfc9285.txt` and `src/proquint-0901.4016.txt`. -/

/-- RFC 9285 Table 1, values 0 to 44. -/
def base45Alphabet : List Char := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:".toList

/-- RFC 9285 section 4: two bytes `[a, b]` are the number `n = a * 256 + b = c + d * 45 +
e * 45 * 45`, written `c d e` (least significant first); a single byte `a = c + 45 * d` is
written `c d`. -/
def encodeBase45 : Bytes → List Char
  | a :: b :: rest =>
    let n := a * 256 + b
    [base45Alphabet.getD (n % 45) ' ', base45Alphabet.getD (n / 45 % 45) ' ',
     base45Alphabet.getD (n / 2025) ' '] ++ encodeBase45 rest
  | [a] => [base45Alphabet.getD (a % 45) ' ', base45Alphabet.getD (a / 45) ' ']
  | [] => []
termination_by bs => bs.length

/-- The inverse: groups of three characters (the last group may have two); RFC 9285 section 6:
reject characters outside Table 1 and triplets that decode to more than 65535 (and, likewise, a
pair that decodes to more than 255). -/
def decodeBase45 : List Char → Option Bytes
  | c :: d :: e :: rest => do
    let c ← alphabetIndex base45Alphabet c
    let d ← alphabetIndex base45Alphabet d
    let e ← alphabetIndex base45Alphabet e
    let n := c + d * 45 + e * 2025
    if n > 65535 then none
    else do
      let r ← decodeBase45 rest
      pure (n / 256 :: n % 256 :: r)
  | [c, d] => do
    let c ← alphabetIndex base45Alphabet c
    let d ← alphabetIndex base45Alphabet d
    let n := c + d * 45
    if n > 255 then none else pure [n]
  | [] => pure []
  | [_] => none
termination_by cs => cs.length

/-- Proquint consonants (4 bits) and vowels (2 bits). -/
def proquintConsonants : List Char := "bdfghjklmnprstvz".toList
def proquintVowels : List Char := "aiou".toList

/-- Words separated by `-`. -/
def joinDashes : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: ws => w ++ '-' :: joinDashes ws

/-- One 16-bit word as five letters con-vo-con-vo-con. -/
def proquintWord (n : Nat) : List Char :=
  [proquintConsonants.getD (n / 4096 % 16) ' ', proquintVowels.getD (n / 1024 % 4) ' ',
   proquintConsonants.getD (n / 64 % 16) ' ', proquintVowels.getD (n / 16 % 4) ' ',
   proquintConsonants.getD (n % 16) ' ']

/-- The words of a byte string: 16 bits (two bytes) each; the text defines no encoding of an odd
number of bytes (`none`). -/
def proquintWords (bs : Bytes) : Option (List Nat) :=
  go bs.length bs
where
  go : Nat → Bytes → Option (List Nat)
    | _, [] => pure []
    | 0, _ => none
    | _, [_] => none
    | f + 1, a :: b :: rest => do
      let r ← go f rest
      pure ((a * 256 + b) :: r)

/-- "Separate proquints using dashes". -/
def encodeProquint (bs : Bytes) : Option (List Char) := do
  let ws ← proquintWords bs
  pure (joinDashes (ws.map proquintWord))

/-- The value of a five-letter proquint. -/
def proquintValue : List Char → Option Nat
  | [c0, v0, c1, v1, c2] => do
    let a ← alphabetIndex proquintConsonants c0
    let b ← alphabetIndex proquintVowels v0
    let c ← alphabetIndex proquintConsonants c1
    let d ← alphabetIndex proquintVowels v1
    let e ← alphabetIndex proquintConsonants c2
    pure (a * 4096 + b * 1024 + c * 64 + d * 16 + e)
  | _ => none

def splitDashes (cs : List Char) : List (List Char) :=
  cs.foldr (fun c acc => if c = '-' then [] :: acc else
    match acc with
    | [] => [[c]]
    | w :: ws => (c :: w) :: ws) [[]]

def decodeProquint (cs : List Char) : Option Bytes :=
  if cs.isEmpty then pure []
  else do
    let ws ← (splitDashes cs).mapM proquintValue
    pure (ws.flatMap fun n => [n / 256, n % 256])

/-! ## 4. Methods, algorithms, registries -/

/-- PARAMETER: alphabets that no saved document gives (csv `h` "z-base-32 (used by
Tahoe-LAFS)", csv `Z` "Base58 Flicker").  `none` = not supplied. -/
structure ExtAlphabets where
  zbase32 : Option (List Char)
  flickr : Option (List Char)

/-- Assumed properties of supplied alphabets: 32 resp. 58 distinct characters, no `=`. -/
def ExtAlphabets.WF (e : ExtAlphabets) : Prop :=
  (∀ a, e.zbase32 = some a → a.length = 32 ∧ nodupB a = true ∧ a.contains padChar = false) ∧
  (∀ a, e.flickr = some a → a.length = 58 ∧ nodupB a = true)

/-- No external alphabets supplied. -/
def ExtAlphabets.none : ExtAlphabets := ⟨Option.none, Option.none⟩

/-- How an algorithm turns bytes into text and back. -/
inductive Method where
  /-- "8-bit binary (encoder and decoder keeps data unmodified)". -/
  | identity
  /-- RFC 4648 bit grouping. -/
  | bits (s : BitSpec)
  /-- Radix conversion. -/
  | int (s : IntSpec)
  /-- RFC 9285. -/
  | base45
  /-- arXiv 0901.4016. -/
  | proquint
  deriving DecidableEq, Repr

/-- The algorithms implemented: the nine rows of the draft's Table 1 first, then the csv rows
whose encoding is determined (or parameterised).  The csv row `base256emoji` and the reserved
rows are registry data only (`csvRegistry`). -/
inductive Algorithm where
  -- draft Appendix D.1 Table 1
  | identity | base16 | base16upper | base32 | base32upper | base58btc | base64 | base64url
  | base64urlpad
  -- multibase.csv only
  | base2 | base8 | base10 | base32hex | base32hexupper | base32hexpad | base32hexpadupper
  | base32pad | base32padupper | base32z | base36 | base36upper | base58flickr | base64pad
  | base45 | proquint
  deriving DecidableEq, Repr

/-- All implemented algorithms. -/
def Algorithm.all : List Algorithm :=
  [.identity, .base16, .base16upper, .base32, .base32upper, .base58btc, .base64, .base64url,
   .base64urlpad, .base2, .base8, .base10, .base32hex, .base32hexupper, .base32hexpad,
   .base32hexpadupper, .base32pad, .base32padupper, .base32z, .base36, .base36upper,
   .base58flickr, .base64pad, .base45, .proquint]

/-- The method of each algorithm (`none`: needs an alphabet the caller did not supply).
Draft Table 1 "Specification" column, read through RFC 4648:
`base32`/`base32upper` "RFC4648 case-insensitive - no padding", `base64`/`base64url` "RFC4648
no padding", `base64urlpad` "RFC4648 with padding"; csv `base64pad` "RFC4648 with padding -
MIME encoding" (no line feeds, Observation 8). -/
def Algorithm.method (e : ExtAlphabets) : Algorithm → Option Method
  | .identity => some .identity
  | .base16 => some (.bits (base16Spec false))
  | .base16upper => some (.bits (base16Spec true))
  | .base32 => some (.bits (base32Spec false false))
  | .base32upper => some (.bits (base32Spec true false))
  | .base58btc => some (.int base58btcSpec)
  | .base64 => some (.bits base64NoPad)
  | .base64url => some (.bits base64urlNoPad)
  | .base64urlpad => some (.bits base64urlPad)
  | .base2 => some (.bits base2Spec)
  | .base8 => some (.bits base8Spec)
  | .base10 => some (.int base10Spec)
  | .base32hex => some (.bits (base32hexSpec false false))
  | .base32hexupper => some (.bits (base32hexSpec true false))
  | .base32hexpad => some (.bits (base32hexSpec false true))
  | .base32hexpadupper => some (.bits (base32hexSpec true true))
  | .base32pad => some (.bits (base32Spec false true))
  | .base32padupper => some (.bits (base32Spec true true))
  | .base32z => e.zbase32.map (fun a => .bits ⟨5, a, 8, false, false⟩)
  | .base36 => some (.int (base36Spec false))
  | .base36upper => some (.int (base36Spec true))
  | .base58flickr => e.flickr.map (fun a => .int ⟨58, a, false⟩)
  | .base64pad => some (.bits base64Pad)
  | .base45 => some .base45
  | .proquint => some .proquint

/-- Draft Table 1 "Status" column (all rows "default"); csv "status" column values. -/
inductive Status where
  | default | final | draft | experimental | reserved
  deriving DecidableEq, Repr

/-- One registry row: identifier character, name, status, implemented algorithm (if any). -/
structure Entry where
  code : Char
  name : String
  status : Status
  alg : Option Algorithm
  deriving DecidableEq, Repr

/-- Draft Appendix D.1, Table 1 ("Multihash Algorithms Registry" [sic], Observation 4): the
nine initial entries of the Multibase Algorithms Registry, in table order.  The identity
row's identifier is "0x00". -/
def draftRegistry : List Entry :=
  [ ⟨Char.ofNat 0, "identity", .default, some .identity⟩
  , ⟨'f', "base16", .default, some .base16⟩
  , ⟨'F', "base16upper", .default, some .base16upper⟩
  , ⟨'b', "base32", .default, some .base32⟩
  , ⟨'B', "base32upper", .default, some .base32upper⟩
  , ⟨'z', "base58btc", .default, some .base58btc⟩
  , ⟨'m', "base64", .default, some .base64⟩
  , ⟨'u', "base64url", .default, some .base64url⟩
  , ⟨'U', "base64urlpad", .default, some .base64urlpad⟩ ]

/-- The `multibase.csv` table (all 30 rows, in file order).  The csv's NUL row is
"none ... reserved", unlike the draft's identity row (Observation 6).  `base256emoji` (a four-byte UTF-8 prefix U+1F680, alphabet in no saved document) is not
implemented. -/
def csvRegistry : List Entry :=
  [ ⟨Char.ofNat 0, "none", .reserved, none⟩
  , ⟨'0', "base2", .experimental, some .base2⟩
  , ⟨'1', "none", .reserved, none⟩
  , ⟨'7', "base8", .draft, some .base8⟩
  , ⟨'9', "base10", .draft, some .base10⟩
  , ⟨'f', "base16", .final, some .base16⟩
  , ⟨'F', "base16upper", .final, some .base16upper⟩
  , ⟨'v', "base32hex", .experimental, some .base32hex⟩
  , ⟨'V', "base32hexupper", .experimental, some .base32hexupper⟩
  , ⟨'t', "base32hexpad", .experimental, some .base32hexpad⟩
  , ⟨'T', "base32hexpadupper", .experimental, some .base32hexpadupper⟩
  , ⟨'b', "base32", .final, some .base32⟩
  , ⟨'B', "base32upper", .final, some .base32upper⟩
  , ⟨'c', "base32pad", .draft, some .base32pad⟩
  , ⟨'C', "base32padupper", .draft, some .base32padupper⟩
  , ⟨'h', "base32z", .draft, some .base32z⟩
  , ⟨'k', "base36", .draft, some .base36⟩
  , ⟨'K', "base36upper", .draft, some .base36upper⟩
  , ⟨'R', "base45", .draft, some .base45⟩
  , ⟨'z', "base58btc", .final, some .base58btc⟩
  , ⟨'Z', "base58flickr", .experimental, some .base58flickr⟩
  , ⟨'m', "base64", .final, some .base64⟩
  , ⟨'M', "base64pad", .experimental, some .base64pad⟩
  , ⟨'u', "base64url", .final, some .base64url⟩
  , ⟨'U', "base64urlpad", .final, some .base64urlpad⟩
  , ⟨'p', "proquint", .experimental, some .proquint⟩
  , ⟨'Q', "none", .reserved, none⟩
  , ⟨'/', "none", .reserved, none⟩
  , ⟨Char.ofNat 0x1F680, "base256emoji", .experimental, none⟩ ]

/-- A registry used for decoding: the draft's Table 1, or the draft's identity row plus the
implemented csv rows ("extended"). -/
def extendedRegistry : List Entry :=
  draftRegistry.take 1 ++ csvRegistry.filter (fun e => e.alg.isSome)

/-- Identifier character of an implemented algorithm (from the extended registry). -/
def Algorithm.code (a : Algorithm) : Char :=
  ((extendedRegistry.find? (fun e => e.alg == some a)).map Entry.code).getD ' '

/-- Registry lookup by identifier character (first matching row with an implementation). -/
def lookup (reg : List Entry) (c : Char) : Option Algorithm :=
  (reg.find? (fun e => e.code == c && e.alg.isSome)).bind Entry.alg

/-- Distinct identifiers (a registry's basic integrity condition, implicit in "deterministically
identify the base-encoding"). -/
def codesDistinct (reg : List Entry) : Bool := nodupB (reg.map Entry.code)

/-! ## 5. Section 2: the multibase format -/

/-- Base-encode with a method (text part only; identity has no text form). -/
def Method.encodeText : Method → Bytes → Option (List Char)
  | .identity, _ => none
  | .bits s, bs => some (encodeBits s bs)
  | .int s, bs => some (encodeInt s bs)
  | .base45, bs => some (encodeBase45 bs)
  | .proquint, bs => encodeProquint bs

/-- Base-decode with a method. -/
def Method.decodeText : Method → List Char → Option Bytes
  | .identity, _ => none
  | .bits s, cs => decodeBits s cs
  | .int s, cs => decodeInt s cs
  | .base45, cs => decodeBase45 cs
  | .proquint, cs => decodeProquint cs

/-- Section 2: "A multibase-encoded value follows a simple format: base-encoding-character
base-encoded-data.  The encoding algorithm is a single character value that is always the
first byte of the data."  Identity: the prefix byte 0x00 followed by the data unmodified;
text encodings: the ASCII bytes of the prefix character and the encoded text. -/
def encode (e : ExtAlphabets) (a : Algorithm) (data : Bytes) : Option Bytes := do
  let m ← a.method e
  match m with
  | .identity => pure (0 :: data)
  | m =>
    let txt ← m.encodeText data
    pure ((a.code :: txt).map Char.toNat)

/-- The multibase string (text encodings only). -/
def encodeString (e : ExtAlphabets) (a : Algorithm) (data : Bytes) : Option String := do
  let m ← a.method e
  let txt ← m.encodeText data
  pure (String.ofList (a.code :: txt))

/-- Section 2 / Introduction: "Given data 'd' encoded into text 's', what base is it encoded
with?"  Read the first byte, find the algorithm in the registry, decode the rest.  Text
encodings require the rest to be ASCII. -/
def decode (reg : List Entry) (e : ExtAlphabets) (v : Bytes) : Option (Algorithm × Bytes) := do
  match v with
  | [] => none
  | p :: rest =>
    let a ← lookup reg (Char.ofNat p)
    let m ← a.method e
    match m with
    | .identity => pure (a, rest)
    | m =>
      if rest.all (· < 128) then
        let d ← m.decodeText (rest.map Char.ofNat)
        pure (a, d)
      else none

/-- Decode a multibase string. -/
def decodeString (reg : List Entry) (e : ExtAlphabets) (s : String) :
    Option (Algorithm × Bytes) :=
  decode reg e (asciiBytes s)

/-! ## 6. Validation -/

section Checks

/-- Well-formedness of every built-in alphabet spec. -/
theorem bitSpecs_wf :
    [base64Pad, base64NoPad, base64urlNoPad, base64urlPad, base32Spec false false,
     base32Spec true false, base32Spec false true, base32Spec true true,
     base32hexSpec false false, base32hexSpec true false, base32hexSpec false true,
     base32hexSpec true true, base16Spec false, base16Spec true, base2Spec, base8Spec].all
      (fun s => decide s.WF) = true := by decide +kernel

theorem intSpecs_wf :
    [base58btcSpec, base10Spec, base36Spec false, base36Spec true].all
      (fun s => decide s.WF) = true := by decide +kernel

/-- draft-msporny-base58-03 Table 1 spot checks: 0 ↦ '1', 9 ↦ 'A', 17 ↦ 'J', 22 ↦ 'P',
33 ↦ 'a', 44 ↦ 'm', 57 ↦ 'z'. -/
theorem base58_table :
    [0, 9, 17, 22, 33, 44, 57].map (base58btcAlphabet.getD · ' ') =
      ['1', 'A', 'J', 'P', 'a', 'm', 'z'] := by decide +kernel

/-- The draft's Table 1 has distinct identifiers; so has the extended registry. -/
theorem draftRegistry_distinct : codesDistinct draftRegistry = true := by decide +kernel
theorem extendedRegistry_distinct : codesDistinct extendedRegistry = true := by decide +kernel

/-- The csv identifier column is also duplicate-free. -/
theorem csvRegistry_distinct : codesDistinct csvRegistry = true := by decide +kernel

/-- Every non-identity row of the draft's Table 1 appears in the csv with the same identifier
and name (cross-document consistency; status differs: "default" vs "final"). -/
theorem draft_rows_in_csv :
    (draftRegistry.drop 1).all (fun d =>
      csvRegistry.any (fun c => c.code == d.code && c.name == d.name && c.alg == d.alg &&
        c.status == .final)) = true := by decide +kernel

/-- Every implemented algorithm has exactly the identifier its registry row gives, and
looking it up in the extended registry gives it back. -/
theorem lookup_code_all :
    Algorithm.all.all (fun a => lookup extendedRegistry a.code == some a) = true := by
  decide +kernel

/-- Each draft Table 1 algorithm is found again from its identifier in the draft registry. -/
theorem lookup_code_draft :
    (draftRegistry.filterMap Entry.alg).all
      (fun a => lookup draftRegistry a.code == some a) = true := by decide +kernel

theorem Algorithm.mem_all (a : Algorithm) : a ∈ Algorithm.all := by
  cases a <;> decide

/-- Every implemented algorithm's identifier is ASCII. -/
theorem code_ascii : Algorithm.all.all (fun a => a.code.toNat < 128) = true := by
  decide +kernel

theorem lookup_code (a : Algorithm) : lookup extendedRegistry a.code = some a := by
  have h := lookup_code_all
  simp only [List.all_eq_true] at h
  have := h a (Algorithm.mem_all a)
  simpa using this

theorem code_toNat_lt (a : Algorithm) : a.code.toNat < 128 := by
  have h := code_ascii
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h a (Algorithm.mem_all a)

/-- Section 2's prefix rule: the first byte of every multibase value is the identifier of its
algorithm (0x00 for identity). -/
theorem encode_head (e : ExtAlphabets) (a : Algorithm) (d v : Bytes)
    (h : encode e a d = some v) : v.head? = some a.code.toNat := by
  unfold encode at h
  cases hm : a.method e with
  | none => simp [hm] at h
  | some m =>
    cases m with
    | identity =>
      simp [hm] at h
      subst h
      cases a <;> simp [Algorithm.method] at hm <;> rfl
    | bits s =>
      simp [hm, Method.encodeText] at h
      subst h; rfl
    | int s =>
      simp [hm, Method.encodeText] at h
      subst h; rfl
    | base45 =>
      simp [hm, Method.encodeText] at h
      subst h; rfl
    | proquint =>
      simp only [hm, Method.encodeText, bind, Option.bind] at h
      cases ht : encodeProquint d with
      | none => simp [ht] at h
      | some txt =>
        simp [ht] at h
        subst h; rfl

/-- Headline theorem (Abstract: "deterministically identify the base-encoding for a
particular string of data"): from any value produced by `encode`, registry lookup on the
first byte recovers the algorithm. -/
theorem identifies (e : ExtAlphabets) (a : Algorithm) (d v : Bytes)
    (h : encode e a d = some v) :
    (v.head?.bind (fun p => lookup extendedRegistry (Char.ofNat p))) = some a := by
  rw [encode_head e a d v h]
  simp only [Option.bind_some]
  have hc : Char.ofNat a.code.toNat = a.code := Char.ofNat_toNat a.code
  rw [hc, lookup_code]

/-- Appendix B input: "Multibase is awesome! \o/". -/
def testInput : Bytes := asciiBytes "Multibase is awesome! \\o/"

/-- B.1 "Hexadecimal upper-case encoding". -/
theorem testB1 : encodeString .none .base16upper testInput =
    some "F4D756C74696261736520697320617765736F6D6521205C6F2F" := by decide +kernel

/-- B.2 "Base-32 upper-case encoding, no padding". -/
theorem testB2 : encodeString .none .base32upper testInput =
    some "BJV2WY5DJMJQXGZJANFZSAYLXMVZW63LFEEQFY3ZP" := by decide +kernel

/-- B.3 "Base-58 Bitcoin encoding". -/
theorem testB3 : encodeString .none .base58btc testInput =
    some "zYAjKoNbau5KiqmHPmSxYCvn66dA1vLmwbt" := by decide +kernel

/-- B.4 "Base-64 with padding and MIME-encoding": prefix `M`, csv `base64pad`. -/
theorem testB4 : encodeString .none .base64pad testInput =
    some "MTXVsdGliYXNlIGlzIGF3ZXNvbWUhIFxvLw==" := by decide +kernel

/-- B.1-B.3 decode with the draft's own registry. -/
theorem testB123_decode_draft :
    decodeString draftRegistry .none "F4D756C74696261736520697320617765736F6D6521205C6F2F" =
      some (.base16upper, testInput) ∧
    decodeString draftRegistry .none "BJV2WY5DJMJQXGZJANFZSAYLXMVZW63LFEEQFY3ZP" =
      some (.base32upper, testInput) ∧
    decodeString draftRegistry .none "zYAjKoNbau5KiqmHPmSxYCvn66dA1vLmwbt" =
      some (.base58btc, testInput) := by decide +kernel

/-- Observation 1: test value B.4 cannot be decoded with the draft's own registry (no `M`
row in Table 1), but decodes with the csv-extended registry. -/
theorem testB4_not_in_draft :
    decodeString draftRegistry .none "MTXVsdGliYXNlIGlzIGF3ZXNvbWUhIFxvLw==" = none ∧
    decodeString extendedRegistry .none "MTXVsdGliYXNlIGlzIGF3ZXNvbWUhIFxvLw==" =
      some (.base64pad, testInput) := by decide +kernel

/-- Section 2.1: "z2NEpo7TZRRrLZSi2U" encodes "Hello World!" in base58btc. -/
theorem example21 :
    encodeString .none .base58btc (asciiBytes "Hello World!") = some "z2NEpo7TZRRrLZSi2U" ∧
    decodeString draftRegistry .none "z2NEpo7TZRRrLZSi2U" =
      some (.base58btc, asciiBytes "Hello World!") := by decide +kernel

/-- draft-msporny-base58-03 section 5 test vectors (encode and decode). -/
theorem base58_vectors :
    encodeInt base58btcSpec (asciiBytes "The quick brown fox jumps over the lazy dog.") =
      "USm3fpXnKG5EUBx2ndxBDMPVciP5hGey2Jh4NDv6gmeo1LkMeiKrLJUUBk6Z".toList ∧
    encodeInt base58btcSpec [0x00, 0x00, 0x28, 0x7f, 0xb4, 0xcd] = "11233QC4".toList ∧
    decodeInt base58btcSpec "11233QC4".toList = some [0x00, 0x00, 0x28, 0x7f, 0xb4, 0xcd] ∧
    decodeInt base58btcSpec "USm3fpXnKG5EUBx2ndxBDMPVciP5hGey2Jh4NDv6gmeo1LkMeiKrLJUUBk6Z".toList
      = some (asciiBytes "The quick brown fox jumps over the lazy dog.") := by decide +kernel

/-- RFC 4648 section 10 test vectors, BASE64 (padded). -/
theorem rfc4648_base64 :
    ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map
        (fun s => String.ofList (encodeBits base64Pad (asciiBytes s))) =
      ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"] := by decide +kernel

/-- RFC 4648 section 10, BASE32 (padded, upper case). -/
theorem rfc4648_base32 :
    ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map
        (fun s => String.ofList (encodeBits (base32Spec true true) (asciiBytes s))) =
      ["", "MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB", "MZXW6YTBOI======"] := by
  decide +kernel

/-- RFC 4648 section 10, BASE32-HEX. -/
theorem rfc4648_base32hex :
    ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map
        (fun s => String.ofList (encodeBits (base32hexSpec true true) (asciiBytes s))) =
      ["", "CO======", "CPNG====", "CPNMU===", "CPNMUOG=", "CPNMUOJ1", "CPNMUOJ1E8======"] := by
  decide +kernel

/-- RFC 4648 section 10, BASE16. -/
theorem rfc4648_base16 :
    ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map
        (fun s => String.ofList (encodeBits (base16Spec true) (asciiBytes s))) =
      ["", "66", "666F", "666F6F", "666F6F62", "666F6F6261", "666F6F626172"] := by
  decide +kernel

/-- RFC 4648 section 10 vectors decode back (padded base64 and base32). -/
theorem rfc4648_decode :
    ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"].map
        (fun s => decodeBits base64Pad s.toList) =
      ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (fun s => some (asciiBytes s)) ∧
    ["MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB", "MZXW6YTBOI======"].map
        (fun s => decodeBits (base32Spec true true) s.toList) =
      ["f", "fo", "foo", "foob", "fooba", "foobar"].map (fun s => some (asciiBytes s)) := by
  decide +kernel

/-- RFC 4648 section 9 illustration: 0x14fb9c03d97e ↦ "FPucA9l+", 0x14fb9c03d9 ↦
"FPucA9k=", 0x14fb9c03 ↦ "FPucAw==". -/
theorem rfc4648_illustration :
    encodeBits base64Pad [0x14, 0xfb, 0x9c, 0x03, 0xd9, 0x7e] = "FPucA9l+".toList ∧
    encodeBits base64Pad [0x14, 0xfb, 0x9c, 0x03, 0xd9] = "FPucA9k=".toList ∧
    encodeBits base64Pad [0x14, 0xfb, 0x9c, 0x03] = "FPucAw==".toList := by decide +kernel

/-- RFC 4648 section 3.3 (non-alphabet characters rejected), 3.2 (wrong padding rejected),
3.5 (non-zero pad bits rejected), 3.1 (line feeds are non-alphabet). -/
theorem rfc4648_rejections :
    decodeBits base64Pad "Zg=".toList = none ∧
    decodeBits base64Pad "Zh==".toList = none ∧
    decodeBits base64Pad "Zm9v\nYg==".toList = none ∧
    decodeBits base64NoPad "Zg==".toList = none ∧
    decodeBits base64NoPad "Z".toList = none ∧
    decodeBits base64NoPad "Zg".toList = some [0x66] := by decide +kernel

/-- Base 32 is case-insensitive on decoding (draft Table 1 "RFC4648 case-insensitive"). -/
theorem base32_case_insensitive :
    decodeString draftRegistry .none "bjv2wy5djmjqxgzjanfzsaylxmvzw63lfeeqfy3zp" =
      some (.base32, testInput) ∧
    decodeString draftRegistry .none "Bjv2wy5djmjqxgzjanfzsaylxmvzw63lfeeqfy3zp" =
      some (.base32upper, testInput) := by decide +kernel

/-- Identity: "encoder and decoder keeps data unmodified". -/
theorem identity_roundtrip :
    encode .none .identity testInput = some (0 :: testInput) ∧
    decode draftRegistry .none (0 :: testInput) = some (.identity, testInput) := by
  decide +kernel

/-- Round trip of every implemented algorithm whose alphabet is known, on the Appendix B
input and on an input with leading zero bytes (draft registry rows and csv rows). -/
theorem roundtrip_samples :
    (Algorithm.all.filter (fun a => a != .base32z && a != .base58flickr && a != .proquint)).all (fun a =>
      ([testInput, [0, 0, 1, 255, 0], [], [0]].all (fun d =>
        ((encode .none a d).bind (decode extendedRegistry .none)) == some (a, d)))) = true := by
  decide +kernel

/-- With no external alphabets, z-base-32 and Base58 Flickr are unavailable (parameter). -/
theorem ext_unavailable :
    encode .none .base32z testInput = none ∧ encode .none .base58flickr testInput = none := by
  decide


/-- RFC 9285 section 4.3 and 4.4 examples, and the section 6 rejections ("FGW" is 65535, "GGW"
would be 65536, a lone character cannot be decoded, a character outside Table 1). -/
theorem rfc9285_examples :
    String.ofList (encodeBase45 (asciiBytes "AB")) = "BB8" ∧
    String.ofList (encodeBase45 (asciiBytes "Hello!!")) = "%69 VD92EX0" ∧
    String.ofList (encodeBase45 (asciiBytes "base-45")) = "UJCLQE7W581" ∧
    decodeBase45 "QED8WEX0".toList = some (asciiBytes "ietf!") ∧
    decodeBase45 "FGW".toList = some [255, 255] ∧
    decodeBase45 "GGW".toList = none ∧ decodeBase45 "A".toList = none ∧
    decodeBase45 "a00".toList = none := by
  decide +kernel

/-- The twelve dotted quads of arXiv 0901.4016 ("Conclusion and Specification") and their
proquints; an odd number of bytes has no encoding in the text. -/
theorem proquint_examples :
    (([[127,0,0,1], [63,84,220,193], [63,118,7,35], [140,98,193,141], [64,255,6,200],
       [128,30,52,45], [147,67,119,2], [212,58,253,68], [216,35,68,215], [216,68,232,21],
       [198,81,129,136], [12,110,110,204]].map fun b => (encodeProquint b).map String.ofList) =
      ["lusab-babad", "gutih-tugad", "gutuk-bisog", "mudof-sakat", "haguz-biram", "mabiv-gibot",
       "natag-lisaf", "tibup-zujah", "tobog-higil", "todah-vobij", "sinid-makam",
       "budov-kuras"].map some) ∧
    decodeProquint "lusab-babad".toList = some [127, 0, 0, 1] ∧
    encodeProquint [1] = none ∧ decodeProquint "lusa".toList = none := by
  decide +kernel

theorem base45_proquint_multibase :
    encodeString .none .base45 (asciiBytes "AB") = some "RBB8" ∧
    encodeString .none .proquint [127, 0, 0, 1] = some "plusab-babad" ∧
    ((encode .none .base45 testInput).bind (decode extendedRegistry .none)) =
      some (.base45, testInput) ∧
    ((encode .none .proquint [127, 0, 0, 1, 5, 6]).bind (decode extendedRegistry .none)) =
      some (.proquint, [127, 0, 0, 1, 5, 6]) := by
  decide +kernel

end Checks

end Owl2Verify.SemWeb.Full.Multibase
