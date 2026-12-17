/-!
  LeanSemanticWeb.Specs.VcSchemaBarcodes.Common

  Shared basis for the translation of three documents of the Verifiable Credentials family:
  Verifiable Credentials JSON Schema (W3C CR Draft, 4 February 2025), Verifiable Credential
  Barcodes v1.0 (W3C Working Draft, 30 November 2026) and Verifiable Credential Forgery Defense
  v1.0 (W3C Working Draft, 25 August 2026).

  Contents (all structurally recursive, so that `decide` can evaluate them):

  * `Json`: a JSON value (RFC 8259) with integer numbers only, Boolean structural equality,
    lookups, and a small JSON text parser (`Json.parse`) so that the documents' examples can be
    pasted verbatim as raw string literals and parsed;
  * bytes as `List Nat` (each element below 256), bits as `List Bool` (most significant bit
    first), hexadecimal, UTF-8 encoding of strings;
  * base64url (RFC 4648 section 5) with optional `=` padding on decoding;
  * base45 in the chunked form of RFC 9285 (`b45Encode`, `b45Decode`);
  * the general Base Encode / Base Decode algorithms of Controlled Identifiers v1.0
    sections 3.1 / 3.2 (`cidBaseEncode`, `cidBaseDecode`), in their big-integer formulation
    ("Any algorithm with equivalent output MAY be used", CID 2.4).

  The JSON type and lookups follow the same design as `VcExtras.Common` (written afresh here;
  no other `LeanSemanticWeb` module is imported).
-/

namespace LeanSemanticWeb.Specs.VcSchemaBarcodes

/-! ## JSON values -/

/-- A JSON value (RFC 8259), with integer numbers only (no example in the three documents
uses a fraction or an exponent). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited, Repr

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

/-- Is it an object? -/
def isObj : Json → Bool
  | obj _ => true
  | _ => false

/-- A string member. -/
def getStr? (j : Json) (k : String) : Option String := (j.get? k).bind asStr?

/-- An integer member. -/
def getInt? (j : Json) (k : String) : Option Int := (j.get? k).bind asInt?

/-- A value that is "one item or an array of items", read as a list. -/
def oneOrMany : Json → List Json
  | arr xs => xs
  | j => [j]

/-- A value that is "a string or an array of strings", read as a list of strings
(`none` if it is neither, or if an array element is not a string). -/
def strOrStrs? : Json → Option (List String)
  | str s => some [s]
  | arr xs => xs.mapM asStr?
  | _ => none

/-- The `type` of an object read as a list of strings. -/
def types (j : Json) : List String :=
  match j.get? "type" with
  | some t => (strOrStrs? t).getD []
  | none => []

/-- Does `type` contain `t`? -/
def hasType (j : Json) (t : String) : Bool := (j.types).contains t

/-- The member names of an object. -/
def keys : Json → List String
  | obj kvs => kvs.map (·.1)
  | _ => []

/-- Set (replace or append) a member of an object. -/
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

instance : BEq Json := ⟨beq⟩

/-- Member-order-insensitive equality used for JSON Schema `enum` / `const` (JSON Schema
2020-12, section 4.2.2: objects are equal if they have the same set of property names and
equal values).  Implemented with fuel; the fuel is the depth bound. -/
def equiv : Nat → Json → Json → Bool
  | 0, _, _ => false
  | n+1, arr xs, arr ys =>
      xs.length == ys.length && (List.zip xs ys).all (fun p => equiv n p.1 p.2)
  | n+1, obj xs, obj ys =>
      xs.length == ys.length &&
      xs.all (fun p => match (ys.find? (fun q => q.1 == p.1)) with
        | some q => equiv n p.2 q.2
        | none => false)
  | _+1, a, b => beq a b

/-! ### A JSON text parser (RFC 8259, integers only)

The parser works on the UTF-8 bytes of the text (`String.toByteArray`), as natural numbers,
so that the kernel can run it on the examples quickly; strings are decoded from UTF-8. -/

/-- The UTF-8 bytes of a string, as natural numbers. -/
def bytesOf (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

/-- The characters of an ASCII string, read byte by byte (only meaningful for ASCII text; used
to feed the examples to the algorithms cheaply). -/
def asciiChars (s : String) : List Char := (bytesOf s).map Char.ofNat

/-- JSON insignificant whitespace (RFC 8259 section 2): space, LF, TAB, CR. -/
def isWs (c : Nat) : Bool := c == 32 || c == 10 || c == 9 || c == 13

/-- Skip whitespace. -/
def skipWs : List Nat → List Nat
  | [] => []
  | c :: cs => if isWs c then skipWs cs else c :: cs

/-- Value of a hexadecimal digit (as a byte). -/
def hexValN (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else none

/-- Value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat := hexValN c.toNat

/-- The body of a JSON string after the opening quote; `acc` holds the code points, reversed.
UTF-8 multi-byte sequences are decoded (without validity checks). -/
def parseStrBody : List Nat → List Nat → Option (String × List Nat)
  | [], _ => none
  | 34 :: cs, acc => some (String.ofList (acc.reverse.map Char.ofNat), cs)
  | 92 :: 34 :: cs, acc => parseStrBody cs (34 :: acc)
  | 92 :: 92 :: cs, acc => parseStrBody cs (92 :: acc)
  | 92 :: 47 :: cs, acc => parseStrBody cs (47 :: acc)
  | 92 :: 98 :: cs, acc => parseStrBody cs (8 :: acc)
  | 92 :: 102 :: cs, acc => parseStrBody cs (12 :: acc)
  | 92 :: 110 :: cs, acc => parseStrBody cs (10 :: acc)
  | 92 :: 114 :: cs, acc => parseStrBody cs (13 :: acc)
  | 92 :: 116 :: cs, acc => parseStrBody cs (9 :: acc)
  | 92 :: 117 :: a :: b :: c :: d :: cs, acc =>
      match hexValN a, hexValN b, hexValN c, hexValN d with
      | some x, some y, some z, some w => parseStrBody cs ((((x * 16 + y) * 16 + z) * 16 + w) :: acc)
      | _, _, _, _ => none
  | 92 :: _, _ => none
  | c :: d :: cs, acc =>
      if c < 32 then none
      else if c < 128 then parseStrBody (d :: cs) (c :: acc)
      else if c < 224 then parseStrBody cs (((c % 32) * 64 + d % 64) :: acc)
      else match cs with
        | e :: cs' =>
            if c < 240 then parseStrBody cs' (((c % 16) * 4096 + (d % 64) * 64 + e % 64) :: acc)
            else match cs' with
              | f :: cs'' => parseStrBody cs''
                  (((c % 8) * 262144 + (d % 64) * 4096 + (e % 64) * 64 + f % 64) :: acc)
              | [] => none
        | [] => none
  | [_], _ => none

/-- Decimal digits (accumulator, count). -/
def parseDigits : List Nat → Nat → Nat → Nat × Nat × List Nat
  | [], acc, k => (acc, k, [])
  | c :: cs, acc, k =>
      if 48 ≤ c ∧ c ≤ 57 then parseDigits cs (acc * 10 + (c - 48)) (k + 1)
      else (acc, k, c :: cs)

/-- An integer number token; fractions and exponents are rejected (modelling restriction). -/
def parseNum (cs : List Nat) : Option (Json × List Nat) :=
  let (neg, rest) := match cs with
    | 45 :: r => (true, r)
    | r => (false, r)
  match parseDigits rest 0 0 with
  | (_, 0, _) => none
  | (v, k, r) =>
      -- RFC 8259: no leading zeros
      if k > 1 && rest.head? == some 48 then none
      else match r with
        | 46 :: _ => none
        | 101 :: _ => none
        | 69 :: _ => none
        | _ => some (num (if neg then -(v : Int) else (v : Int)), r)

mutual
/-- A JSON value (fuel bounds the number of steps). -/
def parseValue : Nat → List Nat → Option (Json × List Nat)
  | 0, _ => none
  | n+1, cs =>
      match skipWs cs with
      | 110 :: 117 :: 108 :: 108 :: r => some (null, r)
      | 116 :: 114 :: 117 :: 101 :: r => some (bool true, r)
      | 102 :: 97 :: 108 :: 115 :: 101 :: r => some (bool false, r)
      | 34 :: r => (parseStrBody r []).map (fun p => (str p.1, p.2))
      | 91 :: r =>
          match skipWs r with
          | 93 :: r' => some (arr [], r')
          | r' => parseElems n r' []
      | 123 :: r =>
          match skipWs r with
          | 125 :: r' => some (obj [], r')
          | r' => parseMembers n r' []
      | r => parseNum r
/-- Array elements after `[` (at least one element expected). -/
def parseElems : Nat → List Nat → List Json → Option (Json × List Nat)
  | 0, _, _ => none
  | n+1, cs, acc =>
      match parseValue n cs with
      | none => none
      | some (v, r) =>
          match skipWs r with
          | 44 :: r' => parseElems n r' (v :: acc)
          | 93 :: r' => some (arr (v :: acc).reverse, r')
          | _ => none
/-- Object members after `{` (at least one member expected). -/
def parseMembers : Nat → List Nat → List (String × Json) → Option (Json × List Nat)
  | 0, _, _ => none
  | n+1, cs, acc =>
      match skipWs cs with
      | 34 :: r =>
          match parseStrBody r [] with
          | none => none
          | some (k, r1) =>
              match skipWs r1 with
              | 58 :: r2 =>
                  match parseValue n r2 with
                  | none => none
                  | some (v, r3) =>
                      match skipWs r3 with
                      | 44 :: r4 => parseMembers n r4 ((k, v) :: acc)
                      | 125 :: r4 => some (obj ((k, v) :: acc).reverse, r4)
                      | _ => none
              | _ => none
      | _ => none
end

/-- Parse a complete JSON text given as bytes (RFC 8259 `JSON-text = ws value ws`). -/
def parseBytes (bs : List Nat) : Option Json :=
  match parseValue (bs.length + 1) bs with
  | some (v, r) => if skipWs r = [] then some v else none
  | none => none

/-- Parse a complete JSON text. -/
def parse (s : String) : Option Json := parseBytes (bytesOf s)

/-- The bytes of a text given as a list of lines, joined with LF (U+000A).  Long example texts
are stored line by line: the kernel handles many short string literals much faster than one
long one. -/
def linesBytes : List String → List Nat
  | [] => []
  | [l] => bytesOf l
  | l :: ls => bytesOf l ++ 10 :: linesBytes ls

/-- The bytes of a text given in chunks, concatenated without separator. -/
def chunksBytes (cs : List String) : List Nat := cs.flatMap bytesOf

/-- The characters of an ASCII text given in chunks. -/
def chunksChars (cs : List String) : List Char := (chunksBytes cs).map Char.ofNat

/-- Parse a text given as lines. -/
def parseLines (ls : List String) : Option Json := parseBytes (linesBytes ls)

/-- Parse lines and compare with an expected value (for checks). -/
def parsesToL (ls : List String) (j : Json) : Bool :=
  match parseLines ls with
  | some v => beq v j
  | none => false

/-- Are the lines well-formed JSON? -/
def wellFormedL (ls : List String) : Bool := (parseLines ls).isSome

/-- Parse and compare with an expected value (for checks). -/
def parsesTo (s : String) (j : Json) : Bool :=
  match parse s with
  | some v => beq v j
  | none => false

/-- Is the text well-formed JSON (within the integer-only restriction)? -/
def wellFormed (s : String) : Bool := (parse s).isSome

end Json

/-! ## Bytes, bits, hexadecimal, UTF-8 -/

/-- Bytes: natural numbers below 256. -/
abbrev Bytes := List Nat

/-- Parse hexadecimal digits given as bytes (upper or lower case, even length). -/
def hexBytesL : List Nat → Option Bytes
  | [] => some []
  | a :: b :: cs =>
      match Json.hexValN a, Json.hexValN b, hexBytesL cs with
      | some x, some y, some r => some ((x * 16 + y) :: r)
      | _, _, _ => none
  | [_] => none

/-- Bytes from a hexadecimal string (read byte-wise; hexadecimal text is ASCII). -/
def hexBytes? (s : String) : Option Bytes := hexBytesL (Json.bytesOf s)

/-- Bits of a byte, most significant first. -/
def byteBits (b : Nat) : List Bool :=
  [b / 128 % 2 == 1, b / 64 % 2 == 1, b / 32 % 2 == 1, b / 16 % 2 == 1,
   b / 8 % 2 == 1, b / 4 % 2 == 1, b / 2 % 2 == 1, b % 2 == 1]

/-- Bit string of a byte string, most significant bit of the first byte first. -/
def bytesToBits (bs : Bytes) : List Bool := bs.flatMap byteBits

/-- Value of a bit list read most significant first. -/
def bitsVal (bs : List Bool) : Nat := bs.foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0

/-- The `n` low bits of `v`, most significant first. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, v => (v / 2 ^ n % 2 == 1) :: natBits n v

/-- Pack bits into bytes (groups of eight); a trailing incomplete group is dropped. -/
def bitsToBytes : List Bool → Bytes
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      bitsVal [b0, b1, b2, b3, b4, b5, b6, b7] :: bitsToBytes rest
  | _ => []

/-- UTF-8 encoding of one character (RFC 3629). -/
def utf8Char (c : Char) : Bytes :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- UTF-8 encoding of a string ([INFRA] "UTF-8 encode"). -/
def utf8 (s : String) : Bytes := s.toList.flatMap utf8Char

/-! ## base64url (RFC 4648 section 5) -/

/-- The base64url alphabet (CID 2.4, header `u`). -/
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

/-- Six-bit groups of the characters, `none` on a character outside the alphabet; `=`
padding is accepted only at the end. -/
def b64uBits : List Char → Option (List Bool)
  | [] => some []
  | ['='] => some []
  | ['=', '='] => some []
  | c :: cs =>
      match b64uVal c, b64uBits cs with
      | some v, some r => some (natBits 6 v ++ r)
      | _, _ => none

/-- base64url decoding (leftover bits that do not fill a byte are discarded). -/
def b64uDecode (s : List Char) : Option Bytes := (b64uBits s).map bitsToBytes

/-- Character for a 6-bit value. -/
def b64uChar (v : Nat) : Char := b64uAlphabet.getD v 'A'

/-- base64url encoding of a bit list, padding the last group with zero bits, no `=`. -/
def b64uEncodeBits : List Bool → List Char
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
      b64uChar (bitsVal [b0, b1, b2, b3, b4, b5]) :: b64uEncodeBits rest
  | [] => []
  | rest => [b64uChar (bitsVal (rest ++ List.replicate (6 - rest.length) false))]

/-- base64url-no-pad encoding of bytes. -/
def b64uEncode (bs : Bytes) : List Char := b64uEncodeBits (bytesToBits bs)

/-- Multibase base64url (`u` header, CID 2.4). -/
def mbB64uEncode (bs : Bytes) : String := String.ofList ('u' :: b64uEncode bs)

/-- Decode a Multibase base64url string (`none` without the `u` header). -/
def mbB64uDecode (s : String) : Option Bytes :=
  match s.toList with
  | 'u' :: cs => b64uDecode cs
  | _ => none

/-! ## base45 (RFC 9285), chunked -/

/-- The base45 alphabet as given in Verifiable Credential Barcodes 3.1.1 step 4
("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:"), which is the RFC 9285 alphabet. -/
def b45Alphabet : List Char := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:".toList

/-- Position of a character in a list. -/
def indexOfC (c : Char) : List Char → Option Nat
  | [] => none
  | d :: ds => if c = d then some 0 else (indexOfC c ds).map (· + 1)

/-- Value of a base45 character. -/
def b45Val (c : Char) : Option Nat := indexOfC c b45Alphabet

/-- Character of a base45 digit. -/
def b45Char (v : Nat) : Char := b45Alphabet.getD v '0'

/-- RFC 9285 section 4: each pair of bytes `[a, b]` with `n = a*256 + b` becomes
`c d e` with `n = c + d*45 + e*45*45`; a final single byte becomes two characters. -/
def b45Encode : Bytes → List Char
  | a :: b :: rest =>
      let n := a * 256 + b
      b45Char (n % 45) :: b45Char (n / 45 % 45) :: b45Char (n / 2025) :: b45Encode rest
  | [a] => [b45Char (a % 45), b45Char (a / 45)]
  | [] => []

/-- RFC 9285 section 4.2 decoding; `none` on a bad character, a group value above 65535
(resp. 255 for a final pair), or a dangling single character. -/
def b45Decode : List Char → Option Bytes
  | c :: d :: e :: rest =>
      match b45Val c, b45Val d, b45Val e, b45Decode rest with
      | some x, some y, some z, some r =>
          let n := x + y * 45 + z * 2025
          if n ≤ 65535 then some (n / 256 :: n % 256 :: r) else none
      | _, _, _, _ => none
  | [c, d] =>
      match b45Val c, b45Val d with
      | some x, some y => let n := x + y * 45; if n ≤ 255 then some [n] else none
      | _, _ => none
  | [_] => none
  | [] => some []

/-! ## CID 1.0 Base Encode / Base Decode (sections 3.1 / 3.2) -/

/-- Big-endian integer value of a byte list. -/
def bytesVal (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b) 0

/-- Digits of `n` in base `base`, most significant first (fuel = number of digits bound). -/
def digitsOf (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n => if n = 0 then [] else digitsOf base f (n / base) ++ [n % base]

/-- Number of leading elements satisfying `p`. -/
def countLeading {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => if p x then countLeading p xs + 1 else 0

/-- CID 3.1 Base Encode, in its big-integer form: the leading zero bytes become copies of
`baseAlphabet[0]` (steps 2, 6) and the rest is the integer value of the remaining bytes
written in `targetBase` without leading zero digits (steps 3-5, 7).  The array-based loop of
the text computes exactly these digits; that equivalence is the modelling note. -/
def cidBaseEncode (bytes : Bytes) (targetBase : Nat) (baseAlphabet : List Char) : List Char :=
  let zeroes := countLeading (· == 0) bytes
  let rest := bytes.drop zeroes
  let ds := digitsOf targetBase (8 * rest.length + 1) (bytesVal rest)
  List.replicate zeroes (baseAlphabet.getD 0 ' ') ++ ds.map (fun d => baseAlphabet.getD d ' ')

/-- Bytes of `n`, big-endian, without leading zeros (fuel bound). -/
def natBytes : Nat → Nat → Bytes
  | 0, _ => []
  | f+1, n => if n = 0 then [] else natBytes f (n / 256) ++ [n % 256]

/-- CID 3.2 Base Decode, big-integer form: leading `baseAlphabet[0]` characters become zero
bytes (step 3, 7), the rest is read as an integer in `sourceBase` and written in base 256
without leading zeros (steps 4-6, 8).  `none` on a character outside the alphabet (the text
gives no error rule; see the coverage file). -/
def cidBaseDecode (src : List Char) (sourceBase : Nat) (baseAlphabet : List Char) :
    Option Bytes :=
  let zeroes := countLeading (fun c => c == baseAlphabet.getD 0 ' ') src
  let rest := src.drop zeroes
  match rest.mapM (fun c => indexOfC c baseAlphabet) with
  | none => none
  | some ds =>
      let n := ds.foldl (fun acc d => acc * sourceBase + d) 0
      some (List.replicate zeroes 0 ++ natBytes (8 * rest.length + 1) n)

end LeanSemanticWeb.Specs.VcSchemaBarcodes
