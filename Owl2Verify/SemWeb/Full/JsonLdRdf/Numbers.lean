/-
JSON-LD 1.1 API, Part 5a: numbers. §8.6 Data Round Tripping says "xsd:double's value space is
defined by the IEEE double-precision 64-bit floating point type [IEEE-754-2008]" and gives the
canonical form of a double as the JavaScript expression
`(value).toExponential(15).replace(/(\d)0*e\+?/,'$1E')` (Example 21); RFC 8785 (JCS) §3.2.2.3
serialises numbers "according to Section 7.1.12.1 of [ECMA-262], including the "Note 2"
enhancement". This file transcribes, from ECMA-262 10th edition (2019, saved under
`complete/src/ecma262-10.txt`):
* §6.1.6 "the Number value for x" (IEEE 754 round to nearest, ties to even, with overflow to
  infinity), as `roundToDouble`;
* §7.1.12.1 NumberToString with Note 2, as `numberToString`;
* §20.1.3.2 Number.prototype.toExponential, as `toExponential`;
and builds the §8.6 canonical lexical form of an xsd:double and the conversion of an
xsd:integer / xsd:double lexical form to a JSON number (§8.5 step 2.4.3) on top of them.

Numbers are exact rationals `num / den` of natural numbers; every operation is integer
arithmetic, so the kernel can evaluate the checks.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.ToRdf

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## IEEE 754 binary64 -/

/-- An IEEE 754 binary64 value (ECMAScript Number). A finite value is
`(-1)^neg × sig × 2^exp` in the canonical form of the encoding: a normal number has
`2^52 ≤ sig < 2^53` and `-1074 ≤ exp ≤ 971`; a subnormal number or zero has `sig < 2^52` and
`exp = -1074`. `neg` with `sig = 0` is -0. -/
inductive Float64 where
  | finite (neg : Bool) (sig : Nat) (exp : Int)
  | inf (neg : Bool)
  | nan
deriving Repr, DecidableEq, Inhabited

/-- Decode the 64-bit pattern of a binary64 value (sign bit, 11-bit biased exponent, 52-bit
fraction): exponent 2047 is infinity (fraction 0) or NaN; exponent 0 is zero or subnormal
(`fraction × 2^-1074`); otherwise `(2^52 + fraction) × 2^(exponent - 1075)`. -/
def Float64.ofBits (b : Nat) : Float64 :=
  let neg : Bool := (b / (2 ^ 63 : Nat)) % 2 == 1
  let bexp : Nat := (b / (2 ^ 52 : Nat)) % 2048
  let frac : Nat := b % (2 ^ 52 : Nat)
  if bexp == 2047 then (if frac == 0 then .inf neg else .nan)
  else if bexp == 0 then .finite neg frac (-1074)
  else .finite neg (2 ^ 52 + frac) ((bexp : Int) - 1075)

/-- `⌊log2 (num / den)⌋` for positive `num`, `den`. -/
def floorLog2Q (num den : Nat) : Int :=
  let l : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
  -- q ≥ 2^l ?
  let ge : Bool :=
    if l ≥ 0 then decide (num ≥ den * 2 ^ l.toNat) else decide (num * 2 ^ (-l).toNat ≥ den)
  if ge then l else l - 1

/-- Round `num / den` to the nearest natural number, ties to even. -/
def roundHalfEven (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r > den then q + 1
  else if 2 * r < den then q
  else if q % 2 == 0 then q else q + 1

/-- Round `num / den` to the nearest natural number, ties up (away from zero). -/
def roundHalfUp (num den : Nat) : Nat :=
  let q := num / den
  if 2 * (num % den) ≥ den then q + 1 else q

/-- ECMA-262 §6.1.6.1 "the Number value for x": "Consider the set of all finite values of the
Number type, with -0 removed and with two additional values added to it ..., namely 2^1024
... and -2^1024 ... Choose the member of this set that is closest in value to x. If two values
of the set are equally close, then the one with an even significand is chosen; for this
purpose, the two extra values 2^1024 and -2^1024 are considered to have even significands.
Finally, if 2^1024 was chosen, replace it with +∞; if -2^1024 was chosen, replace it with -∞;
if +0 was chosen, replace it with -0 if and only if x is less than zero". Here
`x = (-1)^neg × num / den` (`den > 0`). -/
def roundToDouble (neg : Bool) (num den : Nat) : Float64 :=
  if num == 0 then .finite false 0 (-1074) else
  let e0 := floorLog2Q num den - 52
  let e : Int := if e0 < -1074 then -1074 else e0
  let (n', d') : Nat × Nat :=
    if e ≥ 0 then (num, den * 2 ^ e.toNat) else (num * 2 ^ (-e).toNat, den)
  let r := roundHalfEven n' d'
  let (r, e) := if r == 2 ^ 53 then (2 ^ 52, e + 1) else (r, e)
  if e > 971 then .inf neg else .finite neg r e

/-- The binary64 value of a JSON number (the JSON number is the exact decimal of `JNum`;
"the Number value for" it). -/
def JNum.toFloat64 (n : JNum) : Float64 :=
  let neg := decide (n.mantissa < 0)
  let m := n.mantissa.natAbs
  if n.exponent ≥ 0 then roundToDouble neg (m * 10 ^ n.exponent.toNat) 1
  else roundToDouble neg m (10 ^ (-n.exponent).toNat)

/-- The exact magnitude of a finite value as `(num, den)`. -/
def Float64.magnitude (sig : Nat) (exp : Int) : Nat × Nat :=
  if exp ≥ 0 then (sig * 2 ^ exp.toNat, 1) else (sig, 2 ^ (-exp).toNat)

/-- `⌊log10 (num / den)⌋` for positive `num`, `den`. -/
def floorLog10Q (num den : Nat) : Int :=
  let l : Int := (numDigits num : Int) - (numDigits den : Int)
  let ge : Bool :=
    if l ≥ 0 then decide (num ≥ den * 10 ^ l.toNat) else decide (num * 10 ^ (-l).toNat ≥ den)
  if ge then l else l - 1

/-- `num/den × 10^p` as a pair. -/
def scale10 (num den : Nat) (p : Int) : Nat × Nat :=
  if p ≥ 0 then (num * 10 ^ p.toNat, den) else (num, den * 10 ^ (-p).toNat)

/-- "the Number value for s × 10^(n-k) is m" for a positive finite `m = sig × 2^exp`. -/
def roundTrips (s : Nat) (nk : Int) (sig : Nat) (exp : Int) : Bool :=
  let (a, b) := scale10 s 1 nk
  roundToDouble false a b == .finite false sig exp

/-- ECMA-262 §7.1.12.1 step 5 with Note 2, for a positive finite value `sig × 2^exp`: "let n,
k, and s be integers such that k ≥ 1, 10^(k-1) ≤ s < 10^k, the Number value for s × 10^(n-k)
is m, and k is as small as possible. If there are multiple possibilities for s, choose the
value of s for which s × 10^(n-k) is closest in value to m. If there are two such possible
values of s, choose the one that is even." For each k (1 to 17; 17 digits always suffice for a
binary64) the exponent n is fixed by `10^(k-1) ≤ s < 10^k`; the candidates are the two k-digit
integers around `m × 10^(k-n)`, because the reals whose Number value is m form an interval
around m. Returns `(s, n, k)`. -/
def shortestDigits (sig : Nat) (exp : Int) : Nat × Int × Nat :=
  let (num, den) := Float64.magnitude sig exp
  let n0 := floorLog10Q num den + 1
  let tryK (k : Nat) : Option (Nat × Int × Nat) :=
    let (a, b) := scale10 num den ((k : Int) - n0)
    let lo := a / b
    let exact := a % b == 0
    let hi := lo + 1
    -- a candidate s with exponent n, normalised when s = 10^k
    let norm (s : Nat) : Nat × Int := if s == 10 ^ k then (10 ^ (k - 1), n0 + 1) else (s, n0)
    let (sLo, nLo) := norm lo
    let (sHi, nHi) := norm hi
    let okLo := roundTrips sLo (nLo - k) sig exp
    let okHi := !exact && roundTrips sHi (nHi - k) sig exp
    if okLo && okHi then
      -- the closer one; on a tie the even one
      let near := roundHalfEven a b
      let (s, n) := norm near
      some (s, n, k)
    else if okLo then some (sLo, nLo, k)
    else if okHi then some (sHi, nHi, k)
    else none
  match (List.range 17).findSome? (fun i => tryK (i + 1)) with
  | some r => r
  | none =>
    let (a, b) := scale10 num den (17 - n0)
    let (s, n) := let s := roundHalfEven a b
      if s == 10 ^ 17 then (10 ^ 16, n0 + 1) else (s, n0)
    (s, n, 17)

/-- `count` copies of the character `c`. -/
def replicateChar (count : Nat) (c : Char) : List Char := List.replicate count c

/-- ECMA-262 §7.1.12.1 NumberToString ( m ), with the Note 2 version of step 5:
1. If m is NaN, return the String "NaN".
2. If m is +0 or -0, return the String "0".
3. If m is less than zero, return the string-concatenation of "-" and ! NumberToString(-m).
4. If m is +∞, return the String "Infinity".
5. (`shortestDigits`)
6. If k ≤ n ≤ 21, return the k digits of s followed by n - k occurrences of "0".
7. If 0 < n ≤ 21, return the most significant n digits of s, ".", the remaining k - n digits.
8. If -6 < n ≤ 0, return "0.", -n occurrences of "0", and the k digits of s.
9. Otherwise, if k = 1, return the single digit of s, "e", "+" or "-" according to whether
   n - 1 is positive or negative, and the decimal representation of abs(n - 1).
10. Return the most significant digit of s, ".", the remaining k - 1 digits, "e", the sign and
    abs(n - 1). -/
def numberToString : Float64 → String
  | .nan => "NaN"
  | .inf neg => if neg then "-Infinity" else "Infinity"
  | .finite neg sig exp =>
    if sig == 0 then "0" else
    let sign := if neg then "-" else ""
    let (s, n, k) := shortestDigits sig exp
    let ds := natToDigits s
    let expPart : String :=
      let e := n - 1
      "e" ++ (if e ≥ 0 then "+" else "-") ++ natToStr e.natAbs
    sign ++
    if (k : Int) ≤ n ∧ n ≤ 21 then
      String.ofList (ds ++ replicateChar (n - k).toNat '0')
    else if 0 < n ∧ n ≤ 21 then
      String.ofList (ds.take n.toNat ++ ['.'] ++ ds.drop n.toNat)
    else if -6 < n ∧ n ≤ 0 then
      String.ofList (['0', '.'] ++ replicateChar (-n).toNat '0' ++ ds)
    else if k == 1 then
      String.ofList ds ++ expPart
    else
      String.ofList (ds.take 1 ++ ['.'] ++ ds.drop 1) ++ expPart

/-- ECMA-262 §20.1.3.2 Number.prototype.toExponential ( fractionDigits ) for a given
`fractionDigits = f` (0 ≤ f ≤ 100):
"If x = 0, then Let m be the String value consisting of f + 1 occurrences of the code unit
0x0030 (DIGIT ZERO). Let e be 0. Else ... Let e and n be integers such that 10^f ≤ n < 10^(f+1)
and for which the exact mathematical value of n × 10^(e-f) - x is as close to zero as possible.
If there are two such sets of e and n, pick the e and n for which n × 10^(e-f) is larger.
Let m be the String value consisting of the digits of the decimal representation of n. If
f ≠ 0, then Let a be the first code unit of m, and let b be the remaining f code units of m.
Set m to the string-concatenation of a, ".", and b. If e = 0, then Let c be "+". Let d be "0".
Else, If e > 0, let c be "+". Else e ≤ 0, Let c be "-". Set e to -e. Let d be the String
value consisting of the digits of the decimal representation of e. Set m to the
string-concatenation of m, "e", c, and d. Return the string-concatenation of s and m." -/
def toExponential (x : Float64) (f : Nat) : String :=
  match x with
  | .nan => "NaN"
  | .inf neg => (if neg then "-" else "") ++ "Infinity"
  | .finite neg sig exp =>
    let s := if neg && sig != 0 then "-" else ""
    let (digits, e) : List Char × Int :=
      if sig == 0 then (replicateChar (f + 1) '0', 0) else
      let (num, den) := Float64.magnitude sig exp
      let e0 := floorLog10Q num den
      let (a, b) := scale10 num den ((f : Int) - e0)
      let n := roundHalfUp a b
      let (n, e) := if n == 10 ^ (f + 1) then (10 ^ f, e0 + 1) else (n, e0)
      (natToDigits n, e)
    let m := if f != 0 then digits.take 1 ++ ['.'] ++ digits.drop 1 else digits
    let (c, d) := if e == 0 then ('+', "0")
      else if e > 0 then ('+', natToStr e.natAbs) else ('-', natToStr e.natAbs)
    s ++ String.ofList m ++ "e" ++ String.ofList [c] ++ d

/-- The replacement `.replace(/(\d)0*e\+?/,'$1E')` of §8.6 Example 21: the leftmost match of a
digit followed by zeros, `e` and an optional `+` is replaced by that digit and `E`. -/
def replaceExponentMarker (s : String) : String :=
  let rec go : Nat → List Char → List Char → List Char
    | 0, acc, rest => acc.reverse ++ rest
    | fuel + 1, acc, rest =>
      match rest with
      | [] => acc.reverse
      | c :: r =>
        if isDigitC c then
          let afterZeros := r.dropWhile (· == '0')
          match afterZeros with
          | 'e' :: r' =>
            let r'' := match r' with
              | '+' :: t => t
              | t => t
            acc.reverse ++ [c, 'E'] ++ r''
          | _ => go fuel (c :: acc) r
        else go fuel (c :: acc) r
  String.ofList (go (s.length + 1) [] s.toList)

/-- §8.6 "The canonical lexical form of a double ... In JavaScript, implementers can use the
following snippet of code to convert a double to canonical lexical form:
`(value).toExponential(15).replace(/(\d)0*e\+?/,'$1E')`" (Example 21), applied to the
binary64 value of the JSON number (`JNum.toFloat64`, IEEE rounding). -/
def canonicalDoubleIeee (n : JNum) : String :=
  replaceExponentMarker (toExponential n.toFloat64 15)

/-- A finite binary64 value as a JSON number of the internal representation: the decimal
`s × 10^(n-k)` that NumberToString writes (the shortest decimal whose Number value is the
value). Infinities and NaN have no JSON number. -/
def Float64.toJNum? : Float64 → Option JNum
  | .finite neg sig exp =>
    if sig == 0 then some ⟨0, 0⟩ else
    let (s, n, k) := shortestDigits sig exp
    some ⟨(if neg then -(s : Int) else (s : Int)), n - (k : Int)⟩
  | _ => none

/-- §8.5 step 2.4.3: "if the datatype IRI of value equals xsd:integer or xsd:double and its
lexical form is a valid xsd:integer or xsd:double according [XMLSCHEMA11-2], set converted value
to the result of converting the lexical form to a JSON number". An xsd:integer lexical form is
converted exactly (a "long"); an xsd:double lexical form is converted to its binary64 value
("the Number value for" the decimal), which is `none` when it overflows to an infinity; `INF`,
`-INF`, `+INF` and `NaN` have no JSON number. -/
def lexicalToNumberIeee (datatype lexical : String) : Option JNum :=
  if datatype == xsdInteger then parseDecimalLexical false lexical
  else if datatype == xsdDouble then
    (parseDecimalLexical true lexical).bind (fun n => n.toFloat64.toJNum?)
  else none

/-- §8.6 number formatting with IEEE 754 doubles: the canonical double form of Example 21, the
exact canonical integer form, and `lexicalToNumberIeee`. -/
def ieeeNumberFormatting : NumberFormatting where
  toDoubleLexical := canonicalDoubleIeee
  toIntegerLexical := canonicalIntegerDecimal
  lexicalToNumber := lexicalToNumberIeee

end Owl2Verify.SemWeb.Full.JsonLdRdf
