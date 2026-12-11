import Owl2Verify.SemWeb.Full.XsdDatatypes.Core

/-!
# XSD 1.1 Part 2 — numerals and generic number functions (D.1, E.1, 3.3.1–3.3.3, E.4)

* productions [45]–[55] (D.1.1 "Numerals and Fragments Thereof", special representations);
* every function of E.1 ("Generic Number-related Functions"), transcribed function by function;
* the decimal datatype (3.3.3: production [3], decimalLexicalMap, decimalCanonicalMap);
* string and boolean (3.3.1, 3.3.2, productions [1], [2], and the E.4 maps).

Where the printed algorithm of E.1 cannot be executed as written (typographical errors), the
function below implements the evident intent, and a separate `…Literal` definition keeps the
printed text when it is executable, with a theorem showing the disagreement. See the
Observations section of the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

open Gram

/-! ## D.1.1 productions -/

/-- [45] `digit ::= [0-9]` -/
def digit : Gram := chr isDigitChar
/-- [46] `unsignedNoDecimalPtNumeral ::= digit+` -/
def unsignedNoDecimalPtNumeral : Gram := plus digit
/-- Optional sign `('+' | '-')?` -/
def optSign : Gram := opt (alt (ch '+') (ch '-'))
/-- [47] `noDecimalPtNumeral ::= ('+' | '-')? unsignedNoDecimalPtNumeral` -/
def noDecimalPtNumeral : Gram := seq optSign unsignedNoDecimalPtNumeral
/-- [48] `fracFrag ::= digit+` -/
def fracFrag : Gram := plus digit
/-- [49] `unsignedDecimalPtNumeral ::= (unsignedNoDecimalPtNumeral '.' fracFrag?) | ('.' fracFrag)` -/
def unsignedDecimalPtNumeral : Gram :=
  alt (seqs [unsignedNoDecimalPtNumeral, ch '.', opt fracFrag]) (seq (ch '.') fracFrag)
/-- [50] `unsignedFullDecimalPtNumeral ::= unsignedNoDecimalPtNumeral '.' fracFrag` -/
def unsignedFullDecimalPtNumeral : Gram := seqs [unsignedNoDecimalPtNumeral, ch '.', fracFrag]
/-- [51] `decimalPtNumeral ::= ('+' | '-')? unsignedDecimalPtNumeral` -/
def decimalPtNumeral : Gram := seq optSign unsignedDecimalPtNumeral
/-- [52] `unsignedScientificNotationNumeral ::= (unsignedNoDecimalPtNumeral |
unsignedDecimalPtNumeral) ('e' | 'E') noDecimalPtNumeral` -/
def unsignedScientificNotationNumeral : Gram :=
  seqs [alt unsignedNoDecimalPtNumeral unsignedDecimalPtNumeral, alt (ch 'e') (ch 'E'),
    noDecimalPtNumeral]
/-- [53] `scientificNotationNumeral ::= ('+' | '-')? unsignedScientificNotationNumeral` -/
def scientificNotationNumeral : Gram := seq optSign unsignedScientificNotationNumeral
/-- [54] `minimalNumericalSpecialRep ::= 'INF' | '-INF' | 'NaN'` -/
def minimalNumericalSpecialRep : Gram :=
  alts [lit "INF".toList, lit "-INF".toList, lit "NaN".toList]
/-- [55] `numericalSpecialRep ::= '+INF' | minimalNumericalSpecialRep` -/
def numericalSpecialRep : Gram := alt (lit "+INF".toList) minimalNumericalSpecialRep

/-- [3] `decimalLexicalRep ::= decimalPtNumeral | noDecimalPtNumeral` -/
def decimalLexicalRep : Gram := alt decimalPtNumeral noDecimalPtNumeral

/-- [4] `floatRep ::= noDecimalPtNumeral | decimalPtNumeral | scientificNotationNumeral |
numericalSpecialRep` -/
def floatRep : Gram :=
  alts [noDecimalPtNumeral, decimalPtNumeral, scientificNotationNumeral, numericalSpecialRep]
/-- [5] `doubleRep` (same right-hand side as [4]) -/
def doubleRep : Gram := floatRep

example : decimalLexicalRep "-1.23".toList = true := by decide +kernel
example : decimalLexicalRep "12678967.543233".toList = true := by decide +kernel
example : decimalLexicalRep "+100000.00".toList = true := by decide +kernel
example : decimalLexicalRep "210".toList = true := by decide +kernel
example : decimalLexicalRep ".5".toList = true := by decide +kernel
example : decimalLexicalRep "5.".toList = true := by decide +kernel
example : decimalLexicalRep ".".toList = false := by decide +kernel
example : decimalLexicalRep "1e5".toList = false := by decide +kernel
example : floatRep "1.0E2".toList = true := by decide +kernel
example : floatRep "-INF".toList = true := by decide +kernel
example : floatRep "+NaN".toList = false := by decide +kernel
example : floatRep "1.e-3".toList = true := by decide +kernel

/-! ## E.1 auxiliary functions operating on numeral fragments -/

/-- E.1 ·digitValue· (d) → integer: "0 when d = '0', 1 when d = '1', ..." -/
def digitValue (d : Char) : Nat := d.toNat - '0'.toNat

/-- E.1 ·digitSequenceValue· (S): "the sum of ·digitValue·(S[i]) × 10^(length(S)−i) where i
runs over the domain of S". The domain of S is taken as 1 … length(S) (Observation: with a
0-based domain the formula is off by a factor of ten). -/
def digitSequenceValue (S : Str) : Nat :=
  let n := S.length
  ((List.range n).map fun k => digitValue (S.getD k '0') * 10 ^ (n - (k + 1))).foldl (· + ·) 0

/-- E.1 ·fractionDigitSequenceValue· (S): printed "the sum of ·digitValue·(S[i]) − 10^−i";
the `−` is read as `×` (Observation), 1-based domain. -/
def fractionDigitSequenceValue (S : Str) : Rat :=
  ((List.range S.length).map fun k =>
    (digitValue (S.getD k '0') : Rat) / pow10 (k + 1)).foldl (· + ·) 0

/-- E.1 ·fractionFragValue· (N) = ·fractionDigitSequenceValue·(S). -/
def fractionFragValue (N : Str) : Rat := fractionDigitSequenceValue N

/-! ## E.1 generic numeral-to-number lexical mappings -/

/-- E.1 ·unsignedNoDecimalMap· (N) = ·digitSequenceValue·(S). -/
def unsignedNoDecimalMap (N : Str) : Nat := digitSequenceValue N

/-- Split off an optional leading sign: returns (is '-' present, rest). -/
def splitSign : Str → Bool × Str
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- E.1 ·noDecimalMap· (N): "−1 × ·unsignedNoDecimalMap·(U) when '-' is present, and
·unsignedNoDecimalMap·(U) otherwise." -/
def noDecimalMap (N : Str) : Int :=
  let (neg, U) := splitSign N
  if neg then -(unsignedNoDecimalMap U : Int) else (unsignedNoDecimalMap U : Int)

/-- Split a literal at the first occurrence of character `c` (if any). -/
def splitAtChar (c : Char) : Str → Option (Str × Str)
  | [] => none
  | x :: xs => if x = c then some ([], xs) else
      match splitAtChar c xs with
      | some (a, b) => some (x :: a, b)
      | none => none

/-- E.1 ·unsignedDecimalPtMap· (D): D is an optional N, '.', an optional F; return
·unsignedNoDecimalMap·(N) when F is absent, ·fractionFragValue·(F) when N is absent, the sum
otherwise. -/
def unsignedDecimalPtMap (D : Str) : Rat :=
  match splitAtChar '.' D with
  | none => (unsignedNoDecimalMap D : Rat)
  | some (N, F) =>
    if F.isEmpty then (unsignedNoDecimalMap N : Rat)
    else if N.isEmpty then fractionFragValue F
    else (unsignedNoDecimalMap N : Rat) + fractionFragValue F

/-- E.1 ·decimalPtMap· (N): "−·unsignedDecimalPtMap·(U) when '-' is present, and
·unsignedDecimalPtMap·(U) otherwise." -/
def decimalPtMap (N : Str) : Rat :=
  let (neg, U) := splitSign N
  if neg then -(unsignedDecimalPtMap U) else unsignedDecimalPtMap U

/-- Split at the first 'e' or 'E'. -/
def splitAtExp (s : Str) : Option (Str × Str) :=
  match splitAtChar 'e' s with
  | some p => some p
  | none => splitAtChar 'E' s

/-- E.1 ·scientificMap· (N): N is C, 'e' or 'E', then E (a noDecimalPtNumeral). The printed
algorithm multiplies by `10 ^ ·unsignedDecimalPtMap·(E)`; E may carry a sign, which
·unsignedDecimalPtMap· does not accept, so the exponent is computed with ·noDecimalMap·
(Observation). -/
def scientificMap (N : Str) : Rat :=
  match splitAtExp N with
  | none => 0
  | some (C, E) =>
    if C.contains '.' then decimalPtMap C * zpow10 (noDecimalMap E)
    else (noDecimalMap C : Rat) * zpow10 (noDecimalMap E)

/-! ## E.1 auxiliary functions producing numeral fragments -/

/-- E.1 ·digit· (i): "'0' when i = 0, '1' when i = 1, ..." -/
def digitChar (i : Nat) : Char := Char.ofNat ('0'.toNat + i)

/-- E.1 ·digitRemainderSeq· (i): "s[0] = i and s[j+1] = s[j] ·div· 10", as a function of j. -/
def digitRemainderSeq (i : Nat) (j : Nat) : Nat := i / 10 ^ j

/-- E.1 ·digitSeq· (i): "s[j] = ·digitRemainderSeq·(i)[j] ·mod· 10". -/
def digitSeq (i : Nat) (j : Nat) : Nat := digitRemainderSeq i j % 10

/-- E.1 ·lastSignificantDigit· (s): "the smallest nonnegative integer j such that s[j+1] is
0". The search is bounded by `fuel` (modelling note: for the sequences used, fuel = number of
digits + 1 suffices). -/
def lastSignificantDigit {α : Type} [DecidableEq α] [OfNat α 0] (s : Nat → α) (fuel : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | f + 1, j => if s (j + 1) = 0 then j else go f (j + 1)
  go fuel 0

/-- E.1 ·FractionDigitRemainderSeq· (f) as printed: "s[0] = f − 10, and s[j+1] = (s[j] ·mod· 1)
− 10". Kept for the record; it contradicts the worked example (see theorem below). -/
def FractionDigitRemainderSeqLiteral (f : Rat) : Nat → Rat
  | 0 => f - 10
  | j + 1 => mod (FractionDigitRemainderSeqLiteral f j) 1 - 10

/-- E.1 ·FractionDigitRemainderSeq· (f), with the evident reading `× 10` for the printed
`− 10`: "s[0] = f × 10, and s[j+1] = (s[j] ·mod· 1) × 10". -/
def FractionDigitRemainderSeq (f : Rat) : Nat → Rat
  | 0 => f * 10
  | j + 1 => mod (FractionDigitRemainderSeq f j) 1 * 10

/-- E.1 ·fractionDigitSeq· (f): "s[j] = ·FractionDigitRemainderSeq·(f)[j] ·div· 1". -/
def fractionDigitSeq (f : Rat) (j : Nat) : Int := div (FractionDigitRemainderSeq f j) 1

/-- E.1 ·fractionDigitsCanonicalFragmentMap· (f): "·digit·(·fractionDigitSeq·(f)[0]) & ... &
·digit·(·fractionDigitSeq·(f)[·lastSignificantDigit·(·FractionDigitRemainderSeq·(f))])". -/
def fractionDigitsCanonicalFragmentMap (f : Rat) : Str :=
  let last := lastSignificantDigit (FractionDigitRemainderSeq f) (f.den + 1)
  (List.range (last + 1)).map fun j => digitChar (fractionDigitSeq f j).toNat

/-! ## E.1 generic number-to-numeral canonical mappings -/

/-- E.1 ·unsignedNoDecimalPtCanonicalMap· (i): "·digit·(·digitSeq·(i)[·lastSignificantDigit·
(·digitRemainderSeq·(i))]) & ... & ·digit·(·digitSeq·(i)[0])" (reverse order). -/
def unsignedNoDecimalPtCanonicalMap (i : Nat) : Str :=
  let last := lastSignificantDigit (digitRemainderSeq i) (numDigits 10 i + 1)
  ((List.range (last + 1)).map fun j => digitChar (digitSeq i j)).reverse

/-- E.1 ·noDecimalPtCanonicalMap· (i): "'-' & ·unsignedNoDecimalPtCanonicalMap·(−i) when i is
negative, ·unsignedNoDecimalPtCanonicalMap·(i) otherwise." -/
def noDecimalPtCanonicalMap (i : Int) : Str :=
  if i < 0 then '-' :: unsignedNoDecimalPtCanonicalMap (-i).toNat
  else unsignedNoDecimalPtCanonicalMap i.toNat

/-- E.1 ·unsignedDecimalPtCanonicalMap· (n): "·unsignedNoDecimalPtCanonicalMap·(n·div·1) & '.' &
·fractionDigitsCanonicalFragmentMap·(n·mod·1)". -/
def unsignedDecimalPtCanonicalMap (n : Rat) : Str :=
  unsignedNoDecimalPtCanonicalMap (div n 1).toNat ++ '.' :: fractionDigitsCanonicalFragmentMap (mod n 1)

/-- E.1 ·decimalPtCanonicalMap· (n): printed in terms of an unbound `i`; read as `n`
(Observation). "'-' & ·unsignedDecimalPtCanonicalMap·(−n) when n is negative, ... otherwise". -/
def decimalPtCanonicalMap (n : Rat) : Str :=
  if n < 0 then '-' :: unsignedDecimalPtCanonicalMap (-n) else unsignedDecimalPtCanonicalMap n

/-- E.1 ·unsignedScientificCanonicalMap· (n): printed "·unsignedDecimalPtCanonicalMap·(n /
10^log(n) ·div· 1) & 'E' & ·noDecimalPtCanonicalMap·(log(n) ·div· 1)". Read with
`k = log(n) ·div· 1` (the floor of the decimal logarithm) as
`·unsignedDecimalPtCanonicalMap·(n / 10^k) & 'E' & ·noDecimalPtCanonicalMap·(k)` (Observation:
the printed grouping would truncate the mantissa to an integer). Defined for n > 0. -/
def unsignedScientificCanonicalMap (n : Rat) : Str :=
  let k := ilog 10 n
  unsignedDecimalPtCanonicalMap (n / zpow10 k) ++ 'E' :: noDecimalPtCanonicalMap k

/-- E.1 ·scientificCanonicalMap· (n) ("·unsignedScientificCanonicalMap·(i) otherwise" read with
n for i). -/
def scientificCanonicalMap (n : Rat) : Str :=
  if n < 0 then '-' :: unsignedScientificCanonicalMap (-n) else unsignedScientificCanonicalMap n

/-! ### The worked examples printed after E.1 ("For example: ...") -/

example : mod ((1234567 : Rat) / 10000) 1 = (4567 : Rat) / 10000 := by decide +kernel
example : div ((1234567 : Rat) / 10000) 1 = 123 := by decide +kernel
example : (List.range 5).map (digitRemainderSeq 123) = [123, 12, 1, 0, 0] := by decide +kernel
example : (List.range 5).map (digitSeq 123) = [3, 2, 1, 0, 0] := by decide +kernel
example : lastSignificantDigit (digitRemainderSeq 123) 10 = 2 := by decide +kernel
example : unsignedNoDecimalPtCanonicalMap 123 = "123".toList := by decide +kernel
example : (List.range 6).map (FractionDigitRemainderSeq ((4567 : Rat) / 10000)) =
    [(4567 : Rat) / 1000, (567 : Rat) / 100, (67 : Rat) / 10, 7, 0, 0] := by decide +kernel
example : (List.range 6).map (fractionDigitSeq ((4567 : Rat) / 10000)) = [4, 5, 6, 7, 0, 0] := by
  decide +kernel
example : lastSignificantDigit (FractionDigitRemainderSeq ((4567 : Rat) / 10000)) 10 = 3 := by
  decide +kernel
example : fractionDigitsCanonicalFragmentMap ((4567 : Rat) / 10000) = "4567".toList := by
  decide +kernel
example : unsignedDecimalPtCanonicalMap ((1234567 : Rat) / 10000) = "123.4567".toList := by
  decide +kernel

/-- The printed ·FractionDigitRemainderSeq· ("f − 10") contradicts the document's own example
"·FractionDigitRemainderSeq·(0.4567) is 4.567, 5.67, 6.7, 7, 0, 0, ...". -/
theorem fractionDigitRemainderSeq_literal_contradicts_example :
    FractionDigitRemainderSeqLiteral ((4567 : Rat) / 10000) 0 ≠ (4567 : Rat) / 1000 := by
  decide +kernel

/-! ## Special values used with numerical datatypes (D.1, E.1) -/

/-- D [Definition] special values shared by float and double: positiveInfinity,
negativeInfinity, notANumber. -/
inductive NumSpecial where
  | positiveInfinity | negativeInfinity | notANumber
  deriving DecidableEq, Repr

/-- E.1 ·specialRepValue· (S): "positiveInfinity when S is 'INF' or '+INF', negativeInfinity
when S is '-INF', and notANumber when S is 'NaN'". -/
def specialRepValue (S : Str) : Option NumSpecial :=
  if S = "INF".toList ∨ S = "+INF".toList then some .positiveInfinity
  else if S = "-INF".toList then some .negativeInfinity
  else if S = "NaN".toList then some .notANumber
  else none

/-- E.1 ·specialRepCanonicalMap· (c): 'INF', '-INF', 'NaN'. -/
def specialRepCanonicalMap : NumSpecial → Str
  | .positiveInfinity => "INF".toList
  | .negativeInfinity => "-INF".toList
  | .notANumber => "NaN".toList

theorem specialRep_roundtrip (c : NumSpecial) :
    specialRepValue (specialRepCanonicalMap c) = some c := by
  cases c <;> decide +kernel

/-! ## 3.3.3 decimal -/

/-- §3.3.3 value space of decimal: "expressible as i / 10^n where i and n are integers and
n ≥ 0". Values are rationals; precision is not reflected ("2.0 is not distinct from 2.00"). -/
def decimalValueSpace (q : Rat) : Bool := isDecimalNumber q

/-- E.1 ·decimalLexicalMap· (LEX): ·noDecimalMap·(LEX) for a noDecimalPtNumeral,
·decimalPtMap·(LEX) for a decimalPtNumeral. Returns `none` off the lexical space. -/
def decimalLexicalMap (LEX : Str) : Option Rat :=
  if noDecimalPtNumeral LEX then some (noDecimalMap LEX : Rat)
  else if decimalPtNumeral LEX then some (decimalPtMap LEX)
  else none

/-- E.1 ·decimalCanonicalMap· (d): "If d is an integer, then return ·noDecimalPtCanonicalMap·(d).
Otherwise, return ·decimalPtCanonicalMap·(d)." -/
def decimalCanonicalMap (d : Rat) : Str :=
  if isInt d then noDecimalPtCanonicalMap d.num else decimalPtCanonicalMap d

/-- §3.3.3 "The order relation on decimal is the order relation on real numbers, restricted to
this subset"; equality is identity. -/
def decimalCompare (x y : Rat) : PartialOrdering :=
  some (if x < y then .lt else if x = y then .eq else .gt)

/-- §3.3.3 the decimal datatype. -/
def decimalDatatype : Datatype Rat :=
  Datatype.ofFunctions decimalValueSpace decimalLexicalRep.accepts decimalLexicalMap
    (fun x y => decide (x = y)) decimalCompare (some fun d => some (decimalCanonicalMap d))

example : decimalLexicalMap "-1.23".toList = some ((-123 : Rat) / 100) := by decide +kernel
example : decimalLexicalMap "+100000.00".toList = some 100000 := by decide +kernel
example : decimalLexicalMap "2.0".toList = decimalLexicalMap "2.00".toList := by decide +kernel
example : decimalCanonicalMap 100000 = "100000".toList := by decide +kernel
example : decimalCanonicalMap ((-123 : Rat) / 100) = "-1.23".toList := by decide +kernel
example : decimalCanonicalMap ((1 : Rat) / 2) = "0.5".toList := by decide +kernel
example : decimalCanonicalMap (0 : Rat) = "0".toList := by decide +kernel
/-- §2.2.1 note: "'+2', treated as a decimal, '+2', treated as an integer, and '+2', treated as
a byte, all denote the same value" (integer and byte share decimal's lexical mapping). -/
example : decimalLexicalMap "+2".toList = some 2 := by decide +kernel

/-- Canonical mapping is a right inverse of the lexical mapping on the decimals k/100 with
|k| ≤ 300 (§2.3.1 "a prescribed subset of the inverse of a lexical mapping"). -/
theorem decimal_canonical_right_inverse_small :
    ((List.range 601).all fun k =>
      let d : Rat := ((k : Int) - 300 : Int) / 100
      decimalLexicalMap (decimalCanonicalMap d) == some d &&
      decimalLexicalRep (decimalCanonicalMap d)) = true := by
  decide +kernel

/-- The same for the integers −500 … 500 and ·noDecimalPtCanonicalMap· / ·noDecimalMap·. -/
theorem integer_canonical_right_inverse_small :
    ((List.range 1001).all fun k =>
      let i : Int := (k : Int) - 500
      noDecimalMap (noDecimalPtCanonicalMap i) == i &&
      noDecimalPtNumeral (noDecimalPtCanonicalMap i)) = true := by
  decide +kernel

/-! ## 3.3.1 string and 3.3.2 boolean (E.4) -/

/-- [1] `stringRep ::= Char*` where `Char` is the XML production, a parameter `isXmlChar`. -/
def stringRep (isXmlChar : Char → Bool) : Rec := fun s => s.all isXmlChar

/-- E.4 ·stringLexicalMap· (LEX): "Return LEX. (The function is the identity function on the
domain.)" -/
def stringLexicalMap (LEX : Str) : Str := LEX

/-- E.4 ·stringCanonicalMap· (s): "Return s." -/
def stringCanonicalMap (s : Str) : Str := s

/-- [2] `booleanRep ::= 'true' | 'false' | '1' | '0'` -/
def booleanRep : Gram := alts [lit "true".toList, lit "false".toList, lit ['1'], lit ['0']]

/-- E.4 ·booleanLexicalMap· (LEX): "true when LEX is 'true' or '1', and false otherwise". -/
def booleanLexicalMap (LEX : Str) : Bool := LEX = "true".toList ∨ LEX = ['1']

/-- E.4 ·booleanCanonicalMap· (b): 'true' / 'false'. -/
def booleanCanonicalMap (b : Bool) : Str := if b then "true".toList else "false".toList

/-- §3.3.2 boolean: value space {true, false}; no order; equality identity. -/
def booleanDatatype : Datatype Bool :=
  Datatype.ofFunctions (fun _ => true) booleanRep.accepts
    (fun s => if booleanRep s then some (booleanLexicalMap s) else none)
    (fun x y => x == y) (fun x y => if x = y then some .eq else none)
    (some fun b => some (booleanCanonicalMap b))

theorem boolean_canonical_right_inverse (b : Bool) :
    booleanLexicalMap (booleanCanonicalMap b) = b ∧ booleanRep (booleanCanonicalMap b) = true := by
  cases b <;> decide +kernel

example : booleanLexicalMap ['1'] = true ∧ booleanLexicalMap ['0'] = false := by decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
