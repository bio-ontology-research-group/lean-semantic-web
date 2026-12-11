import Owl2Verify.SemWeb.Full.XsdDatatypes.Numerals

/-!
# XSD 1.1 Part 2 — float and double (3.3.4, 3.3.5, E.1 floating-point functions)

The value spaces are modelled exactly as the document defines them: "the non-zero numbers
m × 2^e, where m is an integer whose absolute value is less than 2^24, and e is an integer
between −149 and 104, inclusive" plus the five special values (and 2^53, −1074, 971 for
double). Numbers are rationals; nothing uses hardware floating point.

The lexical mapping is the document's ·floatLexicalMap· / ·doubleLexicalMap· with the rounding
algorithm ·floatingPointRound·, and the canonical mapping is ·floatCanonicalMap· /
·doubleCanonicalMap· with ·round· and ·floatApprox·. The document allows any other
IEEE-conformant rounding; that freedom is not modelled (the printed algorithm is the model).
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-- The three "defining constants" of a binary floating-point datatype (3.3.5 note: "The only
significant differences between float and double are the three defining constants 53 (vs 24),
−1074 (vs −149), and 971 (vs 104)"). -/
structure FPFormat where
  cWidth : Nat
  eMin : Int
  eMax : Int
  deriving DecidableEq, Repr

/-- 3.3.4.1 float: |m| < 2^24, −149 ≤ e ≤ 104. -/
def floatFormat : FPFormat := ⟨24, -149, 104⟩
/-- 3.3.5.1 double: |m| < 2^53, −1074 ≤ e ≤ 971. -/
def doubleFormat : FPFormat := ⟨53, -1074, 971⟩

/-- 3.3.4.1 / 3.3.5.1 values of float and double: a non-zero number, or one of the special
values positiveZero, negativeZero, positiveInfinity, negativeInfinity, notANumber. -/
inductive FPValue where
  | num (q : Rat)
  | positiveZero
  | negativeZero
  | positiveInfinity
  | negativeInfinity
  | notANumber
  deriving DecidableEq, Repr

/-- 3.3.4.1 "the non-zero numbers m × 2^e, where m is an integer whose absolute value is less
than 2^cWidth, and e is an integer between eMin and eMax, inclusive" (as a proposition). -/
def isFPNumber (F : FPFormat) (q : Rat) : Prop :=
  q ≠ 0 ∧ ∃ m : Int, ∃ e : Int, m.natAbs < 2 ^ F.cWidth ∧ F.eMin ≤ e ∧ e ≤ F.eMax ∧
    q = (m : Rat) * zpow2 e

/-- Number of factors 2 in a positive natural number (fuel n). -/
def twoAdic (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | f + 1, m, acc => if m != 0 && m % 2 == 0 then go f (m / 2) (acc + 1) else acc
  go n n 0

/-- Executable test for `isFPNumber`: write |q| = m₀ × 2^e₀ with m₀ odd; q is representable iff
some exponent e ≤ e₀ in [eMin, eMax] gives |m₀| × 2^(e₀−e) < 2^cWidth; the best choice is
e = min(e₀, eMax). -/
def isFPNumberB (F : FPFormat) (q : Rat) : Bool :=
  if q = 0 then false
  else
    let d := q.den
    -- the denominator must be a power of two
    if d != 2 ^ twoAdic d then false
    else
      let t := twoAdic q.num.natAbs
      let m0 := q.num.natAbs / 2 ^ t
      let e0 : Int := (t : Int) - (twoAdic d : Int)
      let e := if e0 < F.eMax then e0 else F.eMax
      decide (F.eMin ≤ e) && decide (m0 * 2 ^ (e0 - e).toNat < 2 ^ F.cWidth)

/-- 3.3.4.1 value space membership for an `FPValue`. -/
def FPValue.inValueSpace (F : FPFormat) : FPValue → Bool
  | .num q => isFPNumberB F q
  | _ => true

/-! ## E.1 auxiliary functions for binary floating-point lexical/canonical mappings -/

/-- Result of ·floatingPointRound·: "a decimal number or ·special value· (INF or −INF)". -/
inductive RoundOut where
  | number (q : Rat)
  | posInf
  | negInf
  deriving DecidableEq, Repr

/-- E.1 ·floatingPointRound· (nV, cWidth, eMin, eMax): "Rounds a non-zero decimal number to the
nearest floating-point value."
1. s := −1 when nV < 0.
2. "select e that 2^cWidth × 2^(e−1) ≤ |nV| < 2^cWidth × 2^e" (computed as
   e = ⌊log₂|nV|⌋ − cWidth + 1).
3. "select c that (c − 1) × 2^e ≤ |nV| < c × 2^e" (c = ⌊|nV| / 2^e⌋ + 1).
4. overflow when eMax < e; underflow sets e = eMin and reselects c; then round to the nearer
   of c × 2^e and (c − 1) × 2^e, ties to the even one; return s × nV when
   nV < 2^cWidth × 2^eMax, otherwise ±INF. -/
def floatingPointRound (nV : Rat) (cWidth : Nat) (eMin eMax : Int) : RoundOut :=
  let pos : Bool := !(nV < 0)
  let a := rabs nV
  let e1 : Int := ilog 2 a - (cWidth : Int) + 1
  if eMax < e1 then (if pos then .posInf else .negInf)
  else
    let e : Int := if e1 < eMin then eMin else e1
    let c : Int := div a (zpow2 e) + 1
    let hi : Rat := (c : Rat) * zpow2 e
    let lo : Rat := ((c - 1 : Int) : Rat) * zpow2 e
    let mid : Rat := hi - zpow2 (e - 1)
    let r : Rat := if a > mid then hi else if a < mid then lo else (if c % 2 == 0 then hi else lo)
    if r < (2 : Rat) ^ cWidth * zpow2 eMax then .number (if pos then r else -r)
    else (if pos then .posInf else .negInf)

/-- E.1 ·round· (n, k): "Return ((n / 10^k + 0.5) ·div·1) × 10^k". -/
def roundE (n : Rat) (k : Nat) : Rat := (div (n / pow10 k + 1 / 2) 1 : Rat) * pow10 k

/-- E.1 ·floatApprox· (c, e, j): "Return ·round·(c, j) × 10^e". -/
def floatApprox (c : Nat) (e : Int) (j : Nat) : Rat := roundE (c : Rat) j * zpow10 e

/-! ## Lexical mappings (E.1 ·floatLexicalMap·, ·doubleLexicalMap·) -/

/-- The shared body of ·floatLexicalMap· and ·doubleLexicalMap· for a format `F`:
* ·specialRepValue·(LEX) when LEX is a numericalSpecialRep;
* otherwise nV := ·noDecimalMap· / ·decimalPtMap· / ·scientificMap·(LEX), then
  nV := ·floatingPointRound·(nV, cWidth, eMin, eMax) when nV is not zero, and return
  negativeZero / positiveZero when nV is zero (by the first character of LEX), nV otherwise. -/
def fpLexicalMap (F : FPFormat) (LEX : Str) : Option FPValue :=
  if numericalSpecialRep LEX then
    match specialRepValue LEX with
    | some .positiveInfinity => some .positiveInfinity
    | some .negativeInfinity => some .negativeInfinity
    | some .notANumber => some .notANumber
    | none => none
  else if !(floatRep LEX) then none
  else
    let nV : Rat :=
      if noDecimalPtNumeral LEX then (noDecimalMap LEX : Rat)
      else if decimalPtNumeral LEX then decimalPtMap LEX
      else scientificMap LEX
    let zero : FPValue := if LEX.head? = some '-' then .negativeZero else .positiveZero
    if nV = 0 then some zero
    else match floatingPointRound nV F.cWidth F.eMin F.eMax with
      | .posInf => some .positiveInfinity
      | .negInf => some .negativeInfinity
      | .number q => if q = 0 then some zero else some (.num q)

/-- E.1 ·floatLexicalMap· (LEX). -/
def floatLexicalMap : Str → Option FPValue := fpLexicalMap floatFormat
/-- E.1 ·doubleLexicalMap· (LEX). -/
def doubleLexicalMap : Str → Option FPValue := fpLexicalMap doubleFormat

/-! ## Canonical mappings (E.1 ·floatCanonicalMap·, ·doubleCanonicalMap·) -/

/-- "Let c be the smallest integer for which there exists an integer e for which |f| = c × 10^e"
and "Let e be log₁₀(|f| / c)": for a non-zero decimal number, strip trailing zeros. -/
def decimalCoefficient (a : Rat) : Nat × Int :=
  let k := decimalScale a
  let M := (a * pow10 k).num.natAbs
  let rec strip : Nat → Nat → Int → Nat × Int
    | 0, m, e => (m, e)
    | f + 1, m, e => if m != 0 && m % 10 == 0 then strip f (m / 10) (e + 1) else (m, e)
  strip (M + 1) M (-(k : Int))

/-- "Let l be the largest nonnegative integer for which c × 10^e =
·floatingPointRound·(·floatApprox·(c, e, l), cWidth, eMin, eMax)". The search runs from the
number of digits of c down to 0 (for larger l, ·round· gives 0 or a single power of ten that
the search at l = digits(c) already covers); l = 0 always succeeds for a value of the format. -/
def largestApproxIndex (F : FPFormat) (c : Nat) (e : Int) : Nat :=
  let target : Rat := (c : Rat) * zpow10 e
  let ok (l : Nat) : Bool :=
    let a := floatApprox c e l
    a != 0 && floatingPointRound a F.cWidth F.eMin F.eMax == .number target
  let rec go : Nat → Nat
    | 0 => 0
    | l + 1 => if ok (l + 1) then l + 1 else go l
  go (numDigits 10 c)

/-- The shared body of ·floatCanonicalMap· and ·doubleCanonicalMap·:
* ·specialRepCanonicalMap·(f) for the three special values,
* '0.0E0' for positiveZero, '-0.0E0' for negativeZero,
* otherwise ·scientificCanonicalMap·(s × ·floatApprox·(c, e, l)). -/
def fpCanonicalMap (F : FPFormat) : FPValue → Str
  | .positiveInfinity => specialRepCanonicalMap .positiveInfinity
  | .negativeInfinity => specialRepCanonicalMap .negativeInfinity
  | .notANumber => specialRepCanonicalMap .notANumber
  | .positiveZero => "0.0E0".toList
  | .negativeZero => "-0.0E0".toList
  | .num f =>
    let s : Rat := if f < 0 then -1 else 1
    let (c, e) := decimalCoefficient (rabs f)
    let l := largestApproxIndex F c e
    scientificCanonicalMap (s * floatApprox c e l)

/-- E.1 ·floatCanonicalMap· (f). -/
def floatCanonicalMap : FPValue → Str := fpCanonicalMap floatFormat
/-- E.1 ·doubleCanonicalMap· (f). -/
def doubleCanonicalMap : FPValue → Str := fpCanonicalMap doubleFormat

/-! ## Equality and order (3.3.4.1, 3.3.5.1) -/

/-- 3.3.4.1 "Equality is identity, except that 0 = −0 (although they are not identical) and
NaN ≠ NaN (although NaN is of course identical to itself)." -/
def FPValue.equal : FPValue → FPValue → Bool
  | .notANumber, _ => false
  | _, .notANumber => false
  | .positiveZero, .negativeZero => true
  | .negativeZero, .positiveZero => true
  | x, y => x == y

/-- Position on the extended number line used by the order: −INF, finite (zeros are 0), INF. -/
def FPValue.rank : FPValue → Int × Rat
  | .negativeInfinity => (0, 0)
  | .positiveZero => (1, 0)
  | .negativeZero => (1, 0)
  | .num q => (1, q)
  | .positiveInfinity => (2, 0)
  | .notANumber => (3, 0)

/-- 3.3.4.1 order: "For the basic values, the order relation on float is the order relation for
rational numbers. INF is greater than all other non-NaN values; −INF is less than all other
non-NaN values. NaN is ·incomparable· with any value in the value space including itself. 0 and
−0 are greater than all the negative numbers and less than all the positive numbers." -/
def FPValue.compare (x y : FPValue) : PartialOrdering :=
  if x = .notANumber ∨ y = .notANumber then none
  else
    let (rx, qx) := x.rank
    let (ry, qy) := y.rank
    if rx < ry then some .lt else if ry < rx then some .gt
    else if qx < qy then some .lt else if qy < qx then some .gt else some .eq

/-- 3.3.4 the float datatype. -/
def floatDatatype : Datatype FPValue :=
  Datatype.ofFunctions (FPValue.inValueSpace floatFormat) floatRep.accepts floatLexicalMap
    FPValue.equal FPValue.compare (some fun f => some (floatCanonicalMap f))

/-- 3.3.5 the double datatype. -/
def doubleDatatype : Datatype FPValue :=
  Datatype.ofFunctions (FPValue.inValueSpace doubleFormat) doubleRep.accepts doubleLexicalMap
    FPValue.equal FPValue.compare (some fun f => some (doubleCanonicalMap f))

/-! ## Validation -/

/-- The float nearest to 0.1, as printed in the §2.2.1 WARNING: 0.100000001490116119384765625
= 13421773 × 2^−27. -/
def floatPointOne : Rat := (13421773 : Rat) / 2 ^ 27

example : floatPointOne = (100000001490116119384765625 : Rat) / 10 ^ 27 := by decide +kernel

/-- §2.2.1 WARNING: "The literals '0.1' and '0.10000000009' map to the same value in float
(neither 0.1 nor 0.10000000009 is in the value space, and each literal is mapped to the nearest
value, namely 0.100000001490116119384765625), but map to distinct values in decimal." -/
theorem warning_float_point_one :
    floatLexicalMap "0.1".toList = some (.num floatPointOne) ∧
    floatLexicalMap "0.10000000009".toList = some (.num floatPointOne) ∧
    decimalLexicalMap "0.1".toList ≠ decimalLexicalMap "0.10000000009".toList := by
  decide +kernel

/-- §2.3 "'100' and '1.0E2' are two different ·lexical representations· from the float
datatype which both denote the same value." -/
theorem float_100_eq_1E2 :
    floatLexicalMap "100".toList = floatLexicalMap "1.0E2".toList ∧
    floatLexicalMap "100".toList = some (.num 100) := by
  decide +kernel

example : isFPNumber floatFormat floatPointOne :=
  ⟨by decide +kernel, 13421773, -27, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
example : isFPNumberB floatFormat floatPointOne = true := by decide +kernel
example : isFPNumberB floatFormat ((1 : Rat) / 10) = false := by decide +kernel
example : isFPNumberB floatFormat ((2 : Rat) ^ 24) = true := by decide +kernel
example : isFPNumberB floatFormat ((2 : Rat) ^ 24 + 1) = false := by decide +kernel

/-- Largest finite float (2^24 − 1) × 2^104 and the boundary behaviour of the rounding: the
canonical form, a literal just above half-way to 2^128 overflows to INF. -/
def maxFloat : Rat := ((2 : Rat) ^ 24 - 1) * 2 ^ 104

theorem float_overflow_cases :
    floatLexicalMap "3.4028235E38".toList = some (.num maxFloat) ∧
    floatLexicalMap "3.4028236E38".toList = some .positiveInfinity ∧
    floatLexicalMap "-1E39".toList = some .negativeInfinity := by
  decide +kernel

/-- Underflow: the smallest positive float is 2^−149; a literal below half of it rounds to a
zero whose sign follows the first character of the literal. -/
theorem float_underflow_cases :
    floatLexicalMap "1.4E-45".toList = some (.num ((1 : Rat) / 2 ^ 149)) ∧
    floatLexicalMap "1E-46".toList = some .positiveZero ∧
    floatLexicalMap "-1E-46".toList = some .negativeZero ∧
    floatLexicalMap "-0".toList = some .negativeZero ∧
    floatLexicalMap "0.0".toList = some .positiveZero := by
  decide +kernel

/-- Ties go to the even mantissa: 2^24 + 1 is half-way between 2^24 and 2^24 + 2. -/
theorem float_round_half_even :
    floatLexicalMap "16777217".toList = some (.num 16777216) ∧
    floatLexicalMap "16777219".toList = some (.num 16777220) := by
  decide +kernel

theorem float_specials :
    floatLexicalMap "INF".toList = some .positiveInfinity ∧
    floatLexicalMap "+INF".toList = some .positiveInfinity ∧
    floatLexicalMap "-INF".toList = some .negativeInfinity ∧
    floatLexicalMap "NaN".toList = some .notANumber ∧
    floatLexicalMap "nan".toList = none := by
  decide +kernel

/-- Canonical mapping examples. -/
theorem float_canonical_examples :
    floatCanonicalMap (.num floatPointOne) = "1.0E-1".toList ∧
    floatCanonicalMap (.num 100) = "1.0E2".toList ∧
    floatCanonicalMap (.num (-((3 : Rat) / 2))) = "-1.5E0".toList ∧
    floatCanonicalMap (.num maxFloat) = "3.4028235E38".toList ∧
    floatCanonicalMap .negativeZero = "-0.0E0".toList ∧
    floatCanonicalMap .positiveZero = "0.0E0".toList ∧
    floatCanonicalMap .notANumber = "NaN".toList := by
  decide +kernel

/-- The double nearest to 0.1, 3602879701896397 × 2^−55. -/
def doublePointOne : Rat := (3602879701896397 : Rat) / 2 ^ 55

theorem double_point_one :
    doubleLexicalMap "0.1".toList = some (.num doublePointOne) ∧
    doubleCanonicalMap (.num doublePointOne) = "1.0E-1".toList ∧
    doubleLexicalMap "0.1".toList ≠ floatLexicalMap "0.1".toList := by
  decide +kernel

/-- Canonical mapping is a right inverse of the lexical mapping on a sample of float values:
the special values, both zeros, small integers, halves, the float nearest 0.1, the extreme
values. -/
theorem float_canonical_right_inverse_sample :
    ([FPValue.positiveZero, .negativeZero, .positiveInfinity, .negativeInfinity,
      .num 1, .num (-1), .num 7, .num ((1 : Rat) / 2), .num ((-3 : Rat) / 4), .num 1024,
      .num ((1 : Rat) / 2 ^ 149), .num maxFloat, .num (-maxFloat), .num floatPointOne,
      .num 16777216, .num ((12345 : Rat) / 1024)].all fun f =>
        floatLexicalMap (floatCanonicalMap f) == some f) = true := by
  decide +kernel

/-- NaN: identical to itself (Lean equality) but not equal to itself, and incomparable with
every value including itself (3.3.4.1). -/
theorem nan_cases :
    FPValue.notANumber = FPValue.notANumber ∧ FPValue.equal .notANumber .notANumber = false ∧
    (∀ x : FPValue, FPValue.compare x .notANumber = none ∧ FPValue.compare .notANumber x = none) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  cases x <;> simp [FPValue.compare]

/-- Positive and negative zero: equal but not identical, and both below every positive number
and above every negative number (3.3.4.1). -/
theorem zero_cases :
    FPValue.equal .positiveZero .negativeZero = true ∧ FPValue.positiveZero ≠ FPValue.negativeZero ∧
    FPValue.compare .negativeZero .positiveZero = some .eq ∧
    FPValue.compare .negativeZero (.num ((1 : Rat) / 2 ^ 149)) = some .lt ∧
    FPValue.compare .positiveZero (.num (-((1 : Rat) / 2 ^ 149))) = some .gt ∧
    FPValue.compare .negativeInfinity .negativeZero = some .lt ∧
    FPValue.compare (.num maxFloat) .positiveInfinity = some .lt := by
  decide +kernel

/-- 3.3.4.1 note: "when NaN is used as a facet value for a bounding facet, since no float values
are ·comparable· with it, the result is a ·value space· that is empty": no value is
less-than-or-equal to NaN under the float datatype. -/
theorem nan_bound_empty (x : FPValue) : ¬ floatDatatype.leq x .notANumber := by
  simp only [Datatype.leq, floatDatatype, Datatype.ofFunctions]
  intro h
  rcases h with h | h
  · cases x <;> simp [FPValue.compare] at h
  · cases x <;> simp [FPValue.equal] at h

/-- The value space is closed under the lexical mapping on these sample literals (the result of
·floatLexicalMap· is a float value). -/
theorem float_lexical_into_value_space_sample :
    (["0.1", "1e10", "-2.5E-3", "123456789", "1.17549435E-38", "7E-45"].all fun s =>
      match floatLexicalMap s.toList with
      | some v => v.inValueSpace floatFormat
      | none => false) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
