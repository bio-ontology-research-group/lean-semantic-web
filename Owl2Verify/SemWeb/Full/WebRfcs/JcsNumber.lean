import Owl2Verify.SemWeb.Full.WebRfcs.Common
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.JcsNumber

  RFC 8785 (JSON Canonicalization Scheme) section 3.2.2.3 "Serialization of Numbers": "MUST be
  serialized according to Section 7.1.12.1 of [ECMA-262], including the "Note 2" enhancement".
  The ECMAScript text (ECMA-262 10th edition, 2019, 7.1.12.1 NumberToString) is saved next to
  the RFC (`ecma262-excerpts.txt`) and translated here.

  IEEE 754 binary64 is modelled exactly, without floating point: a Number is its 64-bit pattern;
  `decode` gives NaN, an infinity or the exact rational value (-1)^sign * m * 2^e; ECMAScript's
  "the Number value for x" (6.1.6: round to nearest, ties to the even significand, with 2^1024
  standing for +Infinity) is `numberValueFor`, computed on natural numbers.  Hence no part of
  the number serialisation is a parameter.

  NumberToString step 5 is a search: for k = 1, 2, ... the two k-digit decimals next to the
  value are tested with `numberValueFor`; the first k with a hit is the least k, and Note 2's
  choice (closest, then even) is made between the two.  The fuel (1100 digits) exceeds the
  number of significant digits of any binary64 value.
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Jcs

/-! ## IEEE 754 binary64 -/

/-- A decoded binary64 value: NaN, an infinity, or a finite value (-1)^neg * m * 2^e. -/
inductive Num64 where
  | nan
  | inf (neg : Bool)
  | finite (neg : Bool) (m : Nat) (e : Int)
  deriving DecidableEq, Repr

/-- IEEE 754 binary64 decoding of a 64-bit pattern (sign bit, 11-bit biased exponent, 52-bit
fraction; exponent 0 is subnormal, 2047 is infinity / NaN). -/
def decode (b : Nat) : Num64 :=
  let neg := (b / 2 ^ 63) % 2 == 1
  let ex : Nat := (b / 2 ^ 52) % 2048
  let fr := b % 2 ^ 52
  if ex = 2047 then (if fr = 0 then .inf neg else .nan)
  else if ex = 0 then .finite neg fr (-1074)
  else .finite neg (fr + 2 ^ 52) ((ex : Int) - 1075)

/-- The exact value m * 2^e as a fraction (numerator, denominator). -/
def ratOf (m : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)

/-- The exact value s * 10^p as a fraction. -/
def ratPow10 (s : Nat) (p : Int) : Nat × Nat :=
  if p ≥ 0 then (s * 10 ^ p.toNat, 1) else (s, 10 ^ (-p).toNat)

/-- Round a / b to the nearest natural number, ties to even. -/
def roundHalfEven (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2 * r > b then q + 1 else if 2 * r < b then q else q + q % 2

/-- The pattern of +Infinity. -/
def posInfBits : Nat := 0x7FF0000000000000

/-- ECMAScript 6.1.6 "the Number value for x" for a non-negative rational num / den (den > 0):
the binary64 value nearest to x, ties to the even significand, where 2^1024 (even significand)
stands for +Infinity.  Returns the bit pattern (sign bit 0; +0 for x = 0). -/
def numberValueFor (num den : Nat) : Nat :=
  if num = 0 then 0 else
  let l : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
  let ge : Bool := if l ≥ 0 then decide (num ≥ den * 2 ^ l.toNat) else decide (num * 2 ^ (-l).toNat ≥ den)
  let fl : Int := if ge then l else l - 1
  let E : Int := max (fl - 52) (-1074)
  let ab : Nat × Nat := if E ≥ 0 then (num, den * 2 ^ E.toNat) else (num * 2 ^ (-E).toNat, den)
  let q := roundHalfEven ab.1 ab.2
  let qE : Nat × Int := if q = 2 ^ 53 then (2 ^ 52, E + 1) else (q, E)
  if qE.2 > 971 then posInfBits
  else if qE.1 < 2 ^ 52 then qE.1
  else (qE.2 + 1075).toNat * 2 ^ 52 + (qE.1 - 2 ^ 52)

/-- Number value of a signed rational (sets the sign bit; ES "the Number value for" of a
negative x is the negation). -/
def numberValueForSigned (neg : Bool) (num den : Nat) : Nat :=
  let b := numberValueFor num den
  if neg then b + 2 ^ 63 else b

/-! ## ECMA-262 7.1.12.1 NumberToString -/

/-- Number of decimal digits of a positive natural (fuel 4000 digits). -/
def numDigitsF : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, a => if a < 10 then 1 else 1 + numDigitsF f (a / 10)

/-- Number of decimal digits. -/
def numDigits (a : Nat) : Nat := numDigitsF 4000 a

/-- Decimal digits of a natural, most significant first ("with no leading zeroes"). -/
def digitsF : Nat → Nat → List Char
  | 0, _ => []
  | f + 1, a => if a < 10 then [Char.ofNat (0x30 + a)] else digitsF f (a / 10) ++ [Char.ofNat (0x30 + a % 10)]

/-- Decimal representation of a natural. -/
def decDigits (a : Nat) : List Char := digitsF 4000 a

/-- Is num / den ≥ 10^p? -/
def geRatPow10 (num den : Nat) (p : Int) : Bool :=
  if p ≥ 0 then decide (num ≥ den * 10 ^ p.toNat) else decide (num * 10 ^ (-p).toNat ≥ den)

/-- The decimal exponent n0 with 10^(n0-1) ≤ num/den < 10^n0 (num, den > 0). -/
def decExponent (num den : Nat) : Int :=
  let d : Int := (numDigits num : Int) - (numDigits den : Int)
  if geRatPow10 num den d then d + 1 else d

/-- Step 5 condition "the Number value for s × 10^(n−k) is m" for a positive m given by its
pattern. -/
def isNumberValue (bits s : Nat) (p : Int) : Bool :=
  let r := ratPow10 s p
  numberValueFor r.1 r.2 == bits

/-- Note 2 choice between the candidate below (`lo`) and above (`hi`): only admissible
candidates are returned; when both are, `preferLo` decides. -/
def choose {α : Type} (loOk hiOk preferLo : Bool) (lo hi : α) : Option α :=
  if loOk && hiOk then (if preferLo then some lo else some hi)
  else if loOk then some lo else if hiOk then some hi else none

theorem choose_sound {α : Type} (loOk hiOk preferLo : Bool) (lo hi x : α)
    (h : choose loOk hiOk preferLo lo hi = some x) :
    (loOk = true ∧ lo = x) ∨ (hiOk = true ∧ hi = x) := by
  unfold choose at h
  cases loOk <;> cases hiOk <;> cases preferLo <;> simp_all

/-- One round of the step 5 search for a given k: the two k-digit decimals next to x = num/den
(`lo` below or equal to x, `hi` above it; `hi` = 10^k is written as 10^(k-1) with n one larger),
each kept only if it satisfies the step 5 condition, the choice made by Note 2 ("closest in value
to m"; "If there are two such possible values of s, choose the one that is even").  Returns
(s, n). -/
def step5AtK (bits num den : Nat) (n0 : Int) (k : Nat) : Option (Nat × Int) :=
  let p : Int := n0 - k
  let AB : Nat × Nat := if p ≥ 0 then (num, den * 10 ^ p.toNat) else (num * 10 ^ (-p).toNat, den)
  let sLo := AB.1 / AB.2
  let exact := AB.1 % AB.2 == 0
  let lo : Nat × Int := (sLo, n0)
  let hi : Nat × Int := if sLo + 1 = 10 ^ k then (10 ^ (k - 1), n0 + 1) else (sLo + 1, n0)
  let loOk := isNumberValue bits lo.1 (lo.2 - k)
  let hiOk := !exact && isNumberValue bits hi.1 (hi.2 - k)
  let dLo := AB.1 - sLo * AB.2
  let dHi := (sLo + 1) * AB.2 - AB.1
  choose loOk hiOk (dLo < dHi || (dLo == dHi && sLo % 2 == 0)) lo hi

/-- Step 5 search over k = 1, 2, ... (fuel = number of k values still to try). -/
def step5Search (bits num den : Nat) (n0 : Int) : Nat → Nat → Option (Nat × Int × Nat)
  | 0, _ => none
  | f + 1, k =>
    match step5AtK bits num den n0 k with
    | some (s, n) => some (s, n, k)
    | none => step5Search bits num den n0 f (k + 1)

/-- Step 5 with Note 2, for a positive finite m = num/den with pattern `bits`: integers n, k,
s with k ≥ 1, 10^(k−1) ≤ s < 10^k, the Number value for s × 10^(n−k) is m, k as small as
possible, s chosen by Note 2.  Result (s, n, k). -/
def step5 (bits num den : Nat) : Option (Nat × Int × Nat) :=
  step5Search bits num den (decExponent num den) 1100 1

/-- Steps 6 - 10 of NumberToString: the decimal string for s, n, k. -/
def formatSNK (s : Nat) (n : Int) (k : Nat) : List Char :=
  let ds := decDigits s
  let expPart : List Char :=
    'e' :: (if n - 1 > 0 then '+' else '-') :: decDigits (n - 1).natAbs
  if (k : Int) ≤ n ∧ n ≤ 21 then ds ++ List.replicate (n - k).toNat '0'
  else if 0 < n ∧ n ≤ 21 then ds.take n.toNat ++ '.' :: ds.drop n.toNat
  else if -6 < n ∧ n ≤ 0 then '0' :: '.' :: List.replicate (-n).toNat '0' ++ ds
  else if k = 1 then ds ++ expPart
  else ds.take 1 ++ '.' :: ds.drop 1 ++ expPart

/-- ECMA-262 7.1.12.1 NumberToString(m), with Note 2, on a binary64 pattern.  Steps 1 - 4: NaN,
±0, negative, +∞.  `none` only if the step 5 search runs out of fuel. -/
def numberToString (b : Nat) : Option (List Char) :=
  match decode b with
  | .nan => some "NaN".toList
  | .inf false => some "Infinity".toList
  | .inf true => some "-Infinity".toList
  | .finite neg m e =>
    if m = 0 then some ['0'] else
    let r := ratOf m e
    let posBits := b % 2 ^ 63
    match step5 posBits r.1 r.2 with
    | some (s, n, k) => some ((if neg then ['-'] else []) ++ formatSNK s n k)
    | none => none

/-- Step 5 as a relation (without Note 2): the integers n, k, s are admissible for the positive
pattern `bits` when k ≥ 1, 10^(k-1) ≤ s < 10^k, the Number value for s × 10^(n−k) is m, and no
smaller k has such an s and n.  ("the least significant digit of s is not necessarily uniquely
determined by these criteria".) -/
def Step5Admissible (bits s : Nat) (n : Int) (k : Nat) : Prop :=
  k ≥ 1 ∧ 10 ^ (k - 1) ≤ s ∧ s < 10 ^ k ∧ isNumberValue bits s (n - k) = true ∧
  ∀ k' s' (n' : Int), 1 ≤ k' → k' < k → 10 ^ (k' - 1) ≤ s' → s' < 10 ^ k' →
    isNumberValue bits s' (n' - k') = false

/-! ### Soundness of the search: every answer satisfies the "Number value" condition -/

theorem step5AtK_sound (bits num den : Nat) (n0 : Int) (k : Nat) (s : Nat) (n : Int)
    (h : step5AtK bits num den n0 k = some (s, n)) : isNumberValue bits s (n - k) = true := by
  unfold step5AtK at h
  rcases choose_sound _ _ _ _ _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2] at h1; exact h1
  · rw [Bool.and_eq_true] at h1; rw [h2] at h1; exact h1.2

theorem step5Search_sound (bits num den : Nat) (n0 : Int) :
    ∀ (f k s : Nat) (n : Int) (k' : Nat), step5Search bits num den n0 f k = some (s, n, k') →
      isNumberValue bits s (n - k') = true := by
  intro f
  induction f with
  | zero => intro k s n k' h; simp [step5Search] at h
  | succ f ih =>
    intro k s n k' h
    simp only [step5Search] at h
    split at h
    · rename_i s0 n0' h0
      cases h; exact step5AtK_sound _ _ _ _ _ _ _ h0
    · exact ih _ _ _ _ h

/-- Every (s, n, k) returned by `step5` satisfies the step 5 condition "the Number value for
s × 10^(n−k) is m".  (Minimality of k and the digit bounds are not proved; see the coverage
file.) -/
theorem step5_sound (bits num den s : Nat) (n : Int) (k : Nat)
    (h : step5 bits num den = some (s, n, k)) : isNumberValue bits s (n - k) = true :=
  step5Search_sound _ _ _ _ _ _ _ _ _ h

end Owl2Verify.SemWeb.Full.WebRfcs.Jcs
