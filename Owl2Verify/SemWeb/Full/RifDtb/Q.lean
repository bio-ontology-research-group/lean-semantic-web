/-!
  Owl2Verify.SemWeb.Full.RifDtb.Q
  Exact rational numbers for the value space of `xs:decimal` (and the finite values of
  `xs:float` / `xs:double`).  Core Lean's `Rat` does not reduce in the kernel, so a small
  normalised-fraction type is defined here; all functions are total and `decide`-able.
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-- A rational `num / den`, kept in lowest terms with `den > 0` by every operation below. -/
structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

namespace Q

/-- Normalising constructor (a zero denominator is mapped to `0`; callers guard division). -/
def mk' (n : Int) (d : Nat) : Q :=
  if d = 0 then ⟨0, 1⟩ else
  let g := Nat.gcd n.natAbs d
  ⟨n / (g : Int), d / g⟩

def ofInt (i : Int) : Q := ⟨i, 1⟩
def ofNat' (n : Nat) : Q := ⟨(n : Int), 1⟩
instance : OfNat Q n := ⟨ofInt n⟩
def neg (a : Q) : Q := ⟨-a.num, a.den⟩
def add (a b : Q) : Q := mk' (a.num * b.den + b.num * a.den) (a.den * b.den)
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := mk' (a.num * b.num) (a.den * b.den)
/-- Reciprocal; `inv 0 = 0` (callers must test for zero first). -/
def inv (a : Q) : Q :=
  if a.num = 0 then 0
  else if a.num > 0 then mk' (a.den : Int) a.num.natAbs
  else mk' (-(a.den : Int)) a.num.natAbs
def div (a b : Q) : Q := mul a (inv b)
instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
def isZero (a : Q) : Bool := a.num == 0
def isInt (a : Q) : Bool := a.den == 1
def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den⟩
def sign (a : Q) : Int := if a.num > 0 then 1 else if a.num < 0 then -1 else 0
def cmp (a b : Q) : Ordering := compare (a.num * (b.den : Int)) (b.num * (a.den : Int))
def blt (a b : Q) : Bool := cmp a b == .lt
def ble (a b : Q) : Bool := cmp a b != .gt
def beq (a b : Q) : Bool := a == b
/-- Largest integer `≤ a`. -/
def floor (a : Q) : Int := Int.fdiv a.num (a.den : Int)
/-- Smallest integer `≥ a`. -/
def ceil (a : Q) : Int := -(floor (neg a))
/-- Truncation towards zero. -/
def trunc (a : Q) : Int := Int.tdiv a.num (a.den : Int)
/-- `fn:round`: round half towards positive infinity, i.e. `floor (a + 1/2)`. -/
def roundHalfUp (a : Q) : Int := floor (a + mk' 1 2)
/-- Round to nearest integer, ties to even (used when rounding to a floating-point format). -/
def roundHalfEven (a : Q) : Int :=
  let f := floor a
  let r := a - ofInt f
  match cmp r (mk' 1 2) with
  | .lt => f
  | .gt => f + 1
  | .eq => if f % 2 == 0 then f else f + 1
def powNat (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => mul a (powNat a n)
/-- Integer power `a ^ k` (negative `k` uses the reciprocal). -/
def zpow (a : Q) (k : Int) : Q :=
  if k ≥ 0 then powNat a k.toNat else inv (powNat a (-k).toNat)
def min (a b : Q) : Q := if blt a b then a else b
def max (a b : Q) : Q := if blt a b then b else a

/-- `den` has only the prime factors 2 and 5, i.e. `a` has a terminating decimal expansion. -/
def isDecimalFuel : Nat → Nat → Bool
  | 0, d => d == 1
  | fuel + 1, d =>
    if d == 1 then true
    else if d % 2 == 0 then isDecimalFuel fuel (d / 2)
    else if d % 5 == 0 then isDecimalFuel fuel (d / 5)
    else false
def isDecimal (a : Q) : Bool := isDecimalFuel (a.den + 1) a.den

/-- Number of decimal digits of a natural number (`0` has one digit). -/
def natDigits (n : Nat) : Nat := (Nat.toDigits 10 n).length

/-- Total number of significant decimal digits of a terminating decimal
    (`unscaled` = numerator scaled to an integer; `none` if non-terminating). -/
def totalDigits (a : Q) : Option Nat :=
  if !isDecimal a then none else
  -- scale by 10^k until integral
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, k =>
      let s := mul a (powNat 10 k)
      if isInt s then some (natDigits s.num.natAbs) else go fuel (k + 1)
  go (a.den + 1) 0

end Q
end Owl2Verify.SemWeb.Full.RifDtb
