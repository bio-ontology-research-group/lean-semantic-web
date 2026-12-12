import Owl2Verify.SemWeb.Full.XpathFunctions.Core

/-!
# F&O 3.1 §4: functions and operators on numerics

§4.1 numeric types and type promotion, §4.2 arithmetic operators, §4.3 comparison operators,
§4.4 functions on numeric values (abs, ceiling, floor, round, round-half-to-even, with
precision), and the §4.8 functions SWRL uses (math:pow, math:sin, math:cos, math:tan) on top of
the `FloatModel` parameter.

Modelling notes.
* xs:integer and xs:decimal arithmetic is exact. The only implementation-defined part is the
  result of xs:decimal / xs:integer division whose exact quotient is not a decimal number:
  `DecimalModel.divRound` (a PARAMETER, §4.2 "the result is truncated or rounded in an
  ·implementation-defined· manner").
* xs:float / xs:double: the special values (NaN, ±INF, ±0) follow the Notes of §4.2.1–4.2.8
  and §4.3; a finite exact result is rounded with the `FloatModel` parameter.
* Overflow of xs:integer / xs:decimal does not arise (unbounded). The §4.2 overflow / underflow
  options for floats are inside the rounding parameter; the FOAR0002 trap option is not modelled.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §4.1 numeric types -/

/-- §4.1 the four basic numeric types. -/
inductive NumT where
  | integer | decimal | float | double
  deriving DecidableEq, Repr

/-- The promotion order of XPath B.1 referenced by §4.2: integer ⊂ decimal (substitution),
decimal → float → double (promotion). -/
def NumT.rank : NumT → Nat
  | .integer => 0 | .decimal => 1 | .float => 2 | .double => 3

/-- A numeric value of one of the four basic types. -/
inductive NumV where
  | int (i : Int)
  | dec (q : Rat)
  | flt (x : FVal)
  | dbl (x : FVal)
  deriving DecidableEq, Repr

/-- The type of a numeric value. -/
def NumV.type : NumV → NumT
  | .int _ => .integer | .dec _ => .decimal | .flt _ => .float | .dbl _ => .double

/-- §4.1 "They also apply to types derived by restriction from the above types": the basic type
of an atomic value (by subtype substitution), or `none` when it is not numeric. -/
def AV.toNum? (a : AV) : Option NumV :=
  match a.val with
  | .num q =>
    if a.type.derivesFrom .integer then (if isIntR q then some (.int q.num) else none)
    else if a.type.derivesFrom .decimal then some (.dec q) else none
  | .fp x =>
    if a.type.derivesFrom .double then some (.dbl x)
    else if a.type.derivesFrom .float then some (.flt x) else none
  | _ => none

/-- The atomic value of a numeric value. -/
def NumV.toAV : NumV → AV
  | .int i => ⟨.integer, .num i⟩
  | .dec q => ⟨.decimal, .num q⟩
  | .flt x => ⟨.float, .fp x⟩
  | .dbl x => ⟨.double, .fp x⟩

/-- The exact value of an xs:integer or xs:decimal. -/
def NumV.exact? : NumV → Option Rat
  | .int i => some i
  | .dec q => some q
  | _ => none

/-- Numeric type promotion (XPath 3.1 B.1, used by §4.2 and §4.3): integer to decimal by
substitution (same value); decimal to float or double "xs:float(SV cast as xs:string)"
(§19.1.2.1), that is, rounding of the exact value; float to double exactly (§19.1.2.2: "TV is
the xs:double value m × 2^e"). "As far as possible, the promotions should be done in a single
step": a decimal is rounded once, straight to the target. -/
def NumV.promote (M : FloatModel) (v : NumV) (t : NumT) : NumV :=
  match v, t with
  | .int i, .decimal => .dec i
  | .int i, .float => .flt (M.round .float i)
  | .int i, .double => .dbl (M.round .double i)
  | .dec q, .float => .flt (M.round .float q)
  | .dec q, .double => .dbl (M.round .double q)
  | .flt x, .double => .dbl x
  | v, _ => v

/-- §4.2 "If the two operands of an arithmetic expression are not of the same type, subtype
substitution and numeric type promotion are used to obtain two operands of the same type". -/
def promotePair (M : FloatModel) (a b : NumV) : NumV × NumV :=
  if a.type.rank < b.type.rank then (a.promote M b.type, b)
  else if b.type.rank < a.type.rank then (a, b.promote M a.type)
  else (a, b)

/-- §4.2 example "op:operation(xs:int, xs:double) => op:operation(xs:double, xs:double)". -/
theorem promotion_int_double :
    (promotePair exactModel (.int 3) (.dbl (.finite 2))) = (.dbl (.finite 3), .dbl (.finite 2)) := by
  decide +kernel

/-! ## The implementation-defined decimal precision -/

/-- PARAMETER (§4.2): "for division and modulus operations, the returned result should be
accurate to at least M digits of precision. The actual precision is ·implementation-defined·.
... the result is truncated or rounded in an ·implementation-defined· manner." `divRound q` is
the decimal the implementation returns for the exact quotient `q`. -/
structure DecimalModel where
  divRound : Rat → Rat

/-- What the document assumes: the result is a decimal number and exact quotients that are
decimal numbers are returned unchanged. -/
structure DecimalModel.Laws (D : DecimalModel) : Prop where
  isDecimal : ∀ q, isDecimalNumber (D.divRound q) = true
  exact : ∀ q, isDecimalNumber q = true → D.divRound q = q

/-- A test instance: truncation to 18 fractional digits (the XSD 1.0 minimum of 18 digits). -/
def decimal18 : DecimalModel where
  divRound q := if isDecimalNumber q then q else (truncR (q * pow10 18) : Rat) / pow10 18

/-! ## IEEE special values (§4.2.1–4.2.8 Notes) -/

namespace FVal
/-- Negation (§4.2.8 "NaN returns NaN, 0.0E0 returns -0.0E0 and vice versa. INF returns -INF.
-INF returns INF"). -/
def neg : FVal → FVal
  | nan => nan
  | posInf => negInf
  | negInf => posInf
  | zero n => zero (!n)
  | finite q => finite (-q)

/-- An infinity with a sign. -/
def inf (negative : Bool) : FVal := if negative then negInf else posInf

/-- §4.2.1 addition: "if one of the operands is a zero or a finite number and the other is INF
or -INF, INF or -INF is returned. If both operands are INF, INF is returned. If both operands
are -INF, -INF is returned. If one of the operands is INF and the other is -INF, NaN is
returned"; NaN propagates; the sum of two zeros is −0 only when both are −0 (IEEE); an exact
zero sum of nonzero values is +0; otherwise the exact sum is rounded. -/
def add (rnd : Rat → FVal) : FVal → FVal → FVal
  | nan, _ => nan
  | _, nan => nan
  | posInf, negInf => nan
  | negInf, posInf => nan
  | posInf, _ => posInf
  | negInf, _ => negInf
  | _, posInf => posInf
  | _, negInf => negInf
  | zero a, zero b => zero (a && b)
  | zero _, finite q => finite q
  | finite p, zero _ => finite p
  | finite p, finite q => if p + q = 0 then zero false else rnd (p + q)

/-- §4.2.2 subtraction: `x - y` is `x + (-y)` under IEEE. -/
def sub (rnd : Rat → FVal) (x y : FVal) : FVal := add rnd x y.neg

/-- §4.2.3 multiplication: "if one of the operands is a zero and the other is an infinity, NaN is
returned. If one of the operands is a non-zero number and the other is an infinity, an infinity
with the appropriate sign is returned"; zero results carry the exclusive-or of the signs. -/
def mul (rnd : Rat → FVal) (x y : FVal) : FVal :=
  let s := x.signBit != y.signBit
  match x, y with
  | nan, _ => nan
  | _, nan => nan
  | zero _, posInf => nan
  | zero _, negInf => nan
  | posInf, zero _ => nan
  | negInf, zero _ => nan
  | posInf, _ => inf s
  | negInf, _ => inf s
  | _, posInf => inf s
  | _, negInf => inf s
  | zero _, _ => zero s
  | _, zero _ => zero s
  | finite p, finite q => rnd (p * q)

/-- §4.2.4 division: "A positive number divided by positive zero returns INF. A negative number
divided by positive zero returns -INF. Division by negative zero returns -INF and INF,
respectively. Positive or negative zero divided by positive or negative zero returns NaN. Also,
INF or -INF divided by INF or -INF returns NaN"; a finite number divided by an infinity is a zero
of the appropriate sign. -/
def div (rnd : Rat → FVal) (x y : FVal) : FVal :=
  let s := x.signBit != y.signBit
  match x, y with
  | nan, _ => nan
  | _, nan => nan
  | posInf, posInf => nan
  | posInf, negInf => nan
  | negInf, posInf => nan
  | negInf, negInf => nan
  | zero _, zero _ => nan
  | posInf, _ => inf s
  | negInf, _ => inf s
  | _, posInf => zero s
  | _, negInf => zero s
  | finite _, zero _ => inf s
  | zero _, finite _ => zero s
  | finite p, finite q => rnd (p / q)

/-- §4.2.6 mod for xs:float and xs:double: "If either operand is NaN, the result is NaN. If the
dividend is positive or negative infinity, or the divisor is positive or negative zero (0), or
both, the result is NaN. If the dividend is finite and the divisor is an infinity, the result
equals the dividend. If the dividend is positive or negative zero and the divisor is finite, the
result is the same as the dividend. In the remaining cases ... the result obeys (a idiv b)*b+(a
mod b) = a. Division is truncating division". A zero remainder has the sign of the dividend
(IEEE). -/
def mod (rnd : Rat → FVal) (x y : FVal) : FVal :=
  match x, y with
  | nan, _ => nan
  | _, nan => nan
  | posInf, _ => nan
  | negInf, _ => nan
  | _, zero _ => nan
  | finite p, posInf => finite p
  | finite p, negInf => finite p
  | zero n, _ => zero n
  | finite p, finite q =>
    let r := p - (truncR (p / q) : Rat) * q
    if r = 0 then zero (decide (p < 0)) else rnd r
end FVal

/-! ## §4.2 arithmetic operators -/

/-- The parameters of numeric arithmetic. -/
structure NumParams where
  fm : FloatModel
  dm : DecimalModel

/-- The test parameters: exact floats, 18-digit decimal division. -/
def testNum : NumParams := ⟨exactModel, decimal18⟩

/-- The rounding function of a floating-point type. -/
def NumParams.rnd (P : NumParams) (t : FPType) : Rat → FVal := P.fm.round t

/-- Apply an operation to two operands of the same type (after promotion). The function arguments
give the integer/decimal case and the IEEE case. -/
def numBinary (P : NumParams) (a b : NumV)
    (exact : NumT → Rat → Rat → Res NumV)
    (ieee : (Rat → FVal) → FVal → FVal → FVal) : Res NumV :=
  match promotePair P.fm a b with
  | (.int x, .int y) => exact .integer x y
  | (.dec x, .dec y) => exact .decimal x y
  | (.flt x, .flt y) => .ok (.flt (ieee (P.rnd .float) x y))
  | (.dbl x, .dbl y) => .ok (.dbl (ieee (P.rnd .double) x y))
  | _ => .err .XPTY0004

/-- Result of an exact operation in the operand type (integer results stay integers). -/
def exactResult (t : NumT) (q : Rat) : NumV :=
  match t with
  | .integer => .int q.num
  | _ => .dec q

/-- §4.2.1 op:numeric-add. -/
def numericAdd (P : NumParams) (a b : NumV) : Res NumV :=
  numBinary P a b (fun t x y => .ok (exactResult t (x + y))) FVal.add

/-- §4.2.2 op:numeric-subtract. -/
def numericSubtract (P : NumParams) (a b : NumV) : Res NumV :=
  numBinary P a b (fun t x y => .ok (exactResult t (x - y))) FVal.sub

/-- §4.2.3 op:numeric-multiply. -/
def numericMultiply (P : NumParams) (a b : NumV) : Res NumV :=
  numBinary P a b (fun t x y => .ok (exactResult t (x * y))) FVal.mul

/-- §4.2.4 op:numeric-divide: "if the types of both $arg1 and $arg2 are xs:integer, then the
return type is xs:decimal"; "A dynamic error is raised [err:FOAR0001] for xs:decimal and
xs:integer operands, if the divisor is (positive or negative) zero"; the exact quotient is
passed through the implementation-defined precision. -/
def numericDivide (P : NumParams) (a b : NumV) : Res NumV :=
  numBinary P a b
    (fun _ x y => if y = 0 then .err .FOAR0001 else .ok (.dec (P.dm.divRound (x / y))))
    FVal.div

/-- §4.2.5 op:numeric-integer-divide, the specification of the result: "the largest (furthest
from zero) xs:integer value $N such that fn:abs($N * $arg2) le fn:abs($arg1) and
fn:compare($N * $arg2, 0) eq fn:compare($arg1, 0)" (on exact values; for N = 0 the sign
condition is read as satisfied, otherwise 3.0 idiv 4 = 0 of the examples would have no N).
Since |N × b| grows with |N|, "largest" is stated as: the next integer further from zero (in the
direction of the sign of a/b) violates the first condition. -/
def idivSpec (a b : Rat) (N : Int) : Bool :=
  let cond (M : Int) : Bool := decide (rabs ((M : Rat) * b) ≤ rabs a)
  let sgn (q : Rat) : Int := if q < 0 then -1 else if q = 0 then 0 else 1
  let dir : Int := if a / b < 0 then -1 else 1
  cond N && (N == 0 || sgn ((N : Rat) * b) == sgn a) && !cond (N + dir)

/-- §4.2.5 op:numeric-integer-divide. Errors: "[err:FOAR0001] if the divisor is (positive or
negative) zero"; "[err:FOAR0002] if either operand is NaN or if $arg1 is INF or -INF"; "If $arg2
is INF or -INF, and $arg1 is not INF or -INF, then the result is zero"; otherwise the quotient
truncated toward zero (the largest-magnitude N of `idivSpec`). -/
def numericIntegerDivide (P : NumParams) (a b : NumV) : Res NumV :=
  let ieeeCase (x y : FVal) : Res NumV :=
    if y.isZero then .err .FOAR0001
    else if x.isNaN || y.isNaN || x.isInf then .err .FOAR0002
    else if y.isInf then .ok (.int 0)
    else match x.toRat?, y.toRat? with
      | some p, some q => .ok (.int (truncR (p / q)))
      | _, _ => .err .FOAR0002
  match promotePair P.fm a b with
  | (.int x, .int y) => if y = 0 then .err .FOAR0001 else .ok (.int (truncR ((x : Rat) / y)))
  | (.dec x, .dec y) => if y = 0 then .err .FOAR0001 else .ok (.int (truncR (x / y)))
  | (.flt x, .flt y) => ieeeCase x y
  | (.dbl x, .dbl y) => ieeeCase x y
  | _ => .err .XPTY0004

/-- §4.2.6 op:numeric-mod: for xs:integer and xs:decimal "(a idiv b)*b+(a mod b) is equal to a
and the magnitude of the result is always less than the magnitude of b"; "[err:FOAR0001] for
xs:integer and xs:decimal operands, if $arg2 is zero"; floats by `FVal.mod`. -/
def numericMod (P : NumParams) (a b : NumV) : Res NumV :=
  numBinary P a b
    (fun t x y => if y = 0 then .err .FOAR0001 else
      .ok (exactResult t (x - (truncR (x / y) : Rat) * y)))
    FVal.mod

/-- §4.2.7 op:numeric-unary-plus: "The returned value is equal to $arg". -/
def numericUnaryPlus (a : NumV) : NumV := a

/-- §4.2.8 op:numeric-unary-minus. -/
def numericUnaryMinus : NumV → NumV
  | .int i => .int (-i)
  | .dec q => .dec (-q)
  | .flt x => .flt x.neg
  | .dbl x => .dbl x.neg

/-- Shorthands for examples. -/
def iv (i : Int) : NumV := .int i
/-- An xs:decimal. -/
def dv (q : Rat) : NumV := .dec q
/-- An xs:double. -/
def fv (q : Rat) : NumV := .dbl (FVal.ofRat q)

/-- §4.2.5 examples: idiv(10,3) = 3, (3,-2) = -1, (-3,2) = -1, (-3,-2) = 1, (9.0,3) = 3,
(-3.5,3) = -1, (3.0,4) = 0, (3.1E1,6) = 5, (3.1E1,7) = 4. -/
theorem integer_divide_examples :
    numericIntegerDivide testNum (iv 10) (iv 3) = .ok (iv 3) ∧
    numericIntegerDivide testNum (iv 3) (iv (-2)) = .ok (iv (-1)) ∧
    numericIntegerDivide testNum (iv (-3)) (iv 2) = .ok (iv (-1)) ∧
    numericIntegerDivide testNum (iv (-3)) (iv (-2)) = .ok (iv 1) ∧
    numericIntegerDivide testNum (dv 9) (iv 3) = .ok (iv 3) ∧
    numericIntegerDivide testNum (dv (-7/2)) (iv 3) = .ok (iv (-1)) ∧
    numericIntegerDivide testNum (dv 3) (iv 4) = .ok (iv 0) ∧
    numericIntegerDivide testNum (fv 31) (iv 6) = .ok (iv 5) ∧
    numericIntegerDivide testNum (fv 31) (iv 7) = .ok (iv 4) := by
  decide +kernel

/-- §4.2.5 the truncated quotient meets the "largest N" specification on the examples. -/
theorem idiv_meets_spec_examples :
    (idivSpec 10 3 3 && idivSpec 3 (-2) (-1) && idivSpec (-3) 2 (-1) && idivSpec (-3) (-2) 1 &&
      idivSpec 9 3 3 && idivSpec (-7/2) 3 (-1) && idivSpec 3 4 0 && idivSpec 31 6 5 &&
      idivSpec 31 7 4) = true := by
  decide +kernel

/-- §4.2.6 examples: mod(10,3) = 1, mod(6,-2) = 0, mod(4.5,1.2) = 0.9, mod(1.23E2, 0.6E1) = 3.0E0;
and the identity (a idiv b)*b + (a mod b) = a with |a mod b| < |b| on them. -/
theorem mod_examples :
    numericMod testNum (iv 10) (iv 3) = .ok (iv 1) ∧
    numericMod testNum (iv 6) (iv (-2)) = .ok (iv 0) ∧
    numericMod testNum (dv (9/2)) (dv (6/5)) = .ok (dv (9/10)) ∧
    numericMod testNum (fv 123) (fv 6) = .ok (fv 3) ∧
    numericMod testNum (iv (-7)) (iv 2) = .ok (iv (-1)) := by
  decide +kernel

/-- §4.2.4 "As a special case, if the types of both $arg1 and $arg2 are xs:integer, then the
return type is xs:decimal"; division by zero raises FOAR0001 for decimals and gives INF / -INF /
NaN for doubles. -/
theorem divide_examples :
    numericDivide testNum (iv 6) (iv 4) = .ok (dv (3/2)) ∧
    numericDivide testNum (iv 1) (iv 0) = .err .FOAR0001 ∧
    numericDivide testNum (dv 1) (dv 0) = .err .FOAR0001 ∧
    numericDivide testNum (fv 1) (.dbl (.zero false)) = .ok (.dbl .posInf) ∧
    numericDivide testNum (fv (-1)) (.dbl (.zero false)) = .ok (.dbl .negInf) ∧
    numericDivide testNum (fv 1) (.dbl (.zero true)) = .ok (.dbl .negInf) ∧
    numericDivide testNum (.dbl (.zero true)) (.dbl (.zero false)) = .ok (.dbl .nan) ∧
    numericDivide testNum (.dbl .posInf) (.dbl .negInf) = .ok (.dbl .nan) ∧
    numericDivide testNum (iv 1) (iv 3) = .ok (dv (333333333333333333 / 10^18)) := by
  decide +kernel

/-- §4.2.1–4.2.3 Notes on infinities: INF + -INF = NaN, INF - INF = NaN, INF - -INF = INF,
0 * INF = NaN, -2 * INF = -INF; §4.2.8: -(0.0E0) = -0.0E0; integer and decimal zero negate to
zero. -/
theorem special_value_examples :
    numericAdd testNum (.dbl .posInf) (.dbl .negInf) = .ok (.dbl .nan) ∧
    numericAdd testNum (.dbl .posInf) (fv 5) = .ok (.dbl .posInf) ∧
    numericSubtract testNum (.dbl .posInf) (.dbl .posInf) = .ok (.dbl .nan) ∧
    numericSubtract testNum (.dbl .posInf) (.dbl .negInf) = .ok (.dbl .posInf) ∧
    numericMultiply testNum (.dbl (.zero false)) (.dbl .posInf) = .ok (.dbl .nan) ∧
    numericMultiply testNum (fv (-2)) (.dbl .posInf) = .ok (.dbl .negInf) ∧
    numericUnaryMinus (.dbl (.zero false)) = .dbl (.zero true) ∧
    numericUnaryMinus (iv 0) = iv 0 ∧
    numericAdd testNum (.dbl .nan) (fv 1) = .ok (.dbl .nan) ∧
    numericAdd testNum (iv 2) (dv (1/2)) = .ok (dv (5/2)) := by
  decide +kernel

/-! ## §4.3 comparison operators on numeric values -/

/-- Comparison of two promoted values: `none` when either operand is NaN ("If either, or both,
operands are NaN, false is returned"); "positive zero and negative zero compare equal. INF equals
INF, and -INF equals -INF"; "positive infinity is greater than all other non-NaN values; negative
infinity is less than all other non-NaN values". -/
def fvCompare (x y : FVal) : Option Ordering :=
  let key : FVal → Option (Nat × Rat)
    | .nan => none
    | .negInf => some (0, 0)
    | .posInf => some (2, 0)
    | .zero _ => some (1, 0)
    | .finite q => some (1, q)
  match key x, key y with
  | some (a, p), some (b, q) =>
    if a < b then some .lt else if b < a then some .gt
    else if p < q then some .lt else if q < p then some .gt else some .eq
  | _, _ => none

/-- The comparison of two numeric values after promotion (`none`: NaN involved). -/
def numericCompare (P : NumParams) (a b : NumV) : Option Ordering :=
  match promotePair P.fm a b with
  | (.int x, .int y) => some (compare x y)
  | (.dec x, .dec y) => some (if x < y then .lt else if y < x then .gt else .eq)
  | (.flt x, .flt y) => fvCompare x y
  | (.dbl x, .dbl y) => fvCompare x y
  | _ => none

/-- §4.3.1 op:numeric-equal. -/
def numericEqual (P : NumParams) (a b : NumV) : Bool := numericCompare P a b == some .eq

/-- §4.3.2 op:numeric-less-than. -/
def numericLessThan (P : NumParams) (a b : NumV) : Bool := numericCompare P a b == some .lt

/-- §4.3.3 op:numeric-greater-than: "defined to return the same result as
op:numeric-less-than($B, $A)". -/
def numericGreaterThan (P : NumParams) (a b : NumV) : Bool := numericLessThan P b a

/-- §4.3 the stated rules, checked: NaN is not equal to itself, ±0 are equal, INF equals INF,
-INF is less than every non-NaN value, 1 (integer) equals 1.0E0, and greater-than is less-than
with the arguments swapped. -/
theorem comparison_rules :
    numericEqual testNum (.dbl .nan) (.dbl .nan) = false ∧
    numericLessThan testNum (.dbl .nan) (fv 1) = false ∧
    numericEqual testNum (.dbl (.zero true)) (.dbl (.zero false)) = true ∧
    numericEqual testNum (.dbl .posInf) (.dbl .posInf) = true ∧
    numericLessThan testNum (.dbl .negInf) (fv (-1000)) = true ∧
    numericEqual testNum (iv 1) (fv 1) = true ∧
    numericGreaterThan testNum (dv (5/2)) (iv 2) = true := by
  decide +kernel

/-- §4.3.3 holds by definition. -/
theorem greater_than_is_swapped_less_than (P : NumParams) (a b : NumV) :
    numericGreaterThan P a b = numericLessThan P b a := rfl

/-! ## §4.4 functions on numeric values -/

/-- §4.4.1 fn:abs: "If $arg is negative the function returns -$arg, otherwise it returns $arg";
for floats "if the argument is positive zero or negative zero, then positive zero is returned. If
the argument is positive or negative infinity, positive infinity is returned"; NaN gives NaN. -/
def fnAbs : NumV → NumV
  | .int i => .int (if i < 0 then -i else i)
  | .dec q => .dec (rabs q)
  | .flt x => .flt (absF x)
  | .dbl x => .dbl (absF x)
where
  absF : FVal → FVal
    | .nan => .nan
    | .posInf => .posInf
    | .negInf => .posInf
    | .zero _ => .zero false
    | .finite q => .finite (rabs q)

/-- §4.4.2 fn:ceiling: "the smallest (closest to negative infinity) number with no fractional
part that is not less than the value of $arg"; for floats "if the argument is positive zero, then
positive zero is returned. If the argument is negative zero, then negative zero is returned. If
the argument is less than zero and greater than -1, negative zero is returned"; NaN and the
infinities are returned unchanged (§4.4). -/
def fnCeiling : NumV → NumV
  | .int i => .int i
  | .dec q => .dec (Rat.ceil q)
  | .flt x => .flt (ceilF x)
  | .dbl x => .dbl (ceilF x)
where
  ceilF : FVal → FVal
    | .finite q => if Rat.ceil q = 0 then .zero (decide (q < 0)) else .finite (Rat.ceil q)
    | x => x

/-- §4.4.3 fn:floor: "the largest (closest to positive infinity) number with no fractional part
that is not greater than the value of $arg"; ±0, NaN, ±INF unchanged. -/
def fnFloor : NumV → NumV
  | .int i => .int i
  | .dec q => .dec (Rat.floor q)
  | .flt x => .flt (floorF x)
  | .dbl x => .dbl (floorF x)
where
  floorF : FVal → FVal
    | .finite q => if Rat.floor q = 0 then .zero false else .finite (Rat.floor q)
    | x => x

/-- §4.4.4 "the nearest (that is, numerically closest) value to $arg that is a multiple of ten
to the power of minus $precision. If two such values are equally near ... the function returns
the one that is closest to positive infinity" (on exact values). -/
def roundHalfUp (q : Rat) (precision : Int) : Rat :=
  let s := zpow10 precision
  (Rat.floor (q * s + 1/2) : Rat) / s

/-- §4.4.5 "If two such values are equally near ... the function returns the one whose least
significant digit is even" (on exact values). -/
def roundHalfEven (q : Rat) (precision : Int) : Rat :=
  let s := zpow10 precision
  let x := q * s
  let f := Rat.floor x
  let d := x - f
  let n : Int := if d < 1/2 then f else if d > 1/2 then f + 1 else if f % 2 = 0 then f else f + 1
  (n : Rat) / s

/-- §4.4.4 / §4.4.5 for xs:float and xs:double: "1. If $arg is NaN, positive or negative zero,
or positive or negative infinity, then the result is the same as the argument. 2. For other
values, the argument is cast to xs:decimal using an implementation of xs:decimal that imposes no
limits on the number of digits ... The function is applied to this xs:decimal value, and the
resulting xs:decimal is cast back to xs:float or xs:double as appropriate ... If the resulting
xs:decimal value is zero, then positive or negative zero is returned according to the sign of
$arg." -/
def roundFloating (rnd : Rat → FVal) (f : Rat → Rat) : FVal → FVal
  | .finite q => let r := f q; if r = 0 then .zero (decide (q < 0)) else rnd r
  | x => x

/-- §4.4.4 fn:round($arg, $precision); the one-argument form is `precision = 0`. -/
def fnRound (P : NumParams) (a : NumV) (precision : Int := 0) : NumV :=
  match a with
  | .int i => .int (roundHalfUp i precision).num
  | .dec q => .dec (roundHalfUp q precision)
  | .flt x => .flt (roundFloating (P.rnd .float) (roundHalfUp · precision) x)
  | .dbl x => .dbl (roundFloating (P.rnd .double) (roundHalfUp · precision) x)

/-- §4.4.5 fn:round-half-to-even($arg, $precision); the one-argument form is `precision = 0`. -/
def fnRoundHalfToEven (P : NumParams) (a : NumV) (precision : Int := 0) : NumV :=
  match a with
  | .int i => .int (roundHalfEven i precision).num
  | .dec q => .dec (roundHalfEven q precision)
  | .flt x => .flt (roundFloating (P.rnd .float) (roundHalfEven · precision) x)
  | .dbl x => .dbl (roundFloating (P.rnd .double) (roundHalfEven · precision) x)

/-- §4.4.1–4.4.3 examples: abs(10.5) = 10.5, abs(-10.5) = 10.5, ceiling(10.5) = 11,
ceiling(-10.5) = -10, floor(10.5) = 10, floor(-10.5) = -11; float rules: ceiling(-0.5e0) = -0,
abs(-0e0) = 0, abs(-INF) = INF. -/
theorem abs_ceiling_floor_examples :
    fnAbs (dv (21/2)) = dv (21/2) ∧ fnAbs (dv (-21/2)) = dv (21/2) ∧
    fnCeiling (dv (21/2)) = dv 11 ∧ fnCeiling (dv (-21/2)) = dv (-10) ∧
    fnFloor (dv (21/2)) = dv 10 ∧ fnFloor (dv (-21/2)) = dv (-11) ∧
    fnCeiling (fv (-1/2)) = .dbl (.zero true) ∧ fnAbs (.dbl (.zero true)) = .dbl (.zero false) ∧
    fnAbs (.dbl .negInf) = .dbl .posInf ∧ fnFloor (.dbl (.zero true)) = .dbl (.zero true) := by
  decide +kernel

/-- §4.4.4 examples: round(2.5) = 3.0, round(2.4999) = 2.0, round(-2.5) = -2.0,
round(1.125, 2) = 1.13, round(8452, -2) = 8500, round(3.1415e0, 2) = 3.14e0. -/
theorem round_examples :
    fnRound testNum (dv (5/2)) = dv 3 ∧
    fnRound testNum (dv (24999/10000)) = dv 2 ∧
    fnRound testNum (dv (-5/2)) = dv (-2) ∧
    fnRound testNum (dv (1125/1000)) 2 = dv (113/100) ∧
    fnRound testNum (iv 8452) (-2) = iv 8500 ∧
    fnRound testNum (fv (31415/10000)) 2 = fv (314/100) := by
  decide +kernel

/-- §4.4.5 examples: round-half-to-even(0.5) = 0.0, (1.5) = 2.0, (2.5) = 2.0,
(3.567812e+3, 2) = 3567.81e0, (4.7564e-3, 2) = 0.0e0, (35612.25, -2) = 35600. -/
theorem round_half_to_even_examples :
    fnRoundHalfToEven testNum (dv (1/2)) = dv 0 ∧
    fnRoundHalfToEven testNum (dv (3/2)) = dv 2 ∧
    fnRoundHalfToEven testNum (dv (5/2)) = dv 2 ∧
    fnRoundHalfToEven testNum (fv (3567812/1000)) 2 = fv (356781/100) ∧
    fnRoundHalfToEven testNum (fv (47564/10000000)) 2 = .dbl (.zero false) ∧
    fnRoundHalfToEven testNum (dv (3561225/100)) (-2) = dv 35600 := by
  decide +kernel

/-- §4.4 Note: "fn:round and fn:round-half-to-even produce the same result in all cases except
when the argument is exactly midway between two values with the required precision" (checked on
values that are not midway, and on a midway value where they differ). -/
theorem round_vs_half_even :
    (roundHalfUp (1234/1000) 2 = roundHalfEven (1234/1000) 2) ∧
    (roundHalfUp (-1236/1000) 2 = roundHalfEven (-1236/1000) 2) ∧
    (roundHalfUp (125/100) 1 ≠ roundHalfEven (125/100) 1) := by
  decide +kernel

/-- §4.4.4 Note (non-normative): round(35.425e0, 2) is 35.42 "because the xs:double written as
35.425e0 has an exact value equal to 35.42499999999...": with the exact value of the nearest
double (35.4249999999999971578290569595992565155029296875) the rule gives 35.42. -/
theorem round_double_note :
    roundHalfUp (354249999999999971578290569595992565155029296875 / 10^46) 2 = 3542/100 := by
  decide +kernel

/-! ## §4.8 math:pow, math:sin, math:cos, math:tan (SWRL built-ins) -/

/-- §4.8.6 math:pow($x as xs:double?, $y as xs:numeric): "If $y is an instance of xs:integer,
the result is $x raised to the power of $y as defined in the [IEEE 754-2008] specification of
the pown function ... Otherwise $y is converted to an xs:double by numeric promotion, and the
result is ... the pow function". `none` is the empty sequence. -/
def mathPow (P : NumParams) (x : Option FVal) (y : NumV) : Option FVal :=
  x.map fun x =>
    match y with
    | .int n => P.fm.pown x n
    | y => match y.promote P.fm .double with
      | .dbl d => P.fm.pow x d
      | _ => .nan

/-- §4.8.8 math:sin; "If $θ is the empty sequence, the function returns the empty sequence". -/
def mathSin (P : NumParams) (x : Option FVal) : Option FVal := x.map P.fm.sin
/-- §4.8.9 math:cos. -/
def mathCos (P : NumParams) (x : Option FVal) : Option FVal := x.map P.fm.cos
/-- §4.8.10 math:tan. -/
def mathTan (P : NumParams) (x : Option FVal) : Option FVal := x.map P.fm.tan

/-- §4.8.6 examples with an integer exponent, under the pown of the test model: pow((), 93.7) =
(), pow(2,3) = 8.0e0, pow(-2,3) = -8.0e0, pow(2,-3) = 0.125e0, pow(-2,-3) = -0.125e0, pow(2,0) =
1.0e0, pow(0,0) = 1.0e0, pow(INF,0) = 1.0e0, pow(NaN,0) = 1.0e0, pow(0e0,3) = 0.0e0,
pow(-0e0,3) = -0.0e0, pow(0e0,-3) = INF, pow(-0e0,-3) = -INF, pow(0e0,-4) = INF. -/
theorem pow_integer_examples :
    mathPow testNum none (dv (937/10)) = none ∧
    mathPow testNum (some (.finite 2)) (iv 3) = some (.finite 8) ∧
    mathPow testNum (some (.finite (-2))) (iv 3) = some (.finite (-8)) ∧
    mathPow testNum (some (.finite 2)) (iv (-3)) = some (.finite (1/8)) ∧
    mathPow testNum (some (.finite (-2))) (iv (-3)) = some (.finite (-1/8)) ∧
    mathPow testNum (some (.finite 2)) (iv 0) = some (.finite 1) ∧
    mathPow testNum (some (.zero false)) (iv 0) = some (.finite 1) ∧
    mathPow testNum (some .posInf) (iv 0) = some (.finite 1) ∧
    mathPow testNum (some .nan) (iv 0) = some (.finite 1) ∧
    mathPow testNum (some (.zero false)) (iv 3) = some (.zero false) ∧
    mathPow testNum (some (.zero true)) (iv 3) = some (.zero true) ∧
    mathPow testNum (some (.zero false)) (iv (-3)) = some .posInf ∧
    mathPow testNum (some (.zero true)) (iv (-3)) = some .negInf ∧
    mathPow testNum (some (.zero false)) (iv (-4)) = some .posInf := by
  decide +kernel

/-- §4.8.8–4.8.10 examples on special values: sin(()) = (), sin(-0.0e0) = -0.0e0, cos(0) = 1.0e0,
cos(-0.0e0) = 1.0e0, tan(-0.0e0) = -0.0e0, sin(NaN) = NaN, cos(INF) = NaN, tan(-INF) = NaN. -/
theorem trig_special_examples :
    mathSin testNum none = none ∧
    mathSin testNum (some (.zero true)) = some (.zero true) ∧
    mathCos testNum (some (.zero false)) = some (.finite 1) ∧
    mathCos testNum (some (.zero true)) = some (.finite 1) ∧
    mathTan testNum (some (.zero true)) = some (.zero true) ∧
    mathSin testNum (some .nan) = some .nan ∧
    mathCos testNum (some .posInf) = some .nan ∧
    mathTan testNum (some .negInf) = some .nan := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
