/-!
# XPath and XQuery Functions and Operators 3.1 — core notions

Lean translation of W3C "XPath and XQuery Functions and Operators 3.1", W3C Recommendation
21 March 2017, https://www.w3.org/TR/xpath-functions-31/ , restricted to the functions and
operators that SPARQL 1.1/1.2, RIF-DTB, SHACL and SWRL built-ins refer to (coverage:
`audit/semweb/coverage/xpath-functions.md`).

This file holds:

* strings (§1.7.1), dynamic errors (§3.1, Appendix B) and the result type of every function;
* the atomic type hierarchy (§1.6.3) as data, with the extended notion of ·primitive type· used
  by casting (§19);
* the value spaces the functions operate on: exact decimals (`Rat`), floating-point values
  (`FVal`) with IEEE 754 arithmetic as a PARAMETER (`FloatModel`), durations as
  (months, seconds) pairs (§8), the seven-property date/time model (§9.2);
* XSD 1.0 Appendix E "Adding durations to dateTimes" and the order relation of XSD 1.0
  §3.2.7.4, to which §9.4 and §9.7 refer;
* atomic values and items.

Modelling notes.
* A ·character· is a Lean `Char` (a Unicode scalar value). Whether it matches the XML `Char`
  production is a parameter where it matters (`fn:codepoints-to-string`).
* xs:decimal and xs:integer values are exact rationals; the implementation-defined precision of
  §4.2 is a parameter only where the exact result is not a decimal (division).
* The date/time arithmetic follows XSD 1.0 Appendix E with integer years (year 0 exists, as in
  XSD 1.1; §9.1.1 makes operations crossing year 0000 implementation-defined).
* Small definitions (`daysInMonth`, the `DT7` record, `Duration`) are re-stated here following
  the copies in `Owl2Verify/SemWeb/Full/XsdDatatypes/{DateTime,Duration}.lean`; nothing is
  imported from that module.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §1.7.1 strings, characters, codepoints -/

/-- §1.7.1 "[Definition] A string is a sequence of zero or more ·characters·". -/
abbrev Str := List Char

/-- §1.7.1 "[Definition] A codepoint is an integer assigned to a ·character·". -/
def codepoint (c : Char) : Nat := c.toNat

/-! ## §3.1 and Appendix B: errors -/

/-- Appendix B "Error summary": the error codes raised by the functions translated here, plus the
three XPath codes the text cites (XPTY0004, XPST0080, XPDY0002). -/
inductive FOError where
  /-- Division by zero. -/
  | FOAR0001
  /-- Numeric operation overflow/underflow. -/
  | FOAR0002
  /-- Input value too large for decimal. -/
  | FOCA0001
  /-- Invalid lexical value (casting NaN or INF to decimal / integer). -/
  | FOCA0002
  /-- Input value too large for integer. -/
  | FOCA0003
  /-- NaN supplied as float/double value. -/
  | FOCA0005
  /-- String to be cast to decimal has too many digits of precision. -/
  | FOCA0006
  /-- Codepoint not valid. -/
  | FOCH0001
  /-- Unsupported collation. -/
  | FOCH0002
  /-- Unsupported normalization form. -/
  | FOCH0003
  /-- Collation does not support collation units. -/
  | FOCH0004
  /-- Overflow/underflow in date/time operation. -/
  | FODT0001
  /-- Overflow/underflow in duration operation. -/
  | FODT0002
  /-- Invalid timezone value. -/
  | FODT0003
  /-- Base-uri not defined in the static context. -/
  | FONS0005
  /-- Invalid value for cast/constructor. -/
  | FORG0001
  /-- Invalid argument to fn:resolve-uri(). -/
  | FORG0002
  /-- Invalid argument type. -/
  | FORG0006
  /-- The two arguments to fn:dateTime have inconsistent timezones. -/
  | FORG0008
  /-- Error in resolving a relative URI against a base URI in fn:resolve-uri. -/
  | FORG0009
  /-- Invalid regular expression flags. -/
  | FORX0001
  /-- Invalid regular expression. -/
  | FORX0002
  /-- Regular expression matches zero-length string. -/
  | FORX0003
  /-- Invalid replacement string. -/
  | FORX0004
  /-- XPath type error (cast not supported, wrong operand type). -/
  | XPTY0004
  /-- XPath static error: cast to an abstract type. -/
  | XPST0080
  /-- XPath dynamic error: context item absent. -/
  | XPDY0002
  deriving DecidableEq, Repr

/-- §3.1 "Raising errors": a function either returns a value or raises a dynamic error. -/
inductive Res (α : Type) where
  | ok (a : α)
  | err (e : FOError)
  deriving DecidableEq, Repr

namespace Res
/-- Sequencing of computations that may raise an error. -/
def bind {α β : Type} : Res α → (α → Res β) → Res β
  | ok a, f => f a
  | err e, _ => err e
instance : Monad Res where
  pure := ok
  bind := bind
/-- The value, if no error was raised. -/
def toOption {α : Type} : Res α → Option α
  | ok a => some a
  | err _ => none
/-- Whether an error was raised. -/
def isErr {α : Type} : Res α → Bool
  | ok _ => false
  | err _ => true
end Res

/-! ## Exact numbers -/

/-- Absolute value of a rational. -/
def rabs (q : Rat) : Rat := if q < 0 then -q else q

/-- Whether a rational is an integer. -/
def isIntR (q : Rat) : Bool := q.den == 1

/-- Remove every factor `k` from `n` (fuel `n`). -/
def stripFactor (k : Nat) : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => if k ≥ 2 ∧ n % k = 0 ∧ n ≠ 0 then stripFactor k f (n / k) else n

/-- Whether a rational is a decimal number (its denominator divides a power of ten): the value
space of xs:decimal. -/
def isDecimalNumber (q : Rat) : Bool :=
  stripFactor 5 q.den (stripFactor 2 q.den q.den) == 1

/-- `10 ^ n` as a rational. -/
def pow10 (n : Nat) : Rat := (10 : Rat) ^ n

/-- `10 ^ z` for an integer exponent. -/
def zpow10 (z : Int) : Rat := if 0 ≤ z then (10 : Rat) ^ z.toNat else 1 / (10 : Rat) ^ (-z).toNat

/-- `2 ^ z` for an integer exponent. -/
def zpow2 (z : Int) : Rat := if 0 ≤ z then (2 : Rat) ^ z.toNat else 1 / (2 : Rat) ^ (-z).toNat

/-- Truncation toward zero (the integer part of a rational). -/
def truncR (q : Rat) : Int := if q < 0 then Rat.ceil q else Rat.floor q

/-- XSD 1.0 Appendix E "fQuotient(a, b) = the greatest integer less than or equal to a/b". -/
def fQuotient (a b : Rat) : Int := Rat.floor (a / b)

/-- XSD 1.0 Appendix E "modulo(a, b) = a - fQuotient(a,b)*b". -/
def modulo (a b : Rat) : Rat := a - (fQuotient a b : Rat) * b

/-- XSD 1.0 Appendix E "fQuotient(a, low, high) = fQuotient(a - low, high - low)" (integers). -/
def fQuotient3 (a low high : Int) : Int := Int.fdiv (a - low) (high - low)

/-- XSD 1.0 Appendix E "modulo(a, low, high) = modulo(a - low, high - low) + low" (integers). -/
def modulo3 (a low high : Int) : Int := Int.fmod (a - low) (high - low) + low

theorem appendixE_fQuotient_examples :
    fQuotient (-1) 3 = -1 ∧ fQuotient 0 3 = 0 ∧ fQuotient 2 3 = 0 ∧ fQuotient 3 3 = 1 ∧
    fQuotient (3123/1000) 3 = 1 ∧ modulo (-1) 3 = 2 ∧ modulo 3 3 = 0 ∧
    modulo (3123/1000) 3 = 123/1000 ∧ fQuotient3 0 1 13 = -1 ∧ fQuotient3 12 1 13 = 0 ∧
    fQuotient3 13 1 13 = 1 ∧ modulo3 0 1 13 = 12 ∧ modulo3 13 1 13 = 1 := by
  decide +kernel

/-! ## Floating-point values (xs:float, xs:double) -/

/-- The values of xs:float and xs:double (XSD 1.1 value space, §4.1 Note: IEEE 754 values with
positive and negative zero, the infinities and a single NaN). A `finite` value is a nonzero
rational of the form m × 2^e. -/
inductive FVal where
  | nan
  | posInf
  | negInf
  /-- positive zero (`neg = false`) or negative zero (`neg = true`). -/
  | zero (neg : Bool)
  /-- a nonzero finite value. -/
  | finite (q : Rat)
  deriving DecidableEq, Repr

namespace FVal
/-- Is NaN. -/
def isNaN : FVal → Bool | nan => true | _ => false
/-- Is positive or negative infinity. -/
def isInf : FVal → Bool | posInf => true | negInf => true | _ => false
/-- Is positive or negative zero. -/
def isZero : FVal → Bool | zero _ => true | _ => false
/-- The exact value of a zero or finite value. -/
def toRat? : FVal → Option Rat
  | zero _ => some 0
  | finite q => some q
  | _ => none
/-- The sign bit ("negative"): true for -INF, -0 and negative finite values. -/
def signBit : FVal → Bool
  | negInf => true
  | zero n => n
  | finite q => decide (q < 0)
  | _ => false
/-- The value of an exact rational, without rounding (zero is positive zero). -/
def ofRat (q : Rat) : FVal := if q = 0 then zero false else finite q
end FVal

/-- The binary formats: precision bound and exponent range of XSD 1.1 §3.3.4 / §3.3.5
(float: |m| < 2^24, −149 ≤ e ≤ 104; double: |m| < 2^53, −1074 ≤ e ≤ 971). -/
structure FPFormat where
  mantissaBits : Nat
  minExp : Int
  maxExp : Int
  deriving DecidableEq, Repr

/-- xs:float. -/
def floatFormat : FPFormat := ⟨24, -149, 104⟩
/-- xs:double. -/
def doubleFormat : FPFormat := ⟨53, -1074, 971⟩

/-- The odd mantissa and exponent of a nonzero dyadic rational: q = m × 2^e with m odd, if q has
a power-of-two denominator; fuel bounds the number of halvings. -/
def oddMantissa (q : Rat) : Option (Int × Int) :=
  if q = 0 then none else
  let n := q.num
  let d := q.den
  -- d must be a power of two
  if stripFactor 2 d d ≠ 1 then none else
  let rec go : Nat → Int → Int → Int × Int
    | 0, m, e => (m, e)
    | f + 1, m, e => if m % 2 = 0 then go f (m / 2) (e + 1) else (m, e)
  let e0 : Int := -(Nat.log2 d : Int)
  some (go n.natAbs n e0)

/-- XSD 1.1 §3.3.4.1: a nonzero finite value belongs to the format if it is m × 2^e with
|m| < 2^mantissaBits and minExp ≤ e ≤ maxExp for some such pair. -/
def FPFormat.represents (f : FPFormat) (q : Rat) : Bool :=
  match oddMantissa q with
  | none => false
  | some (m, e) =>
    -- the odd representation has the smallest |m| and the largest e; every other
    -- representation is (m × 2^k) × 2^(e − k) for some k ≥ 0
    decide (f.minExp ≤ e) &&
      (if e ≤ f.maxExp then decide (m.natAbs < 2 ^ f.mantissaBits)
       else decide (m.natAbs * 2 ^ (e - f.maxExp).toNat < 2 ^ f.mantissaBits))

/-- The value space of a format. -/
def FPFormat.inValueSpace (f : FPFormat) : FVal → Bool
  | .finite q => f.represents q
  | _ => true

/-- The PARAMETER for xs:float / xs:double arithmetic (§4.2 "In the case of xs:double and
xs:float the rules are as defined in [IEEE 754-2008]"; §4.8). `roundFloat q` / `roundDouble q`
is the IEEE 754 result of rounding the exact nonzero rational `q` to the format, including the
implementation's choice among the overflow options of §4.2 (INF or the largest finite value) and
underflow options (zero of the sign of `q`, or a subnormal). The trigonometric and power
functions of §4.8 that SWRL uses are given as IEEE functions on doubles. -/
structure FloatModel where
  roundFloat : Rat → FVal
  roundDouble : Rat → FVal
  /-- IEEE 754-2008 `pown` on binary64 (math:pow with an xs:integer exponent, §4.8.6). -/
  pown : FVal → Int → FVal
  /-- IEEE 754-2008 `pow` on binary64 (§4.8.6). -/
  pow : FVal → FVal → FVal
  /-- IEEE 754-2008 `sin`, `cos`, `tan` on binary64 (§4.8.8–4.8.10). -/
  sin : FVal → FVal
  cos : FVal → FVal
  tan : FVal → FVal

/-- The properties the document assumes of the parameter: rounding returns a value of the format,
leaves representable values unchanged, never returns NaN, and keeps the sign. -/
structure FloatModel.Laws (M : FloatModel) : Prop where
  roundFloat_inFormat : ∀ q, floatFormat.inValueSpace (M.roundFloat q) = true
  roundDouble_inFormat : ∀ q, doubleFormat.inValueSpace (M.roundDouble q) = true
  roundFloat_exact : ∀ q, q ≠ 0 → floatFormat.represents q = true → M.roundFloat q = .finite q
  roundDouble_exact : ∀ q, q ≠ 0 → doubleFormat.represents q = true → M.roundDouble q = .finite q
  roundDouble_notNaN : ∀ q, M.roundDouble q ≠ .nan
  roundDouble_sign : ∀ q, q ≠ 0 → (M.roundDouble q).signBit = decide (q < 0)

/-- The two floating-point types. -/
inductive FPType where
  | float
  | double
  deriving DecidableEq, Repr

/-- The format of a floating-point type. -/
def FPType.format : FPType → FPFormat
  | .float => floatFormat
  | .double => doubleFormat

/-- Rounding of an exact rational into a floating-point type (zero stays positive zero). -/
def FloatModel.round (M : FloatModel) (t : FPType) (q : Rat) : FVal :=
  if q = 0 then .zero false else
  match t with
  | .float => M.roundFloat q
  | .double => M.roundDouble q

/-- A test instance of the parameter that does not round: every rational is kept exactly. It is
NOT IEEE arithmetic; it is used only to check the document's examples whose results are exact
(for instance 3.1E1 idiv 6, round(3.1415e0, 2), 2.5e0 * 2.0e0). -/
def exactModel : FloatModel where
  roundFloat q := FVal.ofRat q
  roundDouble q := FVal.ofRat q
  pown x n := match x with
    | .nan => if n = 0 then .finite 1 else .nan
    | .posInf => if n = 0 then .finite 1 else if n > 0 then .posInf else .zero false
    | .negInf =>
      if n = 0 then .finite 1
      else if n > 0 then (if n % 2 = 0 then .posInf else .negInf)
      else .zero (n % 2 ≠ 0)
    | .zero neg =>
      if n = 0 then .finite 1
      else if n > 0 then .zero (neg && n % 2 ≠ 0)
      else (if neg && n % 2 ≠ 0 then .negInf else .posInf)
    | .finite q => if n ≥ 0 then .finite (q ^ n.toNat) else .finite (1 / q ^ n.natAbs)
  pow _ _ := .nan
  sin x := match x with | .zero n => .zero n | .finite _ => .nan | _ => .nan
  cos x := match x with | .zero _ => .finite 1 | _ => .nan
  tan x := match x with | .zero n => .zero n | _ => .nan

/-! ## §1.6.3 the atomic type hierarchy -/

/-- §1.6.3 "Atomic Type Hierarchy": xs:anyAtomicType and every built-in atomic type listed in
the table. -/
inductive XsType where
  | anyAtomicType
  | untypedAtomic
  | dateTime | dateTimeStamp | date | time
  | duration | yearMonthDuration | dayTimeDuration
  | float | double
  | decimal | integer
  | nonPositiveInteger | negativeInteger
  | long | int | short | byte
  | nonNegativeInteger | unsignedLong | unsignedInt | unsignedShort | unsignedByte
  | positiveInteger
  | gYearMonth | gYear | gMonthDay | gDay | gMonth
  | string | normalizedString | token | language | NMTOKEN | Name | NCName | ID | IDREF | ENTITY
  | boolean | base64Binary | hexBinary | anyURI | QName | NOTATION
  deriving DecidableEq, Repr

namespace XsType

/-- §1.6.3 "each type whose name is indented is derived from the type whose name appears nearest
above it with one less level of indentation": the immediate base type. -/
def parent : XsType → Option XsType
  | anyAtomicType => none
  | untypedAtomic => some anyAtomicType
  | dateTime => some anyAtomicType
  | dateTimeStamp => some dateTime
  | date => some anyAtomicType
  | time => some anyAtomicType
  | duration => some anyAtomicType
  | yearMonthDuration => some duration
  | dayTimeDuration => some duration
  | float => some anyAtomicType
  | double => some anyAtomicType
  | decimal => some anyAtomicType
  | integer => some decimal
  | nonPositiveInteger => some integer
  | negativeInteger => some nonPositiveInteger
  | long => some integer
  | int => some long
  | short => some int
  | byte => some short
  | nonNegativeInteger => some integer
  | unsignedLong => some nonNegativeInteger
  | unsignedInt => some unsignedLong
  | unsignedShort => some unsignedInt
  | unsignedByte => some unsignedShort
  | positiveInteger => some nonNegativeInteger
  | gYearMonth => some anyAtomicType
  | gYear => some anyAtomicType
  | gMonthDay => some anyAtomicType
  | gDay => some anyAtomicType
  | gMonth => some anyAtomicType
  | string => some anyAtomicType
  | normalizedString => some string
  | token => some normalizedString
  | language => some token
  | NMTOKEN => some token
  | Name => some token
  | NCName => some Name
  | ID => some NCName
  | IDREF => some NCName
  | ENTITY => some NCName
  | boolean => some anyAtomicType
  | base64Binary => some anyAtomicType
  | hexBinary => some anyAtomicType
  | anyURI => some anyAtomicType
  | QName => some anyAtomicType
  | NOTATION => some anyAtomicType

/-- The ancestors-or-self of a type, nearest first (the hierarchy has depth at most 6). -/
def ancestorsOrSelf (t : XsType) : List XsType :=
  let rec go : Nat → XsType → List XsType
    | 0, t => [t]
    | f + 1, t => t :: (match t.parent with | none => [] | some p => go f p)
  go 8 t

/-- `t` is derived (by restriction, directly or indirectly) from `u`, or equal to it
(`itemType-subtype` restricted to atomic types). -/
def derivesFrom (t u : XsType) : Bool := t.ancestorsOrSelf.contains u

/-- §19 "[Definition] ... the term primitive type means either one of the 19 primitive types
defined in [XML Schema Part 2] or one of the types xs:untypedAtomic, xs:integer,
xs:yearMonthDuration and xs:dayTimeDuration". The 19 XSD primitives are string, boolean,
decimal, float, double, duration, dateTime, time, date, gYearMonth, gYear, gMonthDay, gDay,
gMonth, hexBinary, base64Binary, anyURI, QName, NOTATION. -/
def isCastPrimitive : XsType → Bool
  | untypedAtomic | string | boolean | decimal | integer | float | double | duration
  | yearMonthDuration | dayTimeDuration | dateTime | time | date | gYearMonth | gYear | gMonthDay
  | gDay | gMonth | hexBinary | base64Binary | anyURI | QName | NOTATION => true
  | _ => false

/-- §19.3.1 "let P(T) denote the most specific primitive type such that itemType-subtype(T, P(T))
is true". -/
def primitive (t : XsType) : XsType :=
  (t.ancestorsOrSelf.find? isCastPrimitive).getD anyAtomicType

/-- The 19 primitive types of XSD (without the four added by §19). -/
def isXsdPrimitive (t : XsType) : Bool := t.isCastPrimitive && t != untypedAtomic &&
  t != integer && t != yearMonthDuration && t != dayTimeDuration

/-- §4.1 "xs:numeric is defined as a union type whose member types are (in order) xs:double,
xs:float, and xs:decimal": instances of the numeric types and of types derived from them. -/
def isNumeric (t : XsType) : Bool := t.derivesFrom double || t.derivesFrom float ||
  t.derivesFrom decimal

/-- Abstract types (no immediate instances, §19.1): xs:anyAtomicType and xs:NOTATION. -/
def isAbstract : XsType → Bool
  | anyAtomicType | NOTATION => true
  | _ => false

/-- The seven date/time types other than dateTime share the seven-property model (§9.2). -/
def isDateTimeType (t : XsType) : Bool :=
  t.derivesFrom dateTime || t == date || t == time || t == gYearMonth || t == gYear ||
  t == gMonthDay || t == gDay || t == gMonth

/-- The string-like types of fn:boolean (§7.3.1): xs:string or derived, xs:anyURI or derived,
xs:untypedAtomic. -/
def isStringLike (t : XsType) : Bool :=
  t.derivesFrom string || t.derivesFrom anyURI || t == untypedAtomic

end XsType

/-- Every type is derived from xs:anyAtomicType. -/
theorem every_type_derives_from_anyAtomicType :
    [XsType.untypedAtomic, .dateTimeStamp, .unsignedByte, .negativeInteger, .ENTITY, .language,
      .dayTimeDuration, .gMonth, .NOTATION].all (·.derivesFrom .anyAtomicType) = true := by
  decide

/-- §19.3.1 P(T) on samples: P(xs:byte) = xs:integer, P(xs:dateTimeStamp) = xs:dateTime,
P(xs:ID) = xs:string, P(xs:dayTimeDuration) = xs:dayTimeDuration. -/
theorem primitive_samples :
    XsType.byte.primitive = .integer ∧ XsType.dateTimeStamp.primitive = .dateTime ∧
    XsType.ID.primitive = .string ∧ XsType.dayTimeDuration.primitive = .dayTimeDuration ∧
    XsType.integer.primitive = .integer ∧ XsType.positiveInteger.primitive = .integer := by
  decide

/-! ## §8 durations -/

/-- §8 "the information content of an xs:duration value can be reduced to an xs:integer number of
months, and an xs:decimal number of seconds" (XSD 1.1 §3.3.6.1 two-property model). -/
structure Duration where
  months : Int
  seconds : Rat
  deriving DecidableEq, Repr

/-- XSD 1.1 §3.3.6.1: seconds is a decimal number and does not have the opposite sign of months. -/
def Duration.inValueSpace (d : Duration) : Bool :=
  isDecimalNumber d.seconds && !(d.months > 0 && d.seconds < 0) &&
    !(d.months < 0 && d.seconds > 0)

/-- Negation of a duration. -/
def Duration.neg (d : Duration) : Duration := ⟨-d.months, -d.seconds⟩

/-- The zero-length duration. -/
def Duration.zero : Duration := ⟨0, 0⟩

/-! ## §9.2 the seven-property model -/

/-- §9.2 "represented as seven components or properties: year, month, day, hour, minute, second
and timezone. The first five components are xs:integer values. The value of the second component
is an xs:decimal and the value of the timezone component is an xs:dayTimeDuration ... Absent, or
missing, properties are represented by the empty sequence." The timezone is stored as a whole
number of minutes (an xs:dayTimeDuration with integral minutes, §9.6). -/
structure DT7 where
  year : Option Int
  month : Option Int
  day : Option Int
  hour : Option Int
  minute : Option Int
  second : Option Rat
  tz : Option Int
  deriving DecidableEq, Repr

/-- The eight date/time datatypes of §9.1. -/
inductive DTKind where
  | dateTime | time | date | gYearMonth | gYear | gMonthDay | gDay | gMonth
  deriving DecidableEq, Repr

/-- §9.4 "for xs:date, the year, month and day components are required and hour, minute and
second components must be absent; for xs:time the hour, minute and second components are
required ...": which of year, month, day, hour, minute, second are present. -/
def DTKind.present : DTKind → Bool × Bool × Bool × Bool × Bool × Bool
  | .dateTime => (true, true, true, true, true, true)
  | .time => (false, false, false, true, true, true)
  | .date => (true, true, true, false, false, false)
  | .gYearMonth => (true, true, false, false, false, false)
  | .gYear => (true, false, false, false, false, false)
  | .gMonthDay => (false, true, true, false, false, false)
  | .gDay => (false, false, true, false, false, false)
  | .gMonth => (false, true, false, false, false, false)

/-- The XSD type of a date/time kind. -/
def DTKind.xsType : DTKind → XsType
  | .dateTime => .dateTime | .time => .time | .date => .date | .gYearMonth => .gYearMonth
  | .gYear => .gYear | .gMonthDay => .gMonthDay | .gDay => .gDay | .gMonth => .gMonth

/-- XSD 1.0 Appendix E "maximumDayInMonthFor(yearValue, monthValue)": M := modulo(monthValue, 1,
13), Y := yearValue + fQuotient(monthValue, 1, 13); 31 for months 1,3,5,7,8,10,12; 30 for
4,6,9,11; 29 for February when modulo(Y,400) = 0 or (modulo(Y,100) ≠ 0 and modulo(Y,4) = 0);
28 otherwise. -/
def maximumDayInMonthFor (yearValue monthValue : Int) : Int :=
  let M := modulo3 monthValue 1 13
  let Y := yearValue + fQuotient3 monthValue 1 13
  if M = 1 ∨ M = 3 ∨ M = 5 ∨ M = 7 ∨ M = 8 ∨ M = 10 ∨ M = 12 then 31
  else if M = 4 ∨ M = 6 ∨ M = 9 ∨ M = 11 then 30
  else if Int.fmod Y 400 = 0 ∨ (Int.fmod Y 100 ≠ 0 ∧ Int.fmod Y 4 = 0) then 29
  else 28

/-- The value-space constraints of a seven-property value of the given kind (presence pattern,
ranges month 1–12, day 1–31 and within the month, hour 0–23, minute 0–59, 0 ≤ second < 60,
timezone −840..840 minutes). -/
def DT7.validFor (k : DTKind) (v : DT7) : Bool :=
  let (y, mo, d, h, mi, s) := k.present
  v.year.isSome == y && v.month.isSome == mo && v.day.isSome == d && v.hour.isSome == h &&
  v.minute.isSome == mi && v.second.isSome == s &&
  (v.month.all fun m => 1 ≤ m && m ≤ 12) &&
  (v.day.all fun (d : Int) => 1 ≤ d && d ≤ 31 &&
    (match v.month with
     | none => true
     | some m => d ≤ ((match v.year with
        | some yr => maximumDayInMonthFor yr m
        | none => if m = 2 then 29 else maximumDayInMonthFor 1 m) : Int))) &&
  (v.hour.all fun h => 0 ≤ h && h ≤ 23) &&
  (v.minute.all fun m => 0 ≤ m && m ≤ 59) &&
  (v.second.all fun s => decide (0 ≤ s) && decide (s < 60) && isDecimalNumber s) &&
  (v.tz.all fun t => -840 ≤ t && t ≤ 840)

/-- The day-carrying loop of XSD 1.0 Appendix E ("START LOOP ... GOTO START LOOP"); one round
per unit of fuel. Returns (year, month, day). -/
def appendixEDayLoop : Nat → Int → Int → Int → Int × Int × Int
  | 0, y, m, d => (y, m, d)
  | f + 1, y, m, d =>
    if d < 1 then
      let d := d + maximumDayInMonthFor y (m - 1)
      let carry : Int := -1
      let temp := m + carry
      appendixEDayLoop f (y + fQuotient3 temp 1 13) (modulo3 temp 1 13) d
    else if d > maximumDayInMonthFor y m then
      let d := d - maximumDayInMonthFor y m
      let carry : Int := 1
      let temp := m + carry
      appendixEDayLoop f (y + fQuotient3 temp 1 13) (modulo3 temp 1 13) d
    else (y, m, d)

/-- A duration split into the fields used by Appendix E: the F&O components (§8.3) years, months,
days, hours, minutes, seconds; all carry the sign of the duration. -/
structure DurFields where
  year : Int
  month : Int
  day : Int
  hour : Int
  minute : Int
  second : Rat
  deriving DecidableEq, Repr

/-- §8.3 component extraction, used to present a duration to Appendix E: years = months idiv 12,
months = months mod 12, days = seconds idiv 86400, hours = (seconds mod 86400) idiv 3600,
minutes = (seconds mod 3600) idiv 60, seconds = seconds mod 60 (truncating division). -/
def Duration.fields (d : Duration) : DurFields :=
  let s := d.seconds
  let tq (a b : Rat) : Int := truncR (a / b)
  let tm (a b : Rat) : Rat := a - (tq a b : Rat) * b
  { year := Int.tdiv d.months 12
    month := Int.tmod d.months 12
    day := tq s 86400
    hour := tq (tm s 86400) 3600
    minute := tq (tm s 3600) 60
    second := tm s 60 }

/-- XSD 1.0 Appendix E "Adding durations to dateTimes", E.1 Algorithm, step by step (Months,
Years, Zone, Seconds, Minutes, Hours, Days and the day loop). "If a field in S is not specified,
it is treated in the calculation as if it were the minimum allowed value in that field, however,
after the calculation is concluded, the corresponding field in E is removed." The fuel of the
day loop is |E[day]| + 2 rounds (each round moves the day by at least 28). Leap seconds do not
arise (seconds are always below 60 in the value space). -/
def addDuration (S : DT7) (D : Duration) : DT7 :=
  let Df := D.fields
  let sYear := S.year.getD 1
  let sMonth := S.month.getD 1
  let sDay := S.day.getD 1
  let sHour := S.hour.getD 0
  let sMinute := S.minute.getD 0
  let sSecond := S.second.getD 0
  -- Months
  let temp := sMonth + Df.month
  let eMonth := modulo3 temp 1 13
  let carry := fQuotient3 temp 1 13
  -- Years
  let eYear := sYear + Df.year + carry
  -- Zone
  let eZone := S.tz
  -- Seconds
  let tempS : Rat := sSecond + Df.second
  let eSecond := modulo tempS 60
  let carry := fQuotient tempS 60
  -- Minutes
  let temp := sMinute + Df.minute + carry
  let eMinute := Int.fmod temp 60
  let carry := Int.fdiv temp 60
  -- Hours
  let temp := sHour + Df.hour + carry
  let eHour := Int.fmod temp 24
  let carry := Int.fdiv temp 24
  -- Days
  let tempDays :=
    if sDay > maximumDayInMonthFor eYear eMonth then maximumDayInMonthFor eYear eMonth
    else if sDay < 1 then 1 else sDay
  let eDay := tempDays + Df.day + carry
  let (eYear, eMonth, eDay) := appendixEDayLoop (eDay.natAbs + 2) eYear eMonth eDay
  { year := S.year.map fun _ => eYear
    month := S.month.map fun _ => eMonth
    day := S.day.map fun _ => eDay
    hour := S.hour.map fun _ => eHour
    minute := S.minute.map fun _ => eMinute
    second := S.second.map fun _ => eSecond
    tz := eZone }

/-- A date/time value from its components (helper for examples). -/
def mkDT (y mo d h mi : Int) (s : Rat) (tz : Option Int) : DT7 :=
  ⟨some y, some mo, some d, some h, some mi, some s, tz⟩

/-- XSD 1.0 Appendix E, the three examples: 2000-01-12T12:13:14Z + P1Y3M5DT7H10M3.3S =
2001-04-17T19:23:17.3Z; 2000-01 + -P3M = 1999-10; 2000-01-12 + PT33H = 2000-01-13. -/
theorem appendixE_examples :
    addDuration (mkDT 2000 1 12 12 13 14 (some 0)) ⟨15, 5 * 86400 + 7 * 3600 + 10 * 60 + 33/10⟩
      = mkDT 2001 4 17 19 23 (173/10) (some 0) ∧
    addDuration ⟨some 2000, some 1, none, none, none, none, none⟩ ⟨-3, 0⟩
      = ⟨some 1999, some 10, none, none, none, none, none⟩ ∧
    addDuration ⟨some 2000, some 1, some 12, none, none, none, none⟩ ⟨0, 33 * 3600⟩
      = ⟨some 2000, some 1, some 13, none, none, none, none⟩ := by
  decide +kernel

/-- XSD 1.0 §3.2.7.4 step A: "Normalize P and Q. That is, if there is a timezone present, but it
is not Z, convert it to Z using the addition operation defined in Adding durations to dateTimes
(§E)". The timezone t (minutes) is removed by adding −t minutes. -/
def normalizeToZ (P : DT7) : DT7 :=
  match P.tz with
  | none => P
  | some t => { addDuration { P with tz := some 0 } ⟨0, -(t * 60 : Int)⟩ with tz := some 0 }

/-- The result of the XSD 1.0 §3.2.7.4 algorithm: P < Q, P = Q, P > Q or P <> Q
(indeterminate). -/
inductive Order4 where
  | lt | eq | gt | incomparable
  deriving DecidableEq, Repr

/-- Compare two optional components (`none` = not specified). Step B.1: both unspecified →
continue (`none`), exactly one unspecified → P <> Q. -/
def cmpField {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] :
    Option α → Option α → Option Order4
  | none, none => none
  | some _, none => some .incomparable
  | none, some _ => some .incomparable
  | some a, some b => if a < b then some .lt else if b < a then some .gt else none

/-- XSD 1.0 §3.2.7.4 step B: field-by-field comparison "from the year field down to the second
field". -/
def fieldwiseCompare (P Q : DT7) : Order4 :=
  (cmpField P.year Q.year).getD <|
  (cmpField P.month Q.month).getD <|
  (cmpField P.day Q.day).getD <|
  (cmpField P.hour Q.hour).getD <|
  (cmpField P.minute Q.minute).getD <|
  (cmpField P.second Q.second).getD .eq

/-- XSD 1.0 §3.2.7.4 "Order relation on dateTime", steps A–D (with +14:00 = 840 minutes). -/
def xsdOrder (P Q : DT7) : Order4 :=
  let P := normalizeToZ P
  let Q := normalizeToZ Q
  match P.tz, Q.tz with
  | some _, none =>
    -- C. P < Q if P < (Q with time zone +14:00); P > Q if P > (Q with time zone -14:00)
    if fieldwiseCompare P (normalizeToZ { Q with tz := some 840 }) = .lt then .lt
    else if fieldwiseCompare P (normalizeToZ { Q with tz := some (-840) }) = .gt then .gt
    else .incomparable
  | none, some _ =>
    -- D. P < Q if (P with time zone -14:00) < Q; P > Q if (P with time zone +14:00) > Q
    if fieldwiseCompare (normalizeToZ { P with tz := some (-840) }) Q = .lt then .lt
    else if fieldwiseCompare (normalizeToZ { P with tz := some 840 }) Q = .gt then .gt
    else .incomparable
  | _, _ => fieldwiseCompare P Q

/-- XSD 1.0 §3.2.7.4 examples: determinate 2000-01-15T00:00:00 < 2000-02-15T00:00:00 and
2000-01-15T12:00:00 < 2000-01-16T12:00:00Z; indeterminate 2000-01-01T12:00:00 <>
1999-12-31T23:00:00Z, 2000-01-16T12:00:00 <> 2000-01-16T12:00:00Z, 2000-01-16T00:00:00 <>
2000-01-16T12:00:00Z; and "2000-03-04T23:00:00+03:00 normalizes to 2000-03-04T20:00:00Z". -/
theorem xsd_order_examples :
    xsdOrder (mkDT 2000 1 15 0 0 0 none) (mkDT 2000 2 15 0 0 0 none) = .lt ∧
    xsdOrder (mkDT 2000 1 15 12 0 0 none) (mkDT 2000 1 16 12 0 0 (some 0)) = .lt ∧
    xsdOrder (mkDT 2000 1 1 12 0 0 none) (mkDT 1999 12 31 23 0 0 (some 0)) = .incomparable ∧
    xsdOrder (mkDT 2000 1 16 12 0 0 none) (mkDT 2000 1 16 12 0 0 (some 0)) = .incomparable ∧
    xsdOrder (mkDT 2000 1 16 0 0 0 none) (mkDT 2000 1 16 12 0 0 (some 0)) = .incomparable ∧
    normalizeToZ (mkDT 2000 3 4 23 0 0 (some 180)) = mkDT 2000 3 4 20 0 0 (some 0) := by
  decide +kernel

/-! ## Atomic values and items -/

/-- The value part of an atomic value, by primitive family. -/
inductive Val where
  /-- xs:string, xs:untypedAtomic, xs:anyURI and the types derived from them. -/
  | str (s : Str)
  /-- xs:boolean. -/
  | bool (b : Bool)
  /-- xs:decimal, xs:integer and the types derived from them (exact). -/
  | num (q : Rat)
  /-- xs:float and xs:double. -/
  | fp (x : FVal)
  /-- xs:duration, xs:yearMonthDuration, xs:dayTimeDuration. -/
  | dur (d : Duration)
  /-- The eight date/time types and xs:dateTimeStamp. -/
  | dt (v : DT7)
  /-- xs:base64Binary and xs:hexBinary (a sequence of octets). -/
  | bin (octets : List Nat)
  /-- xs:QName and xs:NOTATION: prefix, namespace URI, local name. -/
  | qname (pfx : Option Str) (ns : Option Str) (localName : Str)
  deriving DecidableEq, Repr

/-- An atomic value: a value with its type annotation (XDM). -/
structure AV where
  type : XsType
  val : Val
  deriving DecidableEq, Repr

/-- An item of a sequence (XDM): an atomic value, a node, or a function item (maps and arrays are
function items). Nodes and functions are opaque identifiers here. -/
inductive Item where
  | atomic (a : AV)
  | node (id : Nat)
  | fn (id : Nat)
  deriving DecidableEq, Repr

/-- Constructors used throughout. -/
def AV.ofString (s : String) : AV := ⟨.string, .str s.toList⟩
/-- An xs:integer. -/
def AV.ofInt (i : Int) : AV := ⟨.integer, .num i⟩
/-- An xs:decimal. -/
def AV.ofDec (q : Rat) : AV := ⟨.decimal, .num q⟩
/-- An xs:double. -/
def AV.ofDouble (x : FVal) : AV := ⟨.double, .fp x⟩
/-- An xs:boolean. -/
def AV.ofBool (b : Bool) : AV := ⟨.boolean, .bool b⟩
/-- An xs:dayTimeDuration of `s` seconds. -/
def AV.ofDTD (s : Rat) : AV := ⟨.dayTimeDuration, .dur ⟨0, s⟩⟩
/-- An xs:yearMonthDuration of `m` months. -/
def AV.ofYMD (m : Int) : AV := ⟨.yearMonthDuration, .dur ⟨m, 0⟩⟩

end Owl2Verify.SemWeb.Full.XpathFunctions
