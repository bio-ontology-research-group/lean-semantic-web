/-!
  Owl2Verify.SemWeb.Full.Swrl.Numeric
  Complete Lean translation (completion pass), part 0a, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Exact rational arithmetic and the numeric functions of XQuery 1.0 and XPath 2.0
  Functions and Operators that Section 8.2 cites (`op:numeric-*`, `fn:abs`,
  `fn:ceiling`, `fn:floor`, `fn:round`, `fn:round-half-to-even`), transcribed
  from the working draft of 23 July 2004 (the draft saved with the sources).
  Exact for `xsd:integer` and `xsd:decimal`; `xsd:float` and `xsd:double`
  (IEEE 754 rounding, NaN, infinities) are NOT modelled here: they are the real
  numeric-precision parameter (see `External.rel` in `Builtins.lean`).
  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-- xsd namespace (Section 2). -/
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"

/-- The namespace in which XQuery 1.0 / XPath 2.0 F&O (July 2004 draft, 10.2)
  declare `xdt:yearMonthDuration` and `xdt:dayTimeDuration`. -/
def xdtNS : String := "http://www.w3.org/2004/07/xpath-datatypes#"

/-- Natural number from a non-empty digit string (`String.toNat?` does not
  reduce in the kernel, so a direct parser is used). -/
def parseNat? (l : List Char) : Option Nat :=
  if l.isEmpty then none else
  l.foldlM (fun acc c => if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- Integer from a lexical form `[+-]?[0-9]+` (no whitespace handling). -/
def parseInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: r => (parseNat? r).map (fun n => -(n : Int))
  | '+' :: r => (parseNat? r).map (fun n => (n : Int))
  | l => (parseNat? l).map (fun n => (n : Int))

/-- Value of a (possibly empty) digit list. -/
def natOfDigits (l : List Char) : Nat :=
  l.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0

/-- Split a character list into its leading digits and the rest. -/
def digitsSplit (l : List Char) : List Char × List Char :=
  (l.takeWhile Char.isDigit, l.dropWhile Char.isDigit)

/-! ## Exact rationals -/

/-- Modelling note: an exact rational `num / den` (`den` is always positive in
  what the functions below build; the representation is not normalised, all
  comparisons go by cross-multiplication).  It carries the value spaces of
  `xsd:integer` and `xsd:decimal` exactly. -/
structure Q where
  num : Int
  den : Nat
  deriving Repr

namespace Q
def ofInt (n : Int) : Q := ⟨n, 1⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1⟩
def zero : Q := ofInt 0
def one : Q := ofInt 1
def half : Q := ⟨1, 2⟩
def add (a b : Q) : Q := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def neg (a : Q) : Q := ⟨-a.num, a.den⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
/-- Reciprocal; `none` for zero. -/
def inv? (a : Q) : Option Q :=
  if a.num == 0 then none
  else if 0 < a.num then some ⟨(a.den : Int), a.num.toNat⟩
  else some ⟨-(a.den : Int), a.num.natAbs⟩
/-- Quotient; `none` when the divisor is zero. -/
def div? (a b : Q) : Option Q := (inv? b).map (mul a)
/-- Equality of values. -/
def eq (a b : Q) : Bool := a.num * (b.den : Int) == b.num * (a.den : Int)
/-- Strict order. -/
def lt (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
def le (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def isZero (a : Q) : Bool := a.num == 0
/-- Largest integer `≤ a`. -/
def floor (a : Q) : Int := Int.fdiv a.num (a.den : Int)
/-- Smallest integer `≥ a`. -/
def ceil (a : Q) : Int := - floor (neg a)
/-- Truncation toward zero. -/
def trunc (a : Q) : Int := Int.tdiv a.num (a.den : Int)
/-- Has `a` no fractional part? -/
def isInt (a : Q) : Bool := eq a (ofInt (floor a))
def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den⟩
def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul (pow a n) a
end Q

/-! ## Functions of XQuery F&O (working draft 23 July 2004), Section 6 -/

/-- `fn:round` (6.4.4): "the number with no fractional part that is closest to
  the argument. If there are two such numbers, then the one that is closest to
  positive infinity is returned. More formally, fn:round(x) produces the same
  result as fn:floor(x+0.5)." -/
def fnRound (a : Q) : Int := Q.floor (Q.add a Q.half)

/-- Round half to even to an integer: "If two such values are equally near ...
  returns the one whose least significant digit is even." -/
def halfEvenInt (a : Q) : Int :=
  let f := Q.floor a
  let r := Q.sub a (Q.ofInt f)
  if Q.lt r Q.half then f
  else if Q.lt Q.half r then f + 1
  else if f % 2 == 0 then f else f + 1

/-- `fn:round-half-to-even($arg, $precision)` (6.4.5): "the nearest (that is,
  numerically closest) numeric to $arg that is a multiple of ten to the power
  of minus $precision. If two such values are equally near ..., returns the one
  whose least significant digit is even." -/
def fnRoundHalfToEven (a : Q) (p : Int) : Q :=
  if 0 ≤ p then
    let m := 10 ^ p.toNat
    ⟨halfEvenInt (Q.mul a (Q.ofNat m)), m⟩
  else
    let m := 10 ^ (-p).toNat
    Q.ofInt (halfEvenInt ⟨a.num, a.den * m⟩ * (m : Int))

/-- `op:numeric-integer-divide` (6.2.5): "returns the integer obtained by
  truncating the fractional part of the result"; an error (here: no value) for
  a zero divisor. -/
def numIdiv (a b : Q) : Option Int := (Q.div? a b).map Q.trunc

/-- `op:numeric-mod` (6.2.6): "(a idiv b)*b+(a mod b) is equal to a and the
  magnitude of the result is always less than the magnitude of b"; an error
  (here: no value) for a zero divisor. -/
def numMod (a b : Q) : Option Q := (numIdiv a b).map (fun k => Q.sub a (Q.mul (Q.ofInt k) b))

/-- `a` raised to the integer power `e`; `none` for `0` to a negative power. -/
def powInt (a : Q) (e : Int) : Option Q :=
  if 0 ≤ e then some (Q.pow a e.toNat) else Q.inv? (Q.pow a (-e).toNat)

/-! ## Lexical forms of the numeric datatypes -/

/-- The lexical form of `xsd:decimal`: `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)`
  (XML Schema Part 2, 3.2.3.1). -/
def parseDecimal? (s : String) : Option Q :=
  let (neg, l) : Bool × List Char :=
    match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | l => (false, l)
  let (ip, r) := digitsSplit l
  let finish (ds : List Char) (scale : Nat) : Q :=
    let n : Int := (natOfDigits ds : Nat)
    ⟨if neg then -n else n, 10 ^ scale⟩
  match r with
  | [] => if ip.isEmpty then none else some (finish ip 0)
  | '.' :: r' =>
      let (fp, r'') := digitsSplit r'
      if !r''.isEmpty then none
      else if ip.isEmpty && fp.isEmpty then none
      else some (finish (ip ++ fp) fp.length)
  | _ => none

/-- Datatype IRIs in the namespaces of XML Schema and of the F&O working draft,
  by the kind of value space the built-ins of Section 8 treat them with. -/
inductive ExtKind where
  | decimal | integer | float | dateTime | date | time
  | gYearMonth | gYear | gMonthDay | gMonth | gDay
  | duration | yearMonthDuration | dayTimeDuration | anyURI | stringLike
  | unknown
  deriving DecidableEq, Repr

/-- Local name of a datatype IRI in the xsd or xdt namespace. -/
def localName? (dt : String) : Option String :=
  if xsdNS.toList.isPrefixOf dt.toList then some (String.ofList (dt.toList.drop xsdNS.length))
  else if xdtNS.toList.isPrefixOf dt.toList then some (String.ofList (dt.toList.drop xdtNS.length))
  else none

/-- The kind of a datatype IRI.  `float` stands for `xsd:float` and
  `xsd:double`; `unknown` for every other datatype (user-defined, or
  recognised only by the datatype map of the interpretation). -/
def extKind (dt : String) : ExtKind :=
  match localName? dt with
  | none => .unknown
  | some n =>
    if n == "decimal" then .decimal
    else if ["integer", "int", "long", "short", "byte", "nonNegativeInteger",
        "nonPositiveInteger", "positiveInteger", "negativeInteger", "unsignedInt",
        "unsignedLong", "unsignedShort", "unsignedByte"].contains n then .integer
    else if n == "float" || n == "double" then .float
    else if n == "dateTime" then .dateTime
    else if n == "date" then .date
    else if n == "time" then .time
    else if n == "gYearMonth" then .gYearMonth
    else if n == "gYear" then .gYear
    else if n == "gMonthDay" then .gMonthDay
    else if n == "gMonth" then .gMonth
    else if n == "gDay" then .gDay
    else if n == "duration" then .duration
    else if n == "yearMonthDuration" then .yearMonthDuration
    else if n == "dayTimeDuration" then .dayTimeDuration
    else if n == "anyURI" then .anyURI
    else if ["normalizedString", "token", "language", "NMTOKEN", "Name", "NCName",
        "ID", "IDREF", "ENTITY"].contains n then .stringLike
    else .unknown

/-! ## Checks -/

private def q (n : Int) (d : Nat) : Q := ⟨n, d⟩

/-- F&O 6.4.4.1: `fn:round(2.5)` is 3, `fn:round(2.4999)` is 2,
  `fn:round(-2.5)` is -2. -/
example : fnRound (q 5 2) = 3 ∧ fnRound (q 24999 10000) = 2 ∧ fnRound (q (-5) 2) = -2 := by
  decide
/-- F&O 6.4.2.1 / 6.4.3.1: ceiling and floor of 10.5 and -10.5. -/
example : Q.ceil (q 21 2) = 11 ∧ Q.ceil (q (-21) 2) = -10 ∧ Q.floor (q 21 2) = 10 ∧
    Q.floor (q (-21) 2) = -11 := by decide
/-- F&O 6.4.5.1: `fn:round-half-to-even(0.5)` is 0, `(1.5)` is 2, `(2.5)` is 2,
  `(35612.25, -2)` is 35600. -/
example : Q.eq (fnRoundHalfToEven (q 1 2) 0) (Q.ofInt 0) = true ∧
    Q.eq (fnRoundHalfToEven (q 3 2) 0) (Q.ofInt 2) = true ∧
    Q.eq (fnRoundHalfToEven (q 5 2) 0) (Q.ofInt 2) = true ∧
    Q.eq (fnRoundHalfToEven (q 3561225 100) (-2)) (Q.ofInt 35600) = true := by decide
/-- F&O 6.2.5.1: integer divide examples `(10,3)=3`, `(3,-2)=-1`, `(-3,2)=-1`,
  `(-3,-2)=1`, `(-3.5,3)=-1`, `(3.0,4)=0`. -/
example : numIdiv (Q.ofInt 10) (Q.ofInt 3) = some 3 ∧ numIdiv (Q.ofInt 3) (Q.ofInt (-2)) = some (-1) ∧
    numIdiv (Q.ofInt (-3)) (Q.ofInt 2) = some (-1) ∧ numIdiv (Q.ofInt (-3)) (Q.ofInt (-2)) = some 1 ∧
    numIdiv (q (-35) 10) (Q.ofInt 3) = some (-1) ∧ numIdiv (q 30 10) (Q.ofInt 4) = some 0 := by
  decide
/-- F&O 6.2.6.1: `op:numeric-mod(10,3)=1`, `(6,-2)=0`, `(4.5,1.2)=0.9`. -/
example : (numMod (Q.ofInt 10) (Q.ofInt 3)).map (Q.eq · (Q.ofInt 1)) = some true ∧
    (numMod (Q.ofInt 6) (Q.ofInt (-2))).map (Q.eq · (Q.ofInt 0)) = some true ∧
    (numMod (q 45 10) (q 12 10)).map (Q.eq · (q 9 10)) = some true := by decide
/-- Decimal lexical forms. -/
example : (parseDecimal? "-12.50").map (Q.eq · (q (-25) 2)) = some true := by decide
example : (parseDecimal? ".5").map (Q.eq · (q 1 2)) = some true := by decide
example : (parseDecimal? "5.").map (Q.eq · (Q.ofInt 5)) = some true := by decide
example : (parseDecimal? ".").isNone = true := by decide
example : (parseDecimal? "1e3").isNone = true := by decide

end Owl2Verify.SemWeb.Full.Swrl
