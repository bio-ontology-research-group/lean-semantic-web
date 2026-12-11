import Owl2Verify.SemWeb.Full.XsdDatatypes.Duration
import Owl2Verify.SemWeb.Full.XsdDatatypes.FloatingPoint
import Owl2Verify.SemWeb.Full.XsdDatatypes.Binary
import Owl2Verify.SemWeb.Full.XsdDatatypes.Strings

/-!
# XSD 1.1 Part 2 — the universe of values (2.2, 2.4.1)

One type for the values of all 19 primitive datatypes (their value spaces made disjoint, 2.2.1
"values from different ·primitive· datatypes' ·value spaces· are made artificially distinct"),
lists of atomic values, and the single identity, equality and order relations of 2.2.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-- 3.2 the 19 built-in primitive datatypes ("string, boolean, decimal, float, double,
duration, dateTime, time, date, gYearMonth, gYear, gMonthDay, gDay, gMonth, hexBinary,
base64Binary, anyURI, QName, NOTATION"). -/
inductive Primitive where
  | string | boolean | decimal | float | double | duration
  | dt (k : DTKind)
  | hexBinary | base64Binary | anyURI | QName | NOTATION
  deriving DecidableEq, Repr

/-- All 19 primitives, in the order of 3.2. -/
def Primitive.all : List Primitive :=
  [.string, .boolean, .decimal, .float, .double, .duration, .dt .dateTime, .dt .time, .dt .date,
   .dt .gYearMonth, .dt .gYear, .dt .gMonthDay, .dt .gDay, .dt .gMonth, .hexBinary, .base64Binary,
   .anyURI, .QName, .NOTATION]

/-- An atomic value, tagged with the primitive whose value space it belongs to. `untyped`
stands for a value of anySimpleType / anyAtomicType (4.3.13 "the dynamic type of X is
xs:untypedAtomic"); modelling choice: it is the literal itself. -/
inductive AtomicValue where
  | string (s : Str)
  | boolean (b : Bool)
  | decimal (q : Rat)
  | float (f : FPValue)
  | double (f : FPValue)
  | duration (d : Duration)
  | dt (k : DTKind) (v : DT7)
  | hexBinary (o : Octets)
  | base64Binary (o : Octets)
  | anyURI (s : Str)
  | qname (q : QNameValue)
  | notation (q : QNameValue)
  | untyped (s : Str)
  deriving DecidableEq, Repr

/-- The primitive datatype whose value space contains the value. -/
def AtomicValue.primitive : AtomicValue → Option Primitive
  | .string _ => some .string | .boolean _ => some .boolean | .decimal _ => some .decimal
  | .float _ => some .float | .double _ => some .double | .duration _ => some .duration
  | .dt k _ => some (.dt k) | .hexBinary _ => some .hexBinary | .base64Binary _ => some .base64Binary
  | .anyURI _ => some .anyURI | .qname _ => some .QName | .notation _ => some .NOTATION
  | .untyped _ => none

/-- 2.2.3 the order: within one primitive, that primitive's order (equal / less / greater /
none); "values from different value spaces are ·incomparable·". Unordered primitives give
`.eq` for equal values and `none` otherwise. -/
def AtomicValue.compare : AtomicValue → AtomicValue → PartialOrdering
  | .decimal a, .decimal b => decimalCompare a b
  | .float a, .float b => FPValue.compare a b
  | .double a, .double b => FPValue.compare a b
  | .duration a, .duration b => durationCompare a b
  | .dt k a, .dt k' b => if k = k' then dtCompare a b else none
  | a, b => if a = b then some .eq else none

/-- 2.2.2 the one equality relation: "values from different primitive data spaces are made
artificially unequal"; float/double: −0 = +0 and NaN ≠ NaN; date/time: same moment. -/
def AtomicValue.equal (a b : AtomicValue) : Bool := a.compare b == some .eq

/-- 2.4.1 a simple value: an atomic value or a list of atomic values. -/
inductive SimpleValue where
  | atom (a : AtomicValue)
  | list (items : List AtomicValue)
  deriving DecidableEq, Repr

/-- 2.2.1 identity: "A and B are the same list if they are the same sequence of atomic values";
4.3.5 "no distinction is made between an atomic value V and a list of length one containing V".
Identity is structural equality, except that a one-item list is identical to its item. -/
def SimpleValue.identical : SimpleValue → SimpleValue → Bool
  | .atom a, .atom b => a == b
  | .list xs, .list ys => xs == ys
  | .list [x], .atom b => x == b
  | .atom a, .list [y] => a == y
  | _, _ => false

/-- 2.2.2 "Two lists A and B are equal if and only if they have the same length and their items
are pairwise equal. A list of length one containing a value V1 and an atomic value V2 are equal
if and only if V1 is equal to V2." -/
def SimpleValue.equal : SimpleValue → SimpleValue → Bool
  | .atom a, .atom b => a.equal b
  | .list xs, .list ys => listEqual AtomicValue.equal xs ys
  | .list [x], .atom b => x.equal b
  | .atom a, .list [y] => a.equal y
  | _, _ => false

/-! ## Validation -/

/-- 2.2.1 "there is a number two in the decimal datatype and a number two in the float datatype
... these two values are considered distinct"; "the two in the decimal datatype is not less than
the three in the float datatype; the two values are incomparable". -/
theorem cross_primitive_distinct :
    AtomicValue.equal (.decimal 2) (.float (.num 2)) = false ∧
    AtomicValue.compare (.decimal 2) (.float (.num 3)) = none ∧
    AtomicValue.compare (.decimal 2) (.decimal 3) = some .lt := by
  decide +kernel

/-- 2.2.2 "the float datatype has an equality which is not the identity ( −0 = +0 , but they are
not identical ...), and whose domain excludes one value, NaN, so that NaN ≠ NaN". -/
theorem float_equality_not_identity :
    AtomicValue.equal (.float .negativeZero) (.float .positiveZero) = true ∧
    (AtomicValue.float .negativeZero == AtomicValue.float .positiveZero) = false ∧
    AtomicValue.equal (.float .notANumber) (.float .notANumber) = false := by
  decide +kernel

/-- 2.2.2 "two values representing the same "moment in time" but with different remembered time
zone offsets are now equal but not identical". -/
theorem dateTime_equal_not_identical :
    (match lx .dateTime "2000-01-01T12:00:00Z", lx .dateTime "2000-01-01T13:00:00+01:00" with
     | some a, some b => AtomicValue.equal (.dt .dateTime a) (.dt .dateTime b) && a != b
     | _, _ => false) = true := by
  decide +kernel

/-- 2.2.1 "the ·literals· '+2', treated as a decimal, '+2', treated as an integer, and '+2',
treated as a byte, all denote the same value": all three use the decimal lexical mapping. -/
theorem plus_two_same_value : decimalLexicalMap "+2".toList = some 2 := by decide +kernel

/-- 2.2.1 "there is only one empty list"; 2.2.2 lists and one-item lists. -/
theorem list_identity_equality :
    SimpleValue.identical (.list []) (.list []) = true ∧
    SimpleValue.equal (.list [.decimal 1]) (.atom (.decimal 1)) = true ∧
    SimpleValue.equal (.list [.float .positiveZero, .decimal 1]) (.list [.float .negativeZero, .decimal 1]) = true ∧
    SimpleValue.equal (.list [.decimal 1]) (.list [.decimal 1, .decimal 1]) = false ∧
    SimpleValue.identical (.list [.decimal 1]) (.atom (.decimal 1)) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
