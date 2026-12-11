/-!
# OWL 2 Datatype Maps: core definitions (Syntax Section 4, introduction)

Complete Lean translation of Section 4 ("Datatype Maps") of "OWL 2 Web Ontology Language:
Structural Specification and Functional-Style Syntax (Second Edition)" and of the definitions
of "rdf:PlainLiteral: A Datatype for RDF Plain Literals (Second Edition)".

This file holds the notions of the introduction of Section 4: value space, lexical space,
facet space, lexical-to-value and facet-to-value mappings, datatype, datatype map, and the
conformance requirements on lexical forms ("MAY support all ... MUST support at least").
It also holds the parameters that the specification delegates to other documents (the real
numbers, the XML Schema regular-expression language, the IRI grammar, the XML Literal lexical
space, the IEEE 754 rounding of lexical forms) and small utilities (a derivative based matcher
for regular expressions over an arbitrary alphabet, used for the lexical grammars).
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

/-- Strings are finite sequences of characters (RDF:PLAINLITERAL Section 2: "A string is a finite
sequence of zero or more characters"). -/
abbrev Str := List Char

/-- IRIs of datatypes and facets are plain strings (IRI resolution is delegated to RFC 3987). -/
abbrev IRI := String

def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def owlNS : String := "http://www.w3.org/2002/07/owl#"
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsd (n : String) : IRI := xsdNS ++ n
def owl (n : String) : IRI := owlNS ++ n
def rdf (n : String) : IRI := rdfNS ++ n

/-! ## Characters -/

/-- RDF:PLAINLITERAL Section 2: "a Unicode code point ... that MUST match the Char production
from XML": `#x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`
(XML 1.0 fifth edition, production [2]). -/
def xmlCharRanges : List (Nat × Nat) :=
  [(0x9, 0x9), (0xA, 0xA), (0xD, 0xD), (0x20, 0xD7FF), (0xE000, 0xFFFD), (0x10000, 0x10FFFF)]

/-- The XML `Char` production. -/
def isXmlChar (c : Char) : Bool :=
  xmlCharRanges.any (fun r => decide (r.1 ≤ c.toNat ∧ c.toNat ≤ r.2))

/-- Number of code points in a list of ranges. -/
def rangesCard (rs : List (Nat × Nat)) : Nat := (rs.map (fun r => r.2 + 1 - r.1)).foldl (· + ·) 0

/-- RDF:PLAINLITERAL Section 2: "rdf:PlainLiteral provides a total of 1,112,033 different
characters." -/
theorem xmlChar_count : rangesCard xmlCharRanges = 1112033 := by decide

/-- All characters of a string are XML characters. -/
def Str.isXml (s : Str) : Prop := ∀ c ∈ s, isXmlChar c = true

/-! ## A derivative-based regular-expression matcher over an arbitrary alphabet

Used for the lexical grammars given as regular expressions or ABNF in the specifications. -/

inductive Re (α : Type) where
  | empty : Re α
  | eps : Re α
  | atom : (α → Bool) → Re α
  | alt : Re α → Re α → Re α
  | seq : Re α → Re α → Re α
  | star : Re α → Re α

namespace Re
variable {α : Type}

def nullable : Re α → Bool
  | empty => false
  | eps => true
  | atom _ => false
  | alt a b => nullable a || nullable b
  | seq a b => nullable a && nullable b
  | star _ => true

def deriv : Re α → α → Re α
  | empty, _ => empty
  | eps, _ => empty
  | atom p, c => if p c then eps else empty
  | alt a b, c => alt (deriv a c) (deriv b c)
  | seq a b, c => if nullable a then alt (seq (deriv a c) b) (deriv b c) else seq (deriv a c) b
  | star a, c => seq (deriv a c) (star a)

def accepts (r : Re α) (w : List α) : Bool := nullable (w.foldl deriv r)

def opt (r : Re α) : Re α := alt eps r
def plus (r : Re α) : Re α := seq r (star r)
def ch (p : α → Bool) : Re α := atom p
def lit [BEq α] (w : List α) : Re α := w.foldr (fun a r => seq (atom (· == a)) r) eps
/-- `r{lo,hi}` -/
def rep (r : Re α) (lo hi : Nat) : Re α :=
  let rec opts : Nat → Re α
    | 0 => eps
    | n + 1 => opt (seq r (opts n))
  (List.replicate lo r).foldr seq (opts (hi - lo))
def repN (r : Re α) (n : Nat) : Re α := rep r n n
def atLeast (r : Re α) (lo : Nat) : Re α := seq (repN r lo) (star r)
def seqs (rs : List (Re α)) : Re α := rs.foldr seq eps

end Re

def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAlnum (c : Char) : Bool := isAlpha c || c.isDigit

/-- Split a string at every occurrence of a separator character. -/
def splitOnChar (d : Char) (s : Str) : List Str :=
  s.foldr (fun c acc => if c == d then [] :: acc else
    match acc with
    | [] => [[c]]
    | a :: r => (c :: a) :: r) [[]]

/-- ASCII lower-casing of a string (used for language tags, which are ASCII). -/
def lowerStr (s : Str) : Str := s.map Char.toLower

/-! ## The real numbers, as a parameter

Section 4.1: "The value space of owl:real is the set of all real numbers." The real numbers are
not constructible in core Lean, so they are a parameter: a linearly ordered type with an order
preserving embedding of the rationals. `RealModel.Complete` states that the order is Dedekind
complete (which, with the rationals dense in it, characterises the reals); it is NOT required of
a `RealModel`, so that `Rat` itself can serve as a test instance. -/

structure RealModel where
  R : Type
  lt : R → R → Prop
  ofRat : Rat → R
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  lt_trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  ofRat_lt : ∀ p q, lt (ofRat p) (ofRat q) ↔ p < q

namespace RealModel
variable (M : RealModel)

def IsUpperBound (S : M.R → Prop) (b : M.R) : Prop := ∀ x, S x → ¬ M.lt b x

/-- Dedekind completeness: every nonempty set that is bounded above has a least upper bound. -/
def Complete : Prop :=
  ∀ S : M.R → Prop, (∃ x, S x) → (∃ b, M.IsUpperBound S b) →
    ∃ s, M.IsUpperBound S s ∧ ∀ b, M.IsUpperBound S b → ¬ M.lt b s

/-- The rationals are dense in the model. -/
def RationalsDense : Prop := ∀ x y, M.lt x y → ∃ q : Rat, M.lt x (M.ofRat q) ∧ M.lt (M.ofRat q) y

end RealModel

/-- `Rat` as a (non-complete) test instance of `RealModel`. -/
def ratModel : RealModel where
  R := Rat
  lt := fun a b => a < b
  ofRat := id
  lt_irrefl := fun _ => Rat.lt_irrefl
  lt_trans := fun a b c h1 h2 => by
    rw [Rat.lt_iff_le_and_not_ge] at *
    exact ⟨Rat.le_trans h1.1 h2.1, fun h => h1.2 (Rat.le_trans h2.1 h)⟩
  lt_trichotomy := fun a b => by
    by_cases h : a < b
    · exact Or.inl h
    · by_cases h' : b < a
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl (Rat.le_antisymm (Rat.not_lt.mp h') (Rat.not_lt.mp h)))
  ofRat_lt := fun _ _ => Iff.rfl

def ratOfInt (i : Int) : Rat := Rat.divInt i 1
def ratOfNat (n : Nat) : Rat := Rat.divInt (Int.ofNat n) 1

/-! ## Floating-point values (Section 4.2; value space as in XSD 1.1 Section 3.3.4/3.3.5) -/

/-- The value space of xsd:float / xsd:double: finite non-zero numbers, two zeros, two infinities
and NaN. The finite values are stored as rational numbers; validity is `FloatVal.valid`. -/
inductive FloatVal where
  | nan | pinf | ninf | pzero | nzero
  | fin (q : Rat)
  deriving DecidableEq

/-- The precision parameters of a floating-point format (XSD 1.1: float 24, -149, 104; double
53, -1074, 971). -/
structure FloatFormat where
  p : Nat
  emin : Int
  emax : Int

def float32Format : FloatFormat := ⟨24, -149, 104⟩
def float64Format : FloatFormat := ⟨53, -1074, 971⟩

def pow2 (e : Int) : Rat :=
  if 0 ≤ e then Rat.ofInt ((2 : Int) ^ e.toNat) else Rat.divInt 1 ((2 : Int) ^ (-e).toNat)

/-- "contains the non-zero numbers m x 2^e, where m is an integer whose absolute value is less
than 2^24, and e is an integer between -149 and 104, inclusive. In addition ... the special
values". -/
def FloatVal.valid (F : FloatFormat) : FloatVal → Prop
  | .fin q => q ≠ 0 ∧ ∃ m e : Int, q = Rat.ofInt m * pow2 e ∧
      -((2 : Int) ^ F.p) < m ∧ m < (2 : Int) ^ F.p ∧ F.emin ≤ e ∧ e ≤ F.emax
  | _ => True

/-- Extended rationals used to compare floating-point values. -/
inductive Ext where
  | bot | num (q : Rat) | top

def Ext.lt : Ext → Ext → Prop
  | .bot, .bot => False
  | .bot, _ => True
  | .num p, .num q => p < q
  | .num _, .top => True
  | _, _ => False

def FloatVal.ext : FloatVal → Option Ext
  | .nan => none
  | .pinf => some .top
  | .ninf => some .bot
  | .pzero => some (.num 0)
  | .nzero => some (.num 0)
  | .fin q => some (.num q)

/-- XSD 1.1 3.3.4.1: "Equality is identity, except that 0 = -0 (although they are not
identical) and NaN != NaN (although NaN is of course identical to itself)." -/
def FloatVal.eqv : FloatVal → FloatVal → Prop
  | .nan, _ => False
  | _, .nan => False
  | .pzero, .nzero => True
  | .nzero, .pzero => True
  | a, b => a = b

/-- "For the basic values, the order relation on float is the order relation for rational
numbers. INF is greater than all other non-NaN values; -INF is less than all other non-NaN
values. NaN is incomparable with any value ... 0 and -0 are greater than all the negative numbers
and less than all the positive numbers." -/
def FloatVal.lt (a b : FloatVal) : Prop :=
  match a.ext, b.ext with
  | some x, some y => Ext.lt x y
  | _, _ => False

/-! ## Time instants (Section 4.7; XSD 1.1 seven-property model, Appendix D.2.1) -/

/-- "The Seven-property Model": year, month, day, hour, minute, second and optional
timezoneOffset (in minutes). Validity is `DateTimeVal.valid`. -/
structure DateTimeVal where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Rat
  tz : Option Int
  deriving DecidableEq

/-- "Constraint: Day-of-month Values". -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else if m = 2 then
    (if (y % 400 = 0) ∨ (y % 4 = 0 ∧ y % 100 ≠ 0) then 29 else 28)
  else 31

def DateTimeVal.valid (d : DateTimeVal) : Prop :=
  1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month ∧
  d.hour ≤ 23 ∧ d.minute ≤ 59 ∧ 0 ≤ d.second ∧ d.second < 60 ∧
  (∀ t, d.tz = some t → -840 ≤ t ∧ t ≤ 840)

/-- XSD 1.1 E.3.4 `timeOnTimeline` (for a value with all of year ... second present):
`31536000*yr + 86400*(yr div 400 - yr div 100 + yr div 4) + 86400*(sum of the days of the
preceding months) + 86400*(day-1) + 3600*hour + 60*(minute - timezoneOffset) + second` with
`yr = year - 1`. The integral part is computed in `Int`; adding the (rational) second is done on
numerators over the denominator of the second, which is the same rational number. -/
def DateTimeVal.timeOnTimeline (d : DateTimeVal) : Rat :=
  let yr : Int := d.year - 1
  let mi : Int := Int.ofNat d.minute - (match d.tz with | some t => t | none => 0)
  let monthDays : Nat := ((List.range (d.month - 1)).map (fun m => daysInMonth (yr + 1) (m + 1))).foldl (· + ·) 0
  let whole : Int :=
    31536000 * yr + 86400 * (yr / 400 - yr / 100 + yr / 4) + 86400 * Int.ofNat monthDays
      + 86400 * (Int.ofNat d.day - 1) + 3600 * Int.ofNat d.hour + 60 * mi
  Rat.divInt (whole * Int.ofNat d.second.den + d.second.num) (Int.ofNat d.second.den)

def DateTimeVal.withTz (d : DateTimeVal) (t : Int) : DateTimeVal := { d with tz := some t }

/-- Section 4.7: "Then, T1 is not equal to T2" when exactly one has a time zone offset; otherwise
equality is equality of `timeOnTimeline` values. -/
def DateTimeVal.eqv (a b : DateTimeVal) : Prop :=
  match a.tz, b.tz with
  | some _, some _ => a.timeOnTimeline = b.timeOnTimeline
  | none, none => a.timeOnTimeline = b.timeOnTimeline
  | _, _ => False

/-- Section 4.7: "T1 is smaller than T2 if the timeOnTimeline value of T1 is smaller than the
timeOnTimeline value of T2low, where T2low is ... T2 but with the time zone offset equal to
+14:00" and "T1 is greater than T2 if ... T2high ... -14:00"; the symmetric cases are the
converse; two values both with or both without offsets are compared by `timeOnTimeline`. -/
def DateTimeVal.lt (a b : DateTimeVal) : Prop :=
  match a.tz, b.tz with
  | some _, some _ => a.timeOnTimeline < b.timeOnTimeline
  | none, none => a.timeOnTimeline < b.timeOnTimeline
  | some _, none => a.timeOnTimeline < (b.withTz 840).timeOnTimeline
  | none, some _ => (a.withTz (-840)).timeOnTimeline < b.timeOnTimeline

instance (a b : DateTimeVal) : Decidable (a.eqv b) := by unfold DateTimeVal.eqv; split <;> infer_instance
instance (a b : DateTimeVal) : Decidable (a.lt b) := by unfold DateTimeVal.lt; split <;> infer_instance
instance (x y : Ext) : Decidable (x.lt y) := by cases x <;> cases y <;> simp [Ext.lt] <;> infer_instance
instance (a b : FloatVal) : Decidable (a.lt b) := by
  unfold FloatVal.lt; split <;> infer_instance
instance (a b : FloatVal) : Decidable (a.eqv b) := by
  unfold FloatVal.eqv; split <;> infer_instance

/-! ## Data values -/

/-- The universe of data values of the OWL 2 datatype map. The constructors keep the value spaces
of the primitive datatypes apart, as XML Schema (and Section 4.2, 4.5, 4.6) require: "the value
spaces of xsd:double, xsd:float, and xsd:decimal are pairwise disjoint", hexBinary and
base64Binary are "isomorphic copies" of the octet sequences, anyURI an "isomorphic copy" of a
subset of the strings. Numbers of owl:real, owl:rational, xsd:decimal and the integer types all
live in `real`. -/
inductive DataValue (M : RealModel) where
  | real (x : M.R)
  | float (v : FloatVal)
  | double (v : FloatVal)
  | str (s : Str)
  | langStr (s : Str) (lang : Str)
  | bool (b : Bool)
  | hex (octets : List Nat)
  | b64 (octets : List Nat)
  | iri (s : Str)
  | dateTime (d : DateTimeVal)
  | xml (s : Str)

namespace DataValue
variable {M : RealModel}

/-- Equality of data values in the sense used for facets ("equality is used only in the
definition of facets", Section 4.2). Values of different primitive datatypes are never equal. -/
def eqv : DataValue M → DataValue M → Prop
  | real x, real y => x = y
  | float a, float b => a.eqv b
  | double a, double b => a.eqv b
  | dateTime a, dateTime b => a.eqv b
  | a, b => a = b ∧ (match a with | real _ | float _ | double _ | dateTime _ => False | _ => True)

/-- The order of data values (not total) used by the bounding facets. -/
def lt : DataValue M → DataValue M → Prop
  | real x, real y => M.lt x y
  | float a, float b => a.lt b
  | double a, double b => a.lt b
  | dateTime a, dateTime b => a.lt b
  | _, _ => False

end DataValue

/-! ## Facet pairs, datatypes, datatype maps (Section 4, introduction) -/

/-- A pair `(F, v)`: "F is an IRI called a constraining facet, and v is an arbitrary data value
called the constraining value". -/
abbrev FacetPair (M : RealModel) := IRI × DataValue M

/-- Section 4: "Each datatype is identified by an IRI and is defined by the following
components": value space, lexical space (with the lexical-to-value mapping), facet space (with
the facet-to-value mapping). `normativeFacets` lists "the normative constraining facets that OWL 2
implementations MUST support" (fixed per datatype by Section 4). `minLexical` is the set of
lexical forms an implementation MUST support (the "MAY support all lexical forms; however, it
MUST support at least ..." clauses). -/
structure Datatype (M : RealModel) where
  iri : IRI
  /-- "The value space is the set of values of the datatype." -/
  valueSpace : DataValue M → Prop
  /-- "The lexical space is a set of strings that can be used to refer to data values." -/
  lexicalSpace : Str → Prop
  /-- "Each member of the lexical space is called a lexical form, and it is mapped to a
  particular data value": the lexical-to-value mapping (`none` outside the lexical space). -/
  lexMap : Str → Option (DataValue M)
  /-- "The facet space is a set of pairs of the form ( F , v )". -/
  facetSpace : FacetPair M → Prop
  /-- "Each such pair is mapped to a subset of the value space of the datatype": the
  facet-to-value mapping, as the characteristic predicate of the subset. -/
  facetMap : FacetPair M → DataValue M → Prop
  normativeFacets : List IRI
  /-- Lexical forms an OWL 2 implementation MUST support. -/
  minLexical : Str → Prop

/-- The conditions the prose of Section 4 puts on the components of a datatype: lexical forms
are mapped to values of the value space; facet pairs are mapped to subsets of the value space;
the normative facets belong to the facet space. -/
structure Datatype.WellFormed {M : RealModel} (D : Datatype M) : Prop where
  lex_iff : ∀ s, D.lexicalSpace s ↔ (D.lexMap s).isSome = true
  lex_value : ∀ s v, D.lexMap s = some v → D.valueSpace v
  facet_subset : ∀ f v, D.facetSpace f → D.facetMap f v → D.valueSpace v
  facet_outside : ∀ f v, ¬ D.facetSpace f → ¬ D.facetMap f v
  minLexical_sub : ∀ s, D.minLexical s → D.lexicalSpace s

/-- "A set of datatypes supported by a reasoner is called a datatype map." Datatypes are
identified by their IRIs, so a datatype map has at most one datatype per IRI. -/
structure DatatypeMap (M : RealModel) where
  datatypes : List (Datatype M)
  wellFormed : ∀ D ∈ datatypes, D.WellFormed
  iris_distinct : ∀ D ∈ datatypes, ∀ E ∈ datatypes, D.iri = E.iri → D = E

namespace DatatypeMap
variable {M : RealModel}

def find (m : DatatypeMap M) (i : IRI) : Option (Datatype M) :=
  m.datatypes.find? (fun D => D.iri == i)

/-- The union of the value spaces of all datatypes of the map (the content of rdfs:Literal as
described in Section 5.2: "the union of the value spaces of all datatypes"). -/
def literalSpace (m : DatatypeMap M) (v : DataValue M) : Prop := ∃ D ∈ m.datatypes, D.valueSpace v

end DatatypeMap

/-- An implementation of a datatype supports a set of lexical forms: "An OWL 2 implementation MAY
support all lexical forms of these datatypes; however, it MUST support at least ..." -/
def Datatype.ConformantSupport {M : RealModel} (D : Datatype M) (supported : Str → Prop) : Prop :=
  (∀ s, D.minLexical s → supported s) ∧ (∀ s, supported s → D.lexicalSpace s)

/-- The set of all lexical forms is always a conformant choice (the "MAY" case). -/
theorem Datatype.conformant_full {M : RealModel} (D : Datatype M) (h : D.WellFormed) :
    D.ConformantSupport D.lexicalSpace :=
  ⟨fun s hs => h.minLexical_sub s hs, fun _ hs => hs⟩

/-- The set of minimal lexical forms is a conformant choice (the "MUST at least" case). -/
theorem Datatype.conformant_min {M : RealModel} (D : Datatype M) (h : D.WellFormed) :
    D.ConformantSupport D.minLexical :=
  ⟨fun _ hs => hs, fun s hs => h.minLexical_sub s hs⟩

/-! ## Bounding facets (shared by all ordered datatypes) -/

def minInclusive : IRI := xsd "minInclusive"
def maxInclusive : IRI := xsd "maxInclusive"
def minExclusive : IRI := xsd "minExclusive"
def maxExclusive : IRI := xsd "maxExclusive"
def lengthF : IRI := xsd "length"
def minLengthF : IRI := xsd "minLength"
def maxLengthF : IRI := xsd "maxLength"
def patternF : IRI := xsd "pattern"
def langRangeF : IRI := rdf "langRange"
/-- The XSD 1.1 constraining facets that Section 4 does not list as normative (XSD 1.1 Part 2,
4.3.5, 4.3.6, 4.3.11-4.3.14). `assertionF` uses the element name `assertion`, as RDF:PLAINLITERAL
Table 1 does ("xs:assertion"). -/
def enumerationF : IRI := xsd "enumeration"
def whiteSpaceF : IRI := xsd "whiteSpace"
def totalDigitsF : IRI := xsd "totalDigits"
def fractionDigitsF : IRI := xsd "fractionDigits"
def assertionF : IRI := xsd "assertion"
def explicitTimezoneF : IRI := xsd "explicitTimezone"

def boundingFacets : List IRI := [minInclusive, maxInclusive, minExclusive, maxExclusive]

/-- The subset of the value space picked by a bounding facet (Table 4): `x = v or x > v`,
`x = v or x < v`, `x > v`, `x < v`. -/
def boundSet {α : Type} (eqv lt : α → α → Prop) (F : IRI) (v x : α) : Prop :=
  (F = minInclusive ∧ (eqv x v ∨ lt v x)) ∨
  (F = maxInclusive ∧ (eqv x v ∨ lt x v)) ∨
  (F = minExclusive ∧ lt v x) ∨
  (F = maxExclusive ∧ lt x v)

/-! ## Lexical space of xsd:float / xsd:double (XSD 1.1 3.3.4.2) -/

def reSign : Re Char := Re.opt (Re.alt (Re.lit ['+']) (Re.lit ['-']))
def reDigits : Re Char := Re.plus (Re.ch Char.isDigit)

/-- XSD 1.1 3.3.4.2: the lexical space of float and double is given by
`(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)([Ee](\+|-)?[0-9]+)?|(\+|-)?INF|NaN`. -/
def floatRepRe : Re Char :=
  Re.alt
    (Re.seq reSign (Re.seq
      (Re.alt (Re.seq reDigits (Re.opt (Re.seq (Re.lit ['.']) (Re.star (Re.ch Char.isDigit)))))
              (Re.seq (Re.lit ['.']) reDigits))
      (Re.opt (Re.seq (Re.ch (fun c => c == 'E' || c == 'e')) (Re.seq reSign reDigits)))))
    (Re.alt (Re.seq reSign (Re.lit "INF".toList)) (Re.lit "NaN".toList))

def isFloatRep (s : Str) : Bool := floatRepRe.accepts s

/-- Value of a string of decimal digits. -/
def decDigitsVal (ds : Str) : Nat := ds.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

/-- The decimal number denoted by a float/double numeral (XSD 1.1 3.3.4.2 and E.1:
·noDecimalMap·, ·decimalPtMap·, ·scientificMap· applied to the part of the lexical form without
its sign): the sign (`true` for a leading '-') and the magnitude. `none` for the special literals
`INF`, `+INF`, `-INF`, `NaN` and for strings that are not numerals. This is the number that
·floatingPointRound· then rounds; it is transcribed, not a parameter. -/
def floatNumeral (s : Str) : Option (Bool × Rat) :=
  let sr : Bool × Str := match s with
    | '+' :: r => (false, r)
    | '-' :: r => (true, r)
    | r => (false, r)
  let r := sr.2
  let ip := r.takeWhile Char.isDigit
  let r1 := r.dropWhile Char.isDigit
  let fr : Option (Str × Str) := match r1 with
    | '.' :: f => some (f.takeWhile Char.isDigit, f.dropWhile Char.isDigit)
    | _ => some ([], r1)
  match fr with
  | none => none
  | some (fp, rest) =>
    if ip.isEmpty && fp.isEmpty then none
    else
      let n : Int := Int.ofNat (decDigitsVal (ip ++ fp))
      match rest with
      | [] => some (sr.1, Rat.divInt n ((10 : Int) ^ fp.length))
      | e :: ex =>
        if e == 'e' || e == 'E' then
          let er : Bool × Str := match ex with
            | '+' :: d => (false, d)
            | '-' :: d => (true, d)
            | d => (false, d)
          if er.2.isEmpty = false ∧ er.2.all Char.isDigit = true then
            let k := decDigitsVal er.2
            some (sr.1, if er.1 then Rat.divInt n ((10 : Int) ^ (fp.length + k))
                        else Rat.divInt (n * (10 : Int) ^ k) ((10 : Int) ^ fp.length))
          else none
        else none

/-! ## Parameters the specification delegates to other documents -/

/-- IEEE 754 rounding of lexical forms is outside the document ("Any lexical mapping that maps
the lexical space just described onto the value space, is a function, satisfies the requirements
of [IEEE 754-2008], and correctly handles the mapping of the literals 'INF', 'NaN', etc., ... is
conformant", XSD 1.1 3.3.4.2). The mapping is therefore a parameter, with the properties that the
text states: it is a function defined on the whole lexical space (`total`), values are in the
value space, special literals are mapped to special values, numerals denoting zero to the zero of
their sign, and exactly representable numerals to themselves. The numerical value of a numeral is
the transcribed `floatNumeral` (completion pass: it was an unconstrained field before, which made
`zeros` and `exact` vacuous). -/
structure FloatParams (F : FloatFormat) where
  lexMap : Str → Option FloatVal
  total : ∀ s, isFloatRep s = true → (lexMap s).isSome = true
  lexMap_valid : ∀ s v, lexMap s = some v → v.valid F
  inf : lexMap "INF".toList = some .pinf ∧ lexMap "+INF".toList = some .pinf ∧
        lexMap "-INF".toList = some .ninf
  nan : lexMap "NaN".toList = some .nan
  zeros : ∀ s neg, isFloatRep s = true → floatNumeral s = some (neg, 0) →
        lexMap s = some (if neg then .nzero else .pzero)
  exact : ∀ s neg r, isFloatRep s = true → floatNumeral s = some (neg, r) → r ≠ 0 →
        (FloatVal.fin (if neg then -r else r)).valid F →
        lexMap s = some (.fin (if neg then -r else r))

/-- All delegated parameters of the OWL 2 datatype map. -/
structure Params (M : RealModel) where
  float32 : FloatParams float32Format
  float64 : FloatParams float64Format
  /-- XSD regular expressions: `regexValid v` says that `v` is a legal pattern; `regexMatches v s`
  that `s` matches it. (Delegated to XSD 1.1 Appendix G.) -/
  regexValid : Str → Prop
  regexMatches : Str → Str → Prop
  /-- Lexical space of xsd:anyURI: "the value space of xsd:anyURI is the set of all IRIs"; lexical
  forms include relative IRIs (RFC 3987 grammar, delegated). -/
  anyURILexical : Str → Prop
  /-- Lexical space of rdf:XMLLiteral (RDF Concepts 5.1): well-balanced, self-contained XML
  content with the canonicalisation and namespace conditions (delegated). -/
  xmlLexical : Str → Prop
  /-- XSD 1.1 4.3.13 assertions facet: `assertionValid t` says that `t` is a legal XPath 2.0
  test expression; `assertionHolds t x` that `t` "evaluates to true" with `$value` bound to `x`
  "without raising any dynamic error or type error" (XPath 2.0 evaluation, delegated). -/
  assertionValid : Str → Prop
  assertionHolds : Str → DataValue M → Prop

end Owl2Verify.SemWeb.Full.OwlDatatypes
