import Owl2Verify.SemWeb.Full.OwlDatatypes.Core

/-!
# OWL 2 Datatype Maps: Sections 4.1 and 4.2

4.1 Real Numbers, Decimal Numbers, and Integers (owl:real, owl:rational, xsd:decimal, xsd:integer
and its eleven derived integer types) and 4.2 Floating-Point Numbers (xsd:float, xsd:double).
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

/-! ## Lexical forms of numerals -/

def stripSign : Str → Bool × Str
  | '+' :: r => (false, r)
  | '-' :: r => (true, r)
  | s => (false, s)

def allDigits (ds : Str) : Bool := ds.all Char.isDigit
def digitsToNat (ds : Str) : Nat := ds.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

/-- Lexical space of xsd:integer (XSD 3.4.13.1): "a finite-length sequence of one or more decimal
digits (#x30-#x39) with an optional leading sign." Value: the integer. -/
def integerLex (s : Str) : Option Int :=
  let p := stripSign s
  if p.2.isEmpty = false ∧ allDigits p.2 = true then
    some (if p.1 then -(Int.ofNat (digitsToNat p.2)) else Int.ofNat (digitsToNat p.2))
  else none

/-- Value of the decimal numeral `a.b` with sign. -/
def decimalValue (neg : Bool) (a b : Str) : Rat :=
  Rat.divInt ((if neg then -1 else 1) * Int.ofNat (digitsToNat (a ++ b))) ((10 : Int) ^ b.length)

/-- Sign, integer part and fractional part of a decimal numeral. -/
def decimalParts (s : Str) : Option (Bool × Str × Str) :=
  let p := stripSign s
  match splitOnChar '.' p.2 with
  | [a] => if a.isEmpty = false ∧ allDigits a = true then some (p.1, a, []) else none
  | [a, b] =>
      if allDigits a = true ∧ allDigits b = true ∧ (a.isEmpty = false ∨ b.isEmpty = false)
      then some (p.1, a, b) else none
  | _ => none

/-- Lexical space of xsd:decimal (XSD 3.3.3.1): an optional sign and either digits with an optional
period and further digits, or a period and digits; leading and trailing zeroes optional. -/
def decimalLex (s : Str) : Option Rat :=
  (decimalParts s).map (fun t => decimalValue t.1 t.2.1 t.2.2)

/-- Section 4.1: the owl:rational grammar `numerator '/' denominator`, "numerator is an integer
with the syntax as specified for the xsd:integer datatype, and denominator is a positive, nonzero
integer with the syntax as specified for the xsd:integer datatype, not containing the plus sign".
Returns numerator and denominator. -/
def rationalParts (s : Str) : Option (Int × Nat) :=
  match splitOnChar '/' s with
  | [n, d] =>
      match integerLex n with
      | some i => if d.isEmpty = false ∧ allDigits d = true ∧ digitsToNat d ≠ 0
                  then some (i, digitsToNat d) else none
      | none => none
  | _ => none

/-- "Each such lexical form of owl:rational is mapped to the rational number obtained by dividing
the value of numerator by the value of denominator." -/
def rationalLex (s : Str) : Option Rat :=
  (rationalParts s).map (fun p => Rat.divInt p.1 (Int.ofNat p.2))

/-! ## Value spaces -/

/-- Numbers are `real` values; this is the set of data values denoting rationals satisfying `P`. -/
def ratVals (M : RealModel) (P : Rat → Prop) (v : DataValue M) : Prop :=
  ∃ q, P q ∧ v = DataValue.real (M.ofRat q)

/-- "The value space of owl:real is the set of all real numbers." -/
def realValueSpace (M : RealModel) (v : DataValue M) : Prop := ∃ x, v = DataValue.real x

/-- "The value space of owl:rational is the set of all rational numbers. It is a subset of the
value space of owl:real". -/
def rationalValueSpace (M : RealModel) : DataValue M → Prop := ratVals M (fun _ => True)

/-- XSD 3.3.3: "the set of numbers that can be obtained by dividing an integer by a non-negative
power of ten, i.e., expressible as i / 10^n where i and n are integers and n >= 0". -/
def IsDecimalRat (q : Rat) : Prop := ∃ (i : Int) (n : Nat), q = Rat.divInt i ((10 : Int) ^ n)

def decimalValueSpace (M : RealModel) : DataValue M → Prop := ratVals M IsDecimalRat

/-- The thirteen integer datatypes of Section 4.1 (bounds as in XSD 1.1 Appendix, schema for
datatypes: e.g. `long.minInclusive = -9223372036854775808`). -/
structure IntType where
  name : String
  lo : Option Int
  hi : Option Int

def IntType.contains (t : IntType) (i : Int) : Bool :=
  (match t.lo with | some l => decide (l ≤ i) | none => true) &&
  (match t.hi with | some h => decide (i ≤ h) | none => true)

def tInteger : IntType := ⟨"integer", none, none⟩
def tNonNegativeInteger : IntType := ⟨"nonNegativeInteger", some 0, none⟩
def tNonPositiveInteger : IntType := ⟨"nonPositiveInteger", none, some 0⟩
def tPositiveInteger : IntType := ⟨"positiveInteger", some 1, none⟩
def tNegativeInteger : IntType := ⟨"negativeInteger", none, some (-1)⟩
def tLong : IntType := ⟨"long", some (-9223372036854775808), some 9223372036854775807⟩
def tInt : IntType := ⟨"int", some (-2147483648), some 2147483647⟩
def tShort : IntType := ⟨"short", some (-32768), some 32767⟩
def tByte : IntType := ⟨"byte", some (-128), some 127⟩
def tUnsignedLong : IntType := ⟨"unsignedLong", some 0, some 18446744073709551615⟩
def tUnsignedInt : IntType := ⟨"unsignedInt", some 0, some 4294967295⟩
def tUnsignedShort : IntType := ⟨"unsignedShort", some 0, some 65535⟩
def tUnsignedByte : IntType := ⟨"unsignedByte", some 0, some 255⟩

/-- The integer datatypes listed in Section 4.1, in the order of the list there. -/
def intTypes : List IntType :=
  [tInteger, tNonNegativeInteger, tNonPositiveInteger, tPositiveInteger, tNegativeInteger,
   tLong, tInt, tShort, tByte, tUnsignedLong, tUnsignedInt, tUnsignedShort, tUnsignedByte]

def intValueSpace (M : RealModel) (t : IntType) : DataValue M → Prop :=
  ratVals M (fun q => ∃ i, t.contains i = true ∧ q = ratOfInt i)

/-! ## Numeric datatypes with the four bounding facets

"For each datatype ... that is identified by an IRI with the xsd: prefix, the definitions of the
value space, the lexical space, and the facet space are provided by XML Schema; furthermore, the
normative constraining facets ... are xsd:minInclusive, xsd:maxInclusive, xsd:minExclusive, and
xsd:maxExclusive." The facet space modelled is the one of the four normative bounding facets
(XSD's other facets, such as totalDigits, are not normative in OWL 2 and are omitted). -/

def numericDatatype (M : RealModel) (i : IRI) (vs boundVS : DataValue M → Prop)
    (lexMap : Str → Option (DataValue M)) (minLex : Str → Prop) : Datatype M where
  iri := i
  valueSpace := vs
  lexicalSpace := fun s => (lexMap s).isSome = true
  lexMap := lexMap
  facetSpace := fun p => p.1 ∈ boundingFacets ∧ boundVS p.2
  facetMap := fun p x => (p.1 ∈ boundingFacets ∧ boundVS p.2) ∧ vs x ∧
    boundSet DataValue.eqv DataValue.lt p.1 p.2 x
  normativeFacets := boundingFacets
  minLexical := minLex

theorem numericDatatype_wf (M : RealModel) (i : IRI) (vs boundVS : DataValue M → Prop)
    (lexMap : Str → Option (DataValue M)) (minLex : Str → Prop)
    (h1 : ∀ s v, lexMap s = some v → vs v) (h2 : ∀ s, minLex s → (lexMap s).isSome = true) :
    (numericDatatype M i vs boundVS lexMap minLex).WellFormed where
  lex_iff := fun _ => Iff.rfl
  lex_value := h1
  facet_subset := fun _ _ _ h => h.2.1
  facet_outside := fun _ _ h h' => h h'.1
  minLexical_sub := h2

/-- The real-valued datatype value of a rational. -/
def ratValue (M : RealModel) (q : Rat) : DataValue M := DataValue.real (M.ofRat q)

/-- owl:real (Section 4.1): value space all reals; "The owl:real datatype does not directly
provide any lexical forms." Facet space Table 4 with DT = owl:real. -/
def owlReal (M : RealModel) : Datatype M :=
  numericDatatype M (owl "real") (realValueSpace M) (realValueSpace M) (fun _ => none) (fun _ => False)

/-- "the set of all rational numbers"; lexical forms by the grammar `numerator '/' denominator`;
facet space Table 4 with DT = owl:rational and constraining values "from the value space of
owl:real". "An OWL 2 implementation MAY support all such lexical forms; however, it MUST support at
least the lexical forms where the numerator and the denominator are in the value space of
xsd:long." -/
def owlRational (M : RealModel) : Datatype M :=
  numericDatatype M (owl "rational") (rationalValueSpace M) (realValueSpace M)
    (fun s => (rationalLex s).map (ratValue M))
    (fun s => ∃ n d, rationalParts s = some (n, d) ∧ tLong.contains n = true ∧ tLong.contains (Int.ofNat d) = true)

/-- XSD 5.4 minimum for decimals: "decimal values whose absolute value can be expressed as i /
10^k, where i and k are nonnegative integers such that i < 10^16 and k <= 16". -/
def MinDecimal (q : Rat) : Prop :=
  ∃ (i : Nat) (k : Nat), i < 10 ^ 16 ∧ k ≤ 16 ∧
    (q = Rat.divInt (Int.ofNat i) ((10 : Int) ^ k) ∨ q = -(Rat.divInt (Int.ofNat i) ((10 : Int) ^ k)))

/-- xsd:decimal. -/
def xsdDecimal (M : RealModel) : Datatype M :=
  numericDatatype M (xsd "decimal") (decimalValueSpace M) (decimalValueSpace M)
    (fun s => (decimalLex s).map (ratValue M))
    (fun s => ∃ q, decimalLex s = some q ∧ MinDecimal q)

/-- The lexical-to-value mapping of an integer datatype. -/
def intLexMap (M : RealModel) (t : IntType) (s : Str) : Option (DataValue M) :=
  match integerLex s with
  | some i => if t.contains i then some (ratValue M (ratOfInt i)) else none
  | none => none

/-- An integer datatype; minimum lexical support from XSD 5.4 (numbers below 10^16). -/
def intDatatype (M : RealModel) (t : IntType) : Datatype M :=
  numericDatatype M (xsd t.name) (intValueSpace M t) (intValueSpace M t) (intLexMap M t)
    (fun s => ∃ i : Int, integerLex s = some i ∧ t.contains i = true ∧ -(10 ^ 16 : Int) < i ∧ i < 10 ^ 16)

section
variable (M : RealModel)

theorem owlReal_wf : (owlReal M).WellFormed :=
  numericDatatype_wf M _ _ _ _ _ (fun _ _ h => by simp at h) (fun _ h => h.elim)

theorem owlRational_wf : (owlRational M).WellFormed := by
  apply numericDatatype_wf
  · intro s v h
    cases e : rationalLex s with
    | none => simp [e] at h
    | some q => simp [e] at h; exact ⟨q, trivial, h.symm⟩
  · intro s ⟨n, d, h, _⟩
    simp [rationalLex, h]

theorem xsdDecimal_wf : (xsdDecimal M).WellFormed := by
  apply numericDatatype_wf
  · intro s v h
    cases e : decimalLex s with
    | none => simp [e] at h
    | some q =>
      simp [e] at h
      refine ⟨q, ?_, h.symm⟩
      unfold decimalLex at e
      cases e' : decimalParts s with
      | none => simp [e'] at e
      | some t => simp [e'] at e; subst e; exact ⟨_, _, rfl⟩
  · intro s ⟨q, h, _⟩
    simp [h]

theorem intDatatype_wf (t : IntType) : (intDatatype M t).WellFormed := by
  apply numericDatatype_wf
  · intro s v h
    unfold intLexMap at h
    cases e : integerLex s with
    | none => simp [e] at h
    | some i =>
      simp [e] at h
      obtain ⟨hc, rfl⟩ := h
      exact ⟨ratOfInt i, ⟨i, hc, rfl⟩, rfl⟩
  · intro s ⟨i, h, hc, _⟩
    simp [intLexMap, h, hc]

end

/-! ## Section 4.2: floating-point numbers -/

/- `reSign`, `reDigits`, `floatRepRe`, `isFloatRep` (the lexical space of float and double) are in
`Core`, where `FloatParams` needs them. -/

/-- xsd:float / xsd:double. The value space is `FloatVal.valid`; "Although floating-point values
are numbers, they are not contained in the value space of owl:real": float and double values are
the separate constructors `float` / `double` of `DataValue`. The lexical-to-value mapping is the
delegated parameter `FloatParams`; the facet space is the four bounding facets, with
`FloatVal.eqv` / `FloatVal.lt` for "x = v or x > v" etc. -/
def floatDatatype (M : RealModel) (i : IRI) (F : FloatFormat) (mk : FloatVal → DataValue M)
    (P : FloatParams F) : Datatype M :=
  numericDatatype M i (fun v => ∃ x, v = mk x ∧ x.valid F) (fun v => ∃ x, v = mk x ∧ x.valid F)
    (fun s => if isFloatRep s then (P.lexMap s).map mk else none) (fun _ => False)

def xsdFloat (M : RealModel) (P : Params M) : Datatype M :=
  floatDatatype M (xsd "float") float32Format DataValue.float P.float32
def xsdDouble (M : RealModel) (P : Params M) : Datatype M :=
  floatDatatype M (xsd "double") float64Format DataValue.double P.float64

theorem floatDatatype_wf (M : RealModel) (i : IRI) (F : FloatFormat) (mk : FloatVal → DataValue M)
    (P : FloatParams F) : (floatDatatype M i F mk P).WellFormed := by
  apply numericDatatype_wf
  · intro s v h
    by_cases hr : isFloatRep s = true
    · simp [hr] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨x, rfl, P.lexMap_valid s x hx⟩
    · simp [hr] at h
  · intro s h; exact h.elim

/-! ## Validation: Sections 4.1 and 4.2 -/

example : integerLex "17".toList = some 17 := by decide
example : integerLex "+1".toList = integerLex "1".toList := by decide
example : integerLex "-0012".toList = some (-12) := by decide
example : integerLex "".toList = none := by decide
example : integerLex "+".toList = none := by decide
example : integerLex "1.0".toList = none := by decide
example : decimalLex "1.50".toList = decimalLex "1.5".toList := by decide
example : decimalLex "3.".toList = some 3 := by decide
example : decimalLex ".5".toList = decimalLex "0.5".toList := by decide
example : decimalLex ".".toList = none := by decide
example : decimalLex "1e3".toList = none := by decide
example : decimalLex "-.25".toList = some (Rat.divInt (-1) 4) := by decide
/-- owl:rational lexical forms: `1/2` and `2/4` denote the same value. -/
example : rationalLex "1/2".toList = rationalLex "2/4".toList := by decide
example : rationalLex "-3/6".toList = some (Rat.divInt (-1) 2) := by decide
example : rationalLex "1/0".toList = none := by decide
example : rationalLex "1/-2".toList = none := by decide
example : rationalLex "1/+2".toList = none := by decide
example : rationalLex "1 / 2".toList = none := by decide
example : rationalLex "+1/2".toList = some (Rat.divInt 1 2) := by decide

/-- Value-space inclusions of Section 4.1 (for the rational model of the reals):
integer ⊆ decimal ⊆ rational ⊆ real, and the integer types are subsets of integer. -/
theorem integer_sub_decimal (M : RealModel) (v : DataValue M) :
    intValueSpace M tInteger v → decimalValueSpace M v := by
  rintro ⟨q, ⟨i, _, rfl⟩, rfl⟩
  exact ⟨ratOfInt i, ⟨i, 0, by simp [ratOfInt]⟩, rfl⟩

theorem decimal_sub_rational (M : RealModel) (v : DataValue M) :
    decimalValueSpace M v → rationalValueSpace M v := by
  rintro ⟨q, _, h⟩; exact ⟨q, trivial, h⟩

theorem rational_sub_real (M : RealModel) (v : DataValue M) :
    rationalValueSpace M v → realValueSpace M v := by
  rintro ⟨q, _, h⟩; exact ⟨_, h⟩

theorem intType_sub_integer (M : RealModel) (t : IntType) (v : DataValue M) :
    intValueSpace M t v → intValueSpace M tInteger v := by
  rintro ⟨q, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨ratOfInt i, ⟨i, by simp [tInteger, IntType.contains], rfl⟩, rfl⟩

/-- Section 4.2: "Although floating-point values are numbers, they are not contained in the value
space of owl:real." -/
theorem float_not_real (M : RealModel) (x : FloatVal) : ¬ realValueSpace M (DataValue.float x) := by
  rintro ⟨y, h⟩; cases h
theorem double_not_real (M : RealModel) (x : FloatVal) : ¬ realValueSpace M (DataValue.double x) := by
  rintro ⟨y, h⟩; cases h
/-- "the value spaces of xsd:double, xsd:float, and xsd:decimal are pairwise disjoint". -/
theorem float_double_disjoint (M : RealModel) (a b : FloatVal) :
    DataValue.float a ≠ (DataValue.double b : DataValue M) := by intro h; cases h
theorem float_decimal_disjoint (M : RealModel) (a : FloatVal) : ¬ decimalValueSpace M (DataValue.float a) := by
  rintro ⟨q, _, h⟩; cases h
theorem double_decimal_disjoint (M : RealModel) (a : FloatVal) : ¬ decimalValueSpace M (DataValue.double a) := by
  rintro ⟨q, _, h⟩; cases h

/-- The Section 4.2 example: `DataPropertyRange( a:hasAge xsd:integer )` and
`"17"^^xsd:double` -- the double 17 is not in the value space of xsd:integer. -/
theorem double17_not_integer (M : RealModel) :
    ¬ intValueSpace M tInteger (DataValue.double (FloatVal.fin 17)) := by
  rintro ⟨q, _, h⟩; cases h

/-- Table 4: bounding facets on owl:real, tested on the model `Rat`. `(minInclusive, 5)` contains 5
and 6, not 4; `(maxExclusive, 5)` does not contain 5. -/
theorem ratValue_lt (p q : Rat) :
    DataValue.lt (ratValue ratModel p) (ratValue ratModel q) ↔ p < q := Iff.rfl
theorem ratValue_eqv (p q : Rat) :
    DataValue.eqv (ratValue ratModel p) (ratValue ratModel q) ↔ p = q := Iff.rfl

example : (owlReal ratModel).facetMap (minInclusive, ratValue ratModel 5) (ratValue ratModel 5) := by
  refine ⟨⟨by simp [boundingFacets], (5 : Rat), rfl⟩, ⟨(5 : Rat), rfl⟩, ?_⟩
  left; exact ⟨rfl, Or.inl ((ratValue_eqv 5 5).2 rfl)⟩
example : (owlReal ratModel).facetMap (minInclusive, ratValue ratModel 5) (ratValue ratModel 6) := by
  refine ⟨⟨by simp [boundingFacets], (5 : Rat), rfl⟩, ⟨(6 : Rat), rfl⟩, ?_⟩
  left; exact ⟨rfl, Or.inr ((ratValue_lt 5 6).2 (by decide))⟩
example : ¬ (owlReal ratModel).facetMap (minInclusive, ratValue ratModel 5) (ratValue ratModel 4) := by
  rintro ⟨_, _, h⟩
  rcases h with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd ((ratValue_eqv 4 5).1 h) (by decide)
  · exact absurd ((ratValue_lt 5 4).1 h) (by decide)
  all_goals (simp [minInclusive, maxInclusive, minExclusive, maxExclusive, xsd, xsdNS] at h)
example : ¬ (owlReal ratModel).facetMap (maxExclusive, ratValue ratModel 5) (ratValue ratModel 5) := by
  rintro ⟨_, _, h⟩
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · simp [minInclusive, maxExclusive, xsd, xsdNS] at h
  · simp [maxInclusive, maxExclusive, xsd, xsdNS] at h
  · simp [minExclusive, maxExclusive, xsd, xsdNS] at h
  · exact absurd ((ratValue_lt 5 5).1 h) (by decide)

/-- Section 4.2, signed zeros: +0 and -0 are equal but not identical; both lie in the
`[-1, 1]` interval. -/
theorem float_zeros_equal : FloatVal.eqv .pzero .nzero := trivial
theorem float_zeros_not_identical : FloatVal.pzero ≠ FloatVal.nzero := by decide
theorem float_zero_in_interval (z : FloatVal) (hz : z = .pzero ∨ z = .nzero) :
    (FloatVal.eqv z (.fin (-1)) ∨ FloatVal.lt (.fin (-1)) z) ∧
    (FloatVal.eqv z (.fin 1) ∨ FloatVal.lt z (.fin 1)) := by
  rcases hz with rfl | rfl <;>
  exact ⟨Or.inr (by simp [FloatVal.lt, FloatVal.ext, Ext.lt]; decide),
         Or.inr (by simp [FloatVal.lt, FloatVal.ext, Ext.lt]; decide)⟩
/-- NaN is identical to itself but not equal to itself, and is incomparable to every value, so a
NaN bound gives the empty set (XSD 3.3.4.1). -/
theorem float_nan_not_eqv : ¬ FloatVal.eqv .nan .nan := fun h => h
theorem float_nan_incomparable (a : FloatVal) : ¬ FloatVal.lt .nan a ∧ ¬ FloatVal.lt a .nan := by
  cases a <;> simp [FloatVal.lt, FloatVal.ext]
theorem float_nan_bound_empty (F : IRI) (x : FloatVal) :
    ¬ boundSet FloatVal.eqv FloatVal.lt F .nan x ∧ ¬ boundSet FloatVal.eqv FloatVal.lt F x .nan := by
  have h1 := float_nan_incomparable x
  have h2 : ∀ y, ¬ FloatVal.eqv .nan y := fun y h => by cases y <;> exact h
  have h3 : ∀ y, ¬ FloatVal.eqv y .nan := fun y h => by cases y <;> exact h
  constructor
  · rintro (⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    all_goals first | exact h3 _ h | exact h1.1 h | exact h1.2 h
  · rintro (⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    all_goals first | exact h2 _ h | exact h1.1 h | exact h1.2 h

/-- The lexical space regular expression of float/double accepts the specified literals. -/
example : isFloatRep "INF".toList = true := by decide
example : isFloatRep "-INF".toList = true := by decide
example : isFloatRep "NaN".toList = true := by decide
example : isFloatRep "+0".toList = true := by decide
example : isFloatRep "-0".toList = true := by decide
example : isFloatRep "1.5E-3".toList = true := by decide
example : isFloatRep ".5e2".toList = true := by decide
example : isFloatRep "5.".toList = true := by decide
example : isFloatRep "+NaN".toList = false := by decide
example : isFloatRep "inf".toList = false := by decide
example : isFloatRep "1e".toList = false := by decide
example : isFloatRep "".toList = false := by decide

/-- The decimal number denoted by float numerals (XSD E.1 ·noDecimalMap·, ·decimalPtMap·,
·scientificMap·); the sign is kept apart so that "-0" can be told from "+0". -/
example : floatNumeral "+0.0".toList = some (false, 0) := by decide
example : floatNumeral "-0".toList = some (true, 0) := by decide
example : floatNumeral "1.5E-3".toList = some (false, Rat.divInt 3 2000) := by decide
example : floatNumeral ".5e2".toList = some (false, 50) := by decide
example : floatNumeral "5.".toList = some (false, 5) := by decide
example : floatNumeral "-17".toList = some (true, 17) := by decide
example : floatNumeral "INF".toList = none := by decide
example : floatNumeral "NaN".toList = none := by decide
example : floatNumeral "1e".toList = none := by decide
example : floatNumeral ".".toList = none := by decide

/-- Section 4.2 example and OWL 2 test case "Plus and Minus Zero are Distinct"
(`"+0.0"^^xsd:float` and `"-0.0"^^xsd:float` as two values of a functional property: inconsistent):
under every admissible rounding parameter the two literals denote the two different zeros. -/
theorem float_plus_minus_zero_distinct (M : RealModel) (P : Params M) :
    (xsdFloat M P).lexMap "+0.0".toList = some (.float .pzero) ∧
    (xsdFloat M P).lexMap "-0.0".toList = some (.float .nzero) ∧
    (DataValue.float FloatVal.pzero : DataValue M) ≠ DataValue.float FloatVal.nzero := by
  have h1 : isFloatRep "+0.0".toList = true := by decide
  have h2 : isFloatRep "-0.0".toList = true := by decide
  have z1 := P.float32.zeros _ false h1 (by decide)
  have z2 := P.float32.zeros _ true h2 (by decide)
  refine ⟨?_, ?_, fun h => by cases h⟩
  · show (if isFloatRep "+0.0".toList then (P.float32.lexMap "+0.0".toList).map DataValue.float else none) = _
    rw [h1, z1]; rfl
  · show (if isFloatRep "-0.0".toList then (P.float32.lexMap "-0.0".toList).map DataValue.float else none) = _
    rw [h2, z2]; rfl

end Owl2Verify.SemWeb.Full.OwlDatatypes
