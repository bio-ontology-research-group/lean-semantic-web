import Owl2Verify.SemWeb.Full.OwlDatatypes.Map

/-!
# OWL 2 Datatype Maps: cases of the W3C OWL 2 test suite

The OWL 2 test suite (https://www.w3.org/2009/11/owl-test/all.rdf, downloaded to the scratch
directory and read, not executed) contains datatype test cases. The verdict of a case (consistent,
inconsistent) needs the Direct Semantics, which is not part of this module; each theorem below
states, for one case, the datatype fact the verdict rests on: equality or distinctness of the
values of its literals, membership in value spaces, and the sets that its facet restrictions
denote. Expected values come from the test descriptions.

Not transcribed: `Datatype-Float-Discrete-001` needs the value of
`"1.401298464324817e-45"^^xsd:float`, which depends on the IEEE rounding parameter
(`FloatParams`) that this module does not fix.
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

theorem boundSet_minInclusive {α : Type} (eqv lt : α → α → Prop) (v x : α) :
    boundSet eqv lt minInclusive v x ↔ eqv x v ∨ lt v x := by
  simp [boundSet, minInclusive, maxInclusive, minExclusive, maxExclusive, xsd, xsdNS]

theorem boundSet_maxInclusive {α : Type} (eqv lt : α → α → Prop) (v x : α) :
    boundSet eqv lt maxInclusive v x ↔ eqv x v ∨ lt x v := by
  simp [boundSet, minInclusive, maxInclusive, minExclusive, maxExclusive, xsd, xsdNS]

/-- "Consistent Datatype restrictions with Different Types" (consistent): "different types are
used, but shorts and ints are integers": "3"^^xsd:integer, "3"^^xsd:int and "3"^^xsd:short denote
the same value, and "4"^^xsd:int, "2"^^xsd:short are literals of their types. -/
theorem test_different_types (M : RealModel) :
    (intDatatype M tInteger).lexMap "3".toList = (intDatatype M tInt).lexMap "3".toList ∧
    (intDatatype M tShort).lexMap "3".toList = (intDatatype M tInt).lexMap "3".toList ∧
    ((intDatatype M tInt).lexMap "4".toList).isSome = true ∧
    ((intDatatype M tShort).lexMap "2".toList).isSome = true := ⟨rfl, rfl, rfl, rfl⟩

/-- "Plus and Minus Zero Integer" (consistent): "For integers 0 and -0 are the same value". -/
theorem test_plus_minus_zero_integer (M : RealModel) :
    (intDatatype M tInteger).lexMap "0".toList = (intDatatype M tInteger).lexMap "-0".toList := rfl

/-- "Minus Infinity is not in owl:real" (inconsistent): "-INF"^^xsd:float is negative infinity, which
is not in the value space of owl:real, and "-0"^^xsd:integer is the value of "0"^^xsd:unsignedInt
(so the negative property assertion excludes the only other choice). -/
theorem test_minus_infinity_not_real (M : RealModel) (P : Params M) :
    (xsdFloat M P).lexMap "-INF".toList = some (.float .ninf) ∧
    ¬ (owlReal M).valueSpace (.float .ninf) ∧
    (intDatatype M tInteger).lexMap "-0".toList = (intDatatype M tUnsignedInt).lexMap "0".toList := by
  refine ⟨?_, float_not_real M _, rfl⟩
  have h : isFloatRep "-INF".toList = true := by decide
  show (if isFloatRep "-INF".toList then (P.float32.lexMap "-INF".toList).map DataValue.float else none) = _
  rw [h, P.float32.inf.2.2]
  rfl

/-- "New-Feature-Rational-002" (inconsistent with two distinct values required):
"0.5"^^xsd:decimal and "1/2"^^owl:rational are the same value. -/
theorem test_rational_002 (M : RealModel) :
    (xsdDecimal M).lexMap "0.5".toList = (owlRational M).lexMap "1/2".toList := by
  show (decimalLex "0.5".toList).map (ratValue M) = (rationalLex "1/2".toList).map (ratValue M)
  rw [show decimalLex "0.5".toList = rationalLex "1/2".toList by decide]

/-- "New-Feature-Rational-003" (consistent): "owl:rational is different from xsd:decimal":
"0.3333333333333333"^^xsd:decimal and "1/3"^^owl:rational are two different values. -/
theorem test_rational_003 (M : RealModel) :
    (xsdDecimal M).lexMap "0.3333333333333333".toList ≠ (owlRational M).lexMap "1/3".toList := by
  show (decimalLex "0.3333333333333333".toList).map (ratValue M) ≠
    (rationalLex "1/3".toList).map (ratValue M)
  rw [show decimalLex "0.3333333333333333".toList = some (Rat.divInt 3333333333333333 (10 ^ 16)) by decide,
    show rationalLex "1/3".toList = some (Rat.divInt 1 3) by decide]
  intro h
  simp only [Option.map_some] at h
  injection h with h
  injection h with h
  exact absurd (M.ofRat_inj h) (by decide)

/-- "Inconsistent Byte Filler": "Since 6542145 is not byte, the ontology is inconsistent": the
integer 6542145 is not in the value space of xsd:byte, and "6542145" is not an xsd:byte literal. -/
theorem test_byte_filler (M : RealModel) :
    (intDatatype M tByte).lexMap "6542145".toList = none ∧
    ¬ (intDatatype M tByte).valueSpace (ratValue M (ratOfInt 6542145)) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨q, ⟨i, hc, rfl⟩, h⟩
  injection h with h
  have h' := M.ofRat_inj h
  simp only [ratOfInt] at h'
  rw [Rat.divInt_eq_divInt_iff (by decide) (by decide)] at h'
  have hi : i = 6542145 := by omega
  subst hi
  exact absurd hc (by decide)

/-- "inconsistent_datatypes" and "string-integer-clash": the value spaces of xsd:string and
xsd:integer are disjoint. -/
theorem test_string_integer_disjoint (M : RealModel) (P : Params M) (v : DataValue M) :
    ¬ ((xsdString M P).valueSpace v ∧ (intDatatype M tInteger).valueSpace v) := by
  rintro ⟨⟨s, rfl, _⟩, ⟨q, _, h⟩⟩
  cases h

/-- "datatype-restriction-min-max-inconsistency": "an integer dp-successor >= 18, but all
dp-successors must be <= 10, which is impossible": the two facet restrictions denote disjoint
sets, in every model of the reals. -/
theorem test_min_max_inconsistency (M : RealModel) (x : DataValue M) :
    ¬ ((intDatatype M tInteger).facetMap (minInclusive, ratValue M 18) x ∧
       (intDatatype M tInteger).facetMap (maxInclusive, ratValue M 10) x) := by
  rintro ⟨⟨_, ⟨q, _, rfl⟩, h1⟩, ⟨_, _, h2⟩⟩
  rw [boundSet_minInclusive] at h1
  rw [boundSet_maxInclusive] at h2
  simp only [ratValue, DataValue.eqv, DataValue.lt] at h1 h2
  have h18 : ¬ M.lt (M.ofRat 18) (M.ofRat 10) := fun h => absurd ((M.ofRat_lt _ _).1 h) (by decide)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1] at h2; exact absurd (M.ofRat_inj h2) (by decide)
  · rw [h1] at h2; exact h18 h2
  · rw [h2] at h1; exact h18 h1
  · exact h18 (M.lt_trans _ _ _ h1 h2)

/-- "Contradicting datatype Restrictions": "3 is not >= 4". -/
theorem test_contradicting_restrictions (M : RealModel) :
    ¬ (intDatatype M tInteger).facetMap (minInclusive, ratValue M 4) (ratValue M 3) := by
  rintro ⟨_, _, h⟩
  rw [boundSet_minInclusive] at h
  simp only [ratValue, DataValue.eqv, DataValue.lt] at h
  rcases h with h | h
  · exact absurd (M.ofRat_inj h) (by decide)
  · exact absurd ((M.ofRat_lt _ _).1 h) (by decide)

/-- "Inconsistent String Pattern with Disjoint Dataproperties": "The pattern a(b|c), however, admits
only ab and ac as values". The regular-expression language is a parameter; for any parameter under
which `a(b|c)` matches exactly "ab" and "ac", the facet pair `(xsd:pattern, "a(b|c)")` of
xsd:string denotes a subset of {"ab", "ac"}. -/
theorem test_string_pattern (M : RealModel) (P : Params M) (r : Str)
    (hm : ∀ s, P.regexMatches r s ↔ s = "ab".toList ∨ s = "ac".toList) (x : DataValue M)
    (h : (xsdString M P).facetMap (patternF, .str r) x) :
    x = .str "ab".toList ∨ x = .str "ac".toList := by
  obtain ⟨_, ⟨s, rfl, _⟩, h⟩ := h
  rcases h with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, r', s', hr, _, hs, hmt⟩
  · simp [patternF, lengthF, xsd, xsdNS] at hF
  · simp [patternF, minLengthF, xsd, xsdNS] at hF
  · simp [patternF, maxLengthF, xsd, xsdNS] at hF
  · injection hr with hr
    subst hr
    simp only [DataValue.strPart?, Option.some.injEq] at hs
    subst hs
    rcases (hm s).1 hmt with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The dateTime literals of the dateTime test cases. -/
def dt2008Oct : DateTimeVal := ⟨2008, 10, 8, 20, 44, Rat.divInt 11656 1000, some 60⟩
def dt2008Jul : DateTimeVal := ⟨2008, 7, 8, 20, 44, Rat.divInt 11656 1000, some 60⟩
def dt2007Oct : DateTimeVal := ⟨2007, 10, 8, 20, 44, Rat.divInt 11656 1000, some 60⟩

example : parseDateTime "2008-10-08T20:44:11.656+01:00".toList = some dt2008Oct := by decide
example : parseDateTime "2008-07-08T20:44:11.656+01:00".toList = some dt2008Jul := by decide
example : parseDateTime "2007-10-08T20:44:11.656+01:00".toList = some dt2007Oct := by decide

/-- "Consistent-dateTime": "The datatype restrictions leave exactly one dateTime value": the value
of "2008-10-08T20:44:11.656+01:00" satisfies both minInclusive and maxInclusive with itself as
bound. -/
theorem test_consistent_dateTime (M : RealModel) :
    (xsdDateTime M).facetMap (minInclusive, .dateTime dt2008Oct) (.dateTime dt2008Oct) ∧
    (xsdDateTime M).facetMap (maxInclusive, .dateTime dt2008Oct) (.dateTime dt2008Oct) := by
  have hv : dateTimeValueSpace M (.dateTime dt2008Oct) := ⟨_, rfl, DateTimeVal.validB_sound _ (by decide)⟩
  have he : dt2008Oct.eqv dt2008Oct := by decide
  exact ⟨⟨⟨by simp [boundingFacets], hv⟩, hv, (boundSet_minInclusive _ _ _ _).2 (Or.inl he)⟩,
         ⟨⟨by simp [boundingFacets], hv⟩, hv, (boundSet_maxInclusive _ _ _ _).2 (Or.inl he)⟩⟩

/-- "Contradicting-dateTime-restrictions": "a dp filler that is a date from 2007, but the
restrictions on dp allow only values from 2008": the 2007 value is not in the minInclusive set. -/
theorem test_contradicting_dateTime (M : RealModel) :
    ¬ (xsdDateTime M).facetMap (minInclusive, .dateTime dt2008Jul) (.dateTime dt2007Oct) := by
  rintro ⟨_, _, h⟩
  rw [boundSet_minInclusive] at h
  rcases h with h | h
  · exact absurd (show dt2007Oct.eqv dt2008Jul from h) (by decide)
  · exact absurd (show dt2008Jul.lt dt2007Oct from h) (by decide)

/-- Section 4.2: "the subset of the value space of xsd:double between -1.0 and 1.0 contains both +0
and -0", through the facet-to-value mapping of xsd:double. -/
theorem double_interval_contains_zeros (M : RealModel) (P : Params M) (z : FloatVal)
    (hz : z = .pzero ∨ z = .nzero) :
    (xsdDouble M P).facetMap (minInclusive, .double (.fin (-1))) (.double z) ∧
    (xsdDouble M P).facetMap (maxInclusive, .double (.fin 1)) (.double z) := by
  have hm1 : (FloatVal.fin (-1)).valid float64Format :=
    ⟨by decide, -1, 0, by decide +kernel, by decide, by decide, by decide, by decide⟩
  have hp1 : (FloatVal.fin 1).valid float64Format :=
    ⟨by decide, 1, 0, by decide +kernel, by decide, by decide, by decide, by decide⟩
  have hzv : z.valid float64Format := by rcases hz with rfl | rfl <;> trivial
  have hlt1 : FloatVal.lt (.fin (-1)) z := by rcases hz with rfl | rfl <;> decide
  have hlt2 : FloatVal.lt z (.fin 1) := by rcases hz with rfl | rfl <;> decide
  exact ⟨⟨⟨by simp [boundingFacets], _, rfl, hm1⟩, ⟨z, rfl, hzv⟩,
           (boundSet_minInclusive _ _ _ _).2 (Or.inr hlt1)⟩,
         ⟨⟨by simp [boundingFacets], _, rfl, hp1⟩, ⟨z, rfl, hzv⟩,
           (boundSet_maxInclusive _ _ _ _).2 (Or.inr hlt2)⟩⟩

end Owl2Verify.SemWeb.Full.OwlDatatypes
