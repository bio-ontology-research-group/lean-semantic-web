import Owl2Verify.SemWeb.Full.OwlDatatypes.Core
import Owl2Verify.SemWeb.Full.OwlDatatypes.Numbers
import Owl2Verify.SemWeb.Full.OwlDatatypes.Strings
import Owl2Verify.SemWeb.Full.OwlDatatypes.Others
import Owl2Verify.SemWeb.Full.OwlDatatypes.Time

/-!
# OWL 2 Datatype Maps: the XSD facet spaces of the xsd: datatypes

Section 4.1: "For each datatype from the above list that is identified by an IRI with the xsd:
prefix, the definitions of the value space, the lexical space, and the facet space are provided by
XML Schema"; Sections 4.2 to 4.7 likewise delegate to XML Schema. Section 4 then lists the
*normative* constraining facets, those that implementations MUST support. The facet space itself
is therefore XML Schema's: every constraining facet applicable to the datatype (XSD 1.1 Part 2,
4.1.5 "Applicable Facets"), with the non-normative ones (totalDigits, fractionDigits, enumeration,
whiteSpace, assertions, explicitTimezone, and pattern where it is not normative) optional for
implementations. (Completion pass, after review NOWL-19: the earlier translation modelled only the
normative facets, a reading the text does not support.)

This file transcribes the applicable-facets table for the primitives that the OWL 2 datatype map
uses, the facet-valid conditions of XSD 1.1 4.3.4-4.3.14 for the facets not already modelled, and
the extension `Datatype.withXsdFacets` that adds them to a datatype. The datatypes of the OWL 2
datatype map (`owl2Datatypes`, in `Map`) are built with it.
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

/-! ## Constraining facets and the applicable-facets table (XSD 1.1 4.1.5) -/

/-- The constraining facets of XSD 1.1 Part 2, Section 4.3. -/
inductive XsdFacet where
  | length | minLength | maxLength | pattern | enumeration | whiteSpace
  | maxInclusive | maxExclusive | minInclusive | minExclusive
  | totalDigits | fractionDigits | assertions | explicitTimezone
  deriving DecidableEq, Repr

/-- The IRI used for a constraining facet in OWL 2 (`xsd:` plus the facet's element name). -/
def XsdFacet.iri : XsdFacet → IRI
  | .length => lengthF
  | .minLength => minLengthF
  | .maxLength => maxLengthF
  | .pattern => patternF
  | .enumeration => enumerationF
  | .whiteSpace => whiteSpaceF
  | .maxInclusive => Owl2Verify.SemWeb.Full.OwlDatatypes.maxInclusive
  | .maxExclusive => Owl2Verify.SemWeb.Full.OwlDatatypes.maxExclusive
  | .minInclusive => Owl2Verify.SemWeb.Full.OwlDatatypes.minInclusive
  | .minExclusive => Owl2Verify.SemWeb.Full.OwlDatatypes.minExclusive
  | .totalDigits => totalDigitsF
  | .fractionDigits => fractionDigitsF
  | .assertions => assertionF
  | .explicitTimezone => explicitTimezoneF

/-- The primitive datatypes of XSD 1.1 from which the xsd: datatypes of the OWL 2 datatype map are
derived. -/
inductive XsdPrimitive where
  | string | boolean | float | double | decimal | dateTime | hexBinary | base64Binary | anyURI
  deriving DecidableEq, Repr

open XsdFacet in
/-- XSD 1.1 4.1.5, Schema Component Constraint "Applicable Facets": the rows of the table for the
primitives used by OWL 2, in the order printed. -/
def applicableFacets : XsdPrimitive → List XsdFacet
  | .string => [length, minLength, maxLength, pattern, enumeration, whiteSpace, assertions]
  | .boolean => [pattern, whiteSpace, assertions]
  | .float => [pattern, enumeration, whiteSpace, .maxInclusive, .maxExclusive, .minInclusive,
      .minExclusive, assertions]
  | .double => [pattern, enumeration, whiteSpace, .maxInclusive, .maxExclusive, .minInclusive,
      .minExclusive, assertions]
  | .decimal => [totalDigits, fractionDigits, pattern, whiteSpace, enumeration, .maxInclusive,
      .maxExclusive, .minInclusive, .minExclusive, assertions]
  | .dateTime => [pattern, enumeration, whiteSpace, .maxInclusive, .maxExclusive, .minInclusive,
      .minExclusive, assertions, explicitTimezone]
  | .hexBinary => [length, minLength, maxLength, pattern, enumeration, whiteSpace, assertions]
  | .base64Binary => [length, minLength, maxLength, pattern, enumeration, whiteSpace, assertions]
  | .anyURI => [length, minLength, maxLength, pattern, enumeration, whiteSpace, assertions]

/-- The primitive of each xsd: datatype of the OWL 2 datatype map (XSD 1.1 3.3, 3.4: the integer
types are derived from decimal, the string types from string, dateTimeStamp from dateTime). -/
def owlXsdPrimitive : List (IRI × XsdPrimitive) :=
  [(xsd "decimal", .decimal)] ++
  (["integer", "nonNegativeInteger", "nonPositiveInteger", "positiveInteger", "negativeInteger",
    "long", "int", "short", "byte", "unsignedLong", "unsignedInt", "unsignedShort",
    "unsignedByte"].map (fun n => (xsd n, .decimal))) ++
  [(xsd "double", .double), (xsd "float", .float)] ++
  (["string", "normalizedString", "token", "language", "Name", "NCName", "NMTOKEN"].map
    (fun n => (xsd n, .string))) ++
  [(xsd "boolean", .boolean), (xsd "hexBinary", .hexBinary), (xsd "base64Binary", .base64Binary),
   (xsd "anyURI", .anyURI), (xsd "dateTime", .dateTime), (xsd "dateTimeStamp", .dateTime)]

/-! ## Facet-valid conditions (XSD 1.1 4.3) -/

/-- 4.3.11 totalDigits, Validation Rule "totalDigits Valid": "v is a decimal value equal to
i / 10^n, for some integers i and n, with | i | < 10^t and 0 ≤ n ≤ t." -/
def TotalDigitsValid (t : Nat) (q : Rat) : Prop :=
  ∃ (i : Int) (n : Nat), i.natAbs < 10 ^ t ∧ n ≤ t ∧ q = Rat.divInt i ((10 : Int) ^ n)

/-- 4.3.12 fractionDigits, Validation Rule "fractionDigits Valid": "that value is equal to
i / 10^n for integer i and n, with 0 ≤ n ≤ {value}." -/
def FractionDigitsValid (f : Nat) (q : Rat) : Prop :=
  ∃ (i : Int) (n : Nat), n ≤ f ∧ q = Rat.divInt i ((10 : Int) ^ n)

/-- 4.3.6 whiteSpace, `replace`: "All occurrences of #x9 (tab), #xA (line feed) and #xD (carriage
return) are replaced with #x20 (space)". -/
def wsReplace (s : Str) : Str := s.map (fun c => if c = '\t' ∨ c = '\n' ∨ c = '\r' then ' ' else c)

/-- Collapse runs of spaces to one and drop leading spaces (`inSpace`: the previous kept character
was a space, or nothing was kept yet). -/
def wsCollapseRuns : Bool → Str → Str
  | _, [] => []
  | b, c :: r => if c = ' ' then (if b then wsCollapseRuns true r else ' ' :: wsCollapseRuns true r)
                 else c :: wsCollapseRuns false r

def dropTrailingSpace (s : Str) : Str := (s.reverse.dropWhile (· = ' ')).reverse

/-- 4.3.6 whiteSpace, `collapse`: "After the processing implied by replace, contiguous sequences of
#x20's are collapsed to a single #x20, and any #x20 at the start or end of the string is then
removed." -/
def wsCollapse (s : Str) : Str := dropTrailingSpace (wsCollapseRuns true (wsReplace s))

/-- The normalisation selected by a whiteSpace value (`preserve`: "No normalization is done"). -/
def wsNormalize (w : Str) (s : Str) : Str :=
  if w = "replace".toList then wsReplace s
  else if w = "collapse".toList then wsCollapse s
  else s

def wsPreserve : Str := "preserve".toList
def wsReplaceV : Str := "replace".toList
def wsCollapseV : Str := "collapse".toList
def tzRequired : Str := "required".toList
def tzProhibited : Str := "prohibited".toList
def tzOptional : Str := "optional".toList

/-- Which values a facet may take on a particular datatype, beyond the generic legality of the
value: whiteSpace "at least as restrictive as the value of the base type" (fixed `collapse` for
every type not derived from string; `preserve` for string; `replace` for normalizedString;
`collapse` for token and its derivatives); fractionDigits fixed at 0 for integer and its
derivatives ("fractionDigits = 0 (fixed)"); explicitTimezone `required` (fixed) for dateTimeStamp,
`optional` for dateTime ("the value of the explicitTimezone facet cannot be changed unless that
value is optional"). `wsOnStrings` says whether whiteSpace constrains the values (types derived
from string) or not (other types, where it is fixed). -/
structure XsdFacetConfig where
  extra : List XsdFacet
  whiteSpaceValues : List Str
  fractionDigitsFixed : Option Nat
  timezoneValues : List Str
  wsOnStrings : Bool

section
variable {M : RealModel}

/-- The facet space contribution of facet `k` on datatype `D` (XSD 1.1 4.3): the facet IRI and a
legal constraining value. A single OWL constraining value stands for the one-element set of the
set-valued facets (pattern, enumeration, assertions). Enumeration values must lie in the value
space of the base type ("enumeration valid restriction"). -/
def xsdExtraSpace (D : Datatype M) (P : Params M) (c : XsdFacetConfig) (k : XsdFacet)
    (p : FacetPair M) : Prop :=
  p.1 = k.iri ∧
  match k with
  | .pattern => ∃ r, p.2 = .str r ∧ P.regexValid r
  | .enumeration => D.valueSpace p.2
  | .whiteSpace => ∃ w ∈ c.whiteSpaceValues, p.2 = .str w
  | .totalDigits => ∃ n, 0 < n ∧ IsNat p.2 n
  | .fractionDigits => ∃ n, IsNat p.2 n ∧ (c.fractionDigitsFixed = none ∨ c.fractionDigitsFixed = some n)
  | .assertions => ∃ t, p.2 = .str t ∧ P.assertionValid t
  | .explicitTimezone => ∃ w ∈ c.timezoneValues, p.2 = .str w
  | _ => False

/-- The subset of the value space picked by facet `k` (the facet-valid values, XSD 1.1 4.3):
* pattern (4.3.4): "Constraining a value space to values that are denoted by literals which match"
  the regular expression;
* enumeration (4.3.5.4): "the value is equal or identical to one of the values specified";
* whiteSpace (4.3.6): for types derived from string, the strings left unchanged by the
  normalisation ("constrains the value space ... such that the various behaviors ... are
  realized"); for other types, where the value is fixed, the whole value space (see Observation
  15);
* totalDigits, fractionDigits (4.3.11, 4.3.12): the decimal values of the stated form;
* assertions (4.3.13): the values on which the XPath test evaluates to true (parameter);
* explicitTimezone (4.3.14.3): required: "V has a (non-absent) value for the timezoneOffset";
  prohibited: "the value for the timezoneOffset property in V is absent"; optional: all. -/
def xsdExtraMap (D : Datatype M) (P : Params M) (c : XsdFacetConfig) (k : XsdFacet)
    (p : FacetPair M) (x : DataValue M) : Prop :=
  D.valueSpace x ∧
  match k with
  | .pattern => ∃ r s, p.2 = .str r ∧ D.lexMap s = some x ∧ P.regexMatches r s
  | .enumeration => DataValue.eqv x p.2 ∨ x = p.2
  | .whiteSpace => ∃ w, p.2 = .str w ∧
      (c.wsOnStrings = true → ∀ s, x.strPart? = some s → wsNormalize w s = s)
  | .totalDigits => ∃ t q, IsNat p.2 t ∧ x = ratValue M q ∧ TotalDigitsValid t q
  | .fractionDigits => ∃ f q, IsNat p.2 f ∧ x = ratValue M q ∧ FractionDigitsValid f q
  | .assertions => ∃ t, p.2 = .str t ∧ P.assertionHolds t x
  | .explicitTimezone => ∃ w d, p.2 = .str w ∧ x = .dateTime d ∧
      (w = tzRequired → d.tz.isSome = true) ∧ (w = tzProhibited → d.tz = none)
  | _ => False

/-- A datatype extended with the XSD facets `c.extra` (which must not already be modelled by
`D`). Everything except the facet space and the facet-to-value mapping is unchanged. -/
def Datatype.withXsdFacets (D : Datatype M) (P : Params M) (c : XsdFacetConfig) : Datatype M :=
  { D with
    facetSpace := fun p => D.facetSpace p ∨ ∃ k ∈ c.extra, xsdExtraSpace D P c k p
    facetMap := fun p x => D.facetMap p x ∨
      ∃ k ∈ c.extra, xsdExtraSpace D P c k p ∧ xsdExtraMap D P c k p x }

theorem Datatype.withXsdFacets_wf (D : Datatype M) (P : Params M) (c : XsdFacetConfig)
    (h : D.WellFormed) : (D.withXsdFacets P c).WellFormed where
  lex_iff := h.lex_iff
  lex_value := h.lex_value
  facet_subset := by
    intro f v _ hm
    rcases hm with hm | ⟨k, _, _, hm⟩
    · by_cases hf : D.facetSpace f
      · exact h.facet_subset f v hf hm
      · exact absurd hm (h.facet_outside f v hf)
    · exact hm.1
  facet_outside := by
    intro f v hn hm
    rcases hm with hm | ⟨k, hk, hs, _⟩
    · exact h.facet_outside f v (fun hs => hn (Or.inl hs)) hm
    · exact hn (Or.inr ⟨k, hk, hs⟩)
  minLexical_sub := h.minLexical_sub

/-- Membership through an added facet. -/
theorem Datatype.withXsdFacets_map {D : Datatype M} {P : Params M} {c : XsdFacetConfig}
    {k : XsdFacet} {p : FacetPair M} {x : DataValue M} (hk : k ∈ c.extra)
    (hs : xsdExtraSpace D P c k p) (hm : xsdExtraMap D P c k p x) :
    (D.withXsdFacets P c).facetMap p x :=
  Or.inr ⟨k, hk, hs, hm⟩

end

/-! ## The facet configurations of the OWL 2 xsd: datatypes -/

open XsdFacet in
/-- xsd:decimal: totalDigits, fractionDigits, pattern, whiteSpace (fixed collapse), enumeration,
assertions (the four bounds are already in `numericDatatype`). -/
def decimalFacetConfig : XsdFacetConfig :=
  ⟨[totalDigits, fractionDigits, pattern, whiteSpace, enumeration, assertions], [wsCollapseV], none, [], false⟩

/-- xsd:integer and the types derived from it: as decimal, with fractionDigits fixed at 0. -/
def integerFacetConfig : XsdFacetConfig := { decimalFacetConfig with fractionDigitsFixed := some 0 }

open XsdFacet in
/-- xsd:float, xsd:double. -/
def floatFacetConfig : XsdFacetConfig :=
  ⟨[pattern, enumeration, whiteSpace, assertions], [wsCollapseV], none, [], false⟩

open XsdFacet in
/-- xsd:boolean: pattern, whiteSpace, assertions (no enumeration in the table). -/
def booleanFacetConfig : XsdFacetConfig :=
  ⟨[pattern, whiteSpace, assertions], [wsCollapseV], none, [], false⟩

open XsdFacet in
/-- xsd:hexBinary, xsd:base64Binary (length facets already modelled). -/
def binaryFacetConfig : XsdFacetConfig :=
  ⟨[pattern, enumeration, whiteSpace, assertions], [wsCollapseV], none, [], false⟩

open XsdFacet in
/-- xsd:anyURI (length facets and pattern already modelled). -/
def anyURIFacetConfig : XsdFacetConfig :=
  ⟨[enumeration, whiteSpace, assertions], [wsCollapseV], none, [], false⟩

open XsdFacet in
/-- The string types (length facets and pattern already modelled); `ws` are the whiteSpace values
at least as restrictive as the type's own. -/
def stringFacetConfig (ws : List Str) : XsdFacetConfig :=
  ⟨[enumeration, whiteSpace, assertions], ws, none, [], true⟩

open XsdFacet in
/-- xsd:dateTime (bounds already modelled). -/
def dateTimeFacetConfig : XsdFacetConfig :=
  ⟨[pattern, enumeration, whiteSpace, assertions, explicitTimezone], [wsCollapseV], none,
   [tzRequired, tzProhibited, tzOptional], false⟩

/-- xsd:dateTimeStamp: "explicitTimezone = required (fixed)". -/
def dateTimeStampFacetConfig : XsdFacetConfig :=
  { dateTimeFacetConfig with timezoneValues := [tzRequired] }

/-! ## Validation -/

/-- whiteSpace normalisation (XSD 4.3.6). -/
example : wsCollapse "  a \t b\n".toList = "a b".toList := by decide
example : wsReplace "a\tb\r\n".toList = "a b  ".toList := by decide
example : wsCollapse "a b".toList = "a b".toList := by decide
/-- The fixpoints of replace and collapse are the normalizedString and token strings, on
samples. -/
example : ["a b", "a\tb", " a", "a  b", "a b ", "", "x"].all
    (fun s => (wsNormalize wsReplaceV s.toList == s.toList) == isNormalizedString s.toList) = true := by decide
example : ["a b", "a\tb", " a", "a  b", "a b ", "", "x"].all
    (fun s => (wsNormalize wsCollapseV s.toList == s.toList) == isToken s.toList) = true := by decide

/-- The normative facets of each xsd: datatype of Section 4 are applicable to its primitive in
XSD 1.1 (so the normative facets are part of the XSD facet space Section 4 delegates to). -/
theorem normative_facets_applicable :
    (owlXsdPrimitive.all fun e =>
      let nf : List IRI :=
        match e.2 with
        | .decimal | .float | .double | .dateTime => boundingFacets
        | .string => [lengthF, minLengthF, maxLengthF, patternF]
        | .boolean => []
        | .hexBinary | .base64Binary => [minLengthF, maxLengthF, lengthF]
        | .anyURI => [minLengthF, maxLengthF, lengthF, patternF]
      nf.all fun f => (applicableFacets e.2).any fun k => k.iri == f) = true := by decide

/-- NOWL-19's test input (`DatatypeRestriction(xsd:decimal xsd:totalDigits 2)`, value "123"):
with the XSD facet space, `(xsd:totalDigits, 2)` is in the facet space of xsd:decimal and the value
123 is not in the set it is mapped to; 0.12 is. -/
theorem totalDigits_example (P : Params ratModel) :
    ((xsdDecimal ratModel).withXsdFacets P decimalFacetConfig).facetSpace
      (totalDigitsF, ratValue ratModel 2) ∧
    ((xsdDecimal ratModel).withXsdFacets P decimalFacetConfig).facetMap
      (totalDigitsF, ratValue ratModel 2) (ratValue ratModel (Rat.divInt 12 100)) ∧
    ¬ ((xsdDecimal ratModel).withXsdFacets P decimalFacetConfig).facetMap
      (totalDigitsF, ratValue ratModel 2) (ratValue ratModel 123) := by
  have hs : xsdExtraSpace (xsdDecimal ratModel) P decimalFacetConfig .totalDigits
      (totalDigitsF, ratValue ratModel 2) := ⟨rfl, 2, by decide, rfl⟩
  refine ⟨Or.inr ⟨.totalDigits, by decide, hs⟩,
    Datatype.withXsdFacets_map (by decide) hs ⟨⟨_, ⟨12, 2, rfl⟩, rfl⟩, 2, _, rfl, rfl, 12, 2, by decide, by decide, rfl⟩, ?_⟩
  rintro (⟨⟨h, _⟩, _⟩ | ⟨k, hk, ⟨hk1, _⟩, hm⟩)
  · simp [boundingFacets, totalDigitsF, minInclusive, maxInclusive, minExclusive, maxExclusive,
      xsd, xsdNS] at h
  · simp only [decimalFacetConfig, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, hm2⟩ := hm
      obtain ⟨t, q, ht, hx, i, n, hi, hn, hq⟩ := hm2
      have ht' : t = 2 := by
        injection ht with h
        have h2 : (2 : Rat) = Rat.divInt (Int.ofNat t) 1 := h
        rw [show (2 : Rat) = Rat.divInt 2 1 by decide,
          Rat.divInt_eq_divInt_iff (by decide) (by decide)] at h2
        simp at h2
        omega
      have hq' : q = 123 := by
        injection hx with h
        exact (h : (123 : Rat) = q).symm
      subst ht' hq'
      have h123 : (123 : Rat) = Rat.divInt 123 1 := by decide
      rw [h123, Rat.divInt_eq_divInt_iff (by decide) (Int.pow_ne_zero (by decide))] at hq
      match n, hn with
      | 0, _ => simp at hq; omega
      | 1, _ => simp at hq; omega
      | 2, _ => simp at hq; omega
    all_goals (simp [XsdFacet.iri, totalDigitsF, fractionDigitsF, patternF, whiteSpaceF,
      enumerationF, assertionF, xsd, xsdNS] at hk1)

/-- The embedding of the rationals into a model of the reals is injective (from `ofRat_lt` and
irreflexivity). -/
theorem RealModel.ofRat_inj (M : RealModel) {p q : Rat} (h : M.ofRat p = M.ofRat q) : p = q := by
  by_cases h1 : p < q
  · have := (M.ofRat_lt p q).2 h1
    rw [h] at this
    exact absurd this (M.lt_irrefl _)
  · by_cases h2 : q < p
    · have := (M.ofRat_lt q p).2 h2
      rw [h] at this
      exact absurd this (M.lt_irrefl _)
    · exact Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)


/-- A non-negative integer as an owl:real-family data value (the constraining values of the
length-like and digit facets). -/
def natValue (M : RealModel) (n : Nat) : DataValue M := .real (M.ofRat (ratOfNat n))

/-- fractionDigits: "fractionDigits = 0 (fixed)" on xsd:integer, so `(xsd:fractionDigits, 0)` is in
its facet space and `(xsd:fractionDigits, 1)` is not; on xsd:decimal, `(xsd:fractionDigits, 1)`
contains 1.2 ("i / 10^n ... with 0 ≤ n ≤ 1"). -/
example (M : RealModel) (P : Params M) :
    ((intDatatype M tInteger).withXsdFacets P integerFacetConfig).facetSpace
      (fractionDigitsF, natValue M 0) :=
  Or.inr ⟨.fractionDigits, by decide, rfl, 0, rfl, Or.inr rfl⟩

example (M : RealModel) (P : Params M) :
    ¬ ((intDatatype M tInteger).withXsdFacets P integerFacetConfig).facetSpace
      (fractionDigitsF, natValue M 1) := by
  have h01 : M.ofRat (ratOfNat 1) ≠ M.ofRat (ratOfNat 0) := fun h =>
    absurd (M.ofRat_inj h) (by decide)
  rintro (⟨h, _⟩ | ⟨k, hk, hk1, hr⟩)
  · simp [boundingFacets, fractionDigitsF, minInclusive, maxInclusive, minExclusive,
      maxExclusive, xsd, xsdNS] at h
  · simp only [integerFacetConfig, decimalFacetConfig, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [XsdFacet.iri, totalDigitsF, fractionDigitsF, xsd, xsdNS] at hk1
    · obtain ⟨n, hn, hf⟩ := hr
      simp [integerFacetConfig, decimalFacetConfig] at hf
      subst hf
      injection hn with hn
      exact h01 hn
    all_goals (simp [XsdFacet.iri, fractionDigitsF, patternF, whiteSpaceF,
      enumerationF, assertionF, xsd, xsdNS] at hk1)

example (M : RealModel) (P : Params M) :
    ((xsdDecimal M).withXsdFacets P decimalFacetConfig).facetMap
      (fractionDigitsF, natValue M 1) (ratValue M (Rat.divInt 12 10)) := by
  have hs : xsdExtraSpace (xsdDecimal M) P decimalFacetConfig .fractionDigits
      (fractionDigitsF, natValue M 1) := ⟨rfl, 1, rfl, Or.inl rfl⟩
  exact Datatype.withXsdFacets_map (by decide) hs
    ⟨⟨_, ⟨12, 1, rfl⟩, rfl⟩, 1, _, rfl, rfl, 12, 1, by decide, rfl⟩

/-- enumeration (4.3.5.4: "equal or identical to one of the values specified"): on xsd:integer,
`(xsd:enumeration, 5)` contains 5; on xsd:float, `(xsd:enumeration, NaN)` contains NaN, which is
identical though not equal to itself; on xsd:dateTime, `(xsd:enumeration, Peter's EST birth
instant)` contains the CET literal's value, which is equal though not identical. -/
example (M : RealModel) (P : Params M) :
    ((intDatatype M tInteger).withXsdFacets P integerFacetConfig).facetMap
      (enumerationF, ratValue M (ratOfInt 5)) (ratValue M (ratOfInt 5)) := by
  have hv : (intDatatype M tInteger).valueSpace (ratValue M (ratOfInt 5)) := ⟨_, ⟨5, rfl, rfl⟩, rfl⟩
  exact Datatype.withXsdFacets_map (k := .enumeration) (by decide) ⟨rfl, hv⟩ ⟨hv, Or.inr rfl⟩

example (M : RealModel) (P : Params M) :
    ((xsdFloat M P).withXsdFacets P floatFacetConfig).facetMap
      (enumerationF, .float .nan) (.float .nan) := by
  have hv : (xsdFloat M P).valueSpace (.float .nan) := ⟨_, rfl, trivial⟩
  exact Datatype.withXsdFacets_map (k := .enumeration) (by decide) ⟨rfl, hv⟩ ⟨hv, Or.inr rfl⟩

example (M : RealModel) (P : Params M) :
    ((xsdDateTime M).withXsdFacets P dateTimeFacetConfig).facetMap
      (enumerationF, .dateTime peterEST) (.dateTime peterCET) := by
  have hv1 : (xsdDateTime M).valueSpace (.dateTime peterEST) :=
    ⟨_, rfl, DateTimeVal.validB_sound _ (by decide)⟩
  have hv2 : (xsdDateTime M).valueSpace (.dateTime peterCET) :=
    ⟨_, rfl, DateTimeVal.validB_sound _ (by decide)⟩
  exact Datatype.withXsdFacets_map (k := .enumeration) (by decide) ⟨rfl, hv1⟩
    ⟨hv2, Or.inl (show peterCET.eqv peterEST from by decide)⟩

/-- whiteSpace: on xsd:decimal the value is fixed at collapse, which constrains no value, and
"preserve" is not a legal value; on xsd:string `(xsd:whiteSpace, "collapse")` keeps the strings
that collapse leaves unchanged: it contains "a b" and not " a". -/
example (M : RealModel) (P : Params M) :
    ((xsdDecimal M).withXsdFacets P decimalFacetConfig).facetMap
      (whiteSpaceF, .str wsCollapseV) (ratValue M 5) ∧
    ¬ ((xsdDecimal M).withXsdFacets P decimalFacetConfig).facetSpace
      (whiteSpaceF, .str wsPreserve) := by
  refine ⟨?_, ?_⟩
  · have hv : (xsdDecimal M).valueSpace (ratValue M 5) := ⟨5, ⟨5, 0, by decide⟩, rfl⟩
    exact Datatype.withXsdFacets_map (k := .whiteSpace) (by decide)
      ⟨rfl, wsCollapseV, by decide, rfl⟩ ⟨hv, wsCollapseV, rfl, fun h => by cases h⟩
  · rintro (⟨h, _⟩ | ⟨k, hk, hk1, hr⟩)
    · simp [boundingFacets, whiteSpaceF, minInclusive, maxInclusive, minExclusive,
        maxExclusive, xsd, xsdNS] at h
    · simp only [decimalFacetConfig, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [XsdFacet.iri, totalDigitsF, whiteSpaceF, xsd, xsdNS] at hk1
      · simp [XsdFacet.iri, fractionDigitsF, whiteSpaceF, xsd, xsdNS] at hk1
      · simp [XsdFacet.iri, patternF, whiteSpaceF, xsd, xsdNS] at hk1
      · obtain ⟨w, hw, he⟩ := hr
        simp [decimalFacetConfig] at hw
        subst hw
        injection he with he
        exact absurd he (by decide)
      · simp [XsdFacet.iri, enumerationF, whiteSpaceF, xsd, xsdNS] at hk1
      · simp [XsdFacet.iri, assertionF, whiteSpaceF, xsd, xsdNS] at hk1

example (M : RealModel) (P : Params M) :
    ((xsdString M P).withXsdFacets P (stringFacetConfig [wsPreserve, wsReplaceV, wsCollapseV])).facetMap
      (whiteSpaceF, .str wsCollapseV) (.str "a b".toList) ∧
    ¬ ((xsdString M P).withXsdFacets P (stringFacetConfig [wsPreserve, wsReplaceV, wsCollapseV])).facetMap
      (whiteSpaceF, .str wsCollapseV) (.str " a".toList) := by
  refine ⟨?_, ?_⟩
  · have hv : (xsdString M P).valueSpace (.str "a b".toList) := ⟨_, rfl, by decide, rfl⟩
    exact Datatype.withXsdFacets_map (k := .whiteSpace) (by decide)
      ⟨rfl, wsCollapseV, by decide, rfl⟩
      ⟨hv, wsCollapseV, rfl, fun _ s hs => by
        simp only [DataValue.strPart?, Option.some.injEq] at hs; subst hs; decide⟩
  · rintro (⟨h, _⟩ | ⟨k, hk, ⟨hk1, _⟩, hm⟩)
    · rcases h with ⟨h | h | h, _⟩ | ⟨_, h, _⟩ <;>
        simp [whiteSpaceF, lengthF, minLengthF, maxLengthF, patternF, xsd, xsdNS] at h
    · simp only [stringFacetConfig, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · simp [XsdFacet.iri, enumerationF, whiteSpaceF, xsd, xsdNS] at hk1
      · obtain ⟨_, w, hw, hn⟩ := hm
        injection hw with hw
        subst hw
        exact absurd (hn rfl " a".toList rfl) (by decide)
      · simp [XsdFacet.iri, assertionF, whiteSpaceF, xsd, xsdNS] at hk1

/-- explicitTimezone (4.3.14.3): `(xsd:explicitTimezone, "required")` on xsd:dateTime contains a
value with an offset and not one without; on xsd:dateTimeStamp ("explicitTimezone = required
(fixed)") the value "prohibited" is not in the facet space. -/
example (M : RealModel) (P : Params M) :
    ((xsdDateTime M).withXsdFacets P dateTimeFacetConfig).facetMap
      (explicitTimezoneF, .str tzRequired) (.dateTime peterEST) := by
  have hv : (xsdDateTime M).valueSpace (.dateTime peterEST) :=
    ⟨_, rfl, DateTimeVal.validB_sound _ (by decide)⟩
  exact Datatype.withXsdFacets_map (k := .explicitTimezone) (by decide)
    ⟨rfl, tzRequired, by decide, rfl⟩
    ⟨hv, tzRequired, peterEST, rfl, rfl, fun _ => rfl, fun h => absurd h (by decide)⟩

example (M : RealModel) (P : Params M) :
    ¬ ((xsdDateTime M).withXsdFacets P dateTimeFacetConfig).facetMap
      (explicitTimezoneF, .str tzRequired) (.dateTime ⟨1956, 1, 1, 10, 0, 0, none⟩) := by
  rintro (⟨⟨h, _⟩, _⟩ | ⟨k, hk, ⟨hk1, _⟩, hm⟩)
  · simp [boundingFacets, explicitTimezoneF, minInclusive, maxInclusive, minExclusive,
      maxExclusive, xsd, xsdNS] at h
  · simp only [dateTimeFacetConfig, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · simp [XsdFacet.iri, patternF, explicitTimezoneF, xsd, xsdNS] at hk1
    · simp [XsdFacet.iri, enumerationF, explicitTimezoneF, xsd, xsdNS] at hk1
    · simp [XsdFacet.iri, whiteSpaceF, explicitTimezoneF, xsd, xsdNS] at hk1
    · simp [XsdFacet.iri, assertionF, explicitTimezoneF, xsd, xsdNS] at hk1
    · obtain ⟨_, w, d, hw, hd, hreq, _⟩ := hm
      injection hw with hw
      injection hd with hd
      subst hw hd
      exact absurd (hreq rfl) (by decide)

example (M : RealModel) (P : Params M) :
    ¬ ((xsdDateTimeStamp M).withXsdFacets P dateTimeStampFacetConfig).facetSpace
      (explicitTimezoneF, .str tzProhibited) := by
  rintro (⟨h, _⟩ | ⟨k, hk, hk1, hr⟩)
  · simp [boundingFacets, explicitTimezoneF, minInclusive, maxInclusive, minExclusive,
      maxExclusive, xsd, xsdNS] at h
  · simp only [dateTimeStampFacetConfig, dateTimeFacetConfig, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · simp [XsdFacet.iri, patternF, explicitTimezoneF, xsd, xsdNS] at hk1
    · simp [XsdFacet.iri, enumerationF, explicitTimezoneF, xsd, xsdNS] at hk1
    · simp [XsdFacet.iri, whiteSpaceF, explicitTimezoneF, xsd, xsdNS] at hk1
    · simp [XsdFacet.iri, assertionF, explicitTimezoneF, xsd, xsdNS] at hk1
    · obtain ⟨w, hw, he⟩ := hr
      simp [dateTimeStampFacetConfig, dateTimeFacetConfig] at hw
      subst hw
      injection he with he
      exact absurd he (by decide)

/-- pattern on a non-string type (4.3.4: "values that are denoted by literals which match"): for
any regular-expression parameter under which `r` matches "05", `(xsd:pattern, r)` on xsd:integer
contains 5, because "05" is a lexical form of 5. -/
example (M : RealModel) (P : Params M) (r : Str) (hv : P.regexValid r)
    (hm : P.regexMatches r "05".toList) :
    ((intDatatype M tInteger).withXsdFacets P integerFacetConfig).facetMap
      (patternF, .str r) (ratValue M (ratOfInt 5)) := by
  have hvs : (intDatatype M tInteger).valueSpace (ratValue M (ratOfInt 5)) := ⟨_, ⟨5, rfl, rfl⟩, rfl⟩
  exact Datatype.withXsdFacets_map (k := .pattern) (by decide) ⟨rfl, r, rfl, hv⟩
    ⟨hvs, r, "05".toList, rfl, rfl, hm⟩

end Owl2Verify.SemWeb.Full.OwlDatatypes
