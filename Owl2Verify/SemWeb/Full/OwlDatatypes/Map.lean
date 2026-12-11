import Owl2Verify.SemWeb.Full.OwlDatatypes.Core
import Owl2Verify.SemWeb.Full.OwlDatatypes.Numbers
import Owl2Verify.SemWeb.Full.OwlDatatypes.Strings
import Owl2Verify.SemWeb.Full.OwlDatatypes.Others
import Owl2Verify.SemWeb.Full.OwlDatatypes.Time
import Owl2Verify.SemWeb.Full.OwlDatatypes.XsdFacets

/-!
# OWL 2 Datatype Maps: the OWL 2 datatype map

Assembly of "the OWL 2 datatype map, which lists the datatypes that can be used in OWL 2
ontologies" (Section 4): the 33 datatypes of Sections 4.1 to 4.8, the table of normative
constraining facets, well-formedness of every datatype, and the value-space inclusions and
disjointness statements of the section.
-/

namespace Owl2Verify.SemWeb.Full.OwlDatatypes

theorem stringDatatype_wf (M : RealModel) (P : Params M) (i : IRI) (ok : Str → Bool) :
    (stringDatatype M P i ok).WellFormed where
  lex_iff := by
    intro s
    simp only [stringDatatype]
    split
    · rename_i hc
      exact ⟨fun _ => rfl, fun _ => ⟨fun c hc' => List.all_eq_true.mp hc.1 c hc', hc.2⟩⟩
    · rename_i hc
      exact ⟨fun ⟨hx, hok⟩ => absurd ⟨List.all_eq_true.mpr hx, hok⟩ hc, fun h => by simp at h⟩
  lex_value := by
    intro s v h
    simp only [stringDatatype] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨s, rfl, fun c hc' => List.all_eq_true.mp hc.1 c hc', hc.2⟩
    · cases h
  facet_subset := fun _ _ _ h => h.2.1
  facet_outside := fun _ _ h h' => h h'.1
  minLexical_sub := fun _ h => h.elim

theorem inj_of_nodup_map {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy, hxy.symm⟩) h1
    · exact absurd (List.mem_map.mpr ⟨x, hx, hxy⟩) h1
    · exact inj_of_nodup_map f l h2 x hx y hy hxy

/-! ## The OWL 2 datatype map -/

/-- The datatypes of Section 4, in the order of the text: 4.1 (owl:real, owl:rational, xsd:decimal,
and the thirteen integer types), 4.2 (xsd:double and xsd:float, in the text's order), 4.3
(rdf:PlainLiteral and the seven XSD string types), 4.4, 4.5, 4.6, 4.7, 4.8. Every xsd: datatype
has the facet space of XML Schema (`withXsdFacets`, completion pass after review NOWL-19): the
normative facets of Section 4 plus the other facets applicable in XSD 1.1. owl:real and
owl:rational have exactly the facet space of Table 4; rdf:PlainLiteral that of its Table 1;
rdf:XMLLiteral none. -/
noncomputable def owl2Datatypes (M : RealModel) (P : Params M) : List (Datatype M) :=
  [owlReal M, owlRational M, (xsdDecimal M).withXsdFacets P decimalFacetConfig] ++
  intTypes.map (fun t => (intDatatype M t).withXsdFacets P integerFacetConfig) ++
  [(xsdDouble M P).withXsdFacets P floatFacetConfig, (xsdFloat M P).withXsdFacets P floatFacetConfig] ++
  [plainLiteral M P,
   (xsdString M P).withXsdFacets P (stringFacetConfig [wsPreserve, wsReplaceV, wsCollapseV]),
   (xsdNormalizedString M P).withXsdFacets P (stringFacetConfig [wsReplaceV, wsCollapseV]),
   (xsdToken M P).withXsdFacets P (stringFacetConfig [wsCollapseV]),
   (xsdLanguage M P).withXsdFacets P (stringFacetConfig [wsCollapseV]),
   (xsdName M P).withXsdFacets P (stringFacetConfig [wsCollapseV]),
   (xsdNCName M P).withXsdFacets P (stringFacetConfig [wsCollapseV]),
   (xsdNMTOKEN M P).withXsdFacets P (stringFacetConfig [wsCollapseV])] ++
  [(xsdBoolean M).withXsdFacets P booleanFacetConfig] ++
  [(xsdHexBinary M P).withXsdFacets P binaryFacetConfig,
   (xsdBase64Binary M P).withXsdFacets P binaryFacetConfig] ++
  [(xsdAnyURI M P).withXsdFacets P anyURIFacetConfig] ++
  [(xsdDateTime M).withXsdFacets P dateTimeFacetConfig,
   (xsdDateTimeStamp M).withXsdFacets P dateTimeStampFacetConfig] ++ [rdfXMLLiteral M P]

/-- The IRIs listed in Section 4, verbatim and in order. -/
def owl2DatatypeIRIs : List IRI :=
  [owl "real", owl "rational", xsd "decimal", xsd "integer", xsd "nonNegativeInteger",
   xsd "nonPositiveInteger", xsd "positiveInteger", xsd "negativeInteger", xsd "long", xsd "int",
   xsd "short", xsd "byte", xsd "unsignedLong", xsd "unsignedInt", xsd "unsignedShort",
   xsd "unsignedByte", xsd "double", xsd "float", rdf "PlainLiteral", xsd "string",
   xsd "normalizedString", xsd "token", xsd "language", xsd "Name", xsd "NCName", xsd "NMTOKEN",
   xsd "boolean", xsd "hexBinary", xsd "base64Binary", xsd "anyURI", xsd "dateTime",
   xsd "dateTimeStamp", rdf "XMLLiteral"]

/-- The datatypes of the translation are exactly the 33 IRIs listed in Section 4. -/
theorem owl2Datatypes_iris (M : RealModel) (P : Params M) :
    (owl2Datatypes M P).map (·.iri) = owl2DatatypeIRIs := rfl

theorem owl2Datatypes_length (M : RealModel) (P : Params M) : (owl2Datatypes M P).length = 33 := rfl

theorem owl2DatatypeIRIs_nodup : owl2DatatypeIRIs.Nodup := by decide

/-- Every datatype of the OWL 2 datatype map is well-formed in the sense of `Datatype.WellFormed`. -/
theorem owl2Datatypes_wf (M : RealModel) (P : Params M) : ∀ D ∈ owl2Datatypes M P, D.WellFormed := by
  intro D hD
  simp only [owl2Datatypes, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hD
  rcases hD with ((((((((h | h | h) | ⟨t, _, h⟩) | (h | h)) | (h | h | h | h | h | h | h | h)) | h) |
    (h | h)) | h) | (h | h)) | h
  · subst h; exact owlReal_wf M
  · subst h; exact owlRational_wf M
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (xsdDecimal_wf M)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (intDatatype_wf M t)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (floatDatatype_wf _ _ _ _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (floatDatatype_wf _ _ _ _ _)
  · subst h; exact plainLiteral_wf M P
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (stringDatatype_wf M P _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (xsdBoolean_wf M)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (binaryDatatype_wf M P _ _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (binaryDatatype_wf M P _ _ _)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (xsdAnyURI_wf M P)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (xsdDateTime_wf M)
  · subst h; exact Datatype.withXsdFacets_wf _ _ _ (xsdDateTimeStamp_wf M)
  · subst h; exact rdfXMLLiteral_wf M P

/-- "A set of datatypes supported by a reasoner is called a datatype map": the OWL 2 datatype map. -/
noncomputable def owl2DatatypeMap (M : RealModel) (P : Params M) : DatatypeMap M where
  datatypes := owl2Datatypes M P
  wellFormed := owl2Datatypes_wf M P
  iris_distinct := by
    have hn : ((owl2Datatypes M P).map (·.iri)).Nodup := by
      rw [owl2Datatypes_iris]; exact owl2DatatypeIRIs_nodup
    intro D hD E hE h
    exact inj_of_nodup_map (·.iri) _ hn D hD E hE h

/-! ## Normative constraining facets (Section 4)

"For all these datatypes, this section lists the normative constraining facets that OWL 2
implementations MUST support." -/

/-- The normative facets of Section 4 as stated in the text (per datatype, in the order of the
text). -/
def owl2NormativeFacets : List (IRI × List IRI) :=
  [(owl "real", boundingFacets), (owl "rational", boundingFacets), (xsd "decimal", boundingFacets)] ++
  (intTypes.map (fun t => (xsd t.name, boundingFacets))) ++
  [(xsd "double", boundingFacets), (xsd "float", boundingFacets),
   (rdf "PlainLiteral", [lengthF, minLengthF, maxLengthF, patternF, langRangeF])] ++
  ([ "string", "normalizedString", "token", "language", "Name", "NCName", "NMTOKEN"].map
    (fun n => (xsd n, [lengthF, minLengthF, maxLengthF, patternF]))) ++
  [(xsd "boolean", []),
   (xsd "hexBinary", [minLengthF, maxLengthF, lengthF]),
   (xsd "base64Binary", [minLengthF, maxLengthF, lengthF]),
   (xsd "anyURI", [minLengthF, maxLengthF, lengthF, patternF]),
   (xsd "dateTime", boundingFacets), (xsd "dateTimeStamp", boundingFacets),
   (rdf "XMLLiteral", [])]

theorem owl2Datatypes_normativeFacets (M : RealModel) (P : Params M) :
    (owl2Datatypes M P).map (fun D => (D.iri, D.normativeFacets)) = owl2NormativeFacets := rfl

/-- The datatypes without normative facets (Sections 4.4 and 4.8): the facet space of the
normative-facet part of xsd:boolean is empty, and rdf:XMLLiteral (RDF Concepts 2004 defines no
facets) has an empty facet space. In the OWL 2 datatype map, xsd:boolean does carry the
non-normative XSD facets pattern, whiteSpace and assertions (`booleanFacetConfig`). -/
theorem boolean_xml_no_facets (M : RealModel) (P : Params M) :
    (∀ f, ¬ (xsdBoolean M).facetSpace f) ∧ (∀ f, ¬ (rdfXMLLiteral M P).facetSpace f) :=
  ⟨fun _ h => h, fun _ h => h⟩

/-! ## Value-space relations stated in Section 4 -/

/-- Section 4.1: "The value space of owl:rational ... is a subset of the value space of owl:real,
and it contains the value space of xsd:decimal (and thus of all xsd: numeric datatypes listed
above as well)." -/
theorem section41_inclusions (M : RealModel) (t : IntType) :
    (∀ v, (owlRational M).valueSpace v → (owlReal M).valueSpace v) ∧
    (∀ v, (xsdDecimal M).valueSpace v → (owlRational M).valueSpace v) ∧
    (∀ v, (intDatatype M tInteger).valueSpace v → (xsdDecimal M).valueSpace v) ∧
    (∀ v, (intDatatype M t).valueSpace v → (intDatatype M tInteger).valueSpace v) :=
  ⟨rational_sub_real M, decimal_sub_rational M, integer_sub_decimal M, intType_sub_integer M t⟩

/-- Section 4.2: float, double, decimal and real have pairwise disjoint value spaces: no data value
belongs to two of them. -/
theorem section42_disjoint (M : RealModel) (P : Params M) (v : DataValue M) :
    ¬ ((xsdFloat M P).valueSpace v ∧ (xsdDouble M P).valueSpace v) ∧
    ¬ ((xsdFloat M P).valueSpace v ∧ (xsdDecimal M).valueSpace v) ∧
    ¬ ((xsdDouble M P).valueSpace v ∧ (xsdDecimal M).valueSpace v) ∧
    ¬ ((xsdFloat M P).valueSpace v ∧ (owlReal M).valueSpace v) ∧
    ¬ ((xsdDouble M P).valueSpace v ∧ (owlReal M).valueSpace v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, rfl, _⟩, ⟨y, h, _⟩⟩; cases h
  · rintro ⟨⟨x, rfl, _⟩, ⟨q, _, h⟩⟩; cases h
  · rintro ⟨⟨x, rfl, _⟩, ⟨q, _, h⟩⟩; cases h
  · rintro ⟨⟨x, rfl, _⟩, ⟨y, h⟩⟩; cases h
  · rintro ⟨⟨x, rfl, _⟩, ⟨y, h⟩⟩; cases h

/-- Section 4.3: "the value spaces of all of these datatypes are contained in the value space of
rdf:PlainLiteral". -/
theorem section43_contained (M : RealModel) (P : Params M) :
    ∀ D ∈ [xsdString M P, xsdNormalizedString M P, xsdToken M P, xsdLanguage M P, xsdName M P,
           xsdNCName M P, xsdNMTOKEN M P], ∀ v, D.valueSpace v → (plainLiteral M P).valueSpace v := by
  intro D hD v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact stringDatatype_sub_plainLiteral M P _ _ v hv

/-- Section 4.5: "the value spaces of these two datatypes are disjoint". -/
theorem section45_disjoint (M : RealModel) (P : Params M) (v : DataValue M) :
    ¬ ((xsdHexBinary M P).valueSpace v ∧ (xsdBase64Binary M P).valueSpace v) := by
  rintro ⟨⟨o, rfl, _⟩, ⟨p, h, _⟩⟩; cases h

/-- Section 4.6: "the value spaces of xsd:anyURI and xsd:string are disjoint". -/
theorem section46_disjoint (M : RealModel) (P : Params M) (v : DataValue M) :
    ¬ ((xsdAnyURI M P).valueSpace v ∧ (xsdString M P).valueSpace v) := by
  rintro ⟨⟨s, rfl, _⟩, ⟨t, h, _⟩⟩; cases h

/-! ## The earlier fragment re-derived against the full model

Earlier audit module `Owl2Verify.SemWeb.OwlStructural` (report `audit/semweb/owl-structural.md`):
the "checked and found sound" items for Section 4 and finding OWLSTRUCT-3 (the facet-to-value
mapping must be indexed by the datatype). -/

/-- Section 4.2 / earlier `float_zeros`: +0 and -0 are equal, but not identical; both are in the
value space of xsd:float; so a functional property with both values has two values, while both
values are in the datatype restriction `[-1, 1]`: `x = -1 or x > -1` and `x = 1 or x < 1` via the
facet-to-value mapping of xsd:float. -/
theorem float_zeros_in_full_model (M : RealModel) (P : Params M) :
    (xsdFloat M P).valueSpace (.float .pzero) ∧ (xsdFloat M P).valueSpace (.float .nzero) ∧
    DataValue.eqv (M := M) (.float .pzero) (.float .nzero) ∧
    (DataValue.float FloatVal.pzero : DataValue M) ≠ DataValue.float FloatVal.nzero := by
  refine ⟨⟨_, rfl, trivial⟩, ⟨_, rfl, trivial⟩, trivial, ?_⟩
  intro h; cases h

/-- Earlier `float_nan`: NaN is identical to itself but not equal to itself. -/
theorem float_nan_in_full_model (M : RealModel) :
    ¬ DataValue.eqv (M := M) (.float .nan) (.float .nan) ∧
    (DataValue.float FloatVal.nan : DataValue M) = DataValue.float FloatVal.nan :=
  ⟨fun h => h, rfl⟩

/-- Earlier `dateTime_spec_example` for the datatype xsd:dateTime itself: the facet pair
`(xsd:minInclusive, "1956-01-01T04:00:00-05:00")` maps to a set that contains the value of
`"1956-01-01T10:00:00Z"`. -/
theorem dateTime_example_in_full_model (M : RealModel) :
    (xsdDateTime M).facetMap (minInclusive, .dateTime lower1956) (.dateTime ⟨1956, 1, 1, 10, 0, 0, some 0⟩) := by
  refine ⟨⟨by simp [boundingFacets], ?_⟩, ?_, ?_⟩
  · exact ⟨lower1956, rfl, DateTimeVal.validB_sound _ (by decide)⟩
  · exact ⟨_, rfl, DateTimeVal.validB_sound _ (by decide)⟩
  · exact Or.inl ⟨rfl, Or.inr (show lower1956.lt ⟨1956, 1, 1, 10, 0, 0, some 0⟩ from by decide)⟩

/-- OWLSTRUCT-3 in the full model: the facet-to-value mapping is per datatype. The pair
`(xsd:minInclusive, 5)` is mapped by owl:real to a set that contains 11/2, and by xsd:integer to a
set that does not (11/2 is not an integer), so no single mapping `FS` independent of the datatype
serves both. In `Datatype` the mapping is a field of each datatype, so the reading of Section 4
("Each such pair is mapped to a subset of the value space of the datatype") is satisfiable. -/
theorem facetMap_depends_on_datatype :
    (owlReal ratModel).facetMap (minInclusive, ratValue ratModel 5) (ratValue ratModel (Rat.divInt 11 2)) ∧
    ¬ (intDatatype ratModel tInteger).facetMap (minInclusive, ratValue ratModel 5)
        (ratValue ratModel (Rat.divInt 11 2)) := by
  constructor
  · refine ⟨⟨by simp [boundingFacets], (5 : Rat), rfl⟩, ⟨Rat.divInt 11 2, rfl⟩, ?_⟩
    left; exact ⟨rfl, Or.inr ((ratValue_lt 5 (Rat.divInt 11 2)).2 (by decide))⟩
  · rintro ⟨_, ⟨q, ⟨i, _, hq⟩, h⟩, _⟩
    have h' : q = Rat.divInt 11 2 := by
      have := congrArg (fun v => match v with | DataValue.real x => some x | _ => none) h
      exact (by simpa [ratValue, ratModel] using this : Rat.divInt 11 2 = q).symm
    subst h'
    have h3 := congrArg Rat.den hq
    have h1 : (ratOfInt i).den = 1 := by simp [ratOfInt, Rat.den_divInt]
    have h2 : (Rat.divInt 11 2).den = 2 := by decide
    rw [h1, h2] at h3
    exact absurd h3 (by decide)

/-! ## Conformance requirements concerning datatypes (OWL 2 Conformance, Section 2.2.1)

Section 4 does not refer to the conformance document, but the conformance document refers to
Section 4: an entailment checker "MUST provide a means to determine any limits it has on datatype
lexical forms" and "MUST return Error if an input document uses datatypes that are not supported by
its datatype map or datatype lexical forms that exceed any limits it has on datatype lexical forms".
Modelled: an implementation is given by the lexical forms it supports per datatype IRI. -/

/-- The lexical forms an implementation supports, per datatype IRI (its "limits on datatype
lexical forms"). -/
abbrev LexicalSupport := IRI → Str → Prop

/-- The implementation respects Section 4: for each datatype of the map it supports at least the
required lexical forms and only lexical forms of the datatype. -/
def ConformantSupportOf {M : RealModel} (m : DatatypeMap M) (sup : LexicalSupport) : Prop :=
  ∀ D ∈ m.datatypes, D.ConformantSupport (sup D.iri)

/-- Conformance 2.2.1: "MUST return Error if an input document uses datatypes that are not
supported by its datatype map or datatype lexical forms that exceed any limits it has on datatype
lexical forms". The literal is given by the datatype IRI and the lexical form. -/
def MustReturnError {M : RealModel} (m : DatatypeMap M) (sup : LexicalSupport) (lit : IRI × Str) : Prop :=
  (∀ D ∈ m.datatypes, D.iri ≠ lit.1) ∨ (∃ D ∈ m.datatypes, D.iri = lit.1 ∧ ¬ sup D.iri lit.2)

/-- A conformant implementation never has to return Error for a lexical form that Section 4 requires
it to support. -/
theorem no_error_for_required_lexical_forms {M : RealModel} (m : DatatypeMap M) (sup : LexicalSupport)
    (hc : ConformantSupportOf m sup) (D : Datatype M) (hD : D ∈ m.datatypes) (s : Str)
    (hs : D.minLexical s) : ¬ MustReturnError m sup (D.iri, s) := by
  rintro (h | ⟨E, hE, hi, hn⟩)
  · exact h D hD rfl
  · have := m.iris_distinct E hE D hD hi
    subst this
    exact hn ((hc E hE).1 s hs)

/-- The full-support implementation (all lexical forms of every datatype) is conformant. -/
theorem full_support_conformant {M : RealModel} (m : DatatypeMap M) :
    ConformantSupportOf m (fun i s => ∃ D ∈ m.datatypes, D.iri = i ∧ D.lexicalSpace s) := by
  intro D hD
  refine ⟨fun s hs => ⟨D, hD, rfl, (m.wellFormed D hD).minLexical_sub s hs⟩, ?_⟩
  rintro s ⟨E, hE, hi, hs⟩
  have := m.iris_distinct E hE D hD hi
  subst this
  exact hs

end Owl2Verify.SemWeb.Full.OwlDatatypes
