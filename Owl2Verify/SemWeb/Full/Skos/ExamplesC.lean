import Owl2Verify.SemWeb.Full.Skos.ExamplesA

/-!
  Owl2Verify.SemWeb.Full.Skos.ExamplesC
  Checks added in the completion pass (December 2026): the stated consequences of the notes
  of Sections 8.4, 8.6.2 and 10.4, language tags compared up to case (Section 5.1 with
  [RDF-CONCEPTS] 6.5 and BCP 47), and the RDF 1.1 reading of "RDF plain literal" (S12).
  Expected results come from the text quoted in each doc comment.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Skos

/-! ## Section 8.6.2 -/

/-- Section 8.6.2: "Because skos:broader, skos:narrower and skos:related are each
    sub-properties of skos:semanticRelation, the graph in example 26 above entails that <A>,
    <B> and <C> are each instances of skos:Concept."  Only Example 25 mentions <C>
    (Observation 3); for Example 25 the three entailments hold. -/
theorem ex25_entails_concepts :
    Entails ex25 [isA eA (K .Concept), isA eB (K .Concept), isA eC (K .Concept)] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-- Section 8.6.2, read literally for Example 26: <A> and <B> are instances of skos:Concept by
    the domain and range of skos:semanticRelation (found in the closure, not merely because
    Example 26 is not consistent). -/
theorem ex26_entails_concepts : Entails ex26 [isA eA (K .Concept), isA eB (K .Concept)] :=
  entails_of_mem_closure 3 (by decide +kernel)

/-! ## Notes of Sections 8.4 and 10.4 (see also `related_disjoint_narrowerTransitive`) -/

/-- Section 8.4: "skos:related is therefore also disjoint with skos:narrowerTransitive." -/
theorem related_narrowerTransitive_not_consistent :
    ¬ Consistent [tr eA (.skos .related) eB, tr eA (.skos .narrowerTransitive) eB] :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- Section 10.4: "skos:exactMatch is therefore also disjoint with skos:narrowMatch." -/
theorem exactMatch_narrowMatch_not_consistent :
    ¬ Consistent [tr eA (.skos .exactMatch) eB, tr eA (.skos .narrowMatch) eB] :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-! ## Language tags up to case (Section 5.1, S14) -/

/-- [RDF-CONCEPTS] 6.5: tags are "normalized to lowercase", so "x"@EN and "x"@en are the same
    plain literal in every interpretation. -/
theorem plain_tag_case {Res : Type} (I : Interp Res) (A : Nat → Res) :
    I.iT A (litL "x" "EN") = I.iT A (litL "x" "en") :=
  I.iPlain_case _ _ _ (by decide +kernel)

/-- S14: "A resource has no more than one value of skos:prefLabel per language tag": "love"@en
    and "luv"@EN have the same tag (BCP 47 tags are case-insensitive), so the graph is not
    consistent. -/
theorem s14_tag_case_not_consistent :
    ¬ Consistent [tr eA (.skos .prefLabel) (litL "love" "en"),
      tr eA (.skos .prefLabel) (litL "luv" "EN")] :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- "love"@en and "love"@EN are one value: S14 is not violated. -/
theorem s14_tag_case_same_consistent :
    Consistent [tr eA (.skos .prefLabel) (litL "love" "en"),
      tr eA (.skos .prefLabel) (litL "love" "EN")] :=
  consistent_of_closure [] 3 (by decide +kernel)

/-- S13 (prefLabel and altLabel are disjoint) as in Example 13, with the tag of the alternative
    label written "EN": still the same literal, still not consistent. -/
theorem ex13_tag_case_not_consistent :
    ¬ Consistent [tr eLove (.skos .prefLabel) (litL "love" "en"),
      tr eLove (.skos .altLabel) (litL "love" "EN")] :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- "EN-gb" and "en-US" are different tags (only case is ignored), so two preferred labels
    with these tags are consistent with S14. -/
theorem s14_region_tags_consistent :
    Consistent [tr eA (.skos .prefLabel) (litL "colour" "EN-gb"),
      tr eA (.skos .prefLabel) (litL "color" "en-US")] :=
  consistent_of_closure [] 3 (by decide +kernel)

/-! ## RDF 1.1 reading of "RDF plain literal" (S12) -/

/-- S12 under RDF 1.1: "love"^^xsd:string is a simple literal, hence in the range of
    skos:prefLabel. -/
theorem s12_xsdString_consistent :
    Consistent [tr eA (.skos .prefLabel) (Lit11.xsdString "love").toTerm] :=
  consistent_of_closure [] 3 (by decide +kernel)

/-- S14 (erratum: "no more than one value of skos:prefLabel without language tag") under RDF
    1.1: "love" and "luv"^^xsd:string are two untagged values. -/
theorem s14_xsdString_not_consistent :
    ¬ Consistent [tr eA (.skos .prefLabel) (Lit11.simple "love").toTerm,
      tr eA (.skos .prefLabel) (Lit11.xsdString "luv").toTerm] :=
  not_consistent_of_clashes 3 (by decide +kernel)

/-- A literal of another datatype is not an RDF plain literal (S12; this relies on the
    modelling assumption `Interp.plain_ne_typed`, see the coverage file). -/
theorem s12_otherDatatype_not_consistent :
    ¬ Consistent [tr eA (.skos .prefLabel) (Lit11.other "love" eMyNotationDatatype).toTerm] :=
  not_consistent_of_clashes 3 (by decide +kernel)

end Owl2Verify.SemWeb.Full.Skos
