import Owl2Verify.SemWeb.Full.DcTerms.Compare

/-!
  Owl2Verify.SemWeb.Full.DcTerms.CompareChecks
  The results of the slot-by-slot comparison of the DCMI Metadata Terms page (2020-01-20)
  with its four RDF schemas.  The expected values come from the two documents: the HTML page
  has 48 terms with a "Subproperty of" row (81 super-properties in all); the 2020-01-20 Turtle
  files contain no `rdfs:subPropertyOf` triple at all.  The number of text slots that differ
  only by Markdown links or double spaces (41) was established with an independent script and
  checked by hand on the saved files.  IRIs are numbers, so the IRI slot checks are by
  `decide`; text slots are checked by `rfl` (see the section on text slots).
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-- The terms with a "Subproperty of" row. -/
def subPropTerms : List TermRecord := htmlTerms.filter (!·.subPropertyOf.isEmpty)

theorem subPropTerms_count :
    subPropTerms.length = 48 ∧ (subPropTerms.flatMap (·.subPropertyOf)).length = 81 := by
  decide +kernel

/-- The 2020-01-20 schema files contain no `rdfs:subPropertyOf` triple; the current /terms/
    file has 81. -/
theorem schema2020_no_subPropertyOf :
    (schema2020.withPred rdfs_subPropertyOf).length = 0 ∧
    currentTermsSubPropertyOf.length = 81 ∧
    currentTermsSubPropertyOf.all (·.p == rdfs_subPropertyOf) = true := by
  decide +kernel

/-- IRI slots, 2020-01-20 release: the only disagreement is the missing "Subproperty of"
    information, for each of the 48 terms that have it in the HTML page.  Types of term,
    Instance Of, Subclass Of, Domain, Domain Includes, Range, Range Includes, Member Of,
    Equivalent Property and See agree for all 129 terms. -/
theorem iri_slots_2020 :
    iriDisagreements schema2020 htmlTerms = subPropTerms.map (·.iri, Slot.subPropertyOf) := by
  decide +kernel

/-- With the `rdfs:subPropertyOf` triples of the current /terms/ file, every IRI slot of every
    term agrees. -/
theorem iri_slots_current : iriDisagreements schemaCurrent htmlTerms = [] := by
  decide +kernel

/-! ### Text slots

    Long texts cannot be processed by `decide` at acceptable cost (the kernel expands string
    literals character by character), so text slots are checked by definitional equality
    (`rfl`): identical literals are equal without expansion.  Label and Definition agree byte
    for byte for all 129 terms; Comment agrees byte for byte for all terms except the 26
    listed in `commentNormalised`; Note (15 terms of /elements/1.1/) differs for all 15.  For
    these 41 slots the two texts agree after removing Markdown links and collapsing double
    spaces (`normText`); that was checked by an independent script, not in Lean. -/

set_option maxRecDepth 200000 in
theorem labels_agree_2_3 :
    (section2Terms ++ section3Terms).map (fun r => htmlText r .label) =
      (section2Terms ++ section3Terms).map (fun r => schemaText schema2020 r .label) := by rfl

set_option maxRecDepth 200000 in
theorem labels_agree_4_8 :
    (section4Terms ++ section5Terms ++ section6Terms ++ section7Terms ++ section8Terms).map
        (fun r => htmlText r .label) =
      (section4Terms ++ section5Terms ++ section6Terms ++ section7Terms ++ section8Terms).map
        (fun r => schemaText schema2020 r .label) := by rfl

set_option maxRecDepth 200000 in
theorem definitions_agree_2_3 :
    (section2Terms ++ section3Terms).map (fun r => htmlText r .definition) =
      (section2Terms ++ section3Terms).map (fun r => schemaText schema2020 r .definition) := by
  rfl

set_option maxRecDepth 200000 in
theorem definitions_agree_4_8 :
    (section4Terms ++ section5Terms ++ section6Terms ++ section7Terms ++ section8Terms).map
        (fun r => htmlText r .definition) =
      (section4Terms ++ section5Terms ++ section6Terms ++ section7Terms ++ section8Terms).map
        (fun r => schemaText schema2020 r .definition) := by rfl

/-- The 26 terms whose Comment differs from the schema's `dcterms:description` only by
    Markdown links or double spaces (independent script; see the module comment). -/
def commentNormalised : List Iri :=
  [dcterms_accrualMethod, dcterms_accrualPeriodicity, dcterms_accrualPolicy, dcterms_coverage,
   dcterms_creator, dcterms_date, dcterms_dateAccepted, dcterms_dateCopyrighted,
   dcterms_dateSubmitted, dcterms_format, dcterms_identifier, dcterms_instructionalMethod,
   dcterms_language, dcterms_relation, dcterms_rights, dcterms_type,
   dc_contributor, dc_coverage, dc_date, dc_format, dc_language, dc_subject, dc_type,
   dcmitype_Dataset, dcmitype_Image, dcmitype_MovingImage]

set_option maxRecDepth 200000 in
theorem comments_agree_2 :
    (section2Terms.filter (!commentNormalised.contains ·.iri)).map (fun r => htmlText r .comment) =
      (section2Terms.filter (!commentNormalised.contains ·.iri)).map
        (fun r => schemaText schema2020 r .comment) := by rfl

set_option maxRecDepth 200000 in
theorem comments_agree_3_8 :
    ((section3Terms ++ section4Terms ++ section5Terms ++ section6Terms ++ section7Terms ++
        section8Terms).filter (!commentNormalised.contains ·.iri)).map
        (fun r => htmlText r .comment) =
      ((section3Terms ++ section4Terms ++ section5Terms ++ section6Terms ++ section7Terms ++
        section8Terms).filter (!commentNormalised.contains ·.iri)).map
        (fun r => schemaText schema2020 r .comment) := by rfl

/-- The terms with a Note are exactly the 15 /elements/1.1/ properties, the terms with a
    Comment in the HTML page are exactly the subjects with a `dcterms:description`, and the
    26 normalised comments all belong to terms with a Comment. -/
theorem note_and_comment_presence :
    (htmlTerms.filter (·.note.isSome)).map (·.iri) = section3Terms.map (·.iri) ∧
    htmlTerms.all (fun r => r.comment.isSome ==
      !(schema2020.objs r.iri dcterms_description).isEmpty) = true ∧
    htmlTerms.all (fun r => r.note.isSome == !(schema2020.objs r.iri skos_note).isEmpty) = true ∧
    commentNormalised.all (fun i => htmlTerms.any (fun r => r.iri == i && r.comment.isSome)) =
      true := by
  decide +kernel

/-- The schema subjects that are not terms of the page are exactly the four namespace IRIs
    (the ontology headers with title, publisher and modification date). -/
theorem schema_extra_subjects :
    schema2020.subjects.filter (fun s => !(htmlTerms.map (·.iri)).contains s) =
      [u_purl_org_dc_terms, u_purl_org_dc_elements_1_1, u_purl_org_dc_dcmitype,
       u_purl_org_dc_dcam] := by
  decide +kernel

/-- Every term has exactly one `rdfs:isDefinedBy`, the IRI of its namespace (schema-only
    slot), and exactly one `dcterms:issued` date (schema-only slot). -/
theorem schema_only_slots :
    htmlTerms.all (fun r =>
      schema2020.iriObjs r.iri rdfs_isDefinedBy ==
        [match r.sec with
         | 3 => u_purl_org_dc_elements_1_1 | 7 => u_purl_org_dc_dcmitype
         | 8 => u_purl_org_dc_dcam | _ => u_purl_org_dc_terms] &&
      (schema2020.litObjs r.iri dcterms_issued).length == 1) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.DcTerms
