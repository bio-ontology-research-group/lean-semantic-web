import LeanSemanticWeb.Specs.Skos

/-!
  Defect statements for the SKOS / SKOS-XL module (batch d9): NVOC-4, NVOC-6, NVOC-7, VOC-4.
  (VOC-2 concerns PROV-O and is covered by existing theorems of the Prov module.)
-/

namespace LeanSemanticWeb.Specs.Skos.DefectProofs

open LeanSemanticWeb.Specs.Skos

/-! ### NVOC-4: Appendix A, label of `skos:hasTopConcept` -/

/-- The `rdfs:label` of `skos:hasTopConcept` in the namespace file `skos.rdf`
(`<rdfs:label xml:lang="en">has top concept</rdfs:label>`), read from the file directly:
a helper defined here, not part of the module's transcription. -/
def fileLabelHasTopConcept : String := "has top concept"

/-- NVOC-4 (SKOS Appendix A): the printed "Label:" of `skos:hasTopConcept` is the bare word
"label"; it differs from the namespace file's label "has top concept", and it is the only
entry of the Appendix A tables whose label is that word.  Depends on
`fileLabelHasTopConcept` (read from the file). -/
theorem nvoc_4_hasTopConcept_label :
    SkosV.appendixALabel .hasTopConcept = "label" ∧
    SkosV.appendixALabel .hasTopConcept ≠ fileLabelHasTopConcept ∧
    ((appendixA1 ++ appendixA2).filter (fun e => e.label == "label")).map AEntry.term =
      [Voc.skos .hasTopConcept] := by
  refine ⟨rfl, by decide, ?_⟩
  decide +kernel

/-! ### NVOC-6: Section 5.6.3 sends the reader to the wrong appendix -/

/-- Titles of the appendices, from the table of contents of the REC (helper defined here). -/
def appendixTitle : String → String
  | "A" => "SKOS Properties and Classes"
  | "B" => "SKOS eXtension for Labels (SKOS-XL)"
  | _ => ""

/-- NVOC-6 (SKOS 5.6.3): "The SKOS eXtension for Labels defined in Appendix A": the terms of
SKOS-XL (all six) are entries of the SKOS-XL schema overview (`appendixB5`, Appendix B) and of
no entry of Appendix A's tables, and the title "SKOS eXtension for Labels" belongs to Appendix B,
not to A.  Depends on `appendixTitle` (from the table of contents). -/
theorem nvoc_6_skosxl_is_appendix_B :
    (XlV.all.all fun v => (appendixB5.map AEntry.term).contains (Voc.xl v)) = true ∧
    (XlV.all.all fun v => !((appendixA1 ++ appendixA2).map AEntry.term).contains (Voc.xl v)) = true ∧
    (appendixTitle "A").startsWith "SKOS eXtension for Labels" = false ∧
    (appendixTitle "B").startsWith "SKOS eXtension for Labels" = true := by
  decide +kernel

/-! ### NVOC-7: integrity conditions printed among definitions -/

/-- The heading under which each statement is printed in the REC (helper defined here, from the
saved text): S9 in 4.4, S13 and S14 in 5.4, S27 in 8.4, S37 in 9.4, S46 in 10.4, all headed
"Integrity Conditions"; S48 in B.2.2 and S58 in B.3.2, both headed
"Class and Property Definitions". -/
def printedHeading : Nat → String
  | 9 | 13 | 14 | 27 | 37 | 46 => "Integrity Conditions"
  | 48 | 58 => "Class and Property Definitions"
  | _ => ""

/-- NVOC-7 (SKOS S48, S58): of the eight statements the module classes as integrity conditions
(by the 2013 erratum), exactly S48 and S58 are printed under a definitions heading, not under
"Integrity Conditions".  Depends on `printedHeading` (from the saved text). -/
theorem nvoc_7_integrity_among_definitions :
    integrityNumbers.filter (fun n => printedHeading n != "Integrity Conditions") = [48, 58] := by
  decide +kernel

/-! ### VOC-4: the SKOS-XL RDF file and S58 -/

/-- The axioms of the normative file `skos-xl.rdf` that carry an `Sn` comment, as
(comment number, axiom) pairs, in file order (helper transcribed here from the file
http://www.w3.org/TR/skos-reference/skos-xl.rdf; the module does not transcribe the file). -/
def xlFileAxioms : List (Nat × Axiom) :=
  [ (47, isInst (.xl .Label) (.owl .Class)),
    (48, disjC (.xl .Label) (.skos .Concept)),
    (48, disjC (.xl .Label) (.skos .Collection)),
    (48, disjC (.xl .Label) (.skos .ConceptScheme)),
    (52, .exactlyOne (.xl .Label) (.xl .literalForm)),
    (49, isInst (.xl .literalForm) (.owl .DatatypeProperty)),
    (50, domOf (.xl .literalForm) (.xl .Label)),
    (53, isInst (.xl .prefLabel) (.owl .ObjectProperty)),
    (54, rngOf (.xl .prefLabel) (.xl .Label)),
    (53, isInst (.xl .altLabel) (.owl .ObjectProperty)),
    (54, rngOf (.xl .altLabel) (.xl .Label)),
    (53, isInst (.xl .hiddenLabel) (.owl .ObjectProperty)),
    (54, rngOf (.xl .hiddenLabel) (.xl .Label)),
    (58, isInst (.xl .labelRelation) (.owl .ObjectProperty)),
    (59, domOf (.xl .labelRelation) (.xl .Label)),
    (60, rngOf (.xl .labelRelation) (.xl .Label)),
    (61, isInst (.xl .labelRelation) (.owl .SymmetricProperty)) ]

/-- The conditions the file's header lists as "not expressed formally". -/
def xlFileHeaderNotFormal : List Nat := [51, 55, 56, 57]

/-- VOC-4 (SKOS-XL RDF file, normative per Appendix C.5): (1) the three disjointness axioms of
S58 are not among the file's axioms and 58 is not in its header list of omitted conditions;
(2) the file's comments `S58` to `S61` are on exactly the axioms that the REC numbers S59 to
S62 (every one of them one too low).  Depends on the transcription `xlFileAxioms` made here
from the file. -/
theorem voc_4_xl_file_s58 :
    (S58.axioms.all fun a => !(xlFileAxioms.map (·.2)).contains a) = true ∧
    !(xlFileHeaderNotFormal.contains 58) = true ∧
    (xlFileAxioms.filter (fun p => p.1 ≥ 58)).all
      (fun p => ((skosXLStatements.filter fun s => s.num == p.1 + 1).any fun s => s.axioms.contains p.2)) = true ∧
    (xlFileAxioms.filter (fun p => p.1 ≥ 58)).map (·.1) = [58, 59, 60, 61] := by
  decide +kernel

end LeanSemanticWeb.Specs.Skos.DefectProofs
