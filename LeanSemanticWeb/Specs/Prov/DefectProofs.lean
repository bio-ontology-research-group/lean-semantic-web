import LeanSemanticWeb.Specs.Prov

/-!
  Defect statements for the PROV module (batch d14).
-/

namespace LeanSemanticWeb.Specs.Prov.DefectProofs
open LeanSemanticWeb.Specs.Prov LeanSemanticWeb.Specs.Prov.Constraints

/-- The headings of PROV-CONSTRAINTS in the table of contents (own transcription of the
    relevant entries): section number and title. -/
def contents : List (String × String) :=
  [("5.4", "Agents"), ("6.1", "Uniqueness Constraints"), ("6.2", "Event Ordering Constraints"),
   ("6.3", "Type Constraints"), ("6.4", "Impossibility constraints")]

/-- The kinds of constraints named by the introduction of Section 6 ("There are three kinds of
    constraints: uniqueness constraints, event ordering constraints, and impossibility
    constraints"; own transcription). -/
def sec6IntroKinds : List String := ["uniqueness", "event ordering", "impossibility"]

/-- The kinds named by 1.3 ("Section 6 presents four kinds of constraints": uniqueness, event
    ordering, impossibility, and type; own transcription). -/
def sec13Kinds : List String := ["uniqueness", "event ordering", "impossibility", "type"]

/-- NVOC-16, 1.3 against 6: the introductions of Section 6 list three kinds and Section 1.3 four
    (the type constraints are missing from the first list); the transcribed Section 6 has the
    four non-empty groups (uniqueness, event ordering, type, impossibility) and four numbered
    subsections 6.1-6.4 in the table of contents. -/
theorem nvoc_16_three_vs_four_kinds :
    sec6IntroKinds.length = 3 ∧ sec13Kinds.length = 4 ∧
    sec13Kinds.filter (fun k => !sec6IntroKinds.contains k) = ["type"] ∧
    (uniqueness (C := Nat)).length ≠ 0 ∧ (orderings (C := Nat)).length ≠ 0 ∧
    (typing50 natK).length ≠ 0 ∧ (impossibilities (C := Nat)).length ≠ 0 ∧
    (contents.filter (fun (n, _) => n.startsWith "6.")).length = 4 := by
  decide +kernel

/-- NVOC-16, 7.1 step "Check that none of the impossibility constraints (section 5.4) are
    violated": the table of contents has the impossibility constraints in 6.4, and 5.4 is
    "Agents" (a section of inferences). -/
theorem nvoc_16_wrong_section_number :
    contents.lookup "6.4" = some "Impossibility constraints" ∧
    contents.lookup "5.4" = some "Agents" ∧
    (contents.filter (fun (_, t) => t.startsWith "Impossib")).length = 1 ∧
    (contents.filter (fun (n, t) => n == "5.4" && t.startsWith "Impossib")).length = 0 := by
  decide +kernel

end LeanSemanticWeb.Specs.Prov.DefectProofs
