import LeanSemanticWeb.Specs.DcTerms.CompareChecks
import LeanSemanticWeb.Specs.DcTerms.Foaf
/-!
  Defect statements for the DC Terms / FOAF module (batch d3).
-/
namespace LeanSemanticWeb.Specs.DcTerms.DefectProofs
open LeanSemanticWeb.Specs.DcTerms V

/-- The (sub-property, super-property) pairs the DCMI Terms page prints under "Subproperty of"
    (Section 2 and 3 term tables), taken from the module's transcription `htmlTerms`. -/
def pagePairs : List (Iri × Iri) :=
  htmlTerms.flatMap fun r => r.subPropertyOf.map (r.iri, ·)

/-- DC-TERMS-O1, Terms Sections 2-3 vs the 2020-01-20 schema files: each of the 81 pairs the
    page prints as "Subproperty of" is missing as a `rdfs:subPropertyOf` triple in the
    2020-01-20 schema graph, while all 81 are triples of the current /terms/ file; so the page
    and the machine-readable release disagree on every one of them. Uses only the module's
    transcription (`htmlTerms`, `schema2020`, `currentTermsSubPropertyOf`). -/
theorem dc_terms_o1_subproperty_missing_in_schema :
    pagePairs.length = 81 ∧
    pagePairs.all (fun (p, q) => !(schema2020.contains ⟨p, rdfs_subPropertyOf, .iri q⟩)) = true ∧
    pagePairs.all (fun (p, q) => currentTermsSubPropertyOf.contains ⟨p, rdfs_subPropertyOf, .iri q⟩) = true := by
  decide +kernel

/-- DC-TERMS-O8, FOAF specification property tables: each of the 22 properties whose RDF range
    is `rdfs:Literal` has no Range row in its HTML table (an empty range list in the
    transcription), so the HTML page says nothing about their range. -/
theorem dc_terms_o8_foaf_literal_range_not_in_html :
    literalRangeFoaf.length = 22 ∧
    literalRangeFoaf.all (fun p =>
      foafRdf.contains ⟨p, rdfs_range, .iri rdfs_Literal⟩ &&
      (foafHtmlTerms.filter (·.iri == p)).all (·.range.isEmpty) &&
      (foafHtmlTerms.filter (·.iri == p)).length == 1) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.DcTerms.DefectProofs
