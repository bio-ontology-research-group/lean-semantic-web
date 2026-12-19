import LeanSemanticWeb.Specs.DcatAp.Checks
/-!
  Defect statements for the DCAT-AP module (batch d3).
-/
namespace LeanSemanticWeb.Specs.DcatAp.DefectProofs
open LeanSemanticWeb.Specs.DcatAp

/-- DCAT-AP-O5, property tables "Range" column vs the new-design shapes: the document's own
    Example 12 has no range violation under the reading that only requires an IRI or blank node
    (`RangeReading.open_`; the only table issue is the missing description), but under the
    reading that the value is typed with the range class (`RangeReading.explicit`, which is what
    the new-design shapes `sh:class` require) the endpoint URL, the place and the series are
    reported, and `shaclNew` indeed reports exactly those three class violations. The table text
    does not say which reading is meant. Uses the module's `rangeOK` / `tableIssues` readings. -/
theorem dcat_ap_o5_range_typing_ambiguous :
    ((tableIssues basicParams .open_ ex12).filter (·.kind == "range")) = [] ∧
    ((tableIssues basicParams .explicit ex12).filter (·.kind == "range")).map (·.rule) =
      ["DataService.endpointURL", "Dataset.geographicalcoverage", "Dataset.inseries"] ∧
    ((validate basicParams shaclNew ex12).filter (·.component == "sh:ClassConstraintComponent")).map
      (·.path) =
      [some (.pred "dcat:endpointURL"), some (.pred "dct:spatial"), some (.pred "dcat:inSeries")] := by
  decide +kernel

/-- DCAT-AP-O12, Example 7 and the Geonames shape: the series and the dataset of Example 7 name
    the same place with two different IRIs (`https://www.geonames.org/734077` and
    `https://sws.geonames.org/734077`, distinct terms), and the Geonames shape
    (`^https://sws.geonames.org`) accepts the second form but warns about the first form where
    it targets a Dataset (Example 13: the `www` form on datasets is warned). -/
theorem dcat_ap_o12_geonames_forms :
    ex07.contains (tr "example-ds:BeePopulation2022" "dct:spatial" "https://sws.geonames.org/734077") = true ∧
    ex07.contains (tr "example-ser:BeePopulation" "dct:spatial" "https://www.geonames.org/734077") = true ∧
    (Term.iri "https://sws.geonames.org/734077" == Term.iri "https://www.geonames.org/734077") = false ∧
    validate basicParams mdrTtl ex07 = [] ∧
    ((validate basicParams mdrTtl ex13).filter (·.severity == .warning)).length = 2 := by
  decide +kernel

end LeanSemanticWeb.Specs.DcatAp.DefectProofs
