import LeanSemanticWeb.Specs.ProvN.Dictionary
/-!
  Defect statements for the PROV-N / PROV-Dictionary module (batch d3).
-/
namespace LeanSemanticWeb.Specs.ProvN.DefectProofs
open LeanSemanticWeb.Specs.ProvN LeanSemanticWeb.Specs.ProvN.Dictionary

/-- PROV-N-O23, PROV-Dictionary Section 4 productions [2] and [3], Examples 8 and 9: read
    literally (`(optionalIdentifier ";")?`, where PROV-N's `optionalIdentifier` already ends in
    ";"), the first expression of Example 8 (`prov:derivedByInsertionFrom(id; d1, d, ...)`) and
    of Example 9 (`prov:derivedByRemovalFrom(id; d3, d, ...)`) are not accepted, while the
    document's other expressions are; an identifier needs two semicolons (`id;;`), which no
    example uses. Under the repaired reading (`IdReading.repaired`, the module's) both parse. -/
theorem prov_n_o23_double_semicolon :
    parseD .literal "prov:derivedByInsertionFrom(id; d1, d, {(\"k1\", e1), (\"k2\", e2)}, [])" = none ∧
    (parseD .repaired "prov:derivedByInsertionFrom(id; d1, d, {(\"k1\", e1), (\"k2\", e2)}, [])").isSome = true ∧
    parseD .literal "prov:derivedByRemovalFrom(id; d3, d, {\"k1\", \"k2\"}, [])" = none ∧
    (parseD .repaired "prov:derivedByRemovalFrom(id; d3, d, {\"k1\", \"k2\"}, [])").isSome = true ∧
    (parseD .literal "prov:derivedByInsertionFrom(id;; d1, d, {(\"k1\", e1)})").isSome = true ∧
    (parseD .literal "prov:derivedByRemovalFrom(id;; d3, d, {\"k1\"})").isSome = true := by
  decide +kernel

/-- PROV-N-O8, Table 1: the namespace printed for `xsd` (`http://www.w3.org/2000/10/XMLSchema#`)
    is not the XML Schema datatype namespace (`http://www.w3.org/2001/XMLSchema#`, the value of
    the module's erratum n-1 constant, which is not from Table 1 itself); so with the table as
    printed `xsd:int` and `xsd:string`, which PROV-N Section 3.7.3 uses for INT_LITERAL and
    STRING_LITERAL, expand to IRIs that are not the XSD datatypes. -/
theorem prov_n_o8_xsd_namespace :
    xsdNamespaceAsPublished = "http://www.w3.org/2000/10/XMLSchema#" ∧
    xsdNamespaceAsPublished ≠ xsdNamespace ∧
    xsdNamespaceAsPublished ++ "int" ≠ xsdNamespace ++ "int" ∧
    xsdNamespaceAsPublished ++ "string" ≠ xsdNamespace ++ "string" := by
  decide +kernel

end LeanSemanticWeb.Specs.ProvN.DefectProofs
