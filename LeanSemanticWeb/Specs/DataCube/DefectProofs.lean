import LeanSemanticWeb.Specs.DataCube

/-!
  LeanSemanticWeb.Specs.DataCube.DefectProofs

  Lean statement of a defect in the Data Cube vocabulary document (batch d4: NDW-31).
-/

namespace LeanSemanticWeb.Specs.DataCube.DefectProofs

open LeanSemanticWeb.Specs.DataCube

/-- NDW-31 (Data Cube Example 16, with IC-4): the example declares `eg:geoDimension a
qb:DimensionProperty` with a code list and no `rdfs:range`; IC-4 ("Every dimension declared in a
qb:DataStructureDefinition must have a declared rdfs:range") is violated by the example's graph
(after normalization), and the only violated constraint is IC-4.  The example is a fragment (it
declares no data structure definition), so this shows only that the fragment, read as a data set
of its own, fails the range rule. -/
theorem ndw_31_example16_dimension_without_range :
    ask (normalize ex16) ic4 = true ∧
    (objs ex16 (eg "geoDimension") (rdfs "range")).isEmpty = true ∧
    violations dm {} (normalize ex16) = [4] := by
  decide +kernel

end LeanSemanticWeb.Specs.DataCube.DefectProofs
