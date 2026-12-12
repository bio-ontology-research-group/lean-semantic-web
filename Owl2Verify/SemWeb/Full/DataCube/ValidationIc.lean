import Owl2Verify.SemWeb.Full.DataCube.ValidationVocab

/-!
  Owl2Verify.SemWeb.Full.DataCube.ValidationIc

  Checks of the integrity constraints IC-0 to IC-21 (section 11): the minimal good cubes and
  one minimal violating graph per constraint, as kernel-checked theorems.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-- The datatype map of the checks. -/
abbrev dm : DatatypeMap := xsdDatatypeMap

/-! ## Good cubes -/

theorem baseCube_wellFormed : wellFormed dm {} baseCube = true := by decide +kernel
theorem baseCube_datatypes : datatypesCovered dm baseCube = true := by decide +kernel
theorem measureDimCube_wellFormed : wellFormed dm {} measureDimCube = true := by decide +kernel
theorem hierCube_wellFormed : wellFormed dm {} hierCube = true := by decide +kernel
theorem hierCubeInv_wellFormed : wellFormed dm {} hierCubeInv = true := by decide +kernel
theorem schemeCube_wellFormed : wellFormed dm {} schemeCube = true := by decide +kernel
theorem collectionCube_wellFormed : wellFormed dm {} collectionCube = true := by decide +kernel

/-! ## One violating graph per constraint: exactly that constraint is violated -/

theorem ic0_violation : violations dm {} v0 = [0] := by decide +kernel
theorem ic1_violation : violations dm {} v1 = [1] := by decide +kernel
theorem ic1_violation_two : violations dm {} v1b = [1] := by decide +kernel
theorem ic2_violation : violations dm {} v2 = [2] := by decide +kernel
theorem ic2_violation_two : violations dm {} v2b = [2] := by decide +kernel
theorem ic3_violation : violations dm {} v3 = [3] := by decide +kernel
theorem ic4_violation : violations dm {} v4 = [4] := by decide +kernel
theorem ic5_violation : violations dm {} v5 = [5] := by decide +kernel
theorem ic6_violation : violations dm {} v6 = [6] := by decide +kernel
theorem ic7_violation : violations dm {} v7 = [7] := by decide +kernel
theorem ic8_violation : violations dm {} v8 = [8] := by decide +kernel
theorem ic9_violation : violations dm {} v9 = [9] := by decide +kernel
theorem ic9_violation_two : violations dm {} v9b = [9] := by decide +kernel
theorem ic10_violation : violations dm {} v10 = [10] := by decide +kernel
theorem ic11_violation : violations dm {} v11 = [11] := by decide +kernel
theorem ic12_violation : violations dm {} v12 = [12] := by decide +kernel
theorem ic13_violation : violations dm {} v13 = [13] := by decide +kernel
theorem ic14_violation : violations dm {} v14 = [14] := by decide +kernel
theorem ic15_violation : violations dm {} v15 = [15] := by decide +kernel
theorem ic16_violation : violations dm {} v16 = [16] := by decide +kernel
/-- IC-17 under the lenient reading of `HAVING` (select aliases visible, as in Jena and RDF4J);
under SPARQL 1.1 as written the query finds nothing (`ic17_strict_reading`, Observation 11). -/
theorem ic17_violation : violations dm lenientCfg v17 = [17] := by decide +kernel
theorem ic18_violation : violations dm {} v18 = [18] := by decide +kernel
theorem ic19_violation : violations dm {} v19 = [19] := by decide +kernel
theorem ic19_violation_collection : violations dm {} v19b = [19] := by decide +kernel
theorem ic20_violation : violations dm {} v20 = [20] := by decide +kernel
theorem ic21_violation : violations dm {} v21 = [21] := by decide +kernel

end Owl2Verify.SemWeb.Full.DataCube
