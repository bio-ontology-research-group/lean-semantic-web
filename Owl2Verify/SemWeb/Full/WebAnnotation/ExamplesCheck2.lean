import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
/-!
# Checks of the model's examples 12 to 22

For each example `exN`: `exN_must` (the MUST-level clauses the JSON check reports) and `exN_agree`
(the JSON check and the check over the RDF graph made by `toGraph` report the same clauses).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

theorem ex12_must : mustOf (checkJson PT ex12) = [] := by decide +kernel
theorem ex12_agree : agrees PT ex12 = true := by decide +kernel
theorem ex13_must : mustOf (checkJson PT ex13) = [] := by decide +kernel
theorem ex13_agree : agrees PT ex13 = true := by decide +kernel
theorem ex14_must : mustOf (checkJson PT ex14) = [] := by decide +kernel
theorem ex14_agree : agrees PT ex14 = true := by decide +kernel
theorem ex15_must : mustOf (checkJson PT ex15) = [] := by decide +kernel
theorem ex15_agree : agrees PT ex15 = true := by decide +kernel
theorem ex16_must : mustOf (checkJson PT ex16) = [] := by decide +kernel
theorem ex16_agree : agrees PT ex16 = true := by decide +kernel
theorem ex17_must : mustOf (checkJson PT ex17) = [] := by decide +kernel
theorem ex17_agree : agrees PT ex17 = true := by decide +kernel
theorem ex18_must : mustOf (checkJson PT ex18) = [] := by decide +kernel
theorem ex18_agree : agrees PT ex18 = true := by decide +kernel
theorem ex19_must : mustOf (checkJson PT ex19) = [] := by decide +kernel
theorem ex19_agree : agrees PT ex19 = true := by decide +kernel
theorem ex20_must : mustOf (checkJson PT ex20) = [] := by decide +kernel
theorem ex20_agree : agrees PT ex20 = true := by decide +kernel
theorem ex21_must : mustOf (checkJson PT ex21) = [] := by decide +kernel
theorem ex21_agree : agrees PT ex21 = true := by decide +kernel
theorem ex22_must : mustOf (checkJson PT ex22) = [] := by decide +kernel
theorem ex22_agree : agrees PT ex22 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
