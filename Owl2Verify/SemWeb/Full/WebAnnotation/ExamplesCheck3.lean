import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
/-!
# Checks of the model's examples 23 to 33

For each example `exN`: `exN_must` (the MUST-level clauses the JSON check reports) and `exN_agree`
(the JSON check and the check over the RDF graph made by `toGraph` report the same clauses).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

theorem ex23_must : mustOf (checkJson PT ex23) = [] := by decide +kernel
theorem ex23_agree : agrees PT ex23 = true := by decide +kernel
theorem ex24_must : mustOf (checkJson PT ex24) = [] := by decide +kernel
theorem ex24_agree : agrees PT ex24 = true := by decide +kernel
theorem ex25_must : mustOf (checkJson PT ex25) = [] := by decide +kernel
theorem ex25_agree : agrees PT ex25 = true := by decide +kernel
theorem ex26_must : mustOf (checkJson PT ex26) = [] := by decide +kernel
theorem ex26_agree : agrees PT ex26 = true := by decide +kernel
theorem ex27_must : mustOf (checkJson PT ex27) = [] := by decide +kernel
theorem ex27_agree : agrees PT ex27 = true := by decide +kernel
theorem ex28_must : mustOf (checkJson PT ex28) = [] := by decide +kernel
theorem ex28_agree : agrees PT ex28 = true := by decide +kernel
theorem ex29_must : mustOf (checkJson PT ex29) = [] := by decide +kernel
theorem ex29_agree : agrees PT ex29 = true := by decide +kernel
theorem ex30_must : mustOf (checkJson PT ex30) = [] := by decide +kernel
theorem ex30_agree : agrees PT ex30 = true := by decide +kernel
theorem ex31_must : mustOf (checkJson PT ex31) = [] := by decide +kernel
theorem ex31_agree : agrees PT ex31 = true := by decide +kernel
theorem ex32_must : mustOf (checkJson PT ex32) = [] := by decide +kernel
theorem ex32_agree : agrees PT ex32 = true := by decide +kernel
theorem ex33_must : mustOf (checkJson PT ex33) = [] := by decide +kernel
theorem ex33_agree : agrees PT ex33 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
