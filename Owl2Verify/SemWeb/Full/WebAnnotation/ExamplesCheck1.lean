import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
/-!
# Checks of the model's examples 1 to 11

For each example `exN`: `exN_must` (the MUST-level clauses the JSON check reports) and `exN_agree`
(the JSON check and the check over the RDF graph made by `toGraph` report the same clauses).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

theorem ex1_must : mustOf (checkJson PT ex1) = [] := by decide +kernel
theorem ex1_agree : agrees PT ex1 = true := by decide +kernel
theorem ex2_must : mustOf (checkJson PT ex2) = [] := by decide +kernel
theorem ex2_agree : agrees PT ex2 = true := by decide +kernel
theorem ex3_must : mustOf (checkJson PT ex3) = [] := by decide +kernel
theorem ex3_agree : agrees PT ex3 = true := by decide +kernel
theorem ex4_must : mustOf (checkJson PT ex4) = [] := by decide +kernel
theorem ex4_agree : agrees PT ex4 = true := by decide +kernel
theorem ex5_must : mustOf (checkJson PT ex5) = [] := by decide +kernel
theorem ex5_agree : agrees PT ex5 = true := by decide +kernel
theorem ex6_must : mustOf (checkJson PT ex6) = [] := by decide +kernel
theorem ex6_agree : agrees PT ex6 = true := by decide +kernel
theorem ex7_must : mustOf (checkJson PT ex7) = [] := by decide +kernel
theorem ex7_agree : agrees PT ex7 = true := by decide +kernel
theorem ex8_must : mustOf (checkJson PT ex8) = [] := by decide +kernel
theorem ex8_agree : agrees PT ex8 = true := by decide +kernel
theorem ex9_must : mustOf (checkJson PT ex9) = [] := by decide +kernel
theorem ex9_agree : agrees PT ex9 = true := by decide +kernel
theorem ex10_must : mustOf (checkJson PT ex10) = [] := by decide +kernel
theorem ex10_agree : agrees PT ex10 = true := by decide +kernel
theorem ex11_must : mustOf (checkJson PT ex11) = [] := by decide +kernel
theorem ex11_agree : agrees PT ex11 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
