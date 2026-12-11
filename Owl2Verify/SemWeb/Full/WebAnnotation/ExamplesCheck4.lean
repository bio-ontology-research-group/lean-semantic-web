import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
/-!
# Checks of the model's examples 34 to 44

For each example `exN`: `exN_must` (the MUST-level clauses the JSON check reports) and `exN_agree`
(the JSON check and the check over the RDF graph made by `toGraph` report the same clauses).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

theorem ex34_must : mustOf (checkJson PT ex34) = [] := by decide +kernel
theorem ex34_agree : agrees PT ex34 = true := by decide +kernel
theorem ex35_must : mustOf (checkJson PT ex35) = [] := by decide +kernel
theorem ex35_agree : agrees PT ex35 = true := by decide +kernel
theorem ex36_must : mustOf (checkJson PT ex36) = [] := by decide +kernel
theorem ex36_agree : agrees PT ex36 = true := by decide +kernel
theorem ex37_must : mustOf (checkJson PT ex37) = [] := by decide +kernel
theorem ex37_agree : agrees PT ex37 = true := by decide +kernel
theorem ex38_must : mustOf (checkJson PT ex38) = [] := by decide +kernel
theorem ex38_agree : agrees PT ex38 = true := by decide +kernel
theorem ex39_must : mustOf (checkJson PT ex39) = [] := by decide +kernel
theorem ex39_agree : agrees PT ex39 = true := by decide +kernel
theorem ex40_must : mustOf (checkJson PT ex40) = [] := by decide +kernel
theorem ex40_agree : agrees PT ex40 = true := by decide +kernel
theorem ex41_must : mustOf (checkJson PT ex41) = [] := by decide +kernel
theorem ex41_agree : agrees PT ex41 = true := by decide +kernel
theorem ex42_must : mustOf (checkJson PT ex42) = [⟨.must, "3.2.1", "ExternalWebResource", "@id:min"⟩] := by decide +kernel
theorem ex42_agree : agrees PT ex42 = true := by decide +kernel
theorem ex42p_must : mustOf (checkJson PT ex42p) = [] := by decide +kernel
theorem ex42p_agree : agrees PT ex42p = true := by decide +kernel
theorem ex43_must : mustOf (checkJson PT ex43) = [⟨.must, "3.2.1", "ExternalWebResource", "@id:min"⟩] := by decide +kernel
theorem ex43_agree : agrees PT ex43 = true := by decide +kernel
theorem ex43p_must : mustOf (checkJson PT ex43p) = [] := by decide +kernel
theorem ex43p_agree : agrees PT ex43p = true := by decide +kernel
theorem ex44_must : mustOf (checkJson PT ex44) = [⟨.must, "3.2.1", "ExternalWebResource", "@id:min"⟩] := by decide +kernel
theorem ex44_agree : agrees PT ex44 = true := by decide +kernel
theorem ex44p_must : mustOf (checkJson PT ex44p) = [] := by decide +kernel
theorem ex44p_agree : agrees PT ex44p = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
