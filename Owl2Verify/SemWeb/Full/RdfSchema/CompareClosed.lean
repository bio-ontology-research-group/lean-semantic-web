import Owl2Verify.SemWeb.Full.RdfSchema.Compare

/-! Owl2Verify.SemWeb.Full.RdfSchema.CompareClosed: part of the comparisons, see `Compare.lean`. -/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-- The stored closures are the computed closures. -/
theorem clAx_eq : closure 3 (mtAxioms 2) = clAx := by decide +kernel
theorem clSpec_eq : closure 3 (specAll 2) = clSpec := by decide +kernel
theorem clDoc_eq : closure 3 docStruct = clDoc := by decide +kernel

/-- The three closures are closed under the rules (no rule application adds a triple): the
    "not in the closure" statements below are statements about the least closed set. -/
theorem clAx_closed : isClosed clAx = true := by decide +kernel
theorem clSpec_closed : isClosed clSpec = true := by decide +kernel
theorem clDoc_closed : isClosed clDoc = true := by decide +kernel

end Owl2Verify.SemWeb.Full.RdfSchema
