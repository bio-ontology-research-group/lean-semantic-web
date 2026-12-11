/-
Results of the test suite sample, part 1: each statement is the Boolean of `Suite.lean` evaluated
by the kernel. (Split in several files because the kernel evaluation of all cases in one file
exhausts memory.)
-/
import Owl2Verify.SemWeb.Full.Rdfa.Suite

namespace Owl2Verify.SemWeb.Full.Rdfa.Suite
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

set_option maxRecDepth 200000

theorem c0001_holds : c0001 = true := by decide +kernel
theorem c0006_holds : c0006 = true := by decide +kernel
theorem c0007_holds : c0007 = true := by decide +kernel
theorem c0008_holds : c0008 = true := by decide +kernel
theorem c0014_holds : c0014 = true := by decide +kernel
theorem c0015_holds : c0015 = true := by decide +kernel
theorem c0017_holds : c0017 = true := by decide +kernel
theorem c0025_holds : c0025 = true := by decide +kernel
theorem c0026_holds : c0026 = true := by decide +kernel
theorem c0029_holds : c0029 = true := by decide +kernel
theorem c0030_holds : c0030 = true := by decide +kernel
theorem c0031_holds : c0031 = true := by decide +kernel
theorem c0033_holds : c0033 = true := by decide +kernel
theorem c0034_holds : c0034 = true := by decide +kernel
theorem c0036_holds : c0036 = true := by decide +kernel
theorem c0038_holds : c0038 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Suite
