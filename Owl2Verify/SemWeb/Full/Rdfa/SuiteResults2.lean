/-
Results of the test suite sample, part 2: each statement is the Boolean of `Suite.lean` evaluated
by the kernel. (Split in several files because the kernel evaluation of all cases in one file
exhausts memory.)
-/
import Owl2Verify.SemWeb.Full.Rdfa.Suite

namespace Owl2Verify.SemWeb.Full.Rdfa.Suite
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

set_option maxRecDepth 200000

theorem c0048_holds : c0048 = true := by decide +kernel
theorem c0050_holds : c0050 = true := by decide +kernel
theorem c0051_holds : c0051 = true := by decide +kernel
theorem c0052_holds : c0052 = true := by decide +kernel
theorem c0054_holds : c0054 = true := by decide +kernel
theorem c0056_holds : c0056 = true := by decide +kernel
theorem c0059_holds : c0059 = true := by decide +kernel
theorem c0060_holds : c0060 = true := by decide +kernel
theorem c0063_holds : c0063 = true := by decide +kernel
theorem c0064_holds : c0064 = true := by decide +kernel
theorem c0065_holds : c0065 = true := by decide +kernel
theorem c0066_holds : c0066 = true := by decide +kernel
theorem c0067_holds : c0067 = true := by decide +kernel
theorem c0068_holds : c0068 = true := by decide +kernel
theorem c0069_holds : c0069 = true := by decide +kernel
theorem c0072_holds : c0072 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Suite
