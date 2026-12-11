/-
Results of the test suite sample, part 3: each statement is the Boolean of `Suite.lean` evaluated
by the kernel. (Split in several files because the kernel evaluation of all cases in one file
exhausts memory.)
-/
import Owl2Verify.SemWeb.Full.Rdfa.Suite

namespace Owl2Verify.SemWeb.Full.Rdfa.Suite
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

set_option maxRecDepth 200000

theorem c0074_holds : c0074 = true := by decide +kernel
theorem c0075_holds : c0075 = true := by decide +kernel
theorem c0083_holds : c0083 = true := by decide +kernel
theorem c0084_holds : c0084 = true := by decide +kernel
theorem c0089_holds : c0089 = true := by decide +kernel
theorem c0091_holds : c0091 = true := by decide +kernel
theorem c0093_holds : c0093 = true := by decide +kernel
theorem c0099_holds : c0099 = true := by decide +kernel
theorem c0104_holds : c0104 = true := by decide +kernel
theorem c0106_holds : c0106 = true := by decide +kernel
theorem c0107_holds : c0107 = true := by decide +kernel
theorem c0110_holds : c0110 = true := by decide +kernel
theorem c0126_holds : c0126 = true := by decide +kernel
theorem c0134_holds : c0134 = true := by decide +kernel
theorem c0140_holds : c0140 = true := by decide +kernel
theorem c0174_holds : c0174 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Suite
