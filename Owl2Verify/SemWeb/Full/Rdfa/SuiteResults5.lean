/-
Results of the test suite sample, part 5: each statement is the Boolean of `Suite.lean` evaluated
by the kernel. (Split in several files because the kernel evaluation of all cases in one file
exhausts memory.)
-/
import Owl2Verify.SemWeb.Full.Rdfa.Suite

namespace Owl2Verify.SemWeb.Full.Rdfa.Suite
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

set_option maxRecDepth 200000

theorem c0257_holds : c0257 = true := by decide +kernel
theorem c0263_holds : c0263 = true := by decide +kernel
theorem c0264_holds : c0264 = true := by decide +kernel
theorem c0265_holds : c0265 = true := by decide +kernel
theorem c0266_holds : c0266 = true := by decide +kernel
theorem c0269_holds : c0269 = true := by decide +kernel
theorem c0271_holds : c0271 = true := by decide +kernel
theorem c0272_holds : c0272 = true := by decide +kernel
theorem c0273_holds : c0273 = true := by decide +kernel
theorem c0274_holds : c0274 = true := by decide +kernel
theorem c0275_holds : c0275 = true := by decide +kernel
theorem c0276_holds : c0276 = true := by decide +kernel
theorem lit1_holds : lit1 = true := by decide +kernel
theorem lit2_holds : lit2 = true := by decide +kernel
theorem lit9_holds : lit9 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Suite
