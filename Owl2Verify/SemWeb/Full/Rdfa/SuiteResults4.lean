/-
Results of the test suite sample, part 4: each statement is the Boolean of `Suite.lean` evaluated
by the kernel. (Split in several files because the kernel evaluation of all cases in one file
exhausts memory.)
-/
import Owl2Verify.SemWeb.Full.Rdfa.Suite

namespace Owl2Verify.SemWeb.Full.Rdfa.Suite
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

set_option maxRecDepth 200000

theorem c0175_holds : c0175 = true := by decide +kernel
theorem c0177_holds : c0177 = true := by decide +kernel
theorem c0181_holds : c0181 = true := by decide +kernel
theorem c0186_holds : c0186 = true := by decide +kernel
theorem c0188_holds : c0188 = true := by decide +kernel
theorem c0189_holds : c0189 = true := by decide +kernel
theorem c0190_holds : c0190 = true := by decide +kernel
theorem c0197_holds : c0197 = true := by decide +kernel
theorem c0217_holds : c0217 = true := by decide +kernel
theorem c0218_holds : c0218 = true := by decide +kernel
theorem c0219_holds : c0219 = true := by decide +kernel
theorem c0221_holds : c0221 = true := by decide +kernel
theorem c0224_holds : c0224 = true := by decide +kernel
theorem c0225_holds : c0225 = true := by decide +kernel
theorem c0251_holds : c0251 = true := by decide +kernel
theorem c0252_holds : c0252 = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Suite
