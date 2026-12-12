import Owl2Verify.SemWeb.Full.ActivityStreams.ExData2
import Owl2Verify.SemWeb.Full.ActivityStreams.ExCheck1
/-!
# Checks of the Vocabulary examples 1 to 60

Expected values: the examples illustrate the vocabulary and violate no MUST-level clause and no
"Domain" row, except where the errata say otherwise (Examples 58, 75, 77, 79, 80, 87: a
property used outside its domain; Example 150: string values for `latitude` and `longitude`)
and Example 146, whose `startTime` "2015-04-21T12:34:56" has no time offset, which
`as2-date-time` requires (Core 2.3; not in the errata, see the coverage file).
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

theorem vocEx1_verdict : verdict vocEx1 = ([], []) := by decide +kernel
theorem vocEx2_verdict : verdict vocEx2 = ([], []) := by decide +kernel
theorem vocEx3_verdict : verdict vocEx3 = ([], []) := by decide +kernel
theorem vocEx4_verdict : verdict vocEx4 = ([], []) := by decide +kernel
theorem vocEx5_verdict : verdict vocEx5 = ([], []) := by decide +kernel
theorem vocEx6_verdict : verdict vocEx6 = ([], []) := by decide +kernel
theorem vocEx7_verdict : verdict vocEx7 = ([], []) := by decide +kernel
theorem vocEx8_verdict : verdict vocEx8 = ([], []) := by decide +kernel
theorem vocEx9_verdict : verdict vocEx9 = ([], []) := by decide +kernel
theorem vocEx10_verdict : verdict vocEx10 = ([], []) := by decide +kernel

theorem vocEx11_verdict : verdict vocEx11 = ([], []) := by decide +kernel
theorem vocEx12_verdict : verdict vocEx12 = ([], []) := by decide +kernel
theorem vocEx13_verdict : verdict vocEx13 = ([], []) := by decide +kernel
theorem vocEx14_verdict : verdict vocEx14 = ([], []) := by decide +kernel
theorem vocEx15_verdict : verdict vocEx15 = ([], []) := by decide +kernel
theorem vocEx16_verdict : verdict vocEx16 = ([], []) := by decide +kernel
theorem vocEx17_verdict : verdict vocEx17 = ([], []) := by decide +kernel
theorem vocEx18_verdict : verdict vocEx18 = ([], []) := by decide +kernel
theorem vocEx19_verdict : verdict vocEx19 = ([], []) := by decide +kernel
theorem vocEx20_verdict : verdict vocEx20 = ([], []) := by decide +kernel

theorem vocEx21_verdict : verdict vocEx21 = ([], []) := by decide +kernel
theorem vocEx22_verdict : verdict vocEx22 = ([], []) := by decide +kernel
theorem vocEx23_verdict : verdict vocEx23 = ([], []) := by decide +kernel
theorem vocEx24_verdict : verdict vocEx24 = ([], []) := by decide +kernel
theorem vocEx25_verdict : verdict vocEx25 = ([], []) := by decide +kernel
theorem vocEx26_verdict : verdict vocEx26 = ([], []) := by decide +kernel
theorem vocEx27_verdict : verdict vocEx27 = ([], []) := by decide +kernel
theorem vocEx28_verdict : verdict vocEx28 = ([], []) := by decide +kernel
theorem vocEx29_verdict : verdict vocEx29 = ([], []) := by decide +kernel
theorem vocEx30_verdict : verdict vocEx30 = ([], []) := by decide +kernel

theorem vocEx31_verdict : verdict vocEx31 = ([], []) := by decide +kernel
theorem vocEx32_verdict : verdict vocEx32 = ([], []) := by decide +kernel
theorem vocEx33_verdict : verdict vocEx33 = ([], []) := by decide +kernel
theorem vocEx34_verdict : verdict vocEx34 = ([], []) := by decide +kernel
theorem vocEx35_verdict : verdict vocEx35 = ([], []) := by decide +kernel
theorem vocEx36_verdict : verdict vocEx36 = ([], []) := by decide +kernel
theorem vocEx37_verdict : verdict vocEx37 = ([], []) := by decide +kernel
theorem vocEx38_verdict : verdict vocEx38 = ([], []) := by decide +kernel
theorem vocEx39_verdict : verdict vocEx39 = ([], []) := by decide +kernel
theorem vocEx40_verdict : verdict vocEx40 = ([], []) := by decide +kernel

theorem vocEx41_verdict : verdict vocEx41 = ([], []) := by decide +kernel
theorem vocEx42_verdict : verdict vocEx42 = ([], []) := by decide +kernel
theorem vocEx43_verdict : verdict vocEx43 = ([], []) := by decide +kernel
theorem vocEx44_verdict : verdict vocEx44 = ([], []) := by decide +kernel
theorem vocEx45_verdict : verdict vocEx45 = ([], []) := by decide +kernel
theorem vocEx46_verdict : verdict vocEx46 = ([], []) := by decide +kernel
theorem vocEx47_verdict : verdict vocEx47 = ([], []) := by decide +kernel
theorem vocEx48_verdict : verdict vocEx48 = ([], []) := by decide +kernel
theorem vocEx49_verdict : verdict vocEx49 = ([], []) := by decide +kernel
theorem vocEx50_verdict : verdict vocEx50 = ([], []) := by decide +kernel

theorem vocEx51_verdict : verdict vocEx51 = ([], []) := by decide +kernel
theorem vocEx52_verdict : verdict vocEx52 = ([], []) := by decide +kernel
theorem vocEx53_verdict : verdict vocEx53 = ([], []) := by decide +kernel
theorem vocEx54_verdict : verdict vocEx54 = ([], []) := by decide +kernel
theorem vocEx55_verdict : verdict vocEx55 = ([], []) := by decide +kernel
theorem vocEx56_verdict : verdict vocEx56 = ([], []) := by decide +kernel
theorem vocEx57_verdict : verdict vocEx57 = ([], []) := by decide +kernel
theorem vocEx59_verdict : verdict vocEx59 = ([], []) := by decide +kernel
theorem vocEx60_verdict : verdict vocEx60 = ([], []) := by decide +kernel

/-- Vocab Example 58: a property outside its "Domain" row (errata). -/
theorem vocab_ex58_domain : verdict vocEx58 = ([], [.domainMismatch]) := by decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
