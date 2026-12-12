import Owl2Verify.SemWeb.Full.ActivityStreams.ExData4
import Owl2Verify.SemWeb.Full.ActivityStreams.ExCheck1
/-!
# Checks of the Vocabulary examples 121 to 159

Expected values: the examples illustrate the vocabulary and violate no MUST-level clause and no
"Domain" row, except where the errata say otherwise (Examples 58, 75, 77, 79, 80, 87: a
property used outside its domain; Example 150: string values for `latitude` and `longitude`)
and Example 146, whose `startTime` "2015-04-21T12:34:56" has no time offset, which
`as2-date-time` requires (Core 2.3; not in the errata, see the coverage file).
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

theorem vocEx121_verdict : verdict vocEx121 = ([], []) := by decide +kernel
theorem vocEx122_verdict : verdict vocEx122 = ([], []) := by decide +kernel
theorem vocEx123_verdict : verdict vocEx123 = ([], []) := by decide +kernel
theorem vocEx124_verdict : verdict vocEx124 = ([], []) := by decide +kernel
theorem vocEx125_verdict : verdict vocEx125 = ([], []) := by decide +kernel
theorem vocEx126_verdict : verdict vocEx126 = ([], []) := by decide +kernel
theorem vocEx127_verdict : verdict vocEx127 = ([], []) := by decide +kernel
theorem vocEx128_verdict : verdict vocEx128 = ([], []) := by decide +kernel
theorem vocEx129_verdict : verdict vocEx129 = ([], []) := by decide +kernel
theorem vocEx130_verdict : verdict vocEx130 = ([], []) := by decide +kernel

theorem vocEx131_verdict : verdict vocEx131 = ([], []) := by decide +kernel
theorem vocEx132_verdict : verdict vocEx132 = ([], []) := by decide +kernel
theorem vocEx133_verdict : verdict vocEx133 = ([], []) := by decide +kernel
theorem vocEx134_verdict : verdict vocEx134 = ([], []) := by decide +kernel
theorem vocEx135_verdict : verdict vocEx135 = ([], []) := by decide +kernel
theorem vocEx136_verdict : verdict vocEx136 = ([], []) := by decide +kernel
theorem vocEx137_verdict : verdict vocEx137 = ([], []) := by decide +kernel
theorem vocEx138_verdict : verdict vocEx138 = ([], []) := by decide +kernel
theorem vocEx139_verdict : verdict vocEx139 = ([], []) := by decide +kernel
theorem vocEx140_verdict : verdict vocEx140 = ([], []) := by decide +kernel

theorem vocEx141_verdict : verdict vocEx141 = ([], []) := by decide +kernel
theorem vocEx142_verdict : verdict vocEx142 = ([], []) := by decide +kernel
theorem vocEx143_verdict : verdict vocEx143 = ([], []) := by decide +kernel
theorem vocEx144_verdict : verdict vocEx144 = ([], []) := by decide +kernel
theorem vocEx145_verdict : verdict vocEx145 = ([], []) := by decide +kernel
theorem vocEx147_verdict : verdict vocEx147 = ([], []) := by decide +kernel
theorem vocEx148_verdict : verdict vocEx148 = ([], []) := by decide +kernel
theorem vocEx149_verdict : verdict vocEx149 = ([], []) := by decide +kernel
theorem vocEx151_verdict : verdict vocEx151 = ([], []) := by decide +kernel
theorem vocEx152_verdict : verdict vocEx152 = ([], []) := by decide +kernel

theorem vocEx153_verdict : verdict vocEx153 = ([], []) := by decide +kernel
theorem vocEx154_verdict : verdict vocEx154 = ([], []) := by decide +kernel
theorem vocEx155_verdict : verdict vocEx155 = ([], []) := by decide +kernel
theorem vocEx156_verdict : verdict vocEx156 = ([], []) := by decide +kernel
theorem vocEx158_verdict : verdict vocEx158 = ([], []) := by decide +kernel
theorem vocEx159_verdict : verdict vocEx159 = ([], []) := by decide +kernel

/-- Vocab Example 146. -/
theorem vocab_ex146_must : verdict vocEx146 = ([.badDateTime], []) := by decide +kernel

/-- Vocab Example 150. -/
theorem vocab_ex150_must : verdict vocEx150 = ([.badFloat], []) := by decide +kernel

/-- The errata versions of Vocab Examples 58, 60, 75, 77, 79, 80, 87, 102, 150 and 157 violate no
MUST-level clause and no "Domain" row. -/
theorem vocEx58e_verdict : verdict vocEx58e = ([], []) := by decide +kernel
theorem vocEx60e_verdict : verdict vocEx60e = ([], []) := by decide +kernel
theorem vocEx75e_verdict : verdict vocEx75e = ([], []) := by decide +kernel
theorem vocEx77e_verdict : verdict vocEx77e = ([], []) := by decide +kernel
theorem vocEx79e_verdict : verdict vocEx79e = ([], []) := by decide +kernel
theorem vocEx80e_verdict : verdict vocEx80e = ([], []) := by decide +kernel
theorem vocEx87e_verdict : verdict vocEx87e = ([], []) := by decide +kernel
theorem vocEx102e_verdict : verdict vocEx102e = ([], []) := by decide +kernel
theorem vocEx150e_verdict : verdict vocEx150e = ([], []) := by decide +kernel
theorem vocEx157e_verdict : verdict vocEx157e = ([], []) := by decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
