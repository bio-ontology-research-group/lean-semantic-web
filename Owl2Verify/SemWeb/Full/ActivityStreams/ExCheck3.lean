import Owl2Verify.SemWeb.Full.ActivityStreams.ExData3
import Owl2Verify.SemWeb.Full.ActivityStreams.ExCheck1
import Owl2Verify.SemWeb.Full.ActivityStreams.Processing
/-!
# Checks of the Vocabulary examples 61 to 120

Expected values: the examples illustrate the vocabulary and violate no MUST-level clause and no
"Domain" row, except where the errata say otherwise (Examples 58, 75, 77, 79, 80, 87: a
property used outside its domain; Example 150: string values for `latitude` and `longitude`)
and Example 146, whose `startTime` "2015-04-21T12:34:56" has no time offset, which
`as2-date-time` requires (Core 2.3; not in the errata, see the coverage file).
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

theorem vocEx61_verdict : verdict vocEx61 = ([], []) := by decide +kernel
theorem vocEx62_verdict : verdict vocEx62 = ([], []) := by decide +kernel
theorem vocEx63_verdict : verdict vocEx63 = ([], []) := by decide +kernel
theorem vocEx64_verdict : verdict vocEx64 = ([], []) := by decide +kernel
theorem vocEx65_verdict : verdict vocEx65 = ([], []) := by decide +kernel
theorem vocEx66_verdict : verdict vocEx66 = ([], []) := by decide +kernel
theorem vocEx67_verdict : verdict vocEx67 = ([], []) := by decide +kernel
theorem vocEx68_verdict : verdict vocEx68 = ([], []) := by decide +kernel
theorem vocEx69_verdict : verdict vocEx69 = ([], []) := by decide +kernel
theorem vocEx70_verdict : verdict vocEx70 = ([], []) := by decide +kernel

theorem vocEx71_verdict : verdict vocEx71 = ([], []) := by decide +kernel
theorem vocEx72_verdict : verdict vocEx72 = ([], []) := by decide +kernel
theorem vocEx73_verdict : verdict vocEx73 = ([], []) := by decide +kernel
theorem vocEx74_verdict : verdict vocEx74 = ([], []) := by decide +kernel
theorem vocEx76_verdict : verdict vocEx76 = ([], []) := by decide +kernel
theorem vocEx78_verdict : verdict vocEx78 = ([], []) := by decide +kernel
theorem vocEx81_verdict : verdict vocEx81 = ([], []) := by decide +kernel
theorem vocEx82_verdict : verdict vocEx82 = ([], []) := by decide +kernel
theorem vocEx83_verdict : verdict vocEx83 = ([], []) := by decide +kernel
theorem vocEx84_verdict : verdict vocEx84 = ([], []) := by decide +kernel

theorem vocEx85_verdict : verdict vocEx85 = ([], []) := by decide +kernel
theorem vocEx86_verdict : verdict vocEx86 = ([], []) := by decide +kernel
theorem vocEx88_verdict : verdict vocEx88 = ([], []) := by decide +kernel
theorem vocEx89_verdict : verdict vocEx89 = ([], []) := by decide +kernel
theorem vocEx90_verdict : verdict vocEx90 = ([], []) := by decide +kernel
theorem vocEx91_verdict : verdict vocEx91 = ([], []) := by decide +kernel
theorem vocEx92_verdict : verdict vocEx92 = ([], []) := by decide +kernel
theorem vocEx93_verdict : verdict vocEx93 = ([], []) := by decide +kernel
theorem vocEx94_verdict : verdict vocEx94 = ([], []) := by decide +kernel
theorem vocEx95_verdict : verdict vocEx95 = ([], []) := by decide +kernel

theorem vocEx96_verdict : verdict vocEx96 = ([], []) := by decide +kernel
theorem vocEx97_verdict : verdict vocEx97 = ([], []) := by decide +kernel
theorem vocEx98_verdict : verdict vocEx98 = ([], []) := by decide +kernel
theorem vocEx99_verdict : verdict vocEx99 = ([], []) := by decide +kernel
theorem vocEx100_verdict : verdict vocEx100 = ([], []) := by decide +kernel
theorem vocEx101_verdict : verdict vocEx101 = ([], []) := by decide +kernel
theorem vocEx102_verdict : verdict vocEx102 = ([], []) := by decide +kernel
theorem vocEx103_verdict : verdict vocEx103 = ([], []) := by decide +kernel
theorem vocEx104_verdict : verdict vocEx104 = ([], []) := by decide +kernel
theorem vocEx105_verdict : verdict vocEx105 = ([], []) := by decide +kernel

theorem vocEx106_verdict : verdict vocEx106 = ([], []) := by decide +kernel
theorem vocEx107_verdict : verdict vocEx107 = ([], []) := by decide +kernel
theorem vocEx108_verdict : verdict vocEx108 = ([], []) := by decide +kernel
theorem vocEx109_verdict : verdict vocEx109 = ([], []) := by decide +kernel
theorem vocEx110_verdict : verdict vocEx110 = ([], []) := by decide +kernel
theorem vocEx111_verdict : verdict vocEx111 = ([], []) := by decide +kernel
theorem vocEx112_verdict : verdict vocEx112 = ([], []) := by decide +kernel
theorem vocEx113_verdict : verdict vocEx113 = ([], []) := by decide +kernel
theorem vocEx114_verdict : verdict vocEx114 = ([], []) := by decide +kernel
theorem vocEx115_verdict : verdict vocEx115 = ([], []) := by decide +kernel

theorem vocEx116_verdict : verdict vocEx116 = ([], []) := by decide +kernel
theorem vocEx117_verdict : verdict vocEx117 = ([], []) := by decide +kernel
theorem vocEx118_verdict : verdict vocEx118 = ([], []) := by decide +kernel
theorem vocEx119_verdict : verdict vocEx119 = ([], []) := by decide +kernel
theorem vocEx120_verdict : verdict vocEx120 = ([], []) := by decide +kernel

/-- Vocab Example 75: a property outside its "Domain" row (errata). -/
theorem vocab_ex75_domain : verdict vocEx75 = ([], [.domainMismatch]) := by decide +kernel

/-- Vocab Example 77: a property outside its "Domain" row (errata). -/
theorem vocab_ex77_domain : verdict vocEx77 = ([], [.domainMismatch]) := by decide +kernel

/-- Vocab Example 79: a property outside its "Domain" row (errata). -/
theorem vocab_ex79_domain : verdict vocEx79 = ([], [.domainMismatch]) := by decide +kernel

/-- Vocab Example 80: a property outside its "Domain" row (errata). -/
theorem vocab_ex80_domain : verdict vocEx80 = ([], [.domainMismatch]) := by decide +kernel

/-- Vocab Example 87: a property outside its "Domain" row (errata). -/
theorem vocab_ex87_domain : verdict vocEx87 = ([], [.domainMismatch]) := by decide +kernel

/-- Vocab 5.1 on Examples 70 (`bcc`), 71 (`bto`) and 108 (`to`): Joe is in the secondary audience,
the primary audience and the primary audience respectively; an intermediary removes `bcc` and
`bto` before redistributing and keeps `to`. -/
theorem audience_examples :
    audience (activeContext noRemote vocEx70) vocEx70 false = ["http://joe.example.org"] ∧
    audience (activeContext noRemote vocEx71) vocEx71 true = ["http://joe.example.org"] ∧
    audience (activeContext noRemote vocEx108) vocEx108 true = ["http://joe.example.org"] ∧
    (redistribute (activeContext noRemote vocEx70) docFuel vocEx70).has "bcc" = false ∧
    (redistribute (activeContext noRemote vocEx71) docFuel vocEx71).has "bto" = false ∧
    (redistribute (activeContext noRemote vocEx108) docFuel vocEx108).has "to" = true ∧
    (redistribute (activeContext noRemote vocEx70) docFuel vocEx70).keys =
      ["@context", "summary", "type", "actor", "object", "target"] := by decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
