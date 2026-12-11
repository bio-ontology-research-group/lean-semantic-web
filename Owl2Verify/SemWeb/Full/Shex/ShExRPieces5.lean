import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces5

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 12-15).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece12` declares exactly `shexrShape12`. -/
theorem shexr_piece12 : pieceDeclares shexrPiece12 shexrShape12 = true := by decide +kernel

/-- Appendix B: `shexrPiece13` declares exactly `shexrShape13`. -/
theorem shexr_piece13 : pieceDeclares shexrPiece13 shexrShape13 = true := by decide +kernel

/-- Appendix B: `shexrPiece14` declares exactly `shexrShape14`. -/
theorem shexr_piece14 : pieceDeclares shexrPiece14 shexrShape14 = true := by decide +kernel

/-- Appendix B: `shexrPiece15` declares exactly `shexrShape15`. -/
theorem shexr_piece15 : pieceDeclares shexrPiece15 shexrShape15 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
