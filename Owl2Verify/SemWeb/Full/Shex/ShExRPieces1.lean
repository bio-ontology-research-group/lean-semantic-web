import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces1

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 1-4).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece1` declares exactly `shexrShape1`. -/
theorem shexr_piece1 : pieceDeclares shexrPiece1 shexrShape1 = true := by decide +kernel

/-- Appendix B: `shexrPiece2` declares exactly `shexrShape2`. -/
theorem shexr_piece2 : pieceDeclares shexrPiece2 shexrShape2 = true := by decide +kernel

/-- Appendix B: `shexrPiece3` declares exactly `shexrShape3`. -/
theorem shexr_piece3 : pieceDeclares shexrPiece3 shexrShape3 = true := by decide +kernel

/-- Appendix B: `shexrPiece4` declares exactly `shexrShape4`. -/
theorem shexr_piece4 : pieceDeclares shexrPiece4 shexrShape4 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
