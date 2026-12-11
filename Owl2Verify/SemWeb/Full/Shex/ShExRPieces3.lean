import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces3

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 7-10).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece7` declares exactly `shexrShape7`. -/
theorem shexr_piece7 : pieceDeclares shexrPiece7 shexrShape7 = true := by decide +kernel

/-- Appendix B: `shexrPiece8` declares exactly `shexrShape8`. -/
theorem shexr_piece8 : pieceDeclares shexrPiece8 shexrShape8 = true := by decide +kernel

/-- Appendix B: `shexrPiece9` declares exactly `shexrShape9`. -/
theorem shexr_piece9 : pieceDeclares shexrPiece9 shexrShape9 = true := by decide +kernel

/-- Appendix B: `shexrPiece10` declares exactly `shexrShape10`. -/
theorem shexr_piece10 : pieceDeclares shexrPiece10 shexrShape10 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
