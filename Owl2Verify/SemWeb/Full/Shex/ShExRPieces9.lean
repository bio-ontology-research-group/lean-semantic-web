import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces9

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 26-27).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece26` declares exactly `shexrShape26`. -/
theorem shexr_piece26 : pieceDeclares shexrPiece26 shexrShape26 = true := by decide +kernel

/-- Appendix B: `shexrPiece27` declares exactly `shexrShape27`. -/
theorem shexr_piece27 : pieceDeclares shexrPiece27 shexrShape27 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
