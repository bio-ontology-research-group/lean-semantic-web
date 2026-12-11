import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces7

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 20-23).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece20` declares exactly `shexrShape20`. -/
theorem shexr_piece20 : pieceDeclares shexrPiece20 shexrShape20 = true := by decide +kernel

/-- Appendix B: `shexrPiece21` declares exactly `shexrShape21`. -/
theorem shexr_piece21 : pieceDeclares shexrPiece21 shexrShape21 = true := by decide +kernel

/-- Appendix B: `shexrPiece22` declares exactly `shexrShape22`. -/
theorem shexr_piece22 : pieceDeclares shexrPiece22 shexrShape22 = true := by decide +kernel

/-- Appendix B: `shexrPiece23` declares exactly `shexrShape23`. -/
theorem shexr_piece23 : pieceDeclares shexrPiece23 shexrShape23 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
