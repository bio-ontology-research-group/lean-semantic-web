import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces12

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 34-36).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece34` declares exactly `shexrShape34`. -/
theorem shexr_piece34 : pieceDeclares shexrPiece34 shexrShape34 = true := by decide +kernel

/-- Appendix B: `shexrPiece35` declares exactly `shexrShape35`. -/
theorem shexr_piece35 : pieceDeclares shexrPiece35 shexrShape35 = true := by decide +kernel

/-- Appendix B: `shexrPiece36` declares exactly `shexrShape36`. -/
theorem shexr_piece36 : pieceDeclares shexrPiece36 shexrShape36 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
