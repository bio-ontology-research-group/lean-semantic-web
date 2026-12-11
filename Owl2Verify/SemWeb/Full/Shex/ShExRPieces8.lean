import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces8

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 24-25).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece24` declares exactly `shexrShape24`. -/
theorem shexr_piece24 : pieceDeclares shexrPiece24 shexrShape24 = true := by decide +kernel

/-- Appendix B: `shexrPiece25` declares exactly `shexrShape25`. -/
theorem shexr_piece25 : pieceDeclares shexrPiece25 shexrShape25 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
