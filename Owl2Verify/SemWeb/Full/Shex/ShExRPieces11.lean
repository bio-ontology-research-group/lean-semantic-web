import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces11

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 30-33).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece30` declares exactly `shexrShape30`. -/
theorem shexr_piece30 : pieceDeclares shexrPiece30 shexrShape30 = true := by decide +kernel

/-- Appendix B: `shexrPiece31` declares exactly `shexrShape31`. -/
theorem shexr_piece31 : pieceDeclares shexrPiece31 shexrShape31 = true := by decide +kernel

/-- Appendix B: `shexrPiece32` declares exactly `shexrShape32`. -/
theorem shexr_piece32 : pieceDeclares shexrPiece32 shexrShape32 = true := by decide +kernel

/-- Appendix B: `shexrPiece33` declares exactly `shexrShape33`. -/
theorem shexr_piece33 : pieceDeclares shexrPiece33 shexrShape33 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
