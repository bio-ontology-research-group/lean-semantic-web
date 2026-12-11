import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces6

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 16-19).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece16` declares exactly `shexrShape16`. -/
theorem shexr_piece16 : pieceDeclares shexrPiece16 shexrShape16 = true := by decide +kernel

/-- Appendix B: `shexrPiece17` declares exactly `shexrShape17`. -/
theorem shexr_piece17 : pieceDeclares shexrPiece17 shexrShape17 = true := by decide +kernel

/-- Appendix B: `shexrPiece18` declares exactly `shexrShape18`. -/
theorem shexr_piece18 : pieceDeclares shexrPiece18 shexrShape18 = true := by decide +kernel

/-- Appendix B: `shexrPiece19` declares exactly `shexrShape19`. -/
theorem shexr_piece19 : pieceDeclares shexrPiece19 shexrShape19 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
