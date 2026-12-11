import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces2

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 5-6).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece5` declares exactly `shexrShape5`. -/
theorem shexr_piece5 : pieceDeclares shexrPiece5 shexrShape5 = true := by decide +kernel

/-- Appendix B: `shexrPiece6` declares exactly `shexrShape6`. -/
theorem shexr_piece6 : pieceDeclares shexrPiece6 shexrShape6 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
