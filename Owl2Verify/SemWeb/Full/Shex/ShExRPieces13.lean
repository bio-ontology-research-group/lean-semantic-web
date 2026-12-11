import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces13

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 37-37).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece37` declares exactly `shexrShape37`. -/
theorem shexr_piece37 : pieceDeclares shexrPiece37 shexrShape37 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
