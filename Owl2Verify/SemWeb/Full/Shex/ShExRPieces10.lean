import Owl2Verify.SemWeb.Full.Shex.ShExR

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExRPieces10

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 28-29).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

/-- Appendix B: `shexrPiece28` declares exactly `shexrShape28`. -/
theorem shexr_piece28 : pieceDeclares shexrPiece28 shexrShape28 = true := by decide +kernel

/-- Appendix B: `shexrPiece29` declares exactly `shexrShape29`. -/
theorem shexr_piece29 : pieceDeclares shexrPiece29 shexrShape29 = true := by decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
