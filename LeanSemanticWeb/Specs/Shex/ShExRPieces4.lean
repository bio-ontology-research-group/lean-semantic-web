import LeanSemanticWeb.Specs.Shex.ShExR

/-!
  LeanSemanticWeb.Specs.Shex.ShExRPieces4

  Appendix B, declaration by declaration: the ShExC parser, with the BASE and prefixes of the
  appendix's directives, turns each piece into exactly the shape expression `ShExR.lean`
  writes out (pieces 11-11).  Split into small files because the kernel evaluation
  of the parser needs several gigabytes of memory.
-/

namespace LeanSemanticWeb.Specs.Shex

namespace ShExR

/-- Appendix B: `shexrPiece11` declares exactly `shexrShape11`. -/
theorem shexr_piece11 : pieceDeclares shexrPiece11 shexrShape11 = true := by decide +kernel

end ShExR

end LeanSemanticWeb.Specs.Shex
