import LeanSemanticWeb.Specs.ShapeSyntax.ShaclcChecks
import LeanSemanticWeb.Specs.ShapeSyntax.ShapeMapGrammar

/-!
  LeanSemanticWeb.Specs.ShapeSyntax.DefectProofs

  Statements of audited defects of the SHACL Compact Syntax and ShEx shape-map grammars over
  the existing transcription.
-/

namespace LeanSemanticWeb.Specs.ShapeSyntax.DefectProofs

open LeanSemanticWeb.Specs.ShapeSyntax

/-- SHAPE-SYNTAX-O15, SHACLC ANTLR `IRIREF`: the same IRI body `http://x/?a=b>` is scanned by
the Turtle/SPARQL-style IRIREF (`scanIriBody false`, the production of the shape-map grammar
[18t], which allows `=`) but rejected by the ANTLR IRIREF of the Compact Syntax
(`scanIriBody true`, which excludes `=`). The existing theorem
`LeanSemanticWeb.Specs.ShapeSyntax.Shaclc.iri_with_eq` states the same defect on whole
documents (`shape <http://x/?a=b> {}` is invalid, the `\u003D` escape works); this one adds the
contrast with the Turtle rule. -/
theorem shape_syntax_o15_eq_in_iriref :
    (scanIriBody false 20 "http://x/?a=b>".toList).isSome = true ∧
    (scanIriBody true 20 "http://x/?a=b>".toList).isSome = false ∧
    (scanIriBody true 20 "http://x/?a\\u003Db>".toList).isSome = true := by
  decide +kernel

end LeanSemanticWeb.Specs.ShapeSyntax.DefectProofs
