import LeanSemanticWeb.Specs.RifFldSwc.FldSyntax
import LeanSemanticWeb.Specs.RifFldSwc.FldEbnf
import LeanSemanticWeb.Specs.RifFldSwc.FldXml
import LeanSemanticWeb.Specs.RifFldSwc.FldSemantics
import LeanSemanticWeb.Specs.RifFldSwc.Swc
import LeanSemanticWeb.Specs.RifFldSwc.SwcEmbed
import LeanSemanticWeb.Specs.RifFldSwc.Gaps

/-!
# RIF-FLD and RIF RDF/OWL Compatibility: full Lean translation

* `Fld` (`FldSyntax`, `FldEbnf`, `FldXml`, `FldSemantics`): RIF Framework for Logic
  Dialects (Second Edition), W3C Recommendation 5 February 2013, Sections 2–5 and
  Appendices 8 (XML Schema) and 9 (Herbrand).
* `Swc` (`Swc`, `SwcEmbed`): RIF RDF and OWL Compatibility (Second Edition), W3C
  Recommendation 5 February 2013, Sections 3–6 and the informative Appendix 9.

Coverage, validation and observations: `coverage/rif-fld-swc.md`.
-/
