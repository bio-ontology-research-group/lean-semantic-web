import Owl2Verify.SemWeb.Full.RifFldSwc.FldSyntax
import Owl2Verify.SemWeb.Full.RifFldSwc.FldEbnf
import Owl2Verify.SemWeb.Full.RifFldSwc.FldXml
import Owl2Verify.SemWeb.Full.RifFldSwc.FldSemantics
import Owl2Verify.SemWeb.Full.RifFldSwc.Swc
import Owl2Verify.SemWeb.Full.RifFldSwc.SwcEmbed
import Owl2Verify.SemWeb.Full.RifFldSwc.Gaps

/-!
# RIF-FLD and RIF RDF/OWL Compatibility: full Lean translation

* `Fld` (`FldSyntax`, `FldEbnf`, `FldXml`, `FldSemantics`): RIF Framework for Logic
  Dialects (Second Edition), W3C Recommendation 5 February 2013, Sections 2–5 and
  Appendices 8 (XML Schema) and 9 (Herbrand).
* `Swc` (`Swc`, `SwcEmbed`): RIF RDF and OWL Compatibility (Second Edition), W3C
  Recommendation 5 February 2013, Sections 3–6 and the informative Appendix 9.

Coverage, validation and observations: `audit/semweb/coverage/rif-fld-swc.md`.
-/
