import LeanSemanticWeb.Specs.ProvN.Lexical
import LeanSemanticWeb.Specs.ProvN.Syntax
import LeanSemanticWeb.Specs.ProvN.Parser
import LeanSemanticWeb.Specs.ProvN.Abstract
import LeanSemanticWeb.Specs.ProvN.Examples1
import LeanSemanticWeb.Specs.ProvN.Examples2
import LeanSemanticWeb.Specs.ProvN.Examples3
import LeanSemanticWeb.Specs.ProvN.Sem
import LeanSemanticWeb.Specs.ProvN.SemRules
import LeanSemanticWeb.Specs.ProvN.SemRules2
import LeanSemanticWeb.Specs.ProvN.Dictionary
import LeanSemanticWeb.Specs.ProvN.DictionaryOnto
import LeanSemanticWeb.Specs.ProvN.Links

/-!
  LeanSemanticWeb.Specs.ProvN

  PROV-N: The Provenance Notation (W3C Recommendation 30 April 2013), with the Semantics of the
  PROV Data Model (PROV-SEM), PROV-Dictionary and PROV-Links (W3C Working Group Notes, 30 April
  2013).  Coverage: `coverage/prov-n.md`.
-/

namespace LeanSemanticWeb.Specs.ProvN

/-- The PROV-N recogniser accepts Example 45 (the document example of §3.7.2) and resolves its
identifiers; restated here as the entry point of the translation. -/
theorem main_document_example :
    ((parseDocument ex45).map (fun d => (d.wf, d.toDM.descriptions.length))) = some (true, 5) :=
  example45

end LeanSemanticWeb.Specs.ProvN
