import Owl2Verify.SemWeb.Full.ProvN.Lexical
import Owl2Verify.SemWeb.Full.ProvN.Syntax
import Owl2Verify.SemWeb.Full.ProvN.Parser
import Owl2Verify.SemWeb.Full.ProvN.Abstract
import Owl2Verify.SemWeb.Full.ProvN.Examples1
import Owl2Verify.SemWeb.Full.ProvN.Examples2
import Owl2Verify.SemWeb.Full.ProvN.Examples3
import Owl2Verify.SemWeb.Full.ProvN.Sem
import Owl2Verify.SemWeb.Full.ProvN.SemRules
import Owl2Verify.SemWeb.Full.ProvN.SemRules2
import Owl2Verify.SemWeb.Full.ProvN.Dictionary
import Owl2Verify.SemWeb.Full.ProvN.DictionaryOnto
import Owl2Verify.SemWeb.Full.ProvN.Links

/-!
  Owl2Verify.SemWeb.Full.ProvN

  PROV-N: The Provenance Notation (W3C Recommendation 30 April 2013), with the Semantics of the
  PROV Data Model (PROV-SEM), PROV-Dictionary and PROV-Links (W3C Working Group Notes, 30 April
  2013).  Coverage: `audit/semweb/coverage/prov-n.md`.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-- The PROV-N recogniser accepts Example 45 (the document example of §3.7.2) and resolves its
identifiers; restated here as the entry point of the translation. -/
theorem main_document_example :
    ((parseDocument ex45).map (fun d => (d.wf, d.toDM.descriptions.length))) = some (true, 5) :=
  example45

end Owl2Verify.SemWeb.Full.ProvN
