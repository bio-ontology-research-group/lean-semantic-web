import Owl2Verify.SemWeb.Full.Prov.Dm
import Owl2Verify.SemWeb.Full.Prov.ConstraintsBasic
import Owl2Verify.SemWeb.Full.Prov.ConstraintsRules
import Owl2Verify.SemWeb.Full.Prov.Normalise
import Owl2Verify.SemWeb.Full.Prov.ConstraintsExamples
import Owl2Verify.SemWeb.Full.Prov.Ontology
import Owl2Verify.SemWeb.Full.Prov.Mapping
/-!
  Owl2Verify.SemWeb.Full.Prov

  The W3C PROV family (Recommendations of 30 April 2013), translated in full:

  * `Prov.Dm` — PROV-DM: The PROV Data Model (types and relations of all six components with
    their attributes, the abstract syntax of statements, bundles and documents, Tables 4-10,
    the document's examples).
  * `Prov.ConstraintsBasic`, `Prov.ConstraintsRules`, `Prov.Normalise`,
    `Prov.ConstraintsExamples` — PROV-CONSTRAINTS: Definitions 1-4, Inferences 5-21,
    Constraints 22-56 as rule data, unification and merging, the normalisation procedure,
    validity and equivalence checkers (with fuel), bundles and documents, and the document's
    worked examples.
  * `Prov.Ontology` — PROV-O: every class, property and axiom of the OWL file as data, the
    document's normative tables checked against it, a direct-semantics reading of the axioms.
  * `Prov.Mapping` — PROV-DM ↔ PROV-O through the qualification pattern.

  Coverage, limits and observations: audit/semweb/coverage/prov.md.
-/

namespace Owl2Verify.SemWeb.Full.Prov
end Owl2Verify.SemWeb.Full.Prov
