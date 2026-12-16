import Owl2Verify.SemWeb.Full.Prov.Dm
import Owl2Verify.SemWeb.Full.Prov.ConstraintsBasic
import Owl2Verify.SemWeb.Full.Prov.ConstraintsRules
import Owl2Verify.SemWeb.Full.Prov.Normalise
import Owl2Verify.SemWeb.Full.Prov.ConstraintsExamples
import Owl2Verify.SemWeb.Full.Prov.Ontology
import Owl2Verify.SemWeb.Full.Prov.Mapping
import Owl2Verify.SemWeb.Full.Prov.DmExtra
import Owl2Verify.SemWeb.Full.Prov.ConstraintsExtra
import Owl2Verify.SemWeb.Full.Prov.ConstraintsTests
import Owl2Verify.SemWeb.Full.Prov.OntologyExtra
import Owl2Verify.SemWeb.Full.Prov.Gaps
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
  * Completion pass (December 2026): `Prov.DmExtra` (PROV-DM Tables 1, 2, 5, Example 54, and
    the PROV-N/SPARQL lexical grammar of qualified names that PROV-DM delegates),
    `Prov.ConstraintsExtra` (PROV-CONSTRAINTS Table 2, §3 compliance, exact §7.2 document
    equivalence), `Prov.ConstraintsTests` (37 cases of the official PROV-CONSTRAINTS test
    suite), `Prov.OntologyExtra` (PROV-O Table 1, Example 7 as printed).

  Coverage, limits and observations: audit/semweb/coverage/prov.md.
-/

namespace Owl2Verify.SemWeb.Full.Prov
end Owl2Verify.SemWeb.Full.Prov
