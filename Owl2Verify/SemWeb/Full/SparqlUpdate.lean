import Owl2Verify.SemWeb.Full.SparqlUpdate.Model
import Owl2Verify.SemWeb.Full.SparqlUpdate.Validation

/-!
# SPARQL 1.1 Update (W3C Recommendation 21 March 2013): complete Lean translation

* `Owl2Verify.SemWeb.Full.SparqlUpdate.Model`: graph store, Dataset-UNION / Dataset-DIFF,
  `Dataset(QuadPattern, mu, DS, GS)`, `Dataset(QuadPattern, P, DS, GS)`, the eleven operations,
  abstract syntax of the update language, request translation `Tr`, store policy and failure behaviour.
* `Owl2Verify.SemWeb.Full.SparqlUpdate.Validation`: worked examples, theorems, observations.

Coverage table: `audit/semweb/coverage/sparql-update.md`.
-/
