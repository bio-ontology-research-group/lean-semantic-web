import Owl2Verify.SemWeb.Full.SparqlUpdate.Model
import Owl2Verify.SemWeb.Full.SparqlUpdate.Syntax
import Owl2Verify.SemWeb.Full.SparqlUpdate.Validation
import Owl2Verify.SemWeb.Full.SparqlUpdate.Texts
import Owl2Verify.SemWeb.Full.SparqlUpdate.Equivalences
import Owl2Verify.SemWeb.Full.SparqlUpdate.Behaviours
import Owl2Verify.SemWeb.Full.SparqlUpdate.Media

/-!
# SPARQL 1.1 Update (W3C Recommendation 21 March 2013): complete Lean translation

* `Owl2Verify.SemWeb.Full.SparqlUpdate.Model`: graph store, Dataset-UNION / Dataset-DIFF,
  `Dataset(QuadPattern, mu, DS, GS)`, `Dataset(QuadPattern, P, DS, GS)`, the eleven operations,
  abstract syntax of the update language, request translation `Tr`, store policy and failure behaviour.
* `Owl2Verify.SemWeb.Full.SparqlUpdate.Syntax`: the update grammar (productions [4]-[6], [29]-[52],
  [75]-[80], [98]-[109], [136]-[138] of SPARQL 1.1 Query 19.8) as a token-level parser, with the
  grammar notes and the blank node label rule of Section 19.6.
* `Owl2Verify.SemWeb.Full.SparqlUpdate.Validation`: worked examples, theorems, observations, and a
  small evaluator for WHERE patterns (an instance of the parameter `eval'`).
* `Owl2Verify.SemWeb.Full.SparqlUpdate.Texts`: Examples 1-15 and the example of 4.2.4 as request text
  (tokens), parsed and run; the grammar productions on sentences and counter-examples.
* `Owl2Verify.SemWeb.Full.SparqlUpdate.Equivalences`: COPY / MOVE / ADD, CLEAR and implicit graph
  creation described independently of their expansions, and proved to agree with them.
* `Owl2Verify.SemWeb.Full.SparqlUpdate.Behaviours`: every operation with every stated behaviour
  (success, failure, SILENT, creation, store policies) and the clauses of Section 4.2.3 one by one.

* `Owl2Verify.SemWeb.Full.SparqlUpdate.Media`: Appendix B (media type, extension, file type, encoding).

Coverage table: `audit/semweb/coverage/sparql-update.md`.
-/
