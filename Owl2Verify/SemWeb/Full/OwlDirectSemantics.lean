import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Syntax
import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Semantics
import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Basic
import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Findings

/-!
  Owl2Verify.SemWeb.Full.OwlDirectSemantics

  Complete Lean translation of "OWL 2 Web Ontology Language: Direct Semantics (Second
  Edition)", W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-direct-semantics/ .

  * `Syntax`    own abstract syntax (Tables 1, 3 to 10), ontologies, imports and axiom
                closure with anonymous individuals standardised apart (Section 2.3.7).
  * `Semantics` datatype maps and vocabularies (2.1), interpretations (2.2), Tables 1, 3, 4
                (2.2.1 to 2.2.3), Tables 5 to 10 (2.3), models (2.4), inference problems,
                conjunctive queries and the decidability restriction (2.5).
  * `Basic`     structural facts and worked checks on concrete interpretations.
  * `Findings`  agreement with `Owl2Verify.Certify` on SROIQ (Section 1), Theorem DS1
                stated and refuted (Section 3), the facet-function issue (Section 2.1).

  Coverage table: `audit/semweb/coverage/owl-direct-semantics.md`.
-/
