/-
  OWL 2 Web Ontology Language: Conformance (Second Edition), W3C Recommendation, 11 Dec 2012,
  https://www.w3.org/TR/owl2-conformance/ : complete Lean translation.

  Parts (namespace `LeanSemanticWeb.Specs.OwlConformance`):
  * `Conformance`: Sections 2 and 4 (document conformance, entailment checkers, query answering,
    the inconsistent ontology), with the notions of other OWL 2 documents as parameters.
  * `TestCases`: Section 3 (test types, test case format, repositories, approval, obligations).
  * `Sample`: validation against a sample of the approved test cases and a toy instance.
  * `Sample2`: a second sample of test cases (completion pass, December 2026).
  * `Completion`: corrections from review and the items added in the completion pass.
-/
import LeanSemanticWeb.Specs.OwlConformance.Conformance
import LeanSemanticWeb.Specs.OwlConformance.TestCases
import LeanSemanticWeb.Specs.OwlConformance.Sample
import LeanSemanticWeb.Specs.OwlConformance.Sample2
import LeanSemanticWeb.Specs.OwlConformance.Completion
