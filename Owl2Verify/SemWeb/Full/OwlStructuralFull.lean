import Owl2Verify.SemWeb.Full.OwlStructuralFull.Syntax
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Restrictions
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Global
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Semantics
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Parser
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples11

/-!
# OWL 2 Web Ontology Language: Structural Specification and Functional-Style Syntax (Second
Edition), full translation

`Owl2Verify.SemWeb.Full.OwlStructuralFull` translates https://www.w3.org/TR/owl2-syntax/ (all of
it except the datatype map of Section 4, which is a parameter `DatatypeMapParam`):

* `Syntax`: IRIs, reserved vocabulary (Tables 2, 3), literals, entities, property expressions,
  data ranges, class expressions, all axiom kinds, annotations, ontologies, ontology documents,
  structural equivalence (§2.1), the grammar side conditions of Appendix 13.
* `Restrictions`: occurrence functions, arity of data ranges, the local restrictions of §§5–10,
  typing constraints (§5.8), imports, import closure, axiom closure, anonymous individual
  renaming (§3.5), prefix expansion (§3.7), canonical parsing (§3.6), OWL 2 ontology (§3).
* `Global`: §11 (simple roles, property hierarchy, datatypes, anonymous individuals) and the
  OWL 2 DL conditions of §3.
* `Semantics`: the meaning sentences of §§6–9 as a Prop-valued interpretation, the syntactic
  shortcuts proved correct.
* `Parser`: tokenisation (§2.2) and a parser for the Appendix 13 grammar.
* `Examples`, `Examples11`: the document's examples and the earlier audit's findings.

The coverage report is `audit/semweb/coverage/owl-structural.md`.
-/
