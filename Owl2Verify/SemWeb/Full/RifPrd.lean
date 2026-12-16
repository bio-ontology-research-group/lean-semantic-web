import Owl2Verify.SemWeb.Full.RifPrd.Syntax
import Owl2Verify.SemWeb.Full.RifPrd.Conditions
import Owl2Verify.SemWeb.Full.RifPrd.Actions
import Owl2Verify.SemWeb.Full.RifPrd.Rules
import Owl2Verify.SemWeb.Full.RifPrd.Soundness
import Owl2Verify.SemWeb.Full.RifPrd.Safeness
import Owl2Verify.SemWeb.Full.RifPrd.ModelTheory
import Owl2Verify.SemWeb.Full.RifPrd.Conformance
import Owl2Verify.SemWeb.Full.RifPrd.Xml
import Owl2Verify.SemWeb.Full.RifPrd.Examples
import Owl2Verify.SemWeb.Full.RifPrd.Bounded
import Owl2Verify.SemWeb.Full.RifPrd.Completion
import Owl2Verify.SemWeb.Full.RifPrd.Schema
import Owl2Verify.SemWeb.Full.RifPrd.Presentation
import Owl2Verify.SemWeb.Full.RifPrd.CoreXml
import Owl2Verify.SemWeb.Full.RifPrd.Checks
import Owl2Verify.SemWeb.Full.RifPrd.TestCases
import Owl2Verify.SemWeb.Full.RifPrd.Attributes
import Owl2Verify.SemWeb.Full.RifPrd.StateSets

/-!
# RIF Production Rule Dialect (Second Edition), W3C Recommendation 5 February 2013

Lean translation of the whole document (https://www.w3.org/TR/rif-prd/), namespace
`Owl2Verify.SemWeb.Full.RifPrd`. Parts:

* `Syntax`: §2.1 conditions, §2.1.4 well-formedness, §3.1 actions, §4.1 rules, groups, §5.1
  documents (abstract syntax).
* `Conditions`: §2.2 operational semantics of conditions (matching, states of the fact base,
  satisfaction), built-ins as a parameter, an executable matcher with its correctness proof.
* `Actions`: §3.2 the transition relation of atomic actions, compound actions, an executable
  action interpreter with its soundness proof.
* `Rules`: §4.2 rule instances, conflict set, PICK with rif:forwardChaining (refraction,
  priority, recency, tie-break), halting, the production rule system, an interpreter with fuel.
* `Soundness`: the interpreter is sound for the relational semantics.
* `Safeness`: §4.1.3 binding patterns, boundedness, safeness, normal form, §4.1.4, §4.2.2,
  §5.1–5.2 documents.
* `ModelTheory`: Appendix 12.
* `Conformance`: §6 built-in actions, §7 conformance and RIF-Core serialisation.
* `Xml`: §8 and Appendix 13 (XML to abstract syntax).
* `Examples`: the worked examples and the observations of the audit.
* `Bounded` (completion pass): §4.1.3 boundedness and variable safeness as inductive relations;
  the fuel-bounded checks are sound for them.
* `Completion` (completion pass): the priority range, the literal partial order of §3.1.3, the
  normalised semantics of §4.2.2, labeled terminal transition systems (§4.2.3), recursive
  well-formedness and the semantics of documents (§5.1.3, §5.2), the literal Herbrand
  interpretation of §12.3.
* `Schema` (completion pass): the XML schema of Appendix 13 as a validator; admissible documents
  (§7.2).
* `Presentation` (completion pass): a printer for the presentation syntax of §9.
* `CoreXml` (completion pass): XML serialisation of conditions and of the RIF-Core form of §7.3.
* `Checks` (completion pass): further validation (Examples 9.1 and 7.1, schema checks, documents).
* `TestCases` (completion pass): a sample of the official RIF test cases for PRD.
* `Attributes`: namespaces and attributes of the XML syntax, and the attribute declarations of
  Appendix 13.
* `StateSets`: §2.2.2 states of the fact base for arbitrary sets of ground atomic formulas.
-/
