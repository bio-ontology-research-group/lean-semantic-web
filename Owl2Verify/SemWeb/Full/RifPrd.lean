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
-/
