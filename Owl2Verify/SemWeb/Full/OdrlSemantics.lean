import Owl2Verify.SemWeb.Full.OdrlSemantics.Model
import Owl2Verify.SemWeb.Full.OdrlSemantics.Semantics
import Owl2Verify.SemWeb.Full.OdrlSemantics.Properties
import Owl2Verify.SemWeb.Full.OdrlSemantics.Examples

/-!
# ODRL Formal Semantics (W3C ODRL Community Group draft)

Lean translation of https://w3c.github.io/odrl/formal-semantics/, a Community Group draft
(`CG-DRAFT`, last changed 2 December 2026; saved 12 December 2026).  It is not a W3C
Recommendation.  The ODRL Information Model itself is translated in the separate module `Odrl`,
which is not imported here.

* `OdrlSemantics.Model`: terminology, the policy model the evaluator reads, State of the World,
  Evaluation Request, Behaviour, the state values and the Evaluation Report.
* `OdrlSemantics.Semantics`: the parameters (`Oracle`), the semantics of policies, permissions,
  conditions, prohibitions and obligations, the policy result and the report generator.
* `OdrlSemantics.Properties`: structural facts proved for every oracle.
* `OdrlSemantics.Examples`: the examples A1, B1, C1, C2, A2, E42 and the example test suite.
-/
