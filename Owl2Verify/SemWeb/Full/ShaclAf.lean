import Owl2Verify.SemWeb.Full.ShaclAf.Rdf
import Owl2Verify.SemWeb.Full.ShaclAf.Core
import Owl2Verify.SemWeb.Full.ShaclAf.Targets
import Owl2Verify.SemWeb.Full.ShaclAf.Expressions
import Owl2Verify.SemWeb.Full.ShaclAf.Rules
import Owl2Verify.SemWeb.Full.ShaclAf.Syntax
import Owl2Verify.SemWeb.Full.ShaclAf.Js
import Owl2Verify.SemWeb.Full.ShaclAf.Consistency
import Owl2Verify.SemWeb.Full.ShaclAf.ExampleEngine
import Owl2Verify.SemWeb.Full.ShaclAf.Examples
import Owl2Verify.SemWeb.Full.ShaclAf.ExamplesExpr
import Owl2Verify.SemWeb.Full.ShaclAf.ExamplesRules
import Owl2Verify.SemWeb.Full.ShaclAf.ExamplesJs

/-!
  Owl2Verify.SemWeb.Full.ShaclAf

  Lean translation of "SHACL Advanced Features", W3C Working Group Note 08 June 2017,
  https://www.w3.org/TR/shacl-af/ , with "SHACL JavaScript Extensions", W3C Working Group Note
  08 June 2017, https://www.w3.org/TR/shacl-js/ , as secondary document (interfaces only).
  Coverage table: `audit/semweb/coverage/shacl-af.md`.

  Parts (in document order):
  * `Rdf`          RDF terms, graphs, SHACL lists, types, local names, property paths (copied
                   from the SHACL translation `ShaclFull`, not imported).
  * `Core`         SHACL Core targets, prefix declarations, parameter declarations (copied);
                   decimals, sorting, label templates; the SPARQL engine and SHACL Core
                   validation as parameters.
  * `Targets`      Sec. 2 conformance and extension hooks; Sec. 3 custom targets, SPARQL-based
                   targets and target types; Sec. 4 annotation properties.
  * `Expressions`  Sec. 5 SHACL functions; Sec. 6 node expressions (syntax and Eval); Sec. 7
                   expression constraints.
  * `Rules`        Sec. 8 rules: syntax, order, deactivation, entailment regime, the 8.4
                   execution procedure, triple rules, SPARQL rules; structural theorems.
  * `Syntax`       Appendix A, every syntax rule as a check.
  * `Js`           SHACL-JS: API, executables, libraries, constraints, components, functions,
                   rules, targets, its Appendix A; the hooks plugging it into SHACL-AF.
  * `Consistency`   Sec. 8.2 consistent semantics of multi-type rules; SHACL-JS 3.1.2 blank node ids.
  * `ExampleEngine`, `Examples`, `ExamplesExpr`, `ExamplesRules`, `ExamplesJs`: the worked
                   examples of both documents, checked by `decide +kernel`.

  The rules engine is `runRules : Params → Graph → Graph → Except String Graph` (Rules.lean);
  node expressions are evaluated by `eval` / `evalNode` (Expressions.lean).
-/
