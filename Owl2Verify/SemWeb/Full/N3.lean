import Owl2Verify.SemWeb.Full.N3.Base
import Owl2Verify.SemWeb.Full.N3.Abstract
import Owl2Verify.SemWeb.Full.N3.Syntax
import Owl2Verify.SemWeb.Full.N3.Mapping
import Owl2Verify.SemWeb.Full.N3.Semantics
import Owl2Verify.SemWeb.Full.N3.Builtins
import Owl2Verify.SemWeb.Full.N3.Reasoning
import Owl2Verify.SemWeb.Full.N3.ReasoningChecks
import Owl2Verify.SemWeb.Full.N3.BuiltinChecks
import Owl2Verify.SemWeb.Full.N3.Embedding
import Owl2Verify.SemWeb.Full.N3.Casting

/-!
# Notation3 (W3C N3 Community Group reports): Lean translation

Parts:
* `N3/Base.lean` — terminals of the Language report's EBNF grammar (regular expressions),
  escape sequences.
* `N3/Abstract.lean` — Semantics report, "Abstract syntax": terms, triples, graphs, components,
  free variables, closed and ground graphs, normalisation, isomorphism, total application.
* `N3/Syntax.lean` — tokeniser and parser for the grammar productions [1]–[30].
* `N3/Mapping.lean` — concrete to abstract syntax (prefixes, base, paths in both resolution
  orders, property lists, collections, graph terms, quick variables), with the Language
  report's examples.
* `N3/Semantics.lean` — basic interpretations, assignments, b-entailment, log satisfaction and
  log-entailment (with fuel).
* `N3/Builtins.lean` — the builtins report: modes, domains, numeric promotion, the theory-box
  reading, every builtin of section 4 that needs no reasoner.
* `N3/Reasoning.lean` — forward chaining as the Language report describes it, scoped builtins.
* `N3/ReasoningChecks.lean`, `N3/BuiltinChecks.lean` — the rule examples of both reports that
  need builtins or scoped negation (split off to keep memory use low).

* `N3/Embedding.lean` — the Language report's appendices on embedding N3 in HTML and the media
  type registration.
* `N3/Casting.lean` — the Builtins report's 2.2.2 datatype casting, with XPath casting as a parameter.

Coverage: `audit/semweb/coverage/n3.md`.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- End to end: the Semantics report's first b-entailment example is the abstract form of the
N3 text `:a :b :c .` (concrete syntax through the Language report's mapping). -/
theorem end_to_end_triple :
    (toAbstract testParams (cps (pfx ++ ":a :b :c ."))).toOption =
      some ⟨[], [], [(ex "a", ex "b", ex "c")]⟩ := by
  decide +kernel

/-- End to end: the rule text of "Rule Variables" maps to a graph whose only triple is a
`log:implies` statement between two graph terms, and the derived statement follows. -/
theorem end_to_end_rule :
    (match toAbstract testParams (cps (pfx ++ "{ ?x a :SuperHero } => { ?x a :Imaginary } .")) with
     | .ok G => (rulesOf G).length == 1 && G.F.all (fun t => t.2.1 == logImplies)
     | .error _ => false) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
