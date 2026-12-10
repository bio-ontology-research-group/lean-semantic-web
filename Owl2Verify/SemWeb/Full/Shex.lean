import Owl2Verify.SemWeb.Full.Shex.Syntax
import Owl2Verify.SemWeb.Full.Shex.Semantics
import Owl2Verify.SemWeb.Full.Shex.Validation
import Owl2Verify.SemWeb.Full.Shex.Examples
import Owl2Verify.SemWeb.Full.Shex.SchemaExamples

/-!
  Owl2Verify.SemWeb.Full.Shex

  Complete Lean translation of the Shape Expressions Language 2.1 (Final Community Group
  Report, 8 October 2019, https://shex.io/shex-semantics/), namespace
  `Owl2Verify.SemWeb.Full.Shex`.  Parts:
  * `Syntax`         — Sec. 2, 3, 5.1, Appendix A: RDF terms, graph access, the ShExJ abstract
                       syntax, well-formedness, terminals, ShapeMaps;
  * `Semantics`      — Sec. 5.3–5.5: parameters, node constraints, satisfies, matches
                       (declarative and executable), matchesShape;
  * `Validation`     — Sec. 5.2, 5.6, 5.7: reference and negation requirements, dependency
                       graph, stratification, completeTyping (declarative, brute force,
                       greatest fixed point), isValid, imports;
  * `Examples`, `SchemaExamples` — the document's examples and the observations.
  Coverage table: audit/semweb/coverage/shex.md.
-/
