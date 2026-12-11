import Owl2Verify.SemWeb.Full.Shex.Syntax
import Owl2Verify.SemWeb.Full.Shex.Semantics
import Owl2Verify.SemWeb.Full.Shex.Validation
import Owl2Verify.SemWeb.Full.Shex.Examples
import Owl2Verify.SemWeb.Full.Shex.SchemaExamples
import Owl2Verify.SemWeb.Full.Shex.ShExCLex
import Owl2Verify.SemWeb.Full.Shex.ShExC
import Owl2Verify.SemWeb.Full.Shex.ShExJ
import Owl2Verify.SemWeb.Full.Shex.ShExCExamples
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesB
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC2
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC3
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC4
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesC5
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesD
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesD2
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesD3
import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesE
import Owl2Verify.SemWeb.Full.Shex.ShExCChecks
import Owl2Verify.SemWeb.Full.Shex.ShExCChecks2
import Owl2Verify.SemWeb.Full.Shex.ShExCChecks3
import Owl2Verify.SemWeb.Full.Shex.ShExR
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces1
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces2
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces3
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces4
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces5
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces6
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces7
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces8
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces9
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces10
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces11
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces12
import Owl2Verify.SemWeb.Full.Shex.ShExRPieces13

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
  * `Examples`, `SchemaExamples` — the document's examples and the observations;
  * `ShExCLex`, `ShExC`   — Sec. 6: the ShExC terminals (tokenizer, RFC 3986 resolution) and
                       the ShExC grammar with its mapping to the ShExJ abstract syntax;
  * `ShExJ`          — Sec. 4, Appendix A: JSON text, a JSON parser, the strict decoder to the
                       abstract syntax and an encoder;
  * `ShExCExamples`, `ShExCExamplesB`..`E` (with `C2`..`C5`, `D2`, `D3`), `ShExCChecks`, `ShExCChecks2`, `ShExCChecks3` — the ShExC/ShExJ examples of the document and one check
                       per production and terminal;
  * `ShExR`, `ShExRPieces1`..`ShExRPieces13` — Appendix B: the ShExR schema (a ShExC text),
                       parsed declaration by declaration, and used.
  Coverage table: audit/semweb/coverage/shex.md.
-/
