import LeanSemanticWeb.Specs.Shex.Syntax
import LeanSemanticWeb.Specs.Shex.Semantics
import LeanSemanticWeb.Specs.Shex.Validation
import LeanSemanticWeb.Specs.Shex.Examples
import LeanSemanticWeb.Specs.Shex.SchemaExamples
import LeanSemanticWeb.Specs.Shex.ShExCLex
import LeanSemanticWeb.Specs.Shex.ShExC
import LeanSemanticWeb.Specs.Shex.ShExJ
import LeanSemanticWeb.Specs.Shex.ShExCExamples
import LeanSemanticWeb.Specs.Shex.ShExCExamplesB
import LeanSemanticWeb.Specs.Shex.ShExCExamplesC
import LeanSemanticWeb.Specs.Shex.ShExCExamplesC2
import LeanSemanticWeb.Specs.Shex.ShExCExamplesC3
import LeanSemanticWeb.Specs.Shex.ShExCExamplesC4
import LeanSemanticWeb.Specs.Shex.ShExCExamplesC5
import LeanSemanticWeb.Specs.Shex.ShExCExamplesD
import LeanSemanticWeb.Specs.Shex.ShExCExamplesD2
import LeanSemanticWeb.Specs.Shex.ShExCExamplesD3
import LeanSemanticWeb.Specs.Shex.ShExCExamplesE
import LeanSemanticWeb.Specs.Shex.ShExCChecks
import LeanSemanticWeb.Specs.Shex.ShExCChecks2
import LeanSemanticWeb.Specs.Shex.ShExCChecks3
import LeanSemanticWeb.Specs.Shex.ShExR
import LeanSemanticWeb.Specs.Shex.ShExRPieces1
import LeanSemanticWeb.Specs.Shex.ShExRPieces2
import LeanSemanticWeb.Specs.Shex.ShExRPieces3
import LeanSemanticWeb.Specs.Shex.ShExRPieces4
import LeanSemanticWeb.Specs.Shex.ShExRPieces5
import LeanSemanticWeb.Specs.Shex.ShExRPieces6
import LeanSemanticWeb.Specs.Shex.ShExRPieces7
import LeanSemanticWeb.Specs.Shex.ShExRPieces8
import LeanSemanticWeb.Specs.Shex.ShExRPieces9
import LeanSemanticWeb.Specs.Shex.ShExRPieces10
import LeanSemanticWeb.Specs.Shex.ShExRPieces11
import LeanSemanticWeb.Specs.Shex.ShExRPieces12
import LeanSemanticWeb.Specs.Shex.ShExRPieces13

/-!
  LeanSemanticWeb.Specs.Shex

  Complete Lean translation of the Shape Expressions Language 2.1 (Final Community Group
  Report, 8 October 2019, https://shex.io/shex-semantics/), namespace
  `LeanSemanticWeb.Specs.Shex`.  Parts:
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
  Coverage table: coverage/shex.md.
-/
