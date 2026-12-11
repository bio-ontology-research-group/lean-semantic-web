import Owl2Verify.SemWeb.Full.ShaclFull.Rdf
import Owl2Verify.SemWeb.Full.ShaclFull.Paths
import Owl2Verify.SemWeb.Full.ShaclFull.Sparql
import Owl2Verify.SemWeb.Full.ShaclFull.Shapes
import Owl2Verify.SemWeb.Full.ShaclFull.Validate
import Owl2Verify.SemWeb.Full.ShaclFull.Syntax
import Owl2Verify.SemWeb.Full.ShaclFull.Report
import Owl2Verify.SemWeb.Full.ShaclFull.Facts
import Owl2Verify.SemWeb.Full.ShaclFull.Examples
import Owl2Verify.SemWeb.Full.ShaclFull.ExamplesSparql
import Owl2Verify.SemWeb.Full.ShaclFull.ShaclShacl
import Owl2Verify.SemWeb.Full.ShaclFull.Completion

/-!
  Owl2Verify.SemWeb.Full.ShaclFull

  Complete Lean translation of "Shapes Constraint Language (SHACL)", W3C Recommendation
  20 July 2017, https://www.w3.org/TR/shacl/ .  Coverage table:
  `audit/semweb/coverage/shacl.md`.

  Parts (in document order):
  * `Rdf`       1.1 terminology: terms, graphs, values, SHACL lists, SHACL subclass / type /
                class / instance, bindings and solutions; character classes for the syntax
                rules; SPARQL str / STRLEN / lang / langMatches; integers.
  * `Paths`     2.3.1 property paths: syntax rules, path mapping (literal and repaired),
                equivalence, SPARQL surface syntax, SPARQL 1.1 18.4 evaluation, 1.1 path
                values.
  * `Sparql`    Appendix A pre-binding (Replace, restrictions), 5.2 PATH position and $PATH
                substitution, SPARQL 1.1 as a parameter (`SparqlEngine`), a toy evaluator.
  * `Shapes`    2.1-2.3 shapes, components and parameters, constraints, targets, severity,
                messages, deactivation; 3.4.3 recursion; 4 component table; 4.7.3 siblings;
                5.2.1 prefixes; 6.2 SPARQL-based components and validator selection.
  * `Validate`  3.4, 3.5, 3.6.2, 3.7, every Core validator (4 / Appendix D), 5.3, 6.3.
  * `Syntax`    Appendix B syntax rules as a decidable check.
  * `Report`    1.5 entailment, 3.1 / 3.3 shapes graph assembly, 3.4 main `validate`
                function (data graph × shapes graph → validation report), 3.6.1 results graph.
  * `Facts`     structural lemmas.
  * `Examples`, `ExamplesSparql`: the document's worked examples and the earlier audit's
                findings, checked by `decide`.
  * `ShaclShacl` Appendix C, the whole SHACL-SHACL shapes graph as triples.
  * `Completion` completion pass (December 2026): BCP 47 language tags (RFC 5646 grammar),
                the "same language tag" recommendations, 2.3.2 non-validating properties,
                3.6 result limits, 6.2.2 label templates, a sample of the W3C test suite.

  The executable validator is `validate : Params → Graph → Graph → Bool →
  Except String ValidationReport` (Report.lean).
-/
