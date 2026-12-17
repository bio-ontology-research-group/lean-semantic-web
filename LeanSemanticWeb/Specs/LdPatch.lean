import LeanSemanticWeb.Specs.LdPatch.Rdf
import LeanSemanticWeb.Specs.LdPatch.Syntax
import LeanSemanticWeb.Specs.LdPatch.Lexical
import LeanSemanticWeb.Specs.LdPatch.Parser
import LeanSemanticWeb.Specs.LdPatch.Exec
import LeanSemanticWeb.Specs.LdPatch.Theorems
import LeanSemanticWeb.Specs.LdPatch.Conformance
import LeanSemanticWeb.Specs.LdPatch.Http
import LeanSemanticWeb.Specs.LdPatch.Examples1
import LeanSemanticWeb.Specs.LdPatch.Examples2
import LeanSemanticWeb.Specs.LdPatch.Examples3
import LeanSemanticWeb.Specs.LdPatch.TestSuiteBase
import LeanSemanticWeb.Specs.LdPatch.TestSuite1
import LeanSemanticWeb.Specs.LdPatch.TestSuite2
import LeanSemanticWeb.Specs.LdPatch.TestSuite3
import LeanSemanticWeb.Specs.LdPatch.TestSuite4
import LeanSemanticWeb.Specs.LdPatch.TestSuite5

/-!
# Linked Data Patch Format (LD Patch), W3C Working Group Note 28 July 2015: Lean translation

Namespace `LeanSemanticWeb.Specs.LdPatch`. Coverage: `coverage/ld-patch.md`.

* `Rdf`: RDF terms, graphs as sets, blank nodes of the target graph and of the patch,
  isomorphism with an explicit renaming.
* `Syntax`: the abstract "Linked Data patch" (Section 3, 4.3): statements, paths, slices,
  argument graphs.
* `Lexical`: every terminal production of Section 6 on code points.
* `Parser`: the non-terminal productions of Section 6, Turtle semantics of argument graphs
  (4.1), IRI resolution against the target IRI (a parameter), the 400 checks of 4.3.8.
* `Exec`: path expressions (4.2), the seven operations (4.3.1-4.3.7, UpdateList by
  Appendix A), the 422 checks and atomicity (4.3.8), unambiguous blank nodes (4.3.9).
* `Theorems`: atomicity, status codes, effects of each operation, freshness of patch blank
  nodes, Cut, slices, and the 4.3.9 claim about graphs of blank nodes only.
* `Conformance`: the four conformance classes of Section 3, Appendix B constants.
* `Http`: the HTTP layer of a conforming server (LDP PATCH and RFC 5789 decisions as an
  argument, 415 for other media types) and atomicity against concurrent GETs.
* `Examples1`-`3`: every example of the document (Examples 1-24, the slice list of 4.3.7,
  Fig. 1-2), each error condition of 4.3.8, terminal tests.
* `TestSuiteBase`, `TestSuite1`-`5`: the official test suite, 500 of its 503 tests as theorems
  (the 3 others disagree; coverage file).

This file is also the module named `LeanSemanticWeb.Specs.LdPatch` in the coverage file.
-/
