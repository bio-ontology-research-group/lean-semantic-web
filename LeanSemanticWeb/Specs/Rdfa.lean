/-
RDFa Core 1.1 - Third Edition (W3C Recommendation 17 March 2015),
https://www.w3.org/TR/rdfa-core/ : complete Lean translation.

Namespace `LeanSemanticWeb.Specs.Rdfa`. Parts:
- `Rdfa/Syntax.lean`: RDF terms, abstract DOM, host parameters, attributes (§5), white space
  (§5.2), CURIE syntax (§6), CURIE/IRI/term processing (§7.4), CURIE datatypes (appendix A).
- `Rdfa/Sequence.lean`: evaluation context and local values (§7.2), the Sequence (§7.5,
  steps 1-14, incomplete triples, list mappings, @inlist), processor graph (§7.6), processor
  conformance (§4.1).
- `Rdfa/Context.lean`: initial contexts (§9) with the RDFa 1.1 initial context data, the
  XML+RDFa host (§4.3), the RDFa Vocabulary (appendix B).
- `Rdfa/Expansion.lean`: vocabulary expansion (§7.7, §10) as a rule set; property copying
  (from HTML+RDFa 1.1 §3.5, not part of RDFa Core).
- `Rdfa/Examples.lean`: the document's examples, checked by kernel evaluation.
- `Rdfa/Xsd.lean`: lexical forms of the XSD date and time datatypes (for HTML+RDFa `@datetime`).
- `Rdfa/Rfc3987.lean`: RFC 3986 reference resolution and the RFC 3987 grammar.
- `Rdfa/Html.lean`: HTML+RDFa 1.1 and XHTML+RDFa 1.1 host rules, XML and HTML literals.
- `Rdfa/Schema.lean`: appendix A.1 and A.2 (XML Schema patterns and DTD).
- `Rdfa/Parse.lean`, `Rdfa/SuiteDocs.lean`, `Rdfa/Suite.lean`, `Rdfa/SuiteResults1-5.lean`,
  `Rdfa/Checks.lean`: HTML reader, ASK matcher and a
  hand-translated sample of the official RDFa test suite.
- `Rdfa/Gaps.lean`: §4.2/§4.3 host language and document requirements, §7 other processing
  orders, §7.6 parser errors, §9 context caching, §10.1.1 entailment over the RDF-Based Semantics
  as an argument, HTML5 language, parsing and RDFa 1.0 rules as arguments.

Coverage table: `coverage/rdfa.md`.
-/
import LeanSemanticWeb.Specs.Rdfa.Syntax
import LeanSemanticWeb.Specs.Rdfa.Sequence
import LeanSemanticWeb.Specs.Rdfa.Context
import LeanSemanticWeb.Specs.Rdfa.Expansion
import LeanSemanticWeb.Specs.Rdfa.Examples
import LeanSemanticWeb.Specs.Rdfa.Xsd
import LeanSemanticWeb.Specs.Rdfa.Rfc3987
import LeanSemanticWeb.Specs.Rdfa.Html
import LeanSemanticWeb.Specs.Rdfa.Schema
import LeanSemanticWeb.Specs.Rdfa.Parse
import LeanSemanticWeb.Specs.Rdfa.SuiteDocs
import LeanSemanticWeb.Specs.Rdfa.Suite
import LeanSemanticWeb.Specs.Rdfa.SuiteResults1
import LeanSemanticWeb.Specs.Rdfa.SuiteResults2
import LeanSemanticWeb.Specs.Rdfa.SuiteResults3
import LeanSemanticWeb.Specs.Rdfa.SuiteResults4
import LeanSemanticWeb.Specs.Rdfa.SuiteResults5
import LeanSemanticWeb.Specs.Rdfa.Checks
import LeanSemanticWeb.Specs.Rdfa.Gaps
