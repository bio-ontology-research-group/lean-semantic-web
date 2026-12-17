/-
HTML+RDFa 1.1 - Second Edition (W3C Recommendation 17 March 2015),
https://www.w3.org/TR/html-rdfa/ : Lean translation, with RDFa Lite 1.1 - Second Edition,
XHTML+RDFa 1.1 - Third Edition (both W3C Recommendations 17 March 2015) and Microdata to RDF -
Second Edition (W3C Interest Group Note 16 December 2014) as secondary documents.

Namespace `LeanSemanticWeb.Specs.HtmlRdfa`. Parts:
- `HtmlRdfa/Base.lean`: RDF terms, the HTML DOM tree datatype, the parser parameter, tokens,
  IRI resolution stand-in, language of a node, XSD lexical forms.
- `HtmlRdfa/Core.lean`: CURIE processing and the RDFa Core Sequence (stand-in), with one switch
  per HTML+RDFa §3.1 extension.
- `HtmlRdfa/Html.lean`: HTML+RDFa §2-§5 (rule sets, initial contexts, base, language, XML and
  HTML literals, property copying, syntax extensions, `@xmlns:` handling).
- `HtmlRdfa/Lite.lean`: RDFa Lite 1.1 conformance; XHTML+RDFa 1.1 conformance, document type
  and attribute collection.
- `HtmlRdfa/Microdata.lean`: Microdata to RDF (item model, registry, conversion, predicate URI
  generation, vocabulary expansion, `itemprop-reverse`).
- `HtmlRdfa/ChecksHtml.lean`, `ChecksLite.lean`, `ChecksMicrodata.lean`: the documents'
  examples and rules, checked by kernel evaluation.

Coverage table: `coverage/html-rdfa.md`.
-/
import LeanSemanticWeb.Specs.HtmlRdfa.Base
import LeanSemanticWeb.Specs.HtmlRdfa.Core
import LeanSemanticWeb.Specs.HtmlRdfa.Html
import LeanSemanticWeb.Specs.HtmlRdfa.Lite
import LeanSemanticWeb.Specs.HtmlRdfa.Microdata
import LeanSemanticWeb.Specs.HtmlRdfa.ChecksHtml
import LeanSemanticWeb.Specs.HtmlRdfa.ChecksLite
import LeanSemanticWeb.Specs.HtmlRdfa.ChecksMicrodata
