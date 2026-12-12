/-
HTML+RDFa 1.1 - Second Edition (W3C Recommendation 17 March 2015),
https://www.w3.org/TR/html-rdfa/ : Lean translation, with RDFa Lite 1.1 - Second Edition,
XHTML+RDFa 1.1 - Third Edition (both W3C Recommendations 17 March 2015) and Microdata to RDF -
Second Edition (W3C Interest Group Note 16 December 2014) as secondary documents.

Namespace `Owl2Verify.SemWeb.Full.HtmlRdfa`. Parts:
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

Coverage table: `audit/semweb/coverage/html-rdfa.md`.
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Base
import Owl2Verify.SemWeb.Full.HtmlRdfa.Core
import Owl2Verify.SemWeb.Full.HtmlRdfa.Html
import Owl2Verify.SemWeb.Full.HtmlRdfa.Lite
import Owl2Verify.SemWeb.Full.HtmlRdfa.Microdata
import Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml
import Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksLite
import Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksMicrodata
