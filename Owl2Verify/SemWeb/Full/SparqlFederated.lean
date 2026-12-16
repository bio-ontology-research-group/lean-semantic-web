import Owl2Verify.SemWeb.Full.SparqlFederated.Core
import Owl2Verify.SemWeb.Full.SparqlFederated.Syntax
import Owl2Verify.SemWeb.Full.SparqlFederated.Props
import Owl2Verify.SemWeb.Full.SparqlFederated.Examples
import Owl2Verify.SemWeb.Full.SparqlFederated.Bounded
import Owl2Verify.SemWeb.Full.SparqlFederated.BoundedExamples
import Owl2Verify.SemWeb.Full.SparqlFederated.Grammar
import Owl2Verify.SemWeb.Full.SparqlFederated.Serialize
import Owl2Verify.SemWeb.Full.SparqlFederated.MoreExamples
import Owl2Verify.SemWeb.Full.SparqlFederated.Gap

/-!
# SPARQL 1.1 Federated Query: complete Lean translation

W3C Recommendation 21 March 2013 (<https://www.w3.org/TR/sparql11-federated-query/>), namespace
`Owl2Verify.SemWeb.Full.SparqlFederated`.

* `Core`: local algebra (solution mappings, multisets, Join, LeftJoin, Minus, Union, Filter, Extend,
  Table, Graph, Service), the endpoint environment parameter, `Invocation` and `eval` (Section 3.2,
  Section 4 variable endpoint).
* `Syntax`: abstract syntax of group graph patterns with `SERVICE [SILENT] VarOrIri {P}` (query
  grammar rule [59]) and the translation of Section 3.1; concrete federations.
* `Props`: general facts (Definition of Service, SILENT, error propagation, `Z` identity,
  conformance of Section 5).
* `Examples`: every example of the Recommendation with its result.
* `Grammar`: parser for query grammar rules [53]-[68] (with [59] SERVICE) over a token stream,
  checked on the document's queries (Section 5 conformance of query strings, token level).
* `Serialize`: Section 3.2 "Q is the serialization of P in SPARQL syntax", with a proof that the
  serialisation translates back to an equivalent pattern (patterns without SERVICE and VALUES).
* `MoreExamples`: checks added in the completion pass (1.1.2, 2.2 federation support, 2.4
  result limits).
* `Gap`: IRI syntax as an argument (`Pattern.iris`, `Dataset.iris`, `IrisValid`), conformance of
  query strings with the tokeniser as an argument (`ConformsString`), completeness of the
  service-safeness checking algorithm (`safeB_iff`).
* `Bounded`, `BoundedExamples`: SUPPLEMENT from the Buil-Aranda et al. paper (boundedness, strong
  boundedness, service-boundedness, service-safeness, Propositions 1 and 2); these are not in the
  Recommendation.
-/
