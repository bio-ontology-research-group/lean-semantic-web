import Owl2Verify.SemWeb.Full.SparqlFederated.Core
import Owl2Verify.SemWeb.Full.SparqlFederated.Syntax
import Owl2Verify.SemWeb.Full.SparqlFederated.Props
import Owl2Verify.SemWeb.Full.SparqlFederated.Examples
import Owl2Verify.SemWeb.Full.SparqlFederated.Bounded
import Owl2Verify.SemWeb.Full.SparqlFederated.BoundedExamples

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
* `Bounded`, `BoundedExamples`: SUPPLEMENT from the Buil-Aranda et al. paper (boundedness, strong
  boundedness, service-boundedness, service-safeness, Propositions 1 and 2); these are not in the
  Recommendation.
-/
