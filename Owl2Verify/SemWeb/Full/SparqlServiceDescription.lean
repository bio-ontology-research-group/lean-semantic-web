import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Core
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Usage
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example1
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example2
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example3
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Extras
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Negotiation
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Accept
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Traces
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Behaviour
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Registries

/-!
Umbrella module for the complete Lean translation of SPARQL 1.1 Service Description
(W3C Recommendation 21 March 2013), namespace `Owl2Verify.SemWeb.Full.SparqlServiceDescription`.

* `Core`: local RDF terms, HTTP environment, Section 2, the vocabulary of Sections 3.2 to 3.4 as
  the document states it and as the published file states it, term-by-term comparison.
* `Usage`: RDFS rules, usage conditions of Section 3 (MUST, IRI objects, inverse functionality).
* `Example1`: the registries of 3.4.9 and the example of Section 4 (two serialisations).
* `Example2`: the example against the usage conditions.
* `Example3`: typings of the example, violation checks, `owl:sameAs` from the inverse-functional
  properties, Sections 2 and 5 (conformance), the example service against the traces.
* `Extras`: further checks on the published file and the document's prose.
* `Negotiation`: Section 2 content negotiation with RFC 2616 14.1 `Accept` preferences.
* `Accept`: the whole `Accept` field value (comma lists, quoted strings, media-type parameters,
  precedence of more specific ranges).
* `Traces`: the HTTP traces of Section 4, field by field, bodies verbatim.
* `Behaviour`: behavioural meaning of 3.1, 3.2.12, 3.2.13 and the features of 3.4.4 to 3.4.8.
* `Registries`: the three registries of 3.4.9 in full, the document's own typing of their IRIs,
  the format SHOULD of 3.2.14/3.2.15, exactness of the RDFS closure on the example.
-/
