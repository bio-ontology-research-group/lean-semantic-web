import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Core
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Usage
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example1
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example2
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example3
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Extras

/-!
Umbrella module for the complete Lean translation of SPARQL 1.1 Service Description
(W3C Recommendation 21 March 2013), namespace `Owl2Verify.SemWeb.Full.SparqlServiceDescription`.

* `Core`: local RDF terms, HTTP environment, Section 2, the vocabulary of Sections 3.2 to 3.4 as
  the document states it and as the published file states it, term-by-term comparison.
* `Usage`: RDFS rules, usage conditions of Section 3 (MUST, IRI objects, inverse functionality).
* `Example1`: the registries of 3.4.9 and the example of Section 4 (two serialisations).
* `Example2`: the example against the usage conditions.
* `Example3`: typings of the example, violation checks, Sections 2 and 5 (conformance).
* `Extras`: further checks on the published file and the document's prose.
-/
