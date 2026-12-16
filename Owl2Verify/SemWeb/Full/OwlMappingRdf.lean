/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf

  Complete Lean translation of "OWL 2 Web Ontology Language: Mapping to RDF Graphs (Second
  Edition)", W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-mapping-to-rdf/ .

  Parts:
  * `Syntax`  : Section 1 notation (RDF terms, triples, graphs), the reserved vocabulary, a
                self-contained OWL 2 abstract syntax, structural equivalence.
  * `Forward` : Section 2, the transformation T (Table 1, Table 2 = TANN, Sections 2.3.1-2.3.3).
  * `Reverse` : Section 3, the reverse mapping (3.1.1 includes, Table 4 header, Tables 5-9,
                Table 10 annotations, Tables 11-15 expressions, Tables 16-18 axioms, the
                annotation-assertion step, and "the graph G MUST be empty").
  * `Order`   : Section 3 without a fixed match order (`ParseRel`), with the proof that the
                deterministic parser computes one of its results, and an exhaustive enumerator.
  * `Checks`  : the document's worked examples, round trips over every row of Table 1, OWL 1 DL
                compatibility graphs, error cases, the earlier audit's findings OWLRDF-1/2, and
                the observations listed in `audit/semweb/coverage/owl-mapping-rdf.md`.
  * `Iris`     : string form of the reserved IRIs and the Table 2 prefixes (Section 1).
  * `Includes` : the rule of 3.1.1 as a relation, "as long as applicable" as a run.
  * `Completion` : checks added in the completion pass (December 2026): NN_INT value mapping,
                the literal list condition, Table 5 order, `ParseRel` (NORDF-17), structural
                equivalence, RDF syntax ontology documents.
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Syntax
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Forward
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Reverse
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Order
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks
import Owl2Verify.SemWeb.Full.OwlMappingRdf.ChecksRT
import Owl2Verify.SemWeb.Full.OwlMappingRdf.ChecksObs
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Completion
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Iris
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Includes
