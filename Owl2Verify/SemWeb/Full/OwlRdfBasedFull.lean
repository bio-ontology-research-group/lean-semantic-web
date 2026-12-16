/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull

  Complete Lean translation of "OWL 2 Web Ontology Language RDF-Based Semantics (Second
  Edition)", W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-rdf-based-semantics/ .
  Coverage table: audit/semweb/coverage/owl-rdf-based.md.

  Parts (in document order):
  * `Vocab`      : Sections 2 - 3 (generalized RDF graphs, Tables 3.1 - 3.4) and the RDF /
                   RDFS vocabularies and axiomatic triples of the RDF Semantics (2004).
  * `Interp`     : Section 4 (datatypes with facets, datatype maps, Definition 4.1,
                   D-interpretations with facets, Table 4.1, ICEXT) and the conventions of
                   Section 5 (sequences, ISEQ, INNI, cardinalities).
  * `Conditions` : Section 5, Tables 5.1 - 5.15 row by row; Definitions 4.2 - 4.5.
  * `Axiomatic`  : Section 6, Tables 6.1 - 6.5 and the soundness of Sections 6.2 / 6.3.
  * `Appendix`   : Section 7 (F(D), Theorem 7.1 and the Balancing Lemma as stated claims,
                   Definition Balanced) and Section 8 (Tables 8.1 - 8.6), with the proved
                   inconsistency of the comprehension conditions (Sections 8 / 9).
  * `Validation` : Section 7.1 example entailment (RDF-Based side, and the Functional-Syntax
                   side in namespace `Fn`), Section 7.3 Steps 2 / 3 examples, stated facts of
                   Sections 5.3, 5.7, 5.10, 5.15, 8.6 and 9, observations.
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Vocab
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Interp
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Conditions
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Axiomatic
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Appendix
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Validation
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Notes
