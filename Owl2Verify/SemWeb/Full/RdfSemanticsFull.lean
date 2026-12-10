import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Syntax
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Simple
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Skolem
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Interp
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Models
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Rules

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull

  Complete Lean translation of W3C "RDF 1.1 Semantics" (Recommendation, 25 February 2014,
  https://www.w3.org/TR/rdf11-mt/), namespace `Owl2Verify.SemWeb.Full.RdfSemanticsFull`.

  Parts:
  * `Syntax`  - Section 4 (terminology: names, vocabularies, subgraphs, ground graphs,
                instances, proper instances, isomorphism, lean graphs), Section 4.1 (union,
                merge), vocabulary tables, RDF and RDFS axiomatic triples as data;
  * `Simple`  - Section 3 (semantic extensions, monotonicity MUST), Section 5 (simple
                interpretations, ground truth conditions), 5.1 (blank nodes), 5.2 (simple
                entailment), 5.3 (properties of simple entailment with Appendix C proofs);
  * `Skolem`  - 5.1.1 example, decision procedure for simple entailment, Section 6
                (skolemization and its four properties);
  * `Interp`  - Section 7 (datatypes, D-interpretations, D-entailment), Section 8 (RDF
                interpretations, rdfD1/rdfD2), Section 9 (RDFS interpretations, rdfs1-13);
  * `Models`  - example datatype theory, the document's examples, explicit RDF and RDFS
                models, refutation of the reversed monotonicity claims (7.2, 9.2) and of
                two "rdfs-valid" triples;
  * `Rules`   - Section 10 (datasets), Appendix A (closures, executable closure, soundness,
                completeness claim and its refutation), Appendix B, Appendix D.

  Coverage: audit/semweb/coverage/rdf-semantics.md.
-/
