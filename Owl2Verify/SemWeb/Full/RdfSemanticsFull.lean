import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Syntax
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Simple
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Skolem
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Interp
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Models
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Rules
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Complete
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Appendices
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Containers
import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Datatypes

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
                completeness claim and its refutation), Appendix B, Appendix D;
  completion pass (December 2026):
  * `Complete`   - isomorphism symmetry and mutual instances (Section 4), entailment by sets
                   of graphs (5.2), change notes (partial IL, datatype map, ill-typed
                   literals), 7.2.1 "ill-typed literals are the only way", Section 9 remarks
                   (RDF axioms derivable from RDFS), Section 10 datasets;
  * `Appendices` - Appendix A (soundness of the legal procedure, its incompleteness, RDF
                   completeness and "tautologies" refuted, closures finite), Appendix B (finite
                   interpretations with the N+B+1 bound, simple entailment), Appendix C (the
                   lean lemma for finite graphs);
  * `Containers` - Appendix D: every stated entailment and non-entailment, for RDFS;
  * `Datatypes`  - the lexical-to-value maps of 26 datatypes transcribed from XML Schema 1.1,
                   XML 1.0, BCP 47 and rdf:PlainLiteral, with their semantic conditions.

  Coverage: audit/semweb/coverage/rdf-semantics.md.
-/
