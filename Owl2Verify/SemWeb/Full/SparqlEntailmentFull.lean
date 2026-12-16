import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Basic
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Regimes
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlDirect
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Rif
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Instances
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples2
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlParse
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples3
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Examples4
import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Gap

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull

  Complete Lean translation of "SPARQL 1.1 Entailment Regimes" (W3C
  Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-entailment/).
  Coverage table: `audit/semweb/coverage/sparql-entailment.md`.

  Parts:
  * `Basic`     — §1: terms, patterns, mappings, graph equivalence, simple
                  entailment, the conditions of §1.3, regime parts (§1.4);
  * `Regimes`   — §§2–6: vocabularies, Skolemization, (C1)/(C2), solutions,
                  multiplicity, datatypes and canonical literals, the RDF, RDFS,
                  D and OWL 2 RDF-Based regime tables, profiles and checkers;
  * `OwlDirect` — §7 and Appendix B;
  * `OwlParse`  — Appendix B.1 in full: the BGP-to-OWL mapping following the
                  OWL 2 Mapping to RDF Graphs (Tables 3–18), CP 1 – CP 4, and a
                  concrete Direct-regime background built on it;
  * `Rif`       — §8, §9, §10 (with a Horn-rule RIF instance, graph merge and
                  property-path evaluation);
  * `Instances` — concrete simple entailment and a toy XSD datatype map;
  * `Examples`, `Examples2` — the document's examples, Appendix C, and the
                  earlier audit's findings SE-1 and SE-2 reproduced;
  * `Examples3`, `Examples4` — completion-pass checks: handling rows, the
                  remaining worked examples, the parser on the §6–§7 examples,
                  §8.1 uniqueness, §8.4.2.2, §10.
-/
