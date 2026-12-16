import Owl2Verify.SemWeb.Full.OwlTime.Syntax
import Owl2Verify.SemWeb.Full.OwlTime.Vocabulary
import Owl2Verify.SemWeb.Full.OwlTime.Semantics
import Owl2Verify.SemWeb.Full.OwlTime.Allen
import Owl2Verify.SemWeb.Full.OwlTime.AllenTheory
import Owl2Verify.SemWeb.Full.OwlTime.Composition
import Owl2Verify.SemWeb.Full.OwlTime.Calendar
import Owl2Verify.SemWeb.Full.OwlTime.Positions
import Owl2Verify.SemWeb.Full.OwlTime.Model
import Owl2Verify.SemWeb.Full.OwlTime.Examples
import Owl2Verify.SemWeb.Full.OwlTime.Checks
import Owl2Verify.SemWeb.Full.OwlTime.Appendix
import Owl2Verify.SemWeb.Full.OwlTime.Xsd
import Owl2Verify.SemWeb.Full.OwlTime.XsdChecks
import Owl2Verify.SemWeb.Full.OwlTime.Completion
import Owl2Verify.SemWeb.Full.OwlTime.Gaps
/-!
# Time Ontology in OWL (W3C Candidate Recommendation Draft, 15 November 2022): full Lean translation

Namespace `Owl2Verify.SemWeb.Full.OwlTime`.  Parts:

* `OwlTime.Syntax`: the small OWL ontology datatype (class expressions, axioms), a regular-expression
  matcher and the three pattern datatypes of Section 4.3;
* `OwlTime.Vocabulary`: Section 4 as data (18 classes, 58 properties, 3 datatypes, individuals), with
  provenance (document, ontology file, Gregorian months), and integrity checks;
* `OwlTime.Semantics`: OWL direct semantics of the axiom forms, entailment, consequences of Section 4,
  the unsatisfiability of the deprecated class `time:January` (earlier finding VOC-5);
* `OwlTime.Allen`, `AllenTheory`, `Composition`: time lines, temporal entities, the Allen relations,
  their laws, composition facts, the IANA descriptions of Section 6, rational instants;
* `OwlTime.Calendar`, `Positions`: Gregorian calendar and clock, date-time descriptions, durations,
  temporal reference systems as parameters, temporal positions and instants;
* `OwlTime.Model`: a model of the temporal-topology axioms over any time line;
* `OwlTime.Examples`: the document's worked examples checked;
* `OwlTime.Appendix`: Section 2 namespaces and Appendix A checked against Section 4;
* `OwlTime.Xsd`, `XsdChecks`: the XML Schema 1.1 date/time and duration datatypes OWL-Time uses
  (lexical spaces, lexical maps, `timeOnTimeline`), the seven position properties of an instant,
  `hasXSDDuration`, checked against both documents;
* `OwlTime.Completion`: items added in the completion pass (December 2026).

The coverage table is `audit/semweb/coverage/owl-time.md`.
-/
