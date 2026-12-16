import Owl2Verify.SemWeb.Full.OrgDcat.Core
import Owl2Verify.SemWeb.Full.OrgDcat.Check
import Owl2Verify.SemWeb.Full.OrgDcat.Org
import Owl2Verify.SemWeb.Full.OrgDcat.OrgExamples
import Owl2Verify.SemWeb.Full.OrgDcat.Dcat
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples
import Owl2Verify.SemWeb.Full.OrgDcat.Conformance
import Owl2Verify.SemWeb.Full.OrgDcat.OrgExData
import Owl2Verify.SemWeb.Full.OrgDcat.OrgMore
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExData
import Owl2Verify.SemWeb.Full.OrgDcat.DcatMore
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples2
import Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples3
import Owl2Verify.SemWeb.Full.OrgDcat.Gaps
/-!
  Owl2Verify.SemWeb.Full.OrgDcat

  Lean translation of **The Organization Ontology** (W3C Recommendation, 16 January 2014,
  https://www.w3.org/TR/vocab-org/) and **Data Catalog Vocabulary (DCAT) - Version 3**
  (W3C Recommendation, 22 August 2024, https://www.w3.org/TR/vocab-dcat-3/), with the ontology
  files `http://www.w3.org/ns/org` and `http://www.w3.org/ns/dcat`.

  * `Core`: a small OWL ontology datatype (`ClassExpr`, `Axiom`, `Ontology`), the RDF-based
    semantics of its axioms, and an executable forward-chaining closure with a proved
    soundness theorem (`closure_sound`).
  * `Check`: generic closed-world checks over RDF graphs (domains, ranges, restrictions,
    functional and inverse-functional properties, keys, disjointness) with the datatype value
    spaces as an explicit parameter (`Datatypes`).
  * `Org`, `OrgExamples`: the classes, properties and axioms of the document and of the file,
    their comparison (the file entails the corrected document), the SPARQL rules of 2.2, and
    the document's examples.
  * `Dcat`, `DcatExamples`: the same for DCAT, the table of inverse properties of section 7,
    and the usage constraints of the prose as checks over graphs (series, versions, records,
    landing pages, licences, checksums, periods), with the document's examples.

  * `Conformance`, `OrgMore`, `DcatMore`, `OrgExData`, `DcatExData`, `DcatExamples2` (completion pass,
    December 2026): conformance facts proved in the semantics (subgraphs, extra triples, extended
    profiles), the formal content of the usage notes and sources they rely on, the SPARQL rules
    as specifications, every Turtle example of both documents as generated literal transcriptions
    with checks.

  Core Lean 4 only.  See audit/semweb/coverage/org-dcat.md for the coverage table.
-/
