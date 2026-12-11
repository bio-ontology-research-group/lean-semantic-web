import Owl2Verify.SemWeb.Full.SosaSsn.Syntax
import Owl2Verify.SemWeb.Full.SosaSsn.Core
import Owl2Verify.SemWeb.Full.SosaSsn.Align
import Owl2Verify.SemWeb.Full.SosaSsn.Inventory
import Owl2Verify.SemWeb.Full.SosaSsn.Modules
import Owl2Verify.SemWeb.Full.SosaSsn.Engine
import Owl2Verify.SemWeb.Full.SosaSsn.ExampleData
import Owl2Verify.SemWeb.Full.SosaSsn.Checks
import Owl2Verify.SemWeb.Full.SosaSsn.Entail
import Owl2Verify.SemWeb.Full.SosaSsn.Examples
import Owl2Verify.SemWeb.Full.SosaSsn.AlignFiles
import Owl2Verify.SemWeb.Full.SosaSsn.Consistency
import Owl2Verify.SemWeb.Full.SosaSsn.FileChecks
import Owl2Verify.SemWeb.Full.SosaSsn.ExamplesMore

/-!
# Semantic Sensor Network Ontology (W3C Recommendation, 19 October 2017)

Full translation: the SOSA and SSN vocabularies, the System Capabilities and Sample Relations
modules, the alignments, the modularisation, and the worked examples as data in a small OWL
ontology datatype (`Syntax`), with checks (`Checks`, `Entail`, `Examples`).  Part files:
`Syntax` (OWL datatype, semantics, import and Section 11.2 checks), `Core` (the four ontologies),
`Align` (Section 6), `Inventory` (Sections 4.2 and the table of contents), `Modules` (Section 2),
`Engine` (typing engine with soundness proof), `ExampleData` (Section 7 and Appendix B).
Completion pass (December 2026): `AlignFiles` (the five served alignment files and the
`rdfs:isDefinedBy` metadata of the core files, as data), `Consistency` (one-element models and a
proved decision procedure for them: Section 2 "logically consistent"), `FileChecks` (served files
versus printed tables, errata 6 and 7, review corrections, consistency of the modules, namespace
tables), `ExamplesMore` (Examples 1 to 3, 11, 13, 15, 18, 20, 22, 24, errata 2, 5, 9 applied, and
the "should" conditions of 4.3.2.3 and 4.4.2.3).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn
end Owl2Verify.SemWeb.Full.SosaSsn
