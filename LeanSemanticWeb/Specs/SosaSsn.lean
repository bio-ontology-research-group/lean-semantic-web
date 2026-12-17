import LeanSemanticWeb.Specs.SosaSsn.Syntax
import LeanSemanticWeb.Specs.SosaSsn.Core
import LeanSemanticWeb.Specs.SosaSsn.Align
import LeanSemanticWeb.Specs.SosaSsn.Inventory
import LeanSemanticWeb.Specs.SosaSsn.Modules
import LeanSemanticWeb.Specs.SosaSsn.Engine
import LeanSemanticWeb.Specs.SosaSsn.ExampleData
import LeanSemanticWeb.Specs.SosaSsn.Checks
import LeanSemanticWeb.Specs.SosaSsn.Entail
import LeanSemanticWeb.Specs.SosaSsn.Examples
import LeanSemanticWeb.Specs.SosaSsn.AlignFiles
import LeanSemanticWeb.Specs.SosaSsn.Consistency
import LeanSemanticWeb.Specs.SosaSsn.FileChecks
import LeanSemanticWeb.Specs.SosaSsn.ExamplesMore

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

namespace LeanSemanticWeb.Specs.SosaSsn
end LeanSemanticWeb.Specs.SosaSsn
