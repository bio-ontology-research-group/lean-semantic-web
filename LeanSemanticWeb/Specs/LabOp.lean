import LeanSemanticWeb.Specs.LabOp.Basic
import LeanSemanticWeb.Specs.LabOp.Model
import LeanSemanticWeb.Specs.LabOp.Tables
import LeanSemanticWeb.Specs.LabOp.Imports
import LeanSemanticWeb.Specs.LabOp.Uml
import LeanSemanticWeb.Specs.LabOp.Execution
import LeanSemanticWeb.Specs.LabOp.Examples
/-!
  LeanSemanticWeb.Specs.LabOp

  Laboratory Open Protocol language (LabOP, formerly PAML), Version 1.0.0-alpha: the LaTeX
  source of the specification (repository Bioprotocols/labop-specification, commit 8bde3ce,
  16 January 2023), translated in full:

  * `LabOp.Basic` — §2 conventions (requirement levels, cardinalities, aggregation), §3.1 URIs,
    §3.2 namespaces, §3.3 primitive types, the document model, §6 serialisation formats.
  * `LabOp.Model` — the form of a class description and what it requires of a document.
  * `LabOp.Tables` — §4 and §5: the 63 class descriptions with their 79 property statements,
    generated from the LaTeX source.
  * `LabOp.Imports` — §3.4 types, §3.5 closure and document composition, §3.6 to §3.8 the
    imported SBOL, PROV-O and OM classes.
  * `LabOp.Uml` — §4 the prose requirements on control nodes and ordered values.
  * `LabOp.Execution` — §5 the prose requirements on execution records, flows, sample
    collections, masks and sample data.
  * `LabOp.Examples` — the specification's examples and checks of the tables.
  * `LabOp.DefectProofs` — the defect statements.

  Coverage and limits: coverage/labop.md. Defects and tests on the reference implementation:
  defects/labop.md.
-/

namespace LeanSemanticWeb.Specs.LabOp
end LeanSemanticWeb.Specs.LabOp
