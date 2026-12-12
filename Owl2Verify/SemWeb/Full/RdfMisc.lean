import Owl2Verify.SemWeb.Full.RdfMisc.Core
import Owl2Verify.SemWeb.Full.RdfMisc.Semantics
import Owl2Verify.SemWeb.Full.RdfMisc.DatasetModels
import Owl2Verify.SemWeb.Full.RdfMisc.DatasetExamples
import Owl2Verify.SemWeb.Full.RdfMisc.RdfJson
import Owl2Verify.SemWeb.Full.RdfMisc.RdfJsonExamples
import Owl2Verify.SemWeb.Full.RdfMisc.Paging
import Owl2Verify.SemWeb.Full.RdfMisc.PagingExamples

/-!
  Owl2Verify.SemWeb.Full.RdfMisc

  Complete Lean translations of three small RDF Working Group / LDP Working Group notes:

  * RDF 1.1: On Semantics of RDF Datasets (W3C Working Group Note, 25 February 2014):
    `Core`, `Semantics`, `DatasetModels`, `DatasetExamples`
    (namespace `Owl2Verify.SemWeb.Full.RdfMisc`).
  * RDF 1.1 JSON Alternate Serialization (RDF/JSON) (W3C Working Group Note, 7 November 2013):
    `RdfJson`, `RdfJsonExamples` (namespace `Owl2Verify.SemWeb.Full.RdfMisc.RdfJson`).
  * Linked Data Platform Paging 1.0 (W3C Working Group Note, 30 June 2015):
    `Paging`, `PagingExamples` (namespace `Owl2Verify.SemWeb.Full.RdfMisc.Paging`).

  Coverage, validation and observations: `audit/semweb/coverage/rdf-misc.md`.
-/
