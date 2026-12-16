import Owl2Verify.SemWeb.Full.Sssom.Basic
import Owl2Verify.SemWeb.Full.Sssom.Schema
import Owl2Verify.SemWeb.Full.Sssom.Curie
import Owl2Verify.SemWeb.Full.Sssom.Model
import Owl2Verify.SemWeb.Full.Sssom.Propagation
import Owl2Verify.SemWeb.Full.Sssom.TsvSyntax
import Owl2Verify.SemWeb.Full.Sssom.TsvRead
import Owl2Verify.SemWeb.Full.Sssom.Hashing
import Owl2Verify.SemWeb.Full.Sssom.TsvExamples
import Owl2Verify.SemWeb.Full.Sssom.Rdf
import Owl2Verify.SemWeb.Full.Sssom.Owl
import Owl2Verify.SemWeb.Full.Sssom.Chaining
import Owl2Verify.SemWeb.Full.Sssom.SchemaProse
import Owl2Verify.SemWeb.Full.Sssom.OboGraphs
import Owl2Verify.SemWeb.Full.Sssom.OboExamples
import Owl2Verify.SemWeb.Full.Sssom.Support
import Owl2Verify.SemWeb.Full.Sssom.OboMeta
/-!
  Owl2Verify.SemWeb.Full.Sssom

  The Simple Standard for Sharing Ontological Mappings (SSSOM, development edition of the
  specification and the LinkML schema `sssom_schema.yaml`, fetched 11 December 2026) and, as a
  secondary specification, OBO Graphs. Coverage: `audit/semweb/coverage/sssom.md`.

  Parts: `Basic` (strings, decimals, dates), `Schema` (slots, classes, enumerations),
  `Curie` (prefix maps), `Model` (records and their conditions), `Propagation` (propagation,
  condensation, cardinality, versions), `TsvSyntax` / `TsvRead` (SSSOM/TSV), `Hashing`
  (record identifiers), `TsvExamples`, `Rdf` (SSSOM/RDF, JSON), `Owl` (OWL/RDF and the meaning
  of mappings), `Chaining` (chaining and inference), `SchemaProse` (prose against schema),
  `OboGraphs` / `OboExamples`, `Support` (implementations: SSSOM/TSV support, the Mapping
  Sameness Identifier, confidence defaults, typed-extension checks, RDF prefix declarations,
  CURIEs, the propagated form, reading doubles and extensions back), `OboMeta` (nested `meta`,
  `meta` as OWL annotations).
-/

namespace Owl2Verify.SemWeb.Full.Sssom
end Owl2Verify.SemWeb.Full.Sssom
