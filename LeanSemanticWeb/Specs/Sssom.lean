import LeanSemanticWeb.Specs.Sssom.Basic
import LeanSemanticWeb.Specs.Sssom.Schema
import LeanSemanticWeb.Specs.Sssom.Curie
import LeanSemanticWeb.Specs.Sssom.Model
import LeanSemanticWeb.Specs.Sssom.Propagation
import LeanSemanticWeb.Specs.Sssom.TsvSyntax
import LeanSemanticWeb.Specs.Sssom.TsvRead
import LeanSemanticWeb.Specs.Sssom.Hashing
import LeanSemanticWeb.Specs.Sssom.TsvExamples
import LeanSemanticWeb.Specs.Sssom.Rdf
import LeanSemanticWeb.Specs.Sssom.Owl
import LeanSemanticWeb.Specs.Sssom.Chaining
import LeanSemanticWeb.Specs.Sssom.SchemaProse
import LeanSemanticWeb.Specs.Sssom.OboGraphs
import LeanSemanticWeb.Specs.Sssom.OboExamples
import LeanSemanticWeb.Specs.Sssom.Support
import LeanSemanticWeb.Specs.Sssom.OboMeta
/-!
  LeanSemanticWeb.Specs.Sssom

  The Simple Standard for Sharing Ontological Mappings (SSSOM, development edition of the
  specification and the LinkML schema `sssom_schema.yaml`, fetched 11 December 2026) and, as a
  secondary specification, OBO Graphs. Coverage: `coverage/sssom.md`.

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

namespace LeanSemanticWeb.Specs.Sssom
end LeanSemanticWeb.Specs.Sssom
