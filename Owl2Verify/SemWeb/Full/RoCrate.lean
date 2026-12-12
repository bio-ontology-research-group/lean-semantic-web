import Owl2Verify.SemWeb.Full.RoCrate.Basic
import Owl2Verify.SemWeb.Full.RoCrate.Uri
import Owl2Verify.SemWeb.Full.RoCrate.Model
import Owl2Verify.SemWeb.Full.RoCrate.RulesCore
import Owl2Verify.SemWeb.Full.RoCrate.RulesEntities
import Owl2Verify.SemWeb.Full.RoCrate.RulesProfiles
import Owl2Verify.SemWeb.Full.RoCrate.Rdf
import Owl2Verify.SemWeb.Full.RoCrate.Algorithms
import Owl2Verify.SemWeb.Full.RoCrate.Conformance
import Owl2Verify.SemWeb.Full.RoCrate.ExamplesData
import Owl2Verify.SemWeb.Full.RoCrate.Examples1
import Owl2Verify.SemWeb.Full.RoCrate.Examples2
/-!
  Owl2Verify.SemWeb.Full.RoCrate

  A Lean translation of the RO-Crate Metadata Specification 1.2 (researchobject.org
  community, status "Recommendation", published 2025-06-04, https://w3id.org/ro/crate/1.2),
  all pages: Introduction, Terminology, RO-Crate Structure, Metadata of the RO-Crate, Root
  Data Entity, Data Entities, Contextual Entities, The focus of an RO-Crate, Provenance of
  entities, Profiles, Workflows and scripts, and the appendices (Changelog, Handling relative
  URI references, Implementation notes, RO-Crate JSON-LD).

  * `Basic`: character lists, JSON and its parser.
  * `Uri`: identifier classification, RFC 3986 resolution and relativization, percent-encoding,
    ISO 8601 dates (reference implementations of what the specification delegates).
  * `Model`: reserved names, the RO-Crate JSON-LD Context term mappings, documents and
    entities, the parameters `Env`, Data/Contextual entities, "Finding the Root Data Entity".
  * `RulesCore`, `RulesEntities`, `RulesProfiles`: one Boolean check per requirement.
  * `Rdf`: JSON-LD expansion, RDF triples, the SPARQL root query.
  * `Algorithms`: retrieving a crate over an abstract Web, identifiers of referenced crates,
    Attached/Detached conversions, relativizing, flattening, Web-behaviour checks.
  * `Conformance`: the requirement table with RFC 2119 levels and `Conforms`.
  * `ExamplesData`, `Examples1`, `Examples2`: the specification's examples, verbatim, checked.

  The headline results are collected below.
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-- The headline results (for `#print axioms`). -/
theorem headline :
    -- the running example and the minimal example conform
    ((parseDoc introRunning).map fun d =>
      conformsMust { mode := .attached [cs! "ro-crate-metadata.json", cs! "data.csv"] } d) =
      some true ∧
    ((parseDoc rootMinimal).map fun d =>
      conformsMust { mode := .attached [cs! "ro-crate-metadata.json"] } d) = some true ∧
    -- the Attached-to-Detached conversion loses the root for the exact-match algorithm
    ((parseDoc relFlattened).map fun d =>
      rootId (absolutize (cs! "http://example.com/c/ro-crate-metadata.json") d)) = some none ∧
    -- the complete workflow example is not a conforming crate
    ((parseDoc wfComplete).map rootRequiredProps) = some false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Owl2Verify.SemWeb.Full.RoCrate
