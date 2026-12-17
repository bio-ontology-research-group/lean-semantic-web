import LeanSemanticWeb.Specs.OboGraphs.Json
import LeanSemanticWeb.Specs.OboGraphs.Model
import LeanSemanticWeb.Specs.OboGraphs.Owl
import LeanSemanticWeb.Specs.OboGraphs.Proofs
import LeanSemanticWeb.Specs.OboGraphs.Examples
/-!
  LeanSemanticWeb.Specs.OboGraphs

  OBO Graphs (geneontology/obographs, community specification of the Gene Ontology project;
  repository commit 4cbeffa235f850a1f6df3bbe5c37ee631dea93b4 of 4 November 2026): the README
  specification text, the JSON Schema (`schema/`), and the OWL mapping (README-owlmapping.md).

  * `OboGraphs.Json` — JSON values; the JSON Schema fragment used by the schema files, with a
    validator; the three schema files as data (checked against the files by rendering).
  * `OboGraphs.Model` — the object model (GraphDocument, Graph, Node, Edge, Meta, property
    values, the four axiom objects); decoding of schema-valid JSON and encoding; basic versus
    expressive graphs; identifier expansion through a JSON-LD context (a parameter); the
    placement rule for `version`.
  * `OboGraphs.Owl` — an OWL 2 fragment with its direct semantics; the annotation vocabulary
    (a parameter, with the OBO 1.4 instance); every rule of the mapping document as a function
    (`fromOwl`); the OWL reading of a graph (`Graph.axioms`).
  * `OboGraphs.Proofs` — `fromOwl_sound`, `fromOwl_complete`, `fromOwl_same_models`: on the
    translated axioms the ontology and its graph have the same models; `fromOwl_partition`;
    `synonym_routes_agree`.
  * `OboGraphs.Examples` — the README and mapping-document examples and the repository's
    example files.

  The OBO flat file format is a separate module (`OboFormat`) and is not imported; the few OBO
  vocabulary IRIs needed here are copied in `OboGraphs.Owl`.

  Coverage, limits and observations: coverage/obo-graphs.md.
-/

namespace LeanSemanticWeb.Specs.OboGraphs
end LeanSemanticWeb.Specs.OboGraphs
