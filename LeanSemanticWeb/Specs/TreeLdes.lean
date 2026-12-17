import LeanSemanticWeb.Specs.TreeLdes.Core
import LeanSemanticWeb.Specs.TreeLdes.Tree
import LeanSemanticWeb.Specs.TreeLdes.Search
import LeanSemanticWeb.Specs.TreeLdes.TreeExamples
import LeanSemanticWeb.Specs.TreeLdes.Ldes
import LeanSemanticWeb.Specs.TreeLdes.LdesExamples
import LeanSemanticWeb.Specs.TreeLdes.Tpf
import LeanSemanticWeb.Specs.TreeLdes.TpfExamples
/-!
  LeanSemanticWeb.Specs.TreeLdes

  The TREE hypermedia specification (W3C TREE Community Group, Draft Community Group Report,
  20 June 2025) translated in full, with Linked Data Event Streams (SEMIC, 9 May 2026) and
  Triple Pattern Fragments (Hydra W3C Community Group, unofficial draft) as secondary
  documents:

  * `TreeLdes.Core` — local RDF model, vocabulary IRIs, SHACL property paths (reading and
    evaluation), HTTP dereferencing as a parameter.
  * `TreeLdes.Tree` — TREE 1–6: definitions and search trees, initialization, member
    extraction, traversal (no page fetched twice), relation types and their comparators, both
    readings of section 6 and the pruning theorems for each.
  * `TreeLdes.Search` — TREE 7–8: Hydra search forms with an RFC 6570 subset, XYZ tiles, time
    search; the vocabulary as data and compared with the published vocabulary file.
  * `TreeLdes.TreeExamples` — the TREE document's examples.
  * `TreeLdes.Ldes`, `TreeLdes.LdesExamples` — LDES: initialization run, state, HTTP status
    table, member extraction, unordered and ordered runs (with the emission safety theorem),
    context information, versions, transactions, retention policies; the document's examples.
  * `TreeLdes.Tpf`, `TreeLdes.TpfExamples` — TPF: selectors, the fragment document type,
    controls and parameter encodings, paging, servers, a reference fragment; the examples.

  Coverage, limits and observations: coverage/tree-ldes.md.
-/

namespace LeanSemanticWeb.Specs.TreeLdes
end LeanSemanticWeb.Specs.TreeLdes
