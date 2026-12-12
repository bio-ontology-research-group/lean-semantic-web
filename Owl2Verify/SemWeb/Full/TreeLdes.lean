import Owl2Verify.SemWeb.Full.TreeLdes.Core
import Owl2Verify.SemWeb.Full.TreeLdes.Tree
import Owl2Verify.SemWeb.Full.TreeLdes.Search
import Owl2Verify.SemWeb.Full.TreeLdes.TreeExamples
import Owl2Verify.SemWeb.Full.TreeLdes.Ldes
import Owl2Verify.SemWeb.Full.TreeLdes.LdesExamples
import Owl2Verify.SemWeb.Full.TreeLdes.Tpf
import Owl2Verify.SemWeb.Full.TreeLdes.TpfExamples
/-!
  Owl2Verify.SemWeb.Full.TreeLdes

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

  Coverage, limits and observations: audit/semweb/coverage/tree-ldes.md.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes
end Owl2Verify.SemWeb.Full.TreeLdes
