import Owl2Verify.SemWeb.Full.ShapeTrees.Base
import Owl2Verify.SemWeb.Full.ShapeTrees.Tree
import Owl2Verify.SemWeb.Full.ShapeTrees.Algorithms
import Owl2Verify.SemWeb.Full.ShapeTrees.Operations
import Owl2Verify.SemWeb.Full.ShapeTrees.Examples
import Owl2Verify.SemWeb.Full.ShapeTrees.Runs
import Owl2Verify.SemWeb.Full.ShapeTrees.Virtual
/-!
  Owl2Verify.SemWeb.Full.ShapeTrees

  Shape Trees Specification (W3C Solid Community Group draft, 2 September 2026, from the
  repository `shapetrees/specification`; normative text unchanged since the editor's draft of
  3 December 2021 except for the namespace `https://w3id.org/shapetrees#`), translated in full,
  with HTTP, RDF syntaxes, the shape languages and ShExPath as parameters:

  * `ShapeTrees.Base` — RDF and HTTP models, namespaces, the vocabulary file as data with its
    integrity checks, the resource-type table (section 2).
  * `ShapeTrees.Tree` — shape trees, references, managers, assignments, descriptions and
    description sets (sections 2, 3, 7); the ShEx schema, all eight shapes, as conformance
    checks; extraction and serialisation.
  * `ShapeTrees.Algorithms` — a resource-server model and the four algorithms of section 6, with
    the readings needed where the text cannot be run as written (`Reading.repaired`,
    `Reading.literal`).
  * `ShapeTrees.Operations` — section 5: Discover, Plant, Unplant, Create, Update, Delete
    (client and server sides), the two `Link` MUSTs of 3.1, shape tree consistency, a
    reference server `handle` with proofs of the MUST clauses.
  * `ShapeTrees.Examples`, `ShapeTrees.Runs`, `ShapeTrees.Virtual` — the document's snippets,
    tables and HTTP examples, complete runs on the physical hierarchy of section 2, the virtual
    hierarchy, and the observations.

  Coverage, limits and observations: audit/semweb/coverage/shape-trees.md.
-/

namespace Owl2Verify.SemWeb.Full.ShapeTrees
end Owl2Verify.SemWeb.Full.ShapeTrees
