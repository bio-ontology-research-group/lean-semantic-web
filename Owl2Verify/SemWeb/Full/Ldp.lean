import Owl2Verify.SemWeb.Full.Ldp.Core
import Owl2Verify.SemWeb.Full.Ldp.Ontology
import Owl2Verify.SemWeb.Full.Ldp.Server
import Owl2Verify.SemWeb.Full.Ldp.Clauses
import Owl2Verify.SemWeb.Full.Ldp.Proofs
import Owl2Verify.SemWeb.Full.Ldp.Proofs2
import Owl2Verify.SemWeb.Full.Ldp.Proofs3
import Owl2Verify.SemWeb.Full.Ldp.Proofs4
import Owl2Verify.SemWeb.Full.Ldp.Proofs5
import Owl2Verify.SemWeb.Full.Ldp.Misc
import Owl2Verify.SemWeb.Full.Ldp.Examples
import Owl2Verify.SemWeb.Full.Ldp.Examples2
/-!
  Owl2Verify.SemWeb.Full.Ldp

  Linked Data Platform 1.0 (W3C Recommendation, 26 February 2015), translated in full:

  * `Ldp.Core` — Sections 2 and 7.2.2: RDF terms and graphs, the LDP vocabulary IRIs, the class
    hierarchy of Fig. 2 and 3, interaction models, a minimal HTTP model (methods, media types
    and `Accept`, `Link`), the `Prefer` header grammar of 7.2.2.
  * `Ldp.Ontology` — the vocabulary file (all 29 terms) as data, compared with the document.
  * `Ldp.Server` — Sections 4 and 5 as an executable state model of a server: GET, HEAD,
    OPTIONS, POST, PUT, PATCH, DELETE on LDP-RS, LDP-NR, Basic / Direct / Indirect Containers,
    containment and membership triples, content negotiation, Prefer hints, headers.
  * `Ldp.Clauses` — one `Prop` per MUST / MUST NOT (and checkable SHOULD) clause over a
    request / response / state transition.
  * `Ldp.Proofs` .. `Ldp.Proofs5`, `Ldp.Misc` — the reference server satisfies every clause
    (`serve_conforms`); containment and membership invariants of POST and DELETE.
  * `Ldp.Examples`, `Ldp.Examples2` — the document's Examples 1 to 25 and further checks.

  Coverage, limits and observations: audit/semweb/coverage/ldp.md.
-/

namespace Owl2Verify.SemWeb.Full.Ldp
end Owl2Verify.SemWeb.Full.Ldp
