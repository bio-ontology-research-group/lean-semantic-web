import LeanSemanticWeb.Specs.Ldp.Core
import LeanSemanticWeb.Specs.Ldp.Ontology
import LeanSemanticWeb.Specs.Ldp.Server
import LeanSemanticWeb.Specs.Ldp.Clauses
import LeanSemanticWeb.Specs.Ldp.Proofs
import LeanSemanticWeb.Specs.Ldp.Proofs2
import LeanSemanticWeb.Specs.Ldp.Proofs3
import LeanSemanticWeb.Specs.Ldp.Proofs4
import LeanSemanticWeb.Specs.Ldp.Proofs5
import LeanSemanticWeb.Specs.Ldp.Proofs6
import LeanSemanticWeb.Specs.Ldp.Misc
import LeanSemanticWeb.Specs.Ldp.Headers
import LeanSemanticWeb.Specs.Ldp.Client
import LeanSemanticWeb.Specs.Ldp.Examples
import LeanSemanticWeb.Specs.Ldp.Examples2
import LeanSemanticWeb.Specs.Ldp.Gaps
import LeanSemanticWeb.Specs.Ldp.Examples3
/-!
  LeanSemanticWeb.Specs.Ldp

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
  * `Ldp.Proofs` .. `Ldp.Proofs6`, `Ldp.Misc` — the reference server satisfies every clause
    (`serve_conforms`); containment and membership invariants of POST and DELETE; the
    interaction model is never changed (`serve_c5_2_3_4_fixed`).
  * `Ldp.Headers` — the `Accept-Post` syntax of 7.1.1 (RFC 7231 media ranges, RFC 7230 lists).
  * `Ldp.Client` — Section 2 client and server as data (exchange logs), the conforming server
    of Section 3, the client clauses 4.2.4.5, 4.3.1.11, 5.2.3.1 on logs.
  * `Ldp.Examples` .. `Ldp.Examples3` — the document's Examples 1 to 25 and further checks.

  Coverage, limits and observations: coverage/ldp.md.
-/

namespace LeanSemanticWeb.Specs.Ldp
end LeanSemanticWeb.Specs.Ldp
