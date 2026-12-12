import Owl2Verify.SemWeb.Full.ConnegProfile.Model
import Owl2Verify.SemWeb.Full.ConnegProfile.Http
import Owl2Verify.SemWeb.Full.ConnegProfile.Qsa
import Owl2Verify.SemWeb.Full.ConnegProfile.Examples
/-!
  Owl2Verify.SemWeb.Full.ConnegProfile

  Content Negotiation by Profile (W3C Working Draft 20 November 2026,
  https://www.w3.org/TR/2026/WD-dx-prof-conneg-20261120/), translated in full:

  * `ConnegProfile.Model` — 3 Definitions, 4 Namespaces, 7 Abstract Model: profile
    identification and token mappings, the two request types and their responses, the 7.3.2
    best-match order with a reference selector proved to follow it, redirects, independent
    profiles, the Alternate Representations Data Model with its OWL ontology (A.4) and an RDF
    rendering, the 7.5 precedence, and what a valid functional profile is.
  * `ConnegProfile.Http` — 8.1 / A.2 functional profiles and their hierarchy; 8.2 HTTP Headers
    functional profile (parameter model of HTTP, `Accept-Profile` reference parser, profile
    dominance in negotiation, Figure 3 mapping, token mappings, R.1.1.a to R.1.2.d); 9.1.
  * `ConnegProfile.Qsa` — 8.3 QSA functional profiles: URIs, keys, the reading of a QSA request
    as an abstract request with a round-trip theorem, R.2.x and R.3.x, and the relation between
    the two QSA profiles.
  * `ConnegProfile.Examples` — the document's examples.

  Coverage, limits and observations: audit/semweb/coverage/conneg-profile.md.
-/

namespace Owl2Verify.SemWeb.Full.ConnegProfile
end Owl2Verify.SemWeb.Full.ConnegProfile
