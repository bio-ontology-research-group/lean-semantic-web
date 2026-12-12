import Owl2Verify.SemWeb.Full.Lws.Json
import Owl2Verify.SemWeb.Full.Lws.Discovery
import Owl2Verify.SemWeb.Full.Lws.Store
import Owl2Verify.SemWeb.Full.Lws.Server
import Owl2Verify.SemWeb.Full.Lws.Clauses
import Owl2Verify.SemWeb.Full.Lws.Notify
import Owl2Verify.SemWeb.Full.Lws.Authn
import Owl2Verify.SemWeb.Full.Lws.Examples
import Owl2Verify.SemWeb.Full.Lws.Examples2
/-!
  Owl2Verify.SemWeb.Full.Lws

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026) and the LWS 1.0
  Authentication Suites for OpenID Connect (WD 03 December 2026), SAML 2.0 and Controlled
  Identifiers (WDs 16 November 2026), translated:

  * `Lws.Json` — JSON values, URI syntax as a parameter, RFC 3339 date-time.
  * `Lws.Discovery` — Sections 2 to 5: terms, operations and core responses, the Section 4
    delegation, the storage description (data model, discovery, MoveResource, StorageRoot,
    `@context`), Examples 1 to 3.
  * `Lws.Store` — Sections 6 and 7: storage state, containment integrity, listing
    authorization, container representations and their RDF reading.
  * `Lws.Server` — Section 8: HTTP model, linkset resources, the reference server `serve`
    (create, read, update, delete, metadata update, move, pagination, negotiation).
  * `Lws.Clauses` — the MUST clauses of Sections 5.1.2, 6, 7, 8, 10 over any server
    transition (`ServerClauses`) and the 8.7 status table.
  * `Lws.Notify` — Sections 9 to 11: notifications, subscriptions, media type and profile,
    content negotiation, pagination model, JSON-LD context; Examples 4 to 7.
  * `Lws.Authn` — the three authentication suites (serialisation, validation, token types)
    with their examples.
  * `Lws.Examples` — the HTTP examples of Sections 7, 8 and 10 run on `serve`, each checked
    against every clause.

  Coverage, limits and observations: audit/semweb/coverage/lws.md.
-/

namespace Owl2Verify.SemWeb.Full.Lws
end Owl2Verify.SemWeb.Full.Lws
