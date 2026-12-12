import Owl2Verify.SemWeb.Full.Vcalm.Json
import Owl2Verify.SemWeb.Full.Vcalm.Architecture
import Owl2Verify.SemWeb.Full.Vcalm.Schemas
import Owl2Verify.SemWeb.Full.Vcalm.Issuing
import Owl2Verify.SemWeb.Full.Vcalm.Query
import Owl2Verify.SemWeb.Full.Vcalm.Workflow
import Owl2Verify.SemWeb.Full.Vcalm.Interact
import Owl2Verify.SemWeb.Full.Vcalm.Examples
import Owl2Verify.SemWeb.Full.Vcalm.Findings
/-!
  Owl2Verify.SemWeb.Full.Vcalm

  VC API for Lifecycle Management (VCALM) v1.0, W3C Working Draft 7 December 2026, translated
  with HTTP bodies as JSON values and every delegated mechanism (cryptography, DID resolution,
  JSON Schema, the template language, the URL Standard, QR symbology, date-time parsing) as a
  parameter:

  * `Vcalm.Json` — JSON values, the OpenAPI schema subset with a validator, `urn:uuid`, JSON
    pointers, `path-absolute`.
  * `Vcalm.Architecture` — roles and components (1.2, 2.1, 2.2), the 3.1 endpoint tables,
    the conformance classes of 1.3, authorization (ZCAP actions, the OAuth 2.0 scope grammar,
    forbidden authorization), options, content serialization, payload sizes (2.4).
  * `Vcalm.Schemas` — the request / response schema of every endpoint and the response tables.
  * `Vcalm.Issuing` — 3.2 issuing (credentialId rules, proof sets / chains), stored
    credentials and presentations, 3.3 verification (3.8.1 errors versus warnings), 3.3.3
    challenges, 3.8 problem details.
  * `Vcalm.Query` — 3.4 VPRs, Query By Example, DID Authentication, logical operations; 3.5
    derive / present; D.1 unknown proofs.
  * `Vcalm.Workflow` — 3.6 workflows, exchanges, the exchange messages, a reference workflow
    engine, current VPR, callbacks.
  * `Vcalm.Interact` — 3.7 interaction URLs, QR codes, schemes, protocols responses; appendix
    E status lists.
  * `Vcalm.Examples` — the document's examples, and a run of the engine on Example 15.
  * `Vcalm.Findings` — consistency checks between 1.3 and the 3.1 tables.

  Coverage, limits and observations: audit/semweb/coverage/vcalm.md.
-/

namespace Owl2Verify.SemWeb.Full.Vcalm
end Owl2Verify.SemWeb.Full.Vcalm
