import Owl2Verify.SemWeb.Full.SolidAuth.Rdf
import Owl2Verify.SemWeb.Full.SolidAuth.Acp
import Owl2Verify.SemWeb.Full.SolidAuth.AcpServer
import Owl2Verify.SemWeb.Full.SolidAuth.AcpExamples
import Owl2Verify.SemWeb.Full.SolidAuth.WebId
import Owl2Verify.SemWeb.Full.SolidAuth.Oidc
import Owl2Verify.SemWeb.Full.SolidAuth.Time
import Owl2Verify.SemWeb.Full.SolidAuth.Cross
/-!
  Owl2Verify.SemWeb.Full.SolidAuth

  Access Control Policy (ACP), Version 0.9.0 (W3C Solid Community Group, Editor's Draft,
  2022-05-18) with the ACP ontology; Solid-OIDC, Version 0.1.0 (Solid Community Group,
  2022-03-28); WebID 1.0 (WebID Community Group, Draft Community Group Report, 05 March 2014),
  translated to Lean:

  * `SolidAuth.Rdf` — RDF terms and graphs, namespaces, the ACP ontology (8 classes,
    21 properties, 6 named individuals) as data with its integrity checks.
  * `SolidAuth.Acp` — Contexts, Matchers, Policies, Access Controls, ACRs; Satisfied Matcher,
    Satisfied Policy (two readings), Effective Policies, Granted Access Modes, resolution,
    access grant graphs; each with its normative proposition and an agreement proof.
  * `SolidAuth.AcpServer` — the 6.4.2 / 6.5.2 pseudocode as written; ACP 7 server clauses and
    a reference server that meets them.
  * `SolidAuth.AcpExamples` — the ACP examples as checks.
  * `SolidAuth.WebId` — WebID URIs, profile documents, 303 and Turtle clauses, processing.
  * `SolidAuth.Oidc` — Client ID Documents and the JSON-LD context, issuer discovery, ID
    token claims and validation, resource access, a reference OP and Authorization Server.
  * `SolidAuth.Cross` — a Solid-OIDC access token as an ACP Context, end to end.

  Coverage, limits and observations: audit/semweb/coverage/solid-auth.md.
  Web Access Control is in the separate module `SolidWac` (not imported).
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth
end Owl2Verify.SemWeb.Full.SolidAuth
