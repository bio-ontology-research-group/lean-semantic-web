import LeanSemanticWeb.Specs.SolidAuth.Rdf
import LeanSemanticWeb.Specs.SolidAuth.Acp
import LeanSemanticWeb.Specs.SolidAuth.AcpServer
import LeanSemanticWeb.Specs.SolidAuth.AcpExamples
import LeanSemanticWeb.Specs.SolidAuth.WebId
import LeanSemanticWeb.Specs.SolidAuth.Oidc
import LeanSemanticWeb.Specs.SolidAuth.Time
import LeanSemanticWeb.Specs.SolidAuth.Cross
/-!
  LeanSemanticWeb.Specs.SolidAuth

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

  Coverage, limits and observations: coverage/solid-auth.md.
  Web Access Control is in the separate module `SolidWac` (not imported).
-/

namespace LeanSemanticWeb.Specs.SolidAuth
end LeanSemanticWeb.Specs.SolidAuth
