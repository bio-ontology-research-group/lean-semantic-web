import LeanSemanticWeb.Specs.SolidWac.Rdf
import LeanSemanticWeb.Specs.SolidWac.Wac
import LeanSemanticWeb.Specs.SolidWac.WacAllow
import LeanSemanticWeb.Specs.SolidWac.N3Patch
import LeanSemanticWeb.Specs.SolidWac.Server
import LeanSemanticWeb.Specs.SolidWac.Clauses
import LeanSemanticWeb.Specs.SolidWac.Proofs
import LeanSemanticWeb.Specs.SolidWac.Proofs2
import LeanSemanticWeb.Specs.SolidWac.Proofs3
import LeanSemanticWeb.Specs.SolidWac.Proofs4
import LeanSemanticWeb.Specs.SolidWac.Examples
/-!
  LeanSemanticWeb.Specs.SolidWac

  Web Access Control, Version 1.0.0 (W3C Solid Community Group, Draft Community Group Report,
  12 May 2024) with the ACL ontology, and the Solid Protocol, Version 0.11.0 (Draft Community
  Group Report, 12 May 2024), translated to Lean:

  * `SolidWac.Rdf` — RDF terms and graphs, prefixes, the ACL ontology (8 classes, 12
    properties) as data with its subclass closure.
  * `SolidWac.Wac` — URIs and slash hierarchy, access modes, Authorizations, Authorization
    Conformance, access subjects, the Effective ACL Resource Algorithm, Authorization
    Evaluation with Web Origin Authorization, operation requirements and the HTTP-method table.
  * `SolidWac.WacAllow` — the WAC-Allow ABNF, server rendering, client processing; the `acl`
    link relation.
  * `SolidWac.N3Patch` — N3 Patch constraints, required modes, the application algorithm.
  * `SolidWac.Server` — a reference Solid server enforcing WAC (HTTP as records).
  * `SolidWac.Clauses` — one predicate per normative requirement.
  * `SolidWac.Proofs` .. `Proofs4` — the reference server satisfies the clauses listed in the
    coverage file.
  * `SolidWac.Examples` — the documents' examples and further checks.

  Coverage, limits and observations: coverage/solid-wac.md.
-/

namespace LeanSemanticWeb.Specs.SolidWac
end LeanSemanticWeb.Specs.SolidWac
