import LeanSemanticWeb.Specs.DidCore.Syntax
import LeanSemanticWeb.Specs.DidCore.SyntaxProofs
import LeanSemanticWeb.Specs.DidCore.Rfc3986
import LeanSemanticWeb.Specs.DidCore.DataModel
import LeanSemanticWeb.Specs.DidCore.Properties
import LeanSemanticWeb.Specs.DidCore.Representations
import LeanSemanticWeb.Specs.DidCore.Resolution
import LeanSemanticWeb.Specs.DidCore.ResolutionProofs
import LeanSemanticWeb.Specs.DidCore.Methods
import LeanSemanticWeb.Specs.DidCore.Examples
import LeanSemanticWeb.Specs.DidCore.Examples2
/-!
# Decentralized Identifiers (DIDs) v1.0 (W3C Recommendation, 19 July 2022)

A translation of the normative content of https://www.w3.org/TR/did-core/ into Lean.
Cryptography, JSON-LD processing, URI syntax (beyond the parts written out here), method
registries and media type registration are parameters.  Coverage, choices and observations:
`coverage/did-core.md`.

* `Syntax`, `SyntaxProofs`: 3.1 DID syntax and 3.2 DID URL syntax (ABNF as relations,
  executable recognisers, equivalence `isDidL_iff`, `isDidUrlL_iff`), 3.2.1 DID parameters.
* `Rfc3986`: 3.2.2 relative DID URLs via RFC 3986 section 5 reference resolution.
* `DataModel`: Section 4 (INFRA values, XML datetimes).
* `Properties`: Section 5 core properties (`checkDocument`), verification relationships.
* `Representations`: Section 6 production and consumption, JSON and JSON-LD
  (`consume_produce`).
* `Resolution`, `ResolutionProofs`: Section 7 function contracts, metadata, a reference
  resolver and dereferencer proved conforming.
* `Methods`: Section 8 requirements on DID methods, 1.4 conformance classes, Appendix B and E.
* `Examples`, `Examples2`: the document's examples.
-/

