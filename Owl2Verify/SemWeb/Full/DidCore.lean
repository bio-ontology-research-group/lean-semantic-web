import Owl2Verify.SemWeb.Full.DidCore.Syntax
import Owl2Verify.SemWeb.Full.DidCore.SyntaxProofs
import Owl2Verify.SemWeb.Full.DidCore.Rfc3986
import Owl2Verify.SemWeb.Full.DidCore.DataModel
import Owl2Verify.SemWeb.Full.DidCore.Properties
import Owl2Verify.SemWeb.Full.DidCore.Representations
import Owl2Verify.SemWeb.Full.DidCore.Resolution
import Owl2Verify.SemWeb.Full.DidCore.ResolutionProofs
import Owl2Verify.SemWeb.Full.DidCore.Methods
import Owl2Verify.SemWeb.Full.DidCore.Examples
import Owl2Verify.SemWeb.Full.DidCore.Examples2
/-!
# Decentralized Identifiers (DIDs) v1.0 (W3C Recommendation, 19 July 2022)

A translation of the normative content of https://www.w3.org/TR/did-core/ into Lean.
Cryptography, JSON-LD processing, URI syntax (beyond the parts written out here), method
registries and media type registration are parameters.  Coverage, choices and observations:
`audit/semweb/coverage/did-core.md`.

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

