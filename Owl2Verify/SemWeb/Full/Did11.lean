import Owl2Verify.SemWeb.Full.Did11.Syntax
import Owl2Verify.SemWeb.Full.Did11.SyntaxProofs
import Owl2Verify.SemWeb.Full.Did11.Relative
import Owl2Verify.SemWeb.Full.Did11.DataModel
import Owl2Verify.SemWeb.Full.Did11.Properties
import Owl2Verify.SemWeb.Full.Did11.Representations
import Owl2Verify.SemWeb.Full.Did11.Methods
import Owl2Verify.SemWeb.Full.Did11.Examples
import Owl2Verify.SemWeb.Full.Did11.DidKey
import Owl2Verify.SemWeb.Full.Did11.DidWeb
import Owl2Verify.SemWeb.Full.Did11.Gaps
/-!
# Decentralized Identifiers (DIDs) v1.1 (W3C Candidate Recommendation Snapshot, 5 March 2026),
# with the did:key and did:web methods (W3C CCG drafts)

A translation of the normative content of https://www.w3.org/TR/did-1.1/ into Lean, written
from the 1.1 text alone (the DID 1.0 module is neither imported nor copied), followed by the
did:key Method v0.9 (https://w3c-ccg.github.io/did-key-spec/) and the did:web Method
(https://w3c-ccg.github.io/did-method-web/).  Controlled Identifiers v1.0, the URL Standard,
XML Schema datatypes, JSON-LD processing, cryptography, HTTP/DNS/TLS are parameters.
Coverage, choices and observations: `audit/semweb/coverage/did11.md`.

* `Syntax`, `SyntaxProofs`: 3.1 DID syntax, 3.2 DID URL syntax (ABNF as relations, executable
  recognisers, `isDidL_iff`, `isDidUrlL_iff`), 5.1.3.
* `Relative`: 3.2.1 relative DID URLs via RFC 3986 Section 5.
* `DataModel`: Section 4.
* `Properties`: Section 5 (`checkDocument`), 1.4 conforming DID / DID document.
* `Representations`: Section 6 (`consume_produce`, `produceJson_conforming`,
  `consumeJson_conforming`), 6.3, 6.3.1.
* `Methods`: Section 7, 1.4 conforming DID method, E.1.
* `Examples`: Examples 1-15 and Figure 3.
* `DidKey`: did:key syntax, algorithms, test vectors, `didKey_syntax_reqs`.
* `DidWeb`: did:web syntax, Read URL construction, processing rules, lifecycle.
-/
