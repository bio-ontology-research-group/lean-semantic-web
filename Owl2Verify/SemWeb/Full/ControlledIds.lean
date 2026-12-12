import Owl2Verify.SemWeb.Full.ControlledIds.Multibase
import Owl2Verify.SemWeb.Full.ControlledIds.Json
import Owl2Verify.SemWeb.Full.ControlledIds.DataModel
import Owl2Verify.SemWeb.Full.ControlledIds.Algorithms
import Owl2Verify.SemWeb.Full.ControlledIds.Vocab
import Owl2Verify.SemWeb.Full.ControlledIds.ExampleData
import Owl2Verify.SemWeb.Full.ControlledIds.Examples
/-!
# Controlled Identifiers v1.0 (W3C Recommendation, 15 May 2025)

A translation of the normative content of https://www.w3.org/TR/cid-1.0/ into Lean.
URL syntax and parsing, RFC 3986 URIs, RFC 7517 JWK validity, the JOSE registries, hash
functions, HTTP dereferencing and JSON-LD processing are parameters.  Coverage, choices and
observations: `audit/semweb/coverage/controlled-ids.md`.

* `Multibase`: 2.4 Multibase, 3.1 Base Encode, 3.2 Base Decode, varint, 2.5 Multihash,
  2.2.2 Multikey tables, 4.3.1 the `multibase` datatype.
* `Json`: JSON values, XSD `dateTimeStamp`, the parameters (`Params`).
* `DataModel`: Section 2 (`checkDocument`, `checkVm`), 1.3 conformance classes and
  conforming processors, SHOULD-level warnings.
* `Algorithms`: 2.1.1 canonical URLs, 2.1.2 controllers, 2.2 expiry and revocation,
  2.3 relationships, 3.4 Fragment Resolution, 3.3 Retrieve Verification Method
  (`retrieveVm_sound`), 3.5 Processing Errors.
* `Vocab`: 4.1 vocabulary, 4.2 context, 4.2.1 context injection.
* `ExampleData`, `Examples`: the document's examples and the checks on them.
-/
