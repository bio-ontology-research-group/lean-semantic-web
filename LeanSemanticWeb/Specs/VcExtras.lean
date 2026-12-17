import LeanSemanticWeb.Specs.VcExtras.Common
import LeanSemanticWeb.Specs.VcExtras.StatusList
import LeanSemanticWeb.Specs.VcExtras.StatusListChecks
import LeanSemanticWeb.Specs.VcExtras.DidResolution
import LeanSemanticWeb.Specs.VcExtras.DidDeref
import LeanSemanticWeb.Specs.VcExtras.DidHttp
import LeanSemanticWeb.Specs.VcExtras.DidChecks
import LeanSemanticWeb.Specs.VcExtras.JoseCose
import LeanSemanticWeb.Specs.VcExtras.JoseChecks
import LeanSemanticWeb.Specs.VcExtras.Gap
/-!
  LeanSemanticWeb.Specs.VcExtras

  Three documents of the Verifiable Credentials / DID family, translated:

  * Bitstring Status List v1.0 (W3C Recommendation, 15 May 2025) — `VcExtras.StatusList`
    (data model, Generate / Validate / Bitstring Generation / Bitstring Expansion algorithms,
    errors, vocabulary and context) and `VcExtras.StatusListChecks` (examples, round-trip
    theorem, observations);
  * DID Resolution (W3C Candidate Recommendation Draft, 30 November 2026) —
    `VcExtras.DidResolution` (parameters, metadata, the resolve algorithm, errors),
    `VcExtras.DidDeref` (DID URL dereferencing), `VcExtras.DidHttp` (the HTTP(S) binding as
    data) and `VcExtras.DidChecks` (examples);
  * Securing Verifiable Credentials using JOSE and COSE (W3C Recommendation, edition of
    13 October 2026) — `VcExtras.JoseCose` and `VcExtras.JoseChecks`.

  `VcExtras.Common` holds the JSON type, base64url, Multibase and GZIP as parameters, bit
  layout and Problem Details.  No other `LeanSemanticWeb` module is imported.
-/
