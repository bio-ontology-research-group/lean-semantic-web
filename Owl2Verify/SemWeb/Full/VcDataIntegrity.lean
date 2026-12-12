import Owl2Verify.SemWeb.Full.VcDataIntegrity.Basic
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Multibase
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Cid
import Owl2Verify.SemWeb.Full.VcDataIntegrity.DataModel
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Algorithms
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Examples
import Owl2Verify.SemWeb.Full.VcDataIntegrity.ExamplesCid
import Owl2Verify.SemWeb.Full.VcDataIntegrity.ExamplesAlg
import Owl2Verify.SemWeb.Full.VcDataIntegrity.JsonLemmas
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Eddsa
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaRoundtrip
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Cbor
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaVectors
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaVectorsRdfc
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EddsaVectorsJcs
import Owl2Verify.SemWeb.Full.VcDataIntegrity.Ecdsa
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EcdsaVectors
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EcdsaVectorsRdfc
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EcdsaSd
import Owl2Verify.SemWeb.Full.VcDataIntegrity.EcdsaSdVectors

/-!
# Verifiable Credential Data Integrity 1.0

A translation of the W3C Recommendation "Verifiable Credential Data Integrity 1.0" (15 May
2025), with the parts of "Controlled Identifiers v1.0" it relies on, and of the cryptosuite
specifications "Data Integrity EdDSA Cryptosuites v1.0" and "Data Integrity ECDSA Cryptosuites
v1.0".  Hash functions, signature schemes, RDF Dataset Canonicalization, JSON Canonicalization
and JSON-LD processing are parameters.

Parts:

* `Basic`: JSON values, bytes, strings, date-times.
* `Multibase`: CID 2.4, 2.5, 3.1, 3.2 (Multibase, Multihash, Multikey).
* `Cid`: CID 2.1 to 2.3, 3.3 to 3.5, 4 (documents, retrieval, fragments, errors, contexts).
* `DataModel`: Data Integrity 1.3, 2, 3, 4.7.
* `Algorithms`: Data Integrity 4.1 to 4.6.
* `Examples`, `ExamplesCid`, `ExamplesAlg`: checks against the examples.
* `Eddsa`, `EddsaRoundtrip`, `EddsaVectors`, `EddsaVectorsRdfc`, `EddsaVectorsJcs`: the EdDSA
  cryptosuites.
* `Ecdsa`, `EcdsaVectors`, `EcdsaVectorsRdfc`, `Cbor`, `EcdsaSd`, `EcdsaSdVectors`: the ECDSA
  cryptosuites.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
end Owl2Verify.SemWeb.Full.VcDataIntegrity
