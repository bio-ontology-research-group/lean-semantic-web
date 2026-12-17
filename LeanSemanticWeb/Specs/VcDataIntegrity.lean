import LeanSemanticWeb.Specs.VcDataIntegrity.Basic
import LeanSemanticWeb.Specs.VcDataIntegrity.Multibase
import LeanSemanticWeb.Specs.VcDataIntegrity.Cid
import LeanSemanticWeb.Specs.VcDataIntegrity.DataModel
import LeanSemanticWeb.Specs.VcDataIntegrity.Algorithms
import LeanSemanticWeb.Specs.VcDataIntegrity.Examples
import LeanSemanticWeb.Specs.VcDataIntegrity.ExamplesCid
import LeanSemanticWeb.Specs.VcDataIntegrity.ExamplesAlg
import LeanSemanticWeb.Specs.VcDataIntegrity.JsonLemmas
import LeanSemanticWeb.Specs.VcDataIntegrity.Eddsa
import LeanSemanticWeb.Specs.VcDataIntegrity.EddsaRoundtrip
import LeanSemanticWeb.Specs.VcDataIntegrity.Cbor
import LeanSemanticWeb.Specs.VcDataIntegrity.EddsaVectors
import LeanSemanticWeb.Specs.VcDataIntegrity.EddsaVectorsRdfc
import LeanSemanticWeb.Specs.VcDataIntegrity.EddsaVectorsJcs
import LeanSemanticWeb.Specs.VcDataIntegrity.Ecdsa
import LeanSemanticWeb.Specs.VcDataIntegrity.EcdsaVectors
import LeanSemanticWeb.Specs.VcDataIntegrity.EcdsaVectorsRdfc
import LeanSemanticWeb.Specs.VcDataIntegrity.EcdsaSd
import LeanSemanticWeb.Specs.VcDataIntegrity.EcdsaSdVectors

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

namespace LeanSemanticWeb.Specs.VcDataIntegrity
end LeanSemanticWeb.Specs.VcDataIntegrity
