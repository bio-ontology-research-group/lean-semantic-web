import LeanSemanticWeb.Specs.VcSchemaBarcodes.Common
import LeanSemanticWeb.Specs.VcSchemaBarcodes.Sha256
import LeanSemanticWeb.Specs.VcSchemaBarcodes.JsonSchema
import LeanSemanticWeb.Specs.VcSchemaBarcodes.JsonSchemaData
import LeanSemanticWeb.Specs.VcSchemaBarcodes.JsonSchemaChecks
import LeanSemanticWeb.Specs.VcSchemaBarcodes.Barcodes
import LeanSemanticWeb.Specs.VcSchemaBarcodes.BarcodesData
import LeanSemanticWeb.Specs.VcSchemaBarcodes.BarcodesChecks
import LeanSemanticWeb.Specs.VcSchemaBarcodes.Forgery
import LeanSemanticWeb.Specs.VcSchemaBarcodes.ForgeryChecks
/-!
  LeanSemanticWeb.Specs.VcSchemaBarcodes

  Three documents of the Verifiable Credentials family, translated:

  * Verifiable Credentials JSON Schema Specification (W3C Candidate Recommendation Draft,
    4 February 2025), main document — `JsonSchema` (data model, JSON Schema versions, reserved
    keywords, representations, processing, integrity, evaluation outcomes, media types),
    `JsonSchemaData` (the examples, verbatim) and `JsonSchemaChecks`;
  * Verifiable Credential Barcodes v1.0 (W3C Working Draft, 30 November 2026) — `Barcodes`
    (OpticalBarcodeCredential, subject types, protectedComponentIndex, character encodings,
    QR encode / decode, encode / decode of optical barcode credentials, ecdsa-xi-2023,
    opticalDataBytes, Appendices A and B), `BarcodesData` (test vectors) and `BarcodesChecks`;
  * Verifiable Credential Forgery Defense v1.0 (W3C Working Draft, 25 August 2026) —
    `Forgery` (data model, Generate / Verify, usage modes, context) and `ForgeryChecks`.

  `Common` holds the JSON type and parser, base64url, base45 and the CID base conversion;
  `Sha256` is a reference SHA-256 used only to check test vectors.  No other `LeanSemanticWeb`
  module is imported.
-/
