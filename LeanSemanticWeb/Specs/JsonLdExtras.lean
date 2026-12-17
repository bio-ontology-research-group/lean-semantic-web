import LeanSemanticWeb.Specs.JsonLdExtras.Base
import LeanSemanticWeb.Specs.JsonLdExtras.YamlLd
import LeanSemanticWeb.Specs.JsonLdExtras.YamlLdRoundTrip
import LeanSemanticWeb.Specs.JsonLdExtras.YamlLdExt
import LeanSemanticWeb.Specs.JsonLdExtras.YamlLdChecks
import LeanSemanticWeb.Specs.JsonLdExtras.Streaming
import LeanSemanticWeb.Specs.JsonLdExtras.StreamingChecks
import LeanSemanticWeb.Specs.JsonLdExtras.CborData
import LeanSemanticWeb.Specs.JsonLdExtras.CborCodecs
import LeanSemanticWeb.Specs.JsonLdExtras.CborAlgo
import LeanSemanticWeb.Specs.JsonLdExtras.CborChecks
/-!
  LeanSemanticWeb.Specs.JsonLdExtras

  Lean translation of three documents of the JSON-LD family:

  * YAML-LD 1.0, W3C Working Draft 29 November 2026 (with the informative YAML-LD Extended
    Profile Draft Group Note): `YamlLd` (encoding, comments, serialization tree with anchors
    and aliases, representation graph, Core Schema resolution, construction, streams, dump),
    `YamlLdRoundTrip` (theorem `roundTrip`: load ∘ dump = identity up to number normal form),
    `YamlLdExt` (extended profile, HTML embedding, media type, conformance), `YamlLdChecks`
    (Examples 1-9 and a sample of the YAML-LD test suite);
  * Streaming JSON-LD, W3C Working Group Note 7 May 2020: `Streaming` (required and
    recommended key order on ordered JSON objects, the streaming RDF form, a streaming
    deserializer and serializer), `StreamingChecks` (Examples 1-24, tests se01-se09);
  * CBOR-LD 1.0, W3C Working Draft 1 December 2026: `CborData` (CBOR items, internal
    representation, tags, registry, processing models), `CborCodecs` (URL, date, date-time
    and multibase codecs), `CborAlgo` (§7.1-§7.5.2 algorithms), `CborChecks`.

  The JSON value type is defined locally (`Base.Json`); no other `LeanSemanticWeb` module is
  imported.  Coverage, limits and observations: coverage/jsonld-extras.md.
-/

namespace LeanSemanticWeb.Specs.JsonLdExtras
end LeanSemanticWeb.Specs.JsonLdExtras
