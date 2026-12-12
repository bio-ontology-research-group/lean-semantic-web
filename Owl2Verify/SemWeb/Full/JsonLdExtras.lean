import Owl2Verify.SemWeb.Full.JsonLdExtras.Base
import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdRoundTrip
import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdExt
import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdChecks
import Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming
import Owl2Verify.SemWeb.Full.JsonLdExtras.StreamingChecks
import Owl2Verify.SemWeb.Full.JsonLdExtras.CborData
import Owl2Verify.SemWeb.Full.JsonLdExtras.CborCodecs
import Owl2Verify.SemWeb.Full.JsonLdExtras.CborAlgo
import Owl2Verify.SemWeb.Full.JsonLdExtras.CborChecks
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras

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

  The JSON value type is defined locally (`Base.Json`); no other `Owl2Verify` module is
  imported.  Coverage, limits and observations: audit/semweb/coverage/jsonld-extras.md.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras
end Owl2Verify.SemWeb.Full.JsonLdExtras
