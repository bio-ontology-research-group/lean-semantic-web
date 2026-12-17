import LeanSemanticWeb.Specs.JsonLdFraming.Json
import LeanSemanticWeb.Specs.JsonLdFraming.Grammar
import LeanSemanticWeb.Specs.JsonLdFraming.NodeMap
import LeanSemanticWeb.Specs.JsonLdFraming.Algorithm
import LeanSemanticWeb.Specs.JsonLdFraming.Api
import LeanSemanticWeb.Specs.JsonLdFraming.Examples
import LeanSemanticWeb.Specs.JsonLdFraming.TestSuite
import LeanSemanticWeb.Specs.JsonLdFraming.Completion

/-!
  LeanSemanticWeb.Specs.JsonLdFraming

  Lean translation of JSON-LD 1.1 Framing, W3C Recommendation 16 July 2020
  (https://www.w3.org/TR/json-ld11-framing/), namespace
  `LeanSemanticWeb.Specs.JsonLdFraming`:

  * `Json`: internal representation, keywords (§1.5), error codes (§5.2);
  * `Grammar`: terminology (§1.4), frame grammar (§4.1.1), matching constructs (§4.2), frame
    validation (§4.1.2 step 1), framing state, `JsonLdOptions` (§5.3.2);
  * `NodeMap`: Node Map Generation, Merge Node Maps, Generate Blank Node Identifier
    (JSON-LD 1.1 API §7.2–7.4, transcribed locally, as framing uses them);
  * `Algorithm`: §4.3 Value Pattern Matching, §4.2 Frame Matching, §4.1.2 Framing Algorithm;
  * `Api`: §5.1 `frame()` with expansion, context processing and compaction as parameters;
  * `Examples`, `TestSuite`: validation;
  * `Completion`: checks added in the completion pass (December 2026): list patterns, a further
    test-suite sample, the reading switches recorded after review, frame() end to end.

  Coverage: coverage/jsonld-framing.md.
-/
