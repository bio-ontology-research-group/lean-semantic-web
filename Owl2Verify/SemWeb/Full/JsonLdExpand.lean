import Owl2Verify.SemWeb.Full.JsonLdExpand.Json
import Owl2Verify.SemWeb.Full.JsonLdExpand.Context
import Owl2Verify.SemWeb.Full.JsonLdExpand.Expansion
import Owl2Verify.SemWeb.Full.JsonLdExpand.Grammar
import Owl2Verify.SemWeb.Full.JsonLdExpand.DataModel
import Owl2Verify.SemWeb.Full.JsonLdExpand.Tests

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand

  Full Lean translation of
  * JSON-LD 1.1, W3C Recommendation 16 July 2020 (https://www.w3.org/TR/json-ld11/):
    §8 Data Model (`DataModel`), §9 JSON-LD Grammar (`Grammar`);
  * JSON-LD 1.1 Processing Algorithms and API, W3C Recommendation 16 July 2020
    (https://www.w3.org/TR/json-ld11-api/), first half: §1.4 terminology and the "add value"
    and "IRI expanding" macros (`Json`), §4.1 Context Processing, §4.2 Create Term
    Definition, §5.2 IRI Expansion (`Context`), §5.1 Expansion, §5.3 Value Expansion and the
    `expand()` method steps 5-8 (`Expansion`), §9.6 error codes (`Json`).

  Compaction (§4.3, §4.4, §6), flattening (§7) and RDF conversion (§8) are translated
  elsewhere.  Validation: `Tests`.  Coverage: audit/semweb/coverage/jsonld-expand.md.
-/
