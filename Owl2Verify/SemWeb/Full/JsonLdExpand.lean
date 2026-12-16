import Owl2Verify.SemWeb.Full.JsonLdExpand.Json
import Owl2Verify.SemWeb.Full.JsonLdExpand.JsonText
import Owl2Verify.SemWeb.Full.JsonLdExpand.Iri
import Owl2Verify.SemWeb.Full.JsonLdExpand.Context
import Owl2Verify.SemWeb.Full.JsonLdExpand.Expansion
import Owl2Verify.SemWeb.Full.JsonLdExpand.Grammar
import Owl2Verify.SemWeb.Full.JsonLdExpand.DataModel
import Owl2Verify.SemWeb.Full.JsonLdExpand.Warnings
import Owl2Verify.SemWeb.Full.JsonLdExpand.Tests
import Owl2Verify.SemWeb.Full.JsonLdExpand.TestsMore
import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteA
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteB
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteC
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteD
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteE
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteF
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteG
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteH
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteI
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteJ
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteK
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteL
import Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteDivergent

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand

  Full Lean translation of
  * JSON-LD 1.1, W3C Recommendation 16 July 2020 (https://www.w3.org/TR/json-ld11/):
    §8 Data Model (`DataModel`), §9 JSON-LD Grammar (`Grammar`);
  * JSON-LD 1.1 Processing Algorithms and API, W3C Recommendation 16 July 2020
    (https://www.w3.org/TR/json-ld11-api/), first half: §1.4 terminology and the "add value"
    and "IRI expanding" macros (`Json`), §4.1 Context Processing, §4.2 Create Term
    Definition, §5.2 IRI Expansion (`Context`), §5.1 Expansion, §5.3 Value Expansion and the
    `expand()` method steps 1-9 (`Expansion`), §9.6 error codes (`Json`);
  * the normative references these need: RFC 8259 JSON text (`JsonText`), RFC 3987 IRI
    syntax, RFC 3986 §5.2 reference resolution and RFC 5646 language-tag syntax (`Iri`).

  Compaction (§4.3, §4.4, §6), flattening (§7) and RDF conversion (§8) are translated
  elsewhere.  Validation: `Tests` (unit checks, examples, observations) and the official
  expansion test suite (`Suite` harness, `SuiteA`-`SuiteL`, `SuiteDivergent`).  Coverage:
  audit/semweb/coverage/jsonld-expand.md.
-/
