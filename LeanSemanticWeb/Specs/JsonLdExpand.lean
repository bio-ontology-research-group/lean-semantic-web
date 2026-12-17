import LeanSemanticWeb.Specs.JsonLdExpand.Json
import LeanSemanticWeb.Specs.JsonLdExpand.JsonText
import LeanSemanticWeb.Specs.JsonLdExpand.Iri
import LeanSemanticWeb.Specs.JsonLdExpand.Context
import LeanSemanticWeb.Specs.JsonLdExpand.Expansion
import LeanSemanticWeb.Specs.JsonLdExpand.Grammar
import LeanSemanticWeb.Specs.JsonLdExpand.DataModel
import LeanSemanticWeb.Specs.JsonLdExpand.Warnings
import LeanSemanticWeb.Specs.JsonLdExpand.Tests
import LeanSemanticWeb.Specs.JsonLdExpand.TestsMore
import LeanSemanticWeb.Specs.JsonLdExpand.Suite
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteA
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteB
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteC
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteD
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteE
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteF
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteG
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteH
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteI
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteJ
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteK
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteL
import LeanSemanticWeb.Specs.JsonLdExpand.SuiteDivergent

/-!
  LeanSemanticWeb.Specs.JsonLdExpand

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
  coverage/jsonld-expand.md.
-/
