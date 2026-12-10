/-
JSON-LD 1.1 API, validation (continued): toRdf test-suite sample. See `Tests.lean` for conventions.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

namespace Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

open Owl2Verify.SemWeb.Full.JsonLdRdf
open JValue

-- The checks evaluate whole algorithms during elaboration.
set_option maxHeartbeats 4000000

/-! ## toRdf test suite sample -/

/-- toRdf test #t0001 "Plain literal with URIs". -/
theorem toRdf_t0001 :
    toRdfApi P alreadyExpanded (arr [obj [("@id", str "http://greggkellogg.net/foaf#me"),
      ("http://xmlns.com/foaf/0.1/name", arr [vo "Gregg Kellogg"])]]) {} =
    .ok { defaultGraph := [tr "http://greggkellogg.net/foaf#me" "http://xmlns.com/foaf/0.1/name" (plainL "Gregg Kellogg")] } := by decide +kernel

/-- toRdf test #t0004 "Literal with language tag" (default subject is a blank node `_:b0`). -/
theorem toRdf_t0004 :
    toRdfApi P alreadyExpanded (arr [obj [("http://www.w3.org/2000/01/rdf-schema#label",
      arr [obj [("@value", str "A plain literal with a lang tag."), ("@language", str "en-us")]])]])
      {} =
    .ok { defaultGraph := [tr "_:b0" "http://www.w3.org/2000/01/rdf-schema#label" (lit "A plain literal with a lang tag." rdfLangString (some "en-us"))] } := by decide +kernel

/-- toRdf test #t0013 "Creation of an empty list". -/
theorem toRdf_t0013 :
    toRdfApi P alreadyExpanded (arr [obj [("@id", str "http://greggkellogg.net/foaf#me"),
      ("http://xmlns.com/foaf/0.1/knows", arr [obj [("@list", arr [])]])]]) {} =
    .ok { defaultGraph := [tr "http://greggkellogg.net/foaf#me" "http://xmlns.com/foaf/0.1/knows" (.node rdfNil)] } := by decide +kernel

/-- toRdf test #t0015 "Creation of a list with multiple elements". -/
theorem toRdf_t0015 :
    toRdfApi P alreadyExpanded (arr [obj [("@id", str "http://greggkellogg.net/foaf#me"),
      ("http://xmlns.com/foaf/0.1/knows", arr [obj [("@list",
        arr [vo "Manu Sporny", vo "Dave Longley"])]])]]) {} =
    .ok { defaultGraph := [ tr "http://greggkellogg.net/foaf#me" "http://xmlns.com/foaf/0.1/knows" (.node "_:b0"), tr "_:b0" rdfFirst (plainL "Manu Sporny"), tr "_:b0" rdfRest (.node "_:b1"), tr "_:b1" rdfFirst (plainL "Dave Longley"), tr "_:b1" rdfRest (.node rdfNil)] } := by decide +kernel

/-- toRdf test #t0022 "Test coercion of double value": 5.3 becomes `"5.3E0"^^xsd:double`. -/
theorem toRdf_t0022 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example/measure#cups",
      arr [obj [("@value", num ⟨53, -1⟩)]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example/measure#cups" (lit "5.3E0" xsdDouble)] } := by decide +kernel

/-- toRdf test #tli02 "@list containing empty @list" (`_:l1` of the expected output is `_:b0`
here). -/
theorem toRdf_tli02 :
    toRdfApi P alreadyExpanded (arr [obj [("@id", str "http://example/A"),
      ("http://example.com/foo", arr [obj [("@list", arr [obj [("@list", arr [])]])]])]]) {} =
    .ok { defaultGraph := [ tr "http://example/A" "http://example.com/foo" (.node "_:b0"), tr "_:b0" rdfFirst (.node rdfNil), tr "_:b0" rdfRest (.node rdfNil)] } := by decide +kernel

/-- toRdf test #tjs01 "Transform JSON literal (boolean true)". -/
theorem toRdf_tjs01 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#bool",
      arr [obj [("@value", bool true), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#bool" (lit "true" rdfJSON)] } := by decide +kernel

/-- §8.2 step 13 with rdfDirection i18n-datatype: `{"@value": "x", "@language": "en-US",
"@direction": "rtl"}` becomes `"x"^^<https://www.w3.org/ns/i18n#en-us_rtl>`. -/
example : (objectToRdf P (some .i18nDatatype) (obj [("@value", str "x"),
    ("@language", str "en-US"), ("@direction", str "rtl")]) [] {}).map (·.1) =
    .ok (some (lit "x" (i18nBase ++ "en-us_rtl"))) := by decide +kernel

/-- §8.2 step 13.3 with rdfDirection compound-literal: a blank node with rdf:value,
rdf:language and rdf:direction. -/
example : (objectToRdf P (some .compoundLiteral) (obj [("@value", str "x"),
    ("@language", str "en"), ("@direction", str "rtl")]) [] {}).map (fun r => (r.1, r.2.1)) =
    .ok (some (.node "_:b0"), [tr "_:b0" rdfValue (plainL "x"), tr "_:b0" rdfLanguage (plainL "en"),
      tr "_:b0" rdfDirectionIri (plainL "rtl")]) := by decide +kernel

/-- §8.1 step 1.3.2.3: a blank node property is dropped unless produceGeneralizedRdf. -/
example : toRdfApi P alreadyExpanded (arr [obj [("@id", str "http://ex/s"),
    ("_:p", arr [vo "x"])]]) { produceGeneralizedRdf := false } = .ok {} := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdRdf.Tests
