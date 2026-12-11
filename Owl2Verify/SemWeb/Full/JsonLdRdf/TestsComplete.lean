/-
JSON-LD 1.1 API, validation (completion pass, December 2026): checks of the parts added in the
completion pass (RFC 8785, RFC 8259, IEEE 754 number formatting, the §8.1 well-formedness
grammars, §9 API, §9.5 HTML, §5.2 IRI expansion) and a further hand-transcribed sample of the
official toRdf test suite (`complete/tests/`, downloaded, never executed). See `Tests.lean`
for conventions: a toRdf test is run from the expanded form of its input (expansion is another
module's part), and blank node identifiers of the expected output are renamed to the ones this
module issues.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

namespace Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

open Owl2Verify.SemWeb.Full.JsonLdRdf
open JValue

set_option maxHeartbeats 4000000

/-! ## RFC 8785 -/

/-- RFC 8785 §3.2.3 sorting example: the property names sort as `\r`, `1`, `\u0080`, `ö`,
`€`, `😀` (a surrogate pair, D83D DE00), `דּ` (FB33) by UTF-16 code units. -/
theorem rfc8785_sorting_example :
    jcsCanonicalJson (obj [("\u20ac", str "Euro Sign"), ("\r", str "Carriage Return"),
      ("\ufb33", str "Hebrew Letter Dalet With Dagesh"), ("1", str "One"),
      ("😀", str "Emoji: Grinning Face"), ("\u0080", str "Control"),
      ("\u00f6", str "Latin Small Letter O With Diaeresis")]) =
    .ok ("{\"\\r\":\"Carriage Return\",\"1\":\"One\",\"\u0080\":\"Control\"," ++
      "\"\u00f6\":\"Latin Small Letter O With Diaeresis\",\"\u20ac\":\"Euro Sign\"," ++
      "\"😀\":\"Emoji: Grinning Face\",\"\ufb33\":\"Hebrew Letter Dalet With Dagesh\"}") := by
  decide +kernel

/-- RFC 8785 §3.2.2 example: input `{"numbers": [333333333.33333329, 1E30, 4.50, 2e-3,
0.000000000000000000000000001], "string": "\u20ac$\u000F\u000aA'\u0042\u0022\u005c\\\"\/",
"literals": [null, true, false]}` has canonical form
`{"literals":[null,true,false],"numbers":[333333333.3333333,1e+30,4.5,0.002,1e-27],"string":"€$\u000f\nA'B\"\\\\\"/"}`. -/
theorem rfc8785_main_example :
    jcsCanonicalJson (obj [("numbers", arr [num ⟨33333333333333329, -8⟩, num ⟨1, 30⟩,
      num ⟨450, -2⟩, num ⟨2, -3⟩, num ⟨1, -27⟩]),
      ("string", str "\u20ac$\u000f\nA'B\"\\\\\"/"),
      ("literals", arr [null, bool true, bool false])]) =
    .ok ("{\"literals\":[null,true,false],\"numbers\":[333333333.3333333,1e+30,4.5,0.002," ++
      "1e-27],\"string\":\"\u20ac$\\u000f\\nA'B\\\"\\\\\\\\\\\"/\"}") := by decide +kernel

/-- RFC 8785 §3.2.4: the UTF-8 bytes of `"€$\u000f\nA'B\"\\\\\"/"` begin 22 e2 82 ac 24 5c 75
30 30 30 66 (the RFC's hex dump of the canonical example, after `"string":`). -/
example : (utf8Encode "\"\u20ac$\\u000f").take 11 =
    [0x22, 0xe2, 0x82, 0xac, 0x24, 0x5c, 0x75, 0x30, 0x30, 0x30, 0x66] := by decide +kernel

/-- RFC 8785 Appendix B rows, through the canonical serialisation of a number. -/
example : (jcsCanonicalJson (num ⟨5, -324⟩), jcsCanonicalJson (num ⟨9007199254740992, 0⟩),
    jcsCanonicalJson (num ⟨295147905179352830000, 0⟩), jcsCanonicalJson (num ⟨1, 21⟩),
    jcsCanonicalJson (num ⟨-33333333333333333, -22⟩)) =
    (.ok "5e-324", .ok "9007199254740992", .ok "295147905179352830000", .ok "1e+21",
      .ok "-0.0000033333333333333333") := by decide +kernel

/-- RFC 8785 Appendix B: 1e+23 and 9.999999999999997e+22 (the nearest doubles of the decimal
representations are distinct; Note 2 picks the one closest). -/
example : (jcsCanonicalJson (num ⟨1, 23⟩), jcsCanonicalJson (num ⟨9999999999999997, 7⟩)) =
    (.ok "1e+23", .ok "9.999999999999997e+22") := by decide +kernel

/-- RFC 8785 §3.2.2.3: a number outside the binary64 range is an error. -/
example : (jcsCanonicalJson (num ⟨1, 400⟩)).toBool = false := by decide +kernel

/-- RFC 8785 §3.1: duplicate property names are an error. -/
example : (jcsCanonicalJson (obj [("a", null), ("a", null)])).toBool = false := by
  decide +kernel

/-! ## §8.6 Example 21 and the IEEE 754 xsd:double form -/

/-- §8.6 Example 21: "(\d)0*E\+?0*(\d)" style replacement on `1.1e-1` / toExponential output;
`replaceExponentMarker` keeps the significant digits and writes `E`. -/
example : (replaceExponentMarker "1.1e-1", replaceExponentMarker "5.3e+0",
    replaceExponentMarker "1.0e+21") = ("1.1E-1", "5.3E0", "1.0E21") := by decide +kernel

/-- The xsd:double canonical form of the binary64 value: 0.1 (not exactly a double) gives
`1.0E-1`; 12345678901234567 is rounded to 15 fraction digits; 1.0000000000000005 is first
rounded to the double 1.000000000000000444..., whose 15-digit form is `1.0E0`. -/
example : (canonicalDoubleIeee ⟨1, -1⟩, canonicalDoubleIeee ⟨12345678901234567, 0⟩,
    canonicalDoubleIeee ⟨10000000000000005, -16⟩) =
    ("1.0E-1", "1.234567890123457E16", "1.0E0") := by decide +kernel

/-! ## RFC 8259 parser -/

/-- §8.6 Example 22 read back: `[56, {"d": true, "10": null, "1": [ ]}]` parses (white space
between tokens), and its canonical form is `[56,{"1":[],"10":null,"d":true}]`. -/
theorem example22_parse_canonical :
    (parseJsonText "[56, {\"d\": true, \"10\": null, \"1\": [ ]}]").map jcsCanonicalJson =
    some (.ok "[56,{\"1\":[],\"10\":null,\"d\":true}]") := by decide +kernel

/-- RFC 8259 §6: a leading zero, a bare decimal point and a trailing comma are not JSON. -/
example : (parseJsonText "01", parseJsonText "1.", parseJsonText "[1,]",
    parseJsonText "true1") = (none, none, none, none) := by decide +kernel

/-- RFC 8259 §7: a surrogate pair escape is one character; a lone surrogate is rejected. -/
example : (parseJsonText "\"\\ud83d\\ude00\"", parseJsonText "\"\\ud83d\"") =
    (some (str "😀"), none) := by decide +kernel

/-! ## §8.1 well-formedness grammars -/

/-- RFC 3987: a space is not allowed, an IPv6 literal with port, query and fragment is, a URN
is, and a relative reference is not an IRI. -/
example : (isWellFormedIriRfc3987 "http://example.org/a b",
    isWellFormedIriRfc3987 "http://[::1]:80/p?q#f", isWellFormedIriRfc3987 "urn:x:y",
    isWellFormedIriRfc3987 "a") = (false, true, true, false) := by decide +kernel

/-- Turtle BLANK_NODE_LABEL: `_:b0` and `_:a.b` match, `_:a.` (final dot) and `_:` do not. -/
example : (isBlankNodeLabel "_:b0", isBlankNodeLabel "_:a.", isBlankNodeLabel "_:a.b",
    isBlankNodeLabel "_:") = (true, false, true, false) := by decide +kernel

/-- BCP 47 well-formedness (RFC 5646 §2.1 and Appendix A examples). -/
example : ["en-US", "zh-Hant-CN", "x-whatever", "i-klingon", "en-a-bbb-x-a-ccc", "de-419-DE",
    "a-DE", "en_US"].map isWellFormedLanguageTag =
    [true, true, true, true, true, false, false, false] := by decide +kernel

/-- §8.1 step 1.3.2.2 with the transcribed grammars: a triple whose predicate is not a
well-formed IRI is not produced. -/
example : toRdfApi specRdfParams alreadyExpanded (arr [obj [("@id", str "http://ex/s"),
    ("http://ex/a b", arr [vo "x"]), ("http://ex/p", arr [vo "y"])]]) {} =
    .ok { defaultGraph := [tr "http://ex/s" "http://ex/p" (plainL "y")] } := by decide +kernel

/-! ## toRdf test-suite sample (JSON literals and directions) -/

/-- toRdf test #tjs02 "Transform JSON literal (boolean false)". -/
theorem toRdf_tjs02 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#bool",
      arr [obj [("@value", bool false), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#bool" (lit "false" rdfJSON)] } := by
  decide +kernel

/-- toRdf test #tjs03 "Transform JSON literal (double)": 1.23 gives `"1.23"^^rdf:JSON`. -/
theorem toRdf_tjs03 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#double",
      arr [obj [("@value", num ⟨123, -2⟩), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#double" (lit "1.23" rdfJSON)] } := by
  decide +kernel

/-- toRdf test #tjs04 "Transform JSON literal (double-zero)": `0.0e0` gives `"0"^^rdf:JSON`. -/
theorem toRdf_tjs04 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#double",
      arr [obj [("@value", num ⟨0, 0⟩), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#double" (lit "0" rdfJSON)] } := by
  decide +kernel

/-- toRdf test #tjs05 "Transform JSON literal (integer)". -/
theorem toRdf_tjs05 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#integer",
      arr [obj [("@value", num ⟨123, 0⟩), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#integer" (lit "123" rdfJSON)] } := by
  decide +kernel

/-- toRdf test #tjs06 "Transform JSON literal (object)". -/
theorem toRdf_tjs06 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#object",
      arr [obj [("@value", obj [("foo", str "bar")]), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#object"
      (lit "{\"foo\":\"bar\"}" rdfJSON)] } := by decide +kernel

/-- toRdf test #tjs07 "Transform JSON literal (array)". -/
theorem toRdf_tjs07 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/vocab#array",
      arr [obj [("@value", arr [obj [("foo", str "bar")]]), ("@type", str "@json")]])]]) {} =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/vocab#array"
      (lit "[{\"foo\":\"bar\"}]" rdfJSON)] } := by decide +kernel

/-- toRdf test #tdi09 "rdfDirection: i18n-datatype with direction and no language": the
datatype is `https://www.w3.org/ns/i18n#_rtl` (`_:a` of the expected output is `_:b0`). -/
theorem toRdf_tdi09 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/label",
      arr [obj [("@value", str "no language"), ("@direction", str "rtl")]])]])
      { rdfDirection := some .i18nDatatype } =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/label"
      (lit "no language" (i18nBase ++ "_rtl"))] } := by decide +kernel

/-- toRdf test #tdi10 "rdfDirection: i18n-datatype with direction and language": the language
is lower-cased (`en-us_rtl`). -/
theorem toRdf_tdi10 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/label",
      arr [obj [("@value", str "en-US"), ("@language", str "en-US"),
        ("@direction", str "rtl")]])]]) { rdfDirection := some .i18nDatatype } =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/label"
      (lit "en-US" (i18nBase ++ "en-us_rtl"))] } := by decide +kernel

/-- toRdf test #tdi11 "rdfDirection: compound-literal with direction and no language" (`_:b2`
of the expected output is `_:b1`). -/
theorem toRdf_tdi11 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/label",
      arr [obj [("@value", str "no language"), ("@direction", str "rtl")]])]])
      { rdfDirection := some .compoundLiteral } =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/label" (.node "_:b1"),
      tr "_:b1" rdfValue (plainL "no language"), tr "_:b1" rdfDirectionIri (plainL "rtl")] } := by
  decide +kernel

/-- toRdf test #tdi12 "rdfDirection: compound-literal with direction and language": rdf:language
is `"en-us"` (lower case, §8.2 step 13.1). -/
theorem toRdf_tdi12 :
    toRdfApi P alreadyExpanded (arr [obj [("http://example.org/label",
      arr [obj [("@value", str "en-US"), ("@language", str "en-US"),
        ("@direction", str "rtl")]])]]) { rdfDirection := some .compoundLiteral } =
    .ok { defaultGraph := [tr "_:b0" "http://example.org/label" (.node "_:b1"),
      tr "_:b1" rdfValue (plainL "en-US"), tr "_:b1" rdfLanguage (plainL "en-us"),
      tr "_:b1" rdfDirectionIri (plainL "rtl")] } := by decide +kernel

/-! ## Literal readings (Observations 8 and 13) -/

/-- §8.1 step 1.1 read literally ("If graph name is not well-formed, continue with the next
graph name-graph pair"): `@default` is not a well-formed IRI, so the default graph of toRdf test
t0001 is dropped; with the reading of this module (the step applies to named graphs) the triple
is produced. -/
theorem step1_1_literal_drops_default_graph :
    (do
      let st ← nodeMapGeneration (arr [obj [("@id", str "http://greggkellogg.net/foaf#me"),
        ("http://xmlns.com/foaf/0.1/name", arr [vo "Gregg Kellogg"])]]) { nodeMap := [], issuer := {} }
      let lit1 ← deserializeJsonLdToRdf P {} st.nodeMap {} st.issuer (literalStep1_1 := true)
      let read ← deserializeJsonLdToRdf P {} st.nodeMap {} st.issuer
      return (lit1.1.defaultGraph.length, read.1.defaultGraph.length)) = .ok (0, 1) := by
  decide +kernel

/-- §8.5 step 2.4 read literally (erratum json-ld-api#670): with useNativeTypes, a JSON literal
that no sub-step of 2.4 converts skips steps 2.5–2.8, so it becomes a plain string value and its
datatype rdf:JSON is lost; fromRdf test t0028 expects the `@json` value of the reading used
here. -/
theorem step2_4_literal_reading :
    (rdfToObject P "json-ld-1.1" (lit "{\"x\": 1}" rdfJSON) none true (literalStep2_4 := true),
     rdfToObject P "json-ld-1.1" (lit "{\"x\": 1}" rdfJSON) none true) =
    (.ok (obj [("@value", str "{\"x\": 1}")]),
     .ok (obj [("@value", obj [("x", num ⟨1, 0⟩)]), ("@type", str "@json")])) := by
  decide +kernel

/-! ## §5.2 IRI expansion and the inverse context -/

/-- §5.2.2 with vocab true: a term expands to its IRI mapping, a compact IRI through its
prefix, a keyword alias to its keyword, and a keyword to itself. -/
example : (iriExpanding ctxEx "ex:foo", iriExpanding ctxEx "@nest",
    iriExpanding {} "http://x/y") =
    (some "http://example.org/foo", some "@nest", some "http://x/y") := by decide +kernel

/-- §4.1.1 / §6.2 step 2 with an inverse context that is up to date: `getInverse` is Inverse
Context Creation. -/
example (h : ActiveContext.inverseFresh ({} : ActiveContext)) :
    ({} : ActiveContext).getInverse = inverseContextCreation {} :=
  ActiveContext.getInverse_eq {} h

/-! ## §9 API and §9.5 HTML -/

/-- A test document loader that knows one URL. -/
def oneDocLoader : LoadDocumentCallback := fun url _ =>
  if url == "http://ex/doc" then
    .ok { documentUrl := "http://ex/doc", document := .parsed (arr [obj [("@id", str "http://ex/s"),
      ("http://ex/p", arr [vo "o"])]]) }
  else .error .loadingDocumentFailed

/-- An expand() stand-in for already expanded inputs and remote documents. -/
def expandedInputMethod : JsonLdInput → JsonLdOptions → Except JsonLdError JValue
  | .remote d, _ => match d.document with
    | .parsed v => .ok v
    | .raw _ => .error .loadingDocumentFailed
  | i, _ => match i.internal? with
    | some v => .ok v
    | none => .error .loadingDocumentFailed

/-- API parameters for the checks. -/
def testApi : ApiParams where
  compact := testCompactParams []
  rdf := P
  expandMethod := expandedInputMethod
  builtinLoader := fun _ _ => .error .loadingDocumentFailed

/-- §9.1 compact() step 3: an IRI input is dereferenced through the documentLoader option
(not the built-in loader); with a null context the result is the compacted form of the
document. -/
example : compactMethodJson testApi (.iri "http://ex/doc") .null
    { documentLoader := some oneDocLoader } =
    .ok "{\"@id\":\"http://ex/s\",\"http://ex/p\":\"o\"}" := by decide +kernel

/-- §9.1 compact() with the built-in loader: dereferencing fails, the promise is rejected with
loading document failed. -/
example : (compactMethod testApi (.iri "http://ex/doc")).toBool = false := by decide +kernel

/-- §9.1 toRdf() with a record input. -/
example : toRdfMethod testApi (.record [("@id", str "http://ex/s"),
    ("http://ex/p", arr [vo "o"])]) =
    .ok { defaultGraph := [tr "http://ex/s" "http://ex/p" (plainL "o")] } := by decide +kernel

/-- §9.1 flatten() without a context: the flattened node list (ordered false: nodes in the
order the node map received them). -/
example : flattenMethod testApi (.sequence [obj [("@id", str "http://ex/s"),
    ("http://ex/p", arr [obj [("@id", str "http://ex/o"), ("http://ex/q", arr [vo "v"])]])]]) =
    .ok (arr [obj [("@id", str "http://ex/s"), ("http://ex/p", arr [ref "http://ex/o"])],
      obj [("@id", str "http://ex/o"), ("http://ex/q", arr [vo "v"])]]) := by
  decide +kernel

/-- An HTML document with two JSON-LD script elements and one other script. -/
def htmlDoc : HtmlDocument where
  documentBaseUrl := "http://ex/base"
  scripts := [
    { id := some "café", mediaType := "application/ld+json", textContent := "{\"a\": 1}" },
    { mediaType := "text/javascript", textContent := "x = 1" },
    { id := some "two", mediaType := "application/ld+json", textContent := "[{\"b\": 2}]" }]

/-- §9.5.1 step 2: the fragment `caf%C3%A9` selects the element with id `café` after
percent-decoding; step 1 the documentUrl is the Document Base URL. -/
example : processHtml parseJsonText "http://ex/page#caf%C3%A9" htmlDoc {} =
    .ok ("http://ex/base", obj [("a", num ⟨1, 0⟩)]) := by decide +kernel

/-- §9.5.1 step 4: without a fragment the first JSON-LD script element is used. -/
example : processHtml parseJsonText "http://ex/page" htmlDoc {} =
    .ok ("http://ex/base", obj [("a", num ⟨1, 0⟩)]) := by decide +kernel

/-- §9.5.1 step 6.2: with extractAllScripts all JSON-LD script elements are merged (an array
content is merged, a map appended). -/
example : processHtml parseJsonText "http://ex/page" htmlDoc { extractAllScripts := true } =
    .ok ("http://ex/base", arr [obj [("a", num ⟨1, 0⟩)], obj [("b", num ⟨2, 0⟩)]]) := by
  decide +kernel

/-- §9.5.1 step 2: a fragment naming no element, or a non-JSON-LD script, is loading document
failed; §9.5.2 step 1: invalid JSON content is invalid script element. -/
example : (processHtml parseJsonText "http://ex/page#nope" htmlDoc {} |>.toBool,
    extractScriptContent parseJsonText "{a:1}") = (false, .error .invalidScriptElement) := by
  decide +kernel

/-! ## §9.6 error codes -/

/-- §9.6.2: the error codes and their strings are a bijection on the 49 listed codes. -/
example : JsonLdErrorCode.all.length = 49 ∧
    JsonLdErrorCode.all.all (fun c => JsonLdErrorCode.ofStr? c.toStr == some c) := by
  decide +kernel

/-! ## compact test-suite sample: index maps with an `@index` property (errata #674) -/

/-- compact/0112 and 0113 contexts `{"ex": "http://example.org/ns/", "prop": {"@id": "ex:prop",
"@container": "@index", "@index": ix}}` with `ix` = `"ex:name"` (0112) or
`"http://example.org/ns/name"` (0113); the index mapping keeps the value as written (§4.2.2
step 20.2). -/
def ctxC0112 (ix : String) : ActiveContext :=
  { termDefinitions := [
      ("ex", some { iriMapping := some "http://example.org/ns/", prefixFlag := true }),
      ("prop", some { iriMapping := some "http://example.org/ns/prop", containerMapping := some ["@index"], indexMapping := some ix })] }

/-- compact/0112-in.jsonld (= 0113-in.jsonld), expanded. -/
def inC0112 : JValue := arr [obj [("http://example.org/ns/prop", arr [
  obj [("@id", str "http://example.org/ns/bar"), ("http://example.org/ns/name", arr [vo "bar"])],
  obj [("@id", str "http://example.org/ns/foo"), ("http://example.org/ns/name", arr [vo "foo"])]])]]

/-- compact test #t0112 "Compact property index using Compact IRI index": step 12.8.9.6.1
"Reinitialize container key by IRI compacting index key" IRI-compacts `ex:name`, which §6.2.2
step 9 rejects as IRI confused with prefix; the test expects
`{"prop": {"foo": {"@id": "ex:foo"}, "bar": {"@id": "ex:bar"}}}`. This is errata
json-ld-api#674 (Observation 19). -/
theorem compact_t0112_text_fails :
    compaction (testCompactParams []) (ctxC0112 "ex:name") none inC0112 true false =
    .error .iriConfusedWithPrefix := by decide +kernel

/-- compact test #t0113 "Compact property index using Absolute IRI index": the expected output
(map entries in the order produced). -/
theorem compact_t0113 :
    compaction (testCompactParams []) (ctxC0112 "http://example.org/ns/name") none inC0112
      true false =
    .ok (obj [("prop", obj [("bar", obj [("@id", str "ex:bar")]),
      ("foo", obj [("@id", str "ex:foo")])])]) := by decide +kernel

/-! ## fromRdf test-suite sample -/

/-- fromRdf test #tjs02 "JSON literal (boolean false)". -/
theorem fromRdf_tjs02 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id"
      "http://example.org/vocab#bool" (lit "false" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#bool",
      arr [obj [("@value", bool false), ("@type", str "@json")]])]]) := by decide +kernel

/-- fromRdf test #tjs03 "JSON literal (double)": `1.23E0`. -/
theorem fromRdf_tjs03 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id"
      "http://example.org/vocab#double" (lit "1.23" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#double",
      arr [obj [("@value", num ⟨123, -2⟩), ("@type", str "@json")]])]]) := by decide +kernel

/-- fromRdf test #tjs04 "JSON literal (double-zero)". -/
theorem fromRdf_tjs04 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id"
      "http://example.org/vocab#double" (lit "0" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#double",
      arr [obj [("@value", num ⟨0, 0⟩), ("@type", str "@json")]])]]) := by decide +kernel

/-- fromRdf test #tjs05 "JSON literal (integer)". -/
theorem fromRdf_tjs05 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id"
      "http://example.org/vocab#integer" (lit "123" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#integer",
      arr [obj [("@value", num ⟨123, 0⟩), ("@type", str "@json")]])]]) := by decide +kernel

/-- fromRdf test #tjs06 "JSON literal (object)". -/
theorem fromRdf_tjs06 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id"
      "http://example.org/vocab#object" (lit "{\"foo\":\"bar\"}" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#object",
      arr [obj [("@value", obj [("foo", str "bar")]), ("@type", str "@json")]])]]) := by
  decide +kernel

/-- fromRdf test #tjs07 "JSON literal (array)". -/
theorem fromRdf_tjs07 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id"
      "http://example.org/vocab#array" (lit "[{\"foo\":\"bar\"}]" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#array",
      arr [obj [("@value", arr [obj [("foo", str "bar")]]), ("@type", str "@json")]])]]) := by
  decide +kernel

/-- fromRdf test #tdi01 "rdfDirection: null with i18n literal with direction and no language":
without the option the i18n datatype is kept. -/
theorem fromRdf_tdi01 :
    fromRdfApi P { defaultGraph := [tr "http://example.com/a" "http://example.org/label"
      (lit "no language" (i18nBase ++ "_rtl"))] } {} =
    .ok (arr [obj [("@id", str "http://example.com/a"), ("http://example.org/label",
      arr [obj [("@value", str "no language"), ("@type", str (i18nBase ++ "_rtl"))]])]]) := by
  decide +kernel

/-- fromRdf test #tdi02 "rdfDirection: null with i18n literal with direction and language". -/
theorem fromRdf_tdi02 :
    fromRdfApi P { defaultGraph := [tr "http://example.com/a" "http://example.org/label"
      (lit "en-US" (i18nBase ++ "en-us_rtl"))] } {} =
    .ok (arr [obj [("@id", str "http://example.com/a"), ("http://example.org/label",
      arr [obj [("@value", str "en-US"), ("@type", str (i18nBase ++ "en-us_rtl"))]])]]) := by
  decide +kernel

/-- fromRdf test #tdi04 "rdfDirection: null with compound literal with direction and
language": without the option the blank node stays (the expected top-level array lists `_:cl1`
first; top-level order is not significant in the test suite's comparison). -/
theorem fromRdf_tdi04 :
    fromRdfApi P { defaultGraph := [tr "http://example.com/a" "http://example.org/label"
      (.node "_:cl1"), tr "_:cl1" rdfValue (plainL "en-US"), tr "_:cl1" rdfLanguage (plainL "en-us"),
      tr "_:cl1" rdfDirectionIri (plainL "rtl")] } {} =
    .ok (arr [obj [("@id", str "http://example.com/a"), ("http://example.org/label",
        arr [ref "_:cl1"])],
      obj [("@id", str "_:cl1"), (rdfValue, arr [vo "en-US"]), (rdfLanguage, arr [vo "en-us"]),
        (rdfDirectionIri, arr [vo "rtl"])]]) := by decide +kernel

/-- fromRdf test #tli02 "@list containing multiple lists": two
well-formed inner lists become nested `@list` values. -/
theorem fromRdf_tli02 :
    fromRdfApi P { defaultGraph := [tr "http://example.com/a" "http://example.com/property"
      (.node "_:l1"), tr "_:a" rdfFirst (plainL "a"), tr "_:a" rdfRest (.node rdfNil),
      tr "_:b" rdfFirst (plainL "b"), tr "_:b" rdfRest (.node rdfNil),
      tr "_:l1" rdfFirst (.node "_:a"), tr "_:l1" rdfRest (.node "_:l2"),
      tr "_:l2" rdfFirst (.node "_:b"), tr "_:l2" rdfRest (.node rdfNil)] } {} =
    .ok (arr [obj [("@id", str "http://example.com/a"), ("http://example.com/property",
      arr [obj [("@list", arr [obj [("@list", arr [vo "a"])], obj [("@list", arr [vo "b"])]])]])]]) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdRdf.Tests
