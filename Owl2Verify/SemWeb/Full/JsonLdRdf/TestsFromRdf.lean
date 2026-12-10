/-
JSON-LD 1.1 API, validation (continued): fromRdf test-suite sample. See `Tests.lean` for conventions.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

namespace Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

open Owl2Verify.SemWeb.Full.JsonLdRdf
open JValue

-- The checks evaluate whole algorithms during elaboration.
set_option maxHeartbeats 4000000

/-! ## fromRdf test suite sample -/

/-- The subject of fromRdf tests 0001/0002/0004/0018. -/
def S1 : String := "http://example.com/Subj1"

/-- fromRdf test #t0001 "Object Lists". -/
theorem fromRdf_t0001 :
    fromRdfApi P { defaultGraph := [ tr S1 rdfType (.node "http://example.com/Type"), tr S1 "http://example.com/prop1" (.node "http://example.com/Obj1"), tr S1 "http://example.com/prop2" (plainL "Plain"), tr S1 "http://example.com/prop2" (lit "2012-05-12" (xsdNs ++ "date")), tr S1 "http://example.com/prop2" (lit "English" rdfLangString (some "en"))] } {} =
    .ok (arr [obj [
      ("@id", str S1), ("@type", arr [str "http://example.com/Type"]),
      ("http://example.com/prop1", arr [ref "http://example.com/Obj1"]),
      ("http://example.com/prop2", arr [vo "Plain",
        obj [("@value", str "2012-05-12"), ("@type", str (xsdNs ++ "date"))],
        obj [("@language", str "en"), ("@value", str "English")]])]]) := by decide +kernel

/-- The triples of fromRdf tests 0002 and 0018. -/
def triples0002 : RdfGraph := [
  tr S1 "http://example.com/prop" (lit "true" xsdBoolean),
  tr S1 "http://example.com/prop" (lit "false" xsdBoolean),
  tr S1 "http://example.com/prop" (lit "1" xsdInteger),
  tr S1 "http://example.com/prop" (lit "1.1" (xsdNs ++ "decimal")),
  tr S1 "http://example.com/prop" (lit "1.1E-1" xsdDouble)]

/-- fromRdf test #t0002 "Native Types" (useNativeTypes false: everything stays typed). -/
theorem fromRdf_t0002 :
    fromRdfApi P { defaultGraph := triples0002 } {} =
    .ok (arr [obj [("@id", str S1), ("http://example.com/prop", arr [
      obj [("@value", str "true"), ("@type", str xsdBoolean)],
      obj [("@value", str "false"), ("@type", str xsdBoolean)],
      obj [("@value", str "1"), ("@type", str xsdInteger)],
      obj [("@value", str "1.1"), ("@type", str (xsdNs ++ "decimal"))],
      obj [("@value", str "1.1E-1"), ("@type", str xsdDouble)]])]]) := by decide +kernel

/-- fromRdf test #t0018 "use native types flag set to true" (`0.11` is `11 × 10^-2`). -/
theorem fromRdf_t0018 :
    fromRdfApi P { defaultGraph := triples0002 } { useNativeTypes := true } =
    .ok (arr [obj [("@id", str S1), ("http://example.com/prop", arr [
      obj [("@value", bool true)], obj [("@value", bool false)],
      obj [("@value", num ⟨1, 0⟩)],
      obj [("@value", str "1.1"), ("@type", str (xsdNs ++ "decimal"))],
      obj [("@value", num ⟨11, -2⟩)]])]]) := by decide +kernel

/-- fromRdf test #t0004 "Lists". -/
theorem fromRdf_t0004 :
    fromRdfApi P { defaultGraph := [ tr S1 rdfType (.node "http://example.com/Type"), tr "_:a" rdfFirst (plainL "apple"), tr "_:a" rdfRest (.node "_:b"), tr "_:b" rdfFirst (plainL "bananna"), tr "_:b" rdfRest (.node rdfNil), tr S1 "http://example.com/literalList" (.node "_:a"), tr S1 "http://example.com/emptyList" (.node rdfNil), tr "_:c" rdfFirst (.node "http://example.com/iri"), tr "_:c" rdfRest (.node rdfNil), tr S1 "http://example.com/iriList" (.node "_:c")] } {} =
    .ok (arr [obj [
      ("@id", str S1), ("@type", arr [str "http://example.com/Type"]),
      ("http://example.com/literalList", arr [obj [("@list", arr [vo "apple", vo "bananna"])]]),
      ("http://example.com/emptyList", arr [obj [("@list", arr [])]]),
      ("http://example.com/iriList", arr [obj [("@list", arr [ref "http://example.com/iri"])]])]])
    := by decide +kernel

/-- fromRdf test #t0010 "List pattern without rdf:nil" (ordered). -/
theorem fromRdf_t0010 :
    fromRdfApi P { defaultGraph := [ tr "http://example.com" "http://example.com/property" (.node "_:a"), tr "_:a" rdfFirst (plainL "a"), tr "_:a" rdfRest (.node "_:b"), tr "_:b" rdfFirst (plainL "b"), tr "_:b" rdfRest (.node "_:c"), tr "_:c" rdfFirst (plainL "c")] } { ordered := true } =
    .ok (arr [
      obj [("@id", str "_:a"), (rdfFirst, arr [vo "a"]), (rdfRest, arr [ref "_:b"])],
      obj [("@id", str "_:b"), (rdfFirst, arr [vo "b"]), (rdfRest, arr [ref "_:c"])],
      obj [("@id", str "_:c"), (rdfFirst, arr [vo "c"])],
      obj [("@id", str "http://example.com"), ("http://example.com/property", arr [ref "_:a"])]])
    := by decide +kernel

/-- fromRdf test #t0017 "Remove duplicate triples". -/
theorem fromRdf_t0017 :
    fromRdfApi P { defaultGraph := [ tr "http://example.com/nodeA" "http://example.com/property" (plainL "1"), tr "http://example.com/nodeA" "http://example.com/property" (plainL "1"), tr "http://example.com/nodeA" "http://example.com/property" (lit "2" xsdInteger), tr "http://example.com/nodeA" "http://example.com/property" (lit "2" xsdInteger), tr "http://example.com/nodeA" "http://example.com/property" (.node "http://example.com/nodeB"), tr "http://example.com/nodeA" "http://example.com/property" (.node "http://example.com/nodeB"), tr "http://example.com/nodeA" rdfType (.node "http://example.com/TypeA"), tr "http://example.com/nodeA" rdfType (.node "http://example.com/TypeA"), tr "http://example.com/nodeA" rdfType (.node "http://example.com/TypeA")] } {} =
    .ok (arr [obj [("@id", str "http://example.com/nodeA"),
      ("http://example.com/property", arr [vo "1",
        obj [("@value", str "2"), ("@type", str xsdInteger)], ref "http://example.com/nodeB"]),
      ("@type", arr [str "http://example.com/TypeA"])]]) := by decide +kernel

/-- fromRdf test #t0028 "use native types flag with non-native values": the language tag,
the invalid boolean, the invalid double and the JSON literal keep their information. -/
theorem fromRdf_t0028 :
    fromRdfApi P { defaultGraph := [ tr "http://example.com" "http://example.com/property" (plainL "string"), tr "http://example.com" "http://example.com/property" (lit "hello" rdfLangString (some "en")), tr "http://example.com" "http://example.com/property" (lit "No" xsdBoolean), tr "http://example.com" "http://example.com/property" (lit "AAA" xsdDouble), tr "http://example.com" "http://example.com/property" (lit "{\"x\": 1}" rdfJSON)] }
      { useNativeTypes := true } =
    .ok (arr [obj [("@id", str "http://example.com"), ("http://example.com/property", arr [
      vo "string", obj [("@language", str "en"), ("@value", str "hello")],
      obj [("@value", str "No"), ("@type", str xsdBoolean)],
      obj [("@value", str "AAA"), ("@type", str xsdDouble)],
      obj [("@value", obj [("x", num ⟨1, 0⟩)]), ("@type", str "@json")]])]]) := by decide +kernel

/-- fromRdf test #t0022 "list from duplicate triples" (named graph; the repeated triple is read
once, the input being a set). -/
theorem fromRdf_t0022 :
    fromRdfApi P { namedGraphs := [("http://www.example.com/G", [ tr "http://www.example.com/z" "http://www.example.com/q" (.node "_:z0"), tr "_:z0" rdfFirst (plainL "cell-A"), tr "_:z0" rdfRest (.node "_:z1"), tr "_:z1" rdfFirst (plainL "cell-B"), tr "_:z1" rdfRest (.node rdfNil), tr "http://www.example.com/z" "http://www.example.com/q" (.node "_:z0")])] } {} =
    .ok (arr [obj [("@id", str "http://www.example.com/G"), ("@graph", arr [obj [
      ("@id", str "http://www.example.com/z"),
      ("http://www.example.com/q", arr [obj [("@list", arr [vo "cell-A", vo "cell-B"])]])]])]]) := by decide +kernel

/-- fromRdf test #tjs01 "JSON literal (boolean true)". -/
theorem fromRdf_tjs01 :
    fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id" "http://example.org/vocab#bool" (lit "true" rdfJSON)] } {} =
    .ok (arr [obj [("@id", str "http://example.org/vocab#id"), ("http://example.org/vocab#bool",
      arr [obj [("@value", bool true), ("@type", str "@json")]])]]) := by decide +kernel

/-- fromRdf test #tjs08 "Invalid JSON literal (bare-word)": error "invalid JSON literal". -/
example : fromRdfApi P { defaultGraph := [tr "http://example.org/vocab#id" "http://example.org/vocab#bool" (lit "true1" rdfJSON)] } {} = .error .invalidJsonLiteral := by decide +kernel

/-- fromRdf test #tli01 "@list containing empty @list". -/
theorem fromRdf_tli01 :
    fromRdfApi P { defaultGraph := [ tr "http://example.com/a" "http://example.com/property" (.node "_:l1"), tr "_:l1" rdfFirst (.node rdfNil), tr "_:l1" rdfRest (.node rdfNil)] } {} =
    .ok (arr [obj [("@id", str "http://example.com/a"),
      ("http://example.com/property", arr [obj [("@list", arr [obj [("@list", arr [])]])]])]]) := by decide +kernel

/-- The same triples in the opposite order give the same result: the inner list head is
mutated after it has been collected into the outer list, which the reference model of §8.4
makes visible. -/
theorem fromRdf_tli01_reversed :
    fromRdfApi P { defaultGraph := [ tr "_:l1" rdfRest (.node rdfNil), tr "_:l1" rdfFirst (.node rdfNil), tr "http://example.com/a" "http://example.com/property" (.node "_:l1")] } {} =
    .ok (arr [obj [("@id", str "http://example.com/a"),
      ("http://example.com/property", arr [obj [("@list", arr [obj [("@list", arr [])]])]])]]) := by decide +kernel

/-- §8.4 with a named graph: the graph becomes a node with an `@graph` entry. -/
example : fromRdfApi P { namedGraphs := [("http://ex/g", [tr "http://ex/s" "http://ex/p" (plainL "o")])] } {} =
    .ok (arr [obj [("@id", str "http://ex/g"), ("@graph", arr [obj [("@id", str "http://ex/s"),
      ("http://ex/p", arr [vo "o"])]])]]) := by decide +kernel

/-- §8.4 compound-literal decoding (rdfDirection compound-literal). -/
example : fromRdfApi P { defaultGraph := [ tr "http://ex/s" "http://ex/p" (.node "_:cl"), tr "_:cl" rdfValue (plainL "x"), tr "_:cl" rdfLanguage (plainL "en"), tr "_:cl" rdfDirectionIri (plainL "rtl")] } { rdfDirection := some .compoundLiteral } =
    .ok (arr [obj [("@id", str "http://ex/s"), ("http://ex/p", arr [obj [("@value", str "x"),
      ("@language", str "en"), ("@direction", str "rtl")]])]]) := by decide +kernel

/-- toRdf followed by fromRdf on toRdf test #t0015: the list comes back as a list. -/
example : (do
    let ds ← toRdfApi P alreadyExpanded (arr [obj [("@id", str "http://ex/s"),
      ("http://ex/p", arr [obj [("@list", arr [vo "a", vo "b"])]])]]) {}
    fromRdfApi P ds {}) =
    .ok (arr [obj [("@id", str "http://ex/s"),
      ("http://ex/p", arr [obj [("@list", arr [vo "a", vo "b"])]])]]) := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdRdf.Tests
