/-
JSON-LD 1.1 API, validation (continued): compact and flatten test-suite sample. See `Tests.lean` for conventions.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

namespace Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

open Owl2Verify.SemWeb.Full.JsonLdRdf
open JValue

-- The checks evaluate whole algorithms during elaboration.
set_option maxHeartbeats 4000000

/-! ## compact test suite sample -/

/-- compact/0005 context `{"ex": "http://example.org/", "term1": {"@id": "ex:term1", "@type":
"ex:datatype"}, "term2": {"@id": "ex:term2", "@type": "@id"}}`, as an active context. -/
def ctxC0005 : ActiveContext :=
  { termDefinitions := [ ("ex", some { iriMapping := some "http://example.org/", prefixFlag := true }), ("term1", some { iriMapping := some "http://example.org/term1", typeMapping := some "http://example.org/datatype" }), ("term2", some { iriMapping := some "http://example.org/term2", typeMapping := some "@id" })] }

/-- compact/0005 input, expanded. -/
def inC0005 : JValue := arr [obj [
  ("@id", str "http://example.org/id1"),
  ("@type", arr [str "http://example.org/Type1", str "http://example.org/Type2"]),
  ("http://example.org/term1", arr [obj [("@value", str "v1"),
    ("@type", str "http://example.org/datatype")]]),
  ("http://example.org/term2", arr [ref "http://example.org/id2"])]]

/-- compact test #t0005 "@type and prefix compaction" (Compaction algorithm; expected output
compact/0005-out.jsonld without its `@context` entry). -/
theorem compact_t0005 :
    compaction (testCompactParams []) ctxC0005 none inC0005 true false =
      .ok (obj [("@id", str "ex:id1"), ("@type", arr [str "ex:Type1", str "ex:Type2"]),
        ("term1", str "v1"), ("term2", str "ex:id2")]) := by decide +kernel

/-- compact/0009 context, as an active context. -/
def ctxC0009 : ActiveContext :=
  { termDefinitions := [ ("dc11", some { iriMapping := some "http://purl.org/dc/elements/1.1/", prefixFlag := true }), ("ex", some { iriMapping := some "http://example.org/vocab#", prefixFlag := true }), ("ex:contains", some { iriMapping := some "http://example.org/vocab#contains", typeMapping := some "@id" })] }

/-- compact test #t0009 "compact @id" (map entries in input order). -/
theorem compact_t0009 :
    compaction (testCompactParams []) ctxC0009 none (arr [obj [
      ("@id", str "http://example.org/test#book"),
      ("http://example.org/vocab#contains", arr [ref "http://example.org/test#chapter"]),
      ("http://purl.org/dc/elements/1.1/title", arr [vo "Title"])]]) true false =
    .ok (obj [("@id", str "http://example.org/test#book"),
      ("ex:contains", str "http://example.org/test#chapter"), ("dc11:title", str "Title")]) := by decide +kernel

/-- compact/0029 context `{"author": {"@id": "http://example.com/vocab/author", "@container":
"@index"}}`. -/
def ctxC0029 : ActiveContext :=
  { termDefinitions := [("author", some { iriMapping := some "http://example.com/vocab/author", containerMapping := some ["@index"] })] }

/-- compact test #t0029 "Simple @index map". -/
theorem compact_t0029 :
    compaction (testCompactParams []) ctxC0029 none (arr [obj [
      ("@id", str "http://example.com/article"),
      ("http://example.com/vocab/author", arr [
        obj [("@id", str "http://example.org/person/1"), ("@index", str "regular")],
        obj [("@id", str "http://example.org/guest/cd24f329aa"), ("@index", str "guest")]])]])
      true false =
    .ok (obj [("@id", str "http://example.com/article"), ("author", obj [
      ("regular", ref "http://example.org/person/1"),
      ("guest", ref "http://example.org/guest/cd24f329aa")])]) := by decide +kernel

/-- compact/0005 through the compact() method, with the context table standing in for
Context Processing: the `@context` entry is added in front. -/
theorem compact_api_t0005 :
    compactApi (testCompactParams [(obj [("ex", str "http://example.org/")], ctxC0005)])
      alreadyExpanded inC0005 (obj [("@context", obj [("ex", str "http://example.org/")])]) {} =
    .ok (obj [("@context", obj [("ex", str "http://example.org/")]),
      ("@id", str "ex:id1"), ("@type", arr [str "ex:Type1", str "ex:Type2"]),
      ("term1", str "v1"), ("term2", str "ex:id2")]) := by decide +kernel

/-- compact test #te002 "Absolute IRI confused with Compact IRI": expected error "IRI confused
with prefix". Context `{"tag": "http://example.org/ns/tag/"}` (a simple term definition ending
in `/`, so its prefix flag is true). -/
theorem compact_te002 :
    compactApi (testCompactParams [(obj [("tag", str "http://example.org/ns/tag/")],
        { termDefinitions := [("tag", some { iriMapping := some "http://example.org/ns/tag/", prefixFlag := true })] })])
      alreadyExpanded (arr [obj [("tag:champin.net,2019:prop", arr [vo "hello world"])]])
      (obj [("@context", obj [("tag", str "http://example.org/ns/tag/")])]) {} =
    .error .iriConfusedWithPrefix := by decide +kernel

/-- compact test #t0001 "drop free-floating nodes": the expanded input is `[]` and the context
is `{"@context": {}}`. The expected output is `{}`; compact() step 9.3 as written ("If context
was not null, add an @context entry") adds `"@context": {}` (see Observations). -/
theorem compact_api_t0001_literal :
    compactApi (testCompactParams []) alreadyExpanded (arr []) (obj [("@context", obj [])]) {} =
      .ok (obj [("@context", obj [])]) := by decide +kernel

/-! ## flatten test suite sample -/

/-- flatten test #t0001 "drop free-floating nodes": expanded input `[]`, output `[]`. -/
example : flattening (arr []) = .ok (arr []) := by decide +kernel

/-- flatten test #t0037 "Flattening reverse properties" (ordered). -/
theorem flatten_t0037 :
    flattening (arr [obj [
      ("@id", str "http://example.com/people/markus"),
      ("@reverse", obj [("http://xmlns.com/foaf/0.1/knows",
        arr [ref "http://example.com/people/dave", ref "http://example.com/people/gregg"])]),
      ("http://xmlns.com/foaf/0.1/name", arr [vo "Markus Lanthaler"])]]) true =
    .ok (arr [
      obj [("@id", str "http://example.com/people/dave"),
        ("http://xmlns.com/foaf/0.1/knows", arr [ref "http://example.com/people/markus"])],
      obj [("@id", str "http://example.com/people/gregg"),
        ("http://xmlns.com/foaf/0.1/knows", arr [ref "http://example.com/people/markus"])],
      obj [("@id", str "http://example.com/people/markus"),
        ("http://xmlns.com/foaf/0.1/name", arr [vo "Markus Lanthaler"])]]) := by decide +kernel

/-- flatten test #te001 "Conflicting indexes": expected error "conflicting indexes". -/
theorem flatten_te001 :
    flattening (arr [obj [("@id", str "http://example/foo"), ("@index", str "bar")],
      obj [("@id", str "http://example/foo"), ("@index", str "baz")]]) =
    .error .conflictingIndexes := by decide +kernel

/-- A blank-node-labelled input is relabelled consistently (§7.2 step 6.1 with §7.4), and an
embedded node is replaced by a reference. -/
example : flattening (arr [obj [("@id", str "_:x"),
    ("http://ex/p", arr [obj [("@id", str "_:y"), ("http://ex/q", arr [ref "_:x"])]])]]) =
    .ok (arr [
      obj [("@id", str "_:b0"), ("http://ex/p", arr [ref "_:b1"])],
      obj [("@id", str "_:b1"), ("http://ex/q", arr [ref "_:b0"])]]) := by decide +kernel

/-- §9.1 flatten() with a context: flattening then compaction. -/
example : flattenApi (testCompactParams [(obj [("ex", str "http://ex/")],
      { termDefinitions := [("ex", some { iriMapping := some "http://ex/", prefixFlag := true })] })])
    alreadyExpanded (arr [obj [("@id", str "http://ex/a"), ("http://ex/p", arr [vo "x"])]])
    (obj [("ex", str "http://ex/")]) {} =
    .ok (obj [("@context", obj [("ex", str "http://ex/")]), ("@id", str "ex:a"),
      ("ex:p", str "x")]) := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdRdf.Tests
