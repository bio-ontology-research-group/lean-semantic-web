import Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.StreamingChecks

  Streaming JSON-LD: the Note's Examples 1-25 (as far as they are about ordering) and the nine
  negative "invalid streaming key order" tests `se01`-`se09` of the Streaming JSON-LD test
  suite (https://w3c.github.io/json-ld-streaming/tests/, saved under scratch
  `src/streamtests/`).  The `// ...` comments of Examples 8-11 are not JSON and are dropped.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming.Checks

open Owl2Verify.SemWeb.Full.JsonLdExtras
open Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming

def s (x : String) : Json := .str x
def o (kvs : List (String × Json)) : Json := .obj kvs
def idr (x : String) : Json := o [("@id", s x)]

/-- No remote context defines a `@type` alias. -/
def noR : RemoteAliases := fun _ => []

def me : String := "https://www.rubensworks.net/#me"
def props : List (String × Json) := [("name", s "Ruben Taelman"),
  ("url", s "https://www.rubensworks.net/"), ("image", s "https://www.rubensworks.net/img/ruben.jpg")]
def fprops : List (String × Json) := [("http://schema.org/name", s "Ruben Taelman"),
  ("http://schema.org/url", idr "https://www.rubensworks.net/"),
  ("http://schema.org/image", idr "https://www.rubensworks.net/img/ruben.jpg")]

def ex1 : Json := o ([("@context", s "http://schema.org/"), ("@id", s me)] ++ props)
def ex2 : Json := o ([("@context", s "http://schema.org/")] ++ props ++ [("@id", s me)])
def ex3 : Json := ex1
def ex4 : Json := o ([("@context", s "http://schema.org/"), ("@id", s "_:blank_node")] ++ props)
def ex5 : Json := o ([("@context", s "http://schema.org/"), ("@id", s me)] ++ props ++
  [("knows", o [("@id", s "https://greggkellogg.net/foaf#me"), ("name", s "Gregg Kellogg")])])
def ex6 : Json := o ([("@context", s "http://schema.org/"), ("@id", s me)] ++ props ++
  [("knows", o [("@context", o [("name", s "http://xmlns.com/foaf/0.1/name")]),
    ("@id", s "https://greggkellogg.net/foaf#me"), ("name", s "Gregg Kellogg")])])
def ex7 : Json := o ([("@context", o [("Person", o [("@id", s "http://schema.org/Person"),
    ("@context", s "http://schema.org/")])]), ("@type", s "Person"), ("@id", s me)] ++ props)
def ex8 : Json := o ([("@context", s "http://schema.org/")] ++ props)
def ex9 : Json := o fprops
def ex10 : Json := o ([("@id", s me), ("@context", s "http://schema.org/")] ++ props)
def ex11 : Json := o [("http://schema.org/name", s "Ruben Taelman"),
  ("@type", s "http://schema.org/Person"),
  ("http://schema.org/url", idr "https://www.rubensworks.net/"),
  ("http://schema.org/image", idr "https://www.rubensworks.net/img/ruben.jpg")]

/-- §3.4.1 Examples 3-7: valid and in recommended order. -/
theorem valid_examples :
    RecommendedOrder noR ex3 ∧ RecommendedOrder noR ex4 ∧ RecommendedOrder noR ex5 ∧
    RecommendedOrder noR ex6 ∧ RecommendedOrder noR ex7 := by decide +kernel

/-- §3.4.2 Examples 8-9: valid but not recommended (no `@id`); a processor MAY warn.  §3.1
Example 2 (`@id` last) is likewise valid but not recommended. -/
theorem nonrecommended_examples :
    RequiredOrder noR ex8 ∧ ¬ RecommendedOrder noR ex8 ∧
    RequiredOrder noR ex9 ∧ ¬ RecommendedOrder noR ex9 ∧
    RequiredOrder noR ex2 ∧ ¬ RecommendedOrder noR ex2 ∧ RecommendedOrder noR ex1 ∧
    warnings noR ex8 ≠ [] ∧ warnings noR ex1 = [] := by decide +kernel

/-- §3.4.3 Examples 10-11: invalid. -/
theorem invalid_examples : ¬ RequiredOrder noR ex10 ∧ ¬ RequiredOrder noR ex11 := by
  decide +kernel

/-- §3.2 note: "@type can be aliased to other keys, for which the order also applies". -/
theorem alias_order :
    ¬ RequiredOrder noR (o [("@context", o [("type", s "@type")]),
        ("name", s "x"), ("type", s "Person")]) ∧
    RequiredOrder noR (o [("@context", o [("type", s "@type")]),
        ("type", s "Person"), ("name", s "x")]) ∧
    RequiredOrder noR (o [("@context", s "http://schema.org/"),
        ("name", s "x"), ("type", s "Person")]) ∧
    ¬ RequiredOrder (fun _ => ["type"]) (o [("@context", s "http://schema.org/"),
        ("name", s "x"), ("type", s "Person")]) := by decide +kernel

/-! ## Test suite: `se01`-`se09`, all "invalid streaming key order" -/

def ctx3 : Json := o [("name", s "http://schema.org/name"), ("url", s "http://schema.org/url"),
  ("image", s "http://schema.org/image")]
def personCtx : Json := o [("Person", o [("@id", s "http://schema.org/Person"), ("@context", ctx3)])]

def se01 : Json := o ([("@id", s me), ("@context", ctx3)] ++ props)
def se02 : Json := o [("name", s "Ruben Taelman"), ("@context", ctx3),
  ("url", s "https://www.rubensworks.net/"), ("image", s "https://www.rubensworks.net/img/ruben.jpg")]
def se03 : Json := o ([("@type", s "Person"), ("@context", personCtx), ("@id", s me)] ++ props)
def se04 : Json := o ([("@id", s me), ("@context", personCtx), ("@type", s "Person")] ++ props)
def se05 : Json := o [("name", s "Ruben Taelman"), ("@context", personCtx), ("@type", s "Person"),
  ("url", s "https://www.rubensworks.net/"), ("image", s "https://www.rubensworks.net/img/ruben.jpg")]
def ctx4 : Json := o [("name", s "http://schema.org/name"), ("url", s "http://schema.org/url"),
  ("image", s "http://schema.org/image"), ("knows", s "http://schema.org/knows")]
def se06 : Json := o ([("@context", ctx4), ("@id", s me)] ++ props ++
  [("knows", o [("@id", s "https://greggkellogg.net/foaf#me"),
    ("@context", o [("name", s "http://xmlns.com/foaf/0.1/name")]), ("name", s "Gregg Kellogg")])])
def se07 : Json := o ([("@context", ctx4), ("@id", s me)] ++ props ++
  [("knows", o [("name", s "Gregg Kellogg"),
    ("@context", o [("name", s "http://xmlns.com/foaf/0.1/name")])])])
def se08 : Json := o ([("@context", ctx3), ("@id", s me), ("@type", s "http://schema.org/Person")] ++ props)
def se09 : Json := o [("@context", ctx3), ("name", s "Ruben Taelman"),
  ("@type", s "http://schema.org/Person"), ("url", s "https://www.rubensworks.net/"),
  ("image", s "https://www.rubensworks.net/img/ruben.jpg")]

theorem test_se : ¬ RequiredOrder noR se01 ∧ ¬ RequiredOrder noR se02 ∧ ¬ RequiredOrder noR se03 ∧
    ¬ RequiredOrder noR se04 ∧ ¬ RequiredOrder noR se05 ∧ ¬ RequiredOrder noR se06 ∧
    ¬ RequiredOrder noR se07 ∧ ¬ RequiredOrder noR se08 ∧ ¬ RequiredOrder noR se09 := by
  decide +kernel

/-! ## §5.1 the streaming deserializer -/

/-- An expander for the examples: the schema.org context's terms, absolute IRIs unchanged. -/
def schemaE : Expander where
  key k := if hasPrefix "http" k then some k
           else if k = "name" ∨ k = "url" ∨ k = "image" ∨ k = "knows" then some ("http://schema.org/" ++ k)
           else none
  typeIri t := if hasPrefix "http" t then t else "http://schema.org/" ++ t
  idIri i := .iri i

/-- Same quads, as sets. -/
def sameQuads (a b : List Quad) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def outOf (r : Except StreamErr DState) : List Quad := match r with
  | .ok st => st.out
  | .error _ => []
def bufOf (r : Except StreamErr DState) : Nat := match r with
  | .ok st => st.maxBuf
  | .error _ => 1000

/-- §3.1: Examples 1 and 2 have the same meaning (same triples), but the streaming deserializer
emits Example 1's triples without buffering and must buffer Example 2's three properties until
`@id`. -/
theorem examples1_2_stream :
    sameQuads (outOf (streamDeserialize schemaE [] 10 ex1))
      (outOf (streamDeserialize schemaE [] 10 ex2)) = true ∧
    (outOf (streamDeserialize schemaE [] 10 ex1)).length = 3 ∧
    bufOf (streamDeserialize schemaE [] 10 ex1) = 0 ∧
    bufOf (streamDeserialize schemaE [] 10 ex2) = 3 := by decide +kernel

/-- §5.1: Examples 10 and 11 raise "invalid streaming key order"; Example 8 gets a fresh blank
node as subject when the node closes; Example 7's `@type` gives an `rdf:type` triple. -/
theorem examples_stream_errors :
    streamDeserialize schemaE [] 10 ex10 = .error .invalidStreamingKeyOrder ∧
    streamDeserialize schemaE [] 10 ex11 = .error .invalidStreamingKeyOrder ∧
    (outOf (streamDeserialize schemaE [] 10 ex8)).all (fun q => q.s = .bnode 0) = true ∧
    (outOf (streamDeserialize schemaE [] 10 ex7)).contains
      ⟨.iri me, rdfType, .iri "http://schema.org/Person", none⟩ = true := by
  constructor
  · rfl
  constructor
  · rfl
  decide +kernel

/-- Example 5's nested node: four triples about `#me` (three properties and `knows`) and one
about Gregg. -/
theorem example5_stream :
    (outOf (streamDeserialize schemaE [] 10 ex5)).length = 5 ∧
    bufOf (streamDeserialize schemaE [] 10 ex5) = 0 := by decide +kernel

/-- §5.1 on the test suite: the streaming deserializer throws "invalid streaming key order" on
each of `se01`-`se09` (the nested cases `se06`, `se07` included). -/
theorem test_se_deserializer :
    [se01, se02, se03, se04, se05, se06, se07, se08, se09].all (fun d =>
      match streamDeserialize schemaE [] 10 d with
      | .error .invalidStreamingKeyOrder => true
      | _ => false) = true := by
  decide +kernel

/-! ## §4 Streaming RDF form -/

def rm : Term := .iri "https://www.rubensworks.net/#me"
def gk : Term := .iri "https://greggkellogg.net/foaf#me"
def sn : String := "http://schema.org/name"
def su : String := "http://schema.org/url"
def g1 : Term := .iri "http://example.org/graph1"
def g2 : Term := .iri "http://example.org/graph2"

def ex12 : List Quad := [⟨rm, sn, .lit "Ruben Taelman", none⟩,
  ⟨rm, su, .iri "https://www.rubensworks.net/", none⟩,
  ⟨gk, sn, .lit "Gregg Kellogg", none⟩, ⟨gk, su, .iri "https://greggkellogg.net/", none⟩]
def ex13 : List Quad := [⟨rm, sn, .lit "Ruben Taelman", none⟩,
  ⟨gk, sn, .lit "Gregg Kellogg", none⟩,
  ⟨rm, su, .iri "https://www.rubensworks.net/", none⟩, ⟨gk, su, .iri "https://greggkellogg.net/", none⟩]

/-- §4.1 Examples 12-13: the first order groups subjects, the second does not; both are
nevertheless "in streaming RDF dataset form" through recommendation 1 (Observation 5).
Sorting by graph, subject, predicate, object (§4.2 note) yields recommendations 1-3. -/
theorem examples12_13 :
    rec2 ex12 = true ∧ rec2 ex13 = false ∧ rec1 ex13 = true ∧ StreamingRdfForm ex13 ∧
    (rec1 (sortQuads ex13) && rec2 (sortQuads ex13) && rec3 (sortQuads ex13)) = true := by
  decide +kernel

/-- Example 14 is the grouped streaming serialization of Example 12. -/
theorem example14 :
    Json.beq (serializeGrouped ex12) (.arr [
      o [("@id", s "https://www.rubensworks.net/#me"), ("http://schema.org/name", s "Ruben Taelman"),
         ("http://schema.org/url", idr "https://www.rubensworks.net/")],
      o [("@id", s "https://greggkellogg.net/foaf#me"), ("http://schema.org/name", s "Gregg Kellogg"),
         ("http://schema.org/url", idr "https://greggkellogg.net/")]]) = true := by decide +kernel

/-- Example 15 is meant to be the serialization of Example 13; for Example 13 the grouped
serializer gives four node objects, whose subjects pair as in Example 13 (Example 15 pairs
them differently: Observation 7). -/
theorem example15 :
    Json.beq (serializeGrouped ex13) (.arr [
      o [("@id", s "https://www.rubensworks.net/#me"), ("http://schema.org/name", s "Ruben Taelman")],
      o [("@id", s "https://greggkellogg.net/foaf#me"), ("http://schema.org/name", s "Gregg Kellogg")],
      o [("@id", s "https://www.rubensworks.net/#me"), ("http://schema.org/url", idr "https://www.rubensworks.net/")],
      o [("@id", s "https://greggkellogg.net/foaf#me"), ("http://schema.org/url", idr "https://greggkellogg.net/")]])
      = true := by decide +kernel

def ex16 : List Quad := [⟨rm, sn, .lit "Ruben Taelman", some g1⟩,
  ⟨rm, su, .iri "https://www.rubensworks.net/", some g1⟩,
  ⟨gk, sn, .lit "Gregg Kellogg", some g2⟩, ⟨gk, su, .iri "https://greggkellogg.net/", some g2⟩]

/-- §4.3.1 Examples 16-17: graph grouping. -/
theorem examples16_17 :
    rec1 ex16 = true ∧
    Json.beq (serializeGrouped ex16) (.arr [
      o [("@id", s "http://example.org/graph1"), ("@graph", .arr [
        o [("@id", s "https://www.rubensworks.net/#me"), ("http://schema.org/name", s "Ruben Taelman"),
           ("http://schema.org/url", idr "https://www.rubensworks.net/")]])],
      o [("@id", s "http://example.org/graph2"), ("@graph", .arr [
        o [("@id", s "https://greggkellogg.net/foaf#me"), ("http://schema.org/name", s "Gregg Kellogg"),
           ("http://schema.org/url", idr "https://greggkellogg.net/")]])]]) = true := by
  decide +kernel

def ex20 : List Quad := [⟨rm, sn, .lit "Ruben", none⟩, ⟨rm, sn, .lit "Ruben Taelman", none⟩,
  ⟨rm, su, .iri "https://www.rubensworks.net/", none⟩, ⟨rm, su, .iri "https://github.com/rubensworks/", none⟩]

/-- §4.3.3 Examples 20-21: property grouping into arrays. -/
theorem examples20_21 :
    rec3 ex20 = true ∧
    Json.beq (serializeGrouped ex20) (.arr [
      o [("@id", s "https://www.rubensworks.net/#me"),
         ("http://schema.org/name", .arr [s "Ruben", s "Ruben Taelman"]),
         ("http://schema.org/url", .arr [idr "https://www.rubensworks.net/",
           idr "https://github.com/rubensworks/"])]]) = true := by decide +kernel

def ex22 : List Quad := ex16.take 2 ++ [⟨g1, sn, .lit "Graph 1", none⟩] ++ ex16.drop 2 ++
  [⟨g2, sn, .lit "Graph 2", none⟩]

/-- §4.3.4 Example 22: recommendation 4 holds; recommendation 1 does not (the default graph is
interrupted). -/
theorem example22 : rec4 ex22 = true ∧ rec1 ex22 = false := by decide +kernel

def ex24 : List Quad := [⟨rm, sn, .lit "Ruben Taelman", none⟩,
  ⟨rm, "http://schema.org/knows", gk, none⟩, ⟨gk, "http://schema.org/knows", .lit "Gregg Kellogg", none⟩]

/-- §4.3.5 Example 24: recommendation 5 holds; moving Gregg's triple first breaks it. -/
theorem example24 :
    rec5 ex24 = true ∧
    rec5 [⟨gk, "http://schema.org/knows", .lit "Gregg Kellogg", none⟩,
      ⟨rm, sn, .lit "Ruben Taelman", none⟩, ⟨rm, "http://schema.org/knows", gk, none⟩] = false := by decide +kernel

/-- §5.2 base case: one node object per quad, and it is in streaming document form (the
`rdf:type` triple is written with `@type` before `@id`). -/
theorem base_serializer :
    RequiredOrder noR (serializeBase (ex12 ++ [⟨rm, rdfType, .iri "http://schema.org/Person", none⟩]))
    ∧ (match serializeBase ex12 with | .arr xs => xs.length | _ => 0) = 4 := by
  decide +kernel

/-- §3.5 profile request. -/
theorem profile_request :
    requestsStreaming "application/ld+json;profile=http://www.w3.org/ns/json-ld#streaming" = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming.Checks
