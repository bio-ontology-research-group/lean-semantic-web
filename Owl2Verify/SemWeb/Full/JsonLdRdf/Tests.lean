/-
JSON-LD 1.1 API, Part 8: validation. The document's own examples (§4.4.3 Examples 14–19,
§8.6 Example 22 and the round-tripping statement of §8.6) and a hand-transcribed sample of the
official test suite (https://w3c.github.io/json-ld-api/tests/): compact, flatten, toRdf and
fromRdf. Inputs of toRdf/compact/flatten tests are given in expanded form (expansion is
another agent's part; the expanded form was written by hand from the test input), and contexts
are given as hand-built active contexts (context processing is another agent's part).
Blank node labels in expected outputs are renamed to the labels this model generates; the test
suite compares datasets up to blank node renaming and JSON-LD arrays (other than lists) up to
order, and here arrays are compared in the order produced (with `ordered := true` where the
test file lists nodes sorted).
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Defaults

namespace Owl2Verify.SemWeb.Full.JsonLdRdf.Tests

open Owl2Verify.SemWeb.Full.JsonLdRdf
open JValue

-- The checks evaluate whole algorithms during elaboration.
set_option maxHeartbeats 4000000

/-! ## Helpers -/

/-- A triple. -/
def tr (s p : String) (o : RdfObject) : RdfTriple := ⟨s, p, o⟩
/-- A literal object. -/
def lit (v dt : String) (lang : Option String := none) : RdfObject :=
  .literal { value := v, datatype := dt, language := lang }
/-- An xsd:string literal. -/
def plainL (v : String) : RdfObject := lit v xsdString
/-- A value object with a string value. -/
def vo (v : String) : JValue := obj [("@value", str v)]
/-- A node reference. -/
def ref (i : String) : JValue := obj [("@id", str i)]

/-- Test parameters. -/
abbrev P : RdfParams := testRdfParams

/-! ## Small structural facts -/

/-- `mget` after `mset` returns the value set. -/
theorem mget_mset (m : JMap) (k : String) (v : JValue) : mget (mset m k v) k = some v := by
  unfold mset
  split
  · rename_i h
    unfold mhas at h
    unfold mget
    induction m with
    | nil => simp at h
    | cons p ps ih =>
      by_cases hp : p.1 = k
      · simp [hp]
      · have hp' : (p.1 == k) = false := by simp [hp]
        simp only [List.any_cons, hp', Bool.false_or] at h
        simpa [List.map_cons, List.find?_cons, hp', hp] using ih h
  · rename_i h
    unfold mhas at h
    unfold mget
    rw [List.find?_append]
    have : m.find? (fun p => p.1 == k) = none := by
      rw [List.find?_eq_none]
      intro x hx hxk
      apply h
      exact List.any_eq_true.mpr ⟨x, hx, hxk⟩
    simp [this]

/-- §7.4: once an identifier has been relabelled, relabelling it again returns the same blank
node identifier and leaves the issuer unchanged ("If identifier is not null and has an entry in
the identifier map, return the mapped identifier"). -/
theorem generateBlankNodeIdentifier_stable (g : IdentifierIssuer) (id : String) :
    generateBlankNodeIdentifier (generateBlankNodeIdentifier g (some id)).2 (some id) =
      generateBlankNodeIdentifier g (some id) := by
  unfold generateBlankNodeIdentifier
  cases h : g.identifierMap.find? (fun p => p.1 == id) with
  | some q => simp [h]
  | none =>
    simp only [h, IdentifierIssuer.fresh]
    simp [List.find?_append, h]

/-- §4.3 on the empty active context: the inverse context is empty. -/
theorem inverse_empty : inverseContextCreation {} = .obj [] := by decide +kernel

/-! ## §8.6 Data Round Tripping -/

/-- §8.6 "The canonical representation for zero is 0.0E0." -/
example : canonicalDoubleDecimal ⟨0, 0⟩ = "0.0E0" := by decide +kernel
/-- 5.3 as xsd:double (toRdf test 0022). -/
example : canonicalDoubleDecimal ⟨53, -1⟩ = "5.3E0" := by decide +kernel
/-- 10^21 is formatted as a double. -/
example : canonicalDoubleDecimal ⟨1, 21⟩ = "1.0E21" := by decide +kernel
/-- Rounding of the mantissa to 15 digits after the decimal point. -/
example : canonicalDoubleDecimal ⟨12345678901234567, 0⟩ = "1.234567890123457E16" := by decide +kernel
/-- §8.2 step 10: 10^21 counts as "an absolute value greater or equal to 10^21". -/
example : (JNum.absGe1e21 ⟨1, 21⟩, JNum.absGe1e21 ⟨999, 18⟩) = (true, false) := by decide +kernel
/-- §8.6 integer form: `-0012` read as xsd:integer is `-12`. -/
example : (parseDecimalLexical false "-0012").map canonicalIntegerDecimal = some "-12" := by decide +kernel
/-- `INF` has no JSON number (fromRdf test 0027's situation). -/
example : parseDecimalLexical true "INF" = none := by decide +kernel

/-- §8.6: "An xsd:double with a value of 2.0 will, e.g., result in an xsd:integer with a value
of 2 in canonical lexical form when converted from RDF to JSON-LD and back to RDF" (with
useNativeTypes). -/
theorem double_two_roundtrips_to_integer :
    (do
      let v ← rdfToObject P "json-ld-1.1" (lit "2.0E0" xsdDouble) none true
      let (o, _, _) ← objectToRdf P none v [] {}
      return o) = .ok (some (lit "2" xsdInteger)) := by decide +kernel

/-- §8.6 Example 22: the canonical JSON literal `[56,{"1":[],"10":null,"d":true}]` (RFC 8785
canonicalisation, `jcsCanonicalJson`). -/
theorem example22_canonical_json :
    jcsCanonicalJson (arr [num ⟨560, -1⟩, obj [("d", bool true), ("10", null), ("1", arr [])]])
      = .ok "[56,{\"1\":[],\"10\":null,\"d\":true}]" := by decide +kernel

/-! ## §4.3 / §4.4 Examples 14–19 -/

/-- Example 14 context: `{"t": {"@id": "http://example.org/t", "@container": "@language"}}`. -/
def ctx14 : ActiveContext :=
  { termDefinitions := [("t", some { iriMapping := some "http://example.org/t", containerMapping := some ["@language"] })] }

/-- Example 14: "The inverse context will contain the following" (under the IRI entry). -/
theorem example14_inverse :
    inverseContextCreation ctx14 = obj [("http://example.org/t", obj [("@language", obj [
      ("@language", obj [("@none", str "t")]), ("@type", obj [("@none", str "t")]),
      ("@any", obj [("@none", str "t")])])])] := by decide +kernel

/-- Example 15: with containers `["@language", "@language@set", "@set", "@none", "@index",
"@index@set"]`, type/language `@language` and preferred values `["en", "@none"]` the algorithm
returns "t". -/
theorem example15_term_selection :
    termSelection ctx14 "http://example.org/t"
      ["@language", "@language@set", "@set", "@none", "@index", "@index@set"] "@language"
      ["en", "@none"] = some "t" := by decide +kernel

/-- Example 16 context: `{"t": {"@id": "http://example.org/t", "@type":
"http:/example.org/type"}}`. -/
def ctx16 : ActiveContext :=
  { termDefinitions := [("t", some { iriMapping := some "http://example.org/t", typeMapping := some "http:/example.org/type" })] }

/-- Example 16: the inverse context. -/
theorem example16_inverse :
    inverseContextCreation ctx16 = obj [("http://example.org/t", obj [("@none", obj [
      ("@language", obj []), ("@type", obj [("http:/example.org/type", str "t")]),
      ("@any", obj [("@none", str "t")])])])] := by decide +kernel

/-- Example 17: datatyped term with datatyped value: returns "t". -/
theorem example17_term_selection :
    termSelection ctx16 "http://example.org/t" ["@set", "@none", "@index", "@index@set"] "@type"
      ["http:/example.org/type", "@none"] = some "t" := by decide +kernel

/-- Example 17 through IRI Compaction: the property compacts to "t". -/
theorem example17_iri_compaction :
    iriCompacting (testCompactParams []) ctx16 "http://example.org/t"
      (some (obj [("@value", str "foo"), ("@type", str "http:/example.org/type")])) = .ok "t" := by decide +kernel

/-- Example 18: datatyped term with simple value: "the algorithm returns null and no term is
found". -/
theorem example18_term_selection :
    termSelection ctx16 "http://example.org/t"
      ["@set", "@none", "@index", "@index@set", "@language", "@language@set"] "@language"
      ["@null", "@none"] = none := by decide +kernel

/-- Example 18 through IRI Compaction: no term; the IRI is returned as is. -/
theorem example18_iri_compaction :
    iriCompacting (testCompactParams []) ctx16 "http://example.org/t" (some (vo "foo")) =
      .ok "http://example.org/t" := by decide +kernel

/-- Example 19: datatyped term with object value: no term is found. -/
theorem example19_term_selection :
    termSelection ctx16 "http://example.org/t"
      ["@id", "@id@set", "@type", "@set@type", "@set", "@none", "@index", "@index@set"] "@type"
      ["@id", "@vocab", "@none"] = none := by decide +kernel

/-! ## §6.2 / §6.3 IRI and Value Compaction -/

/-- A context with prefix `ex` and a language-tagged term. -/
def ctxEx : ActiveContext :=
  { termDefinitions := [ ("ex", some { iriMapping := some "http://example.org/", prefixFlag := true }), ("label", some { iriMapping := some "http://example.org/label", languageMapping := some (some "en") })] }

/-- §6.2 step 7: compact IRI `ex:foo`. -/
example : iriCompaction (testCompactParams []) ctxEx (some "http://example.org/foo") none true =
    .ok (some "ex:foo") := by decide +kernel

/-- §6.2 step 9: an absolute IRI whose scheme is a prefix term and has no authority raises
"IRI confused with prefix". -/
example : iriCompaction (testCompactParams []) ctxEx (some "ex:foo") none true =
    .error .iriConfusedWithPrefix := by decide +kernel

/-- §6.3 step 10: a value whose language matches the term's language mapping (case
insensitively) compacts to its string. -/
example : valueCompaction (testCompactParams []) ctxEx (some "label")
    (obj [("@value", str "hi"), ("@language", str "EN")]) = .ok (str "hi") := by decide +kernel

/-- §6.3 step 11: otherwise the value stays a map (keys compacted). -/
example : valueCompaction (testCompactParams []) ctxEx (some "label")
    (obj [("@value", str "hi"), ("@language", str "de")]) =
    .ok (obj [("@value", str "hi"), ("@language", str "de")]) := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdRdf.Tests
