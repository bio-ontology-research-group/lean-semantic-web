import LeanSemanticWeb.Specs.JsonLdRdf.Tests
/-!
  LeanSemanticWeb.Specs.JsonLdRdf.DefectProofs

  Statements of specification defects of the JSON-LD 1.1 API (batch d12): NJLD-33, NJLD-42, and
  ODRL-SEMANTICS-O16 (the JSON-LD form used in the ODRL test suite, put here because the
  defect is about how JSON-LD reads it).  NJLD-40 is recorded as not formalisable.
-/

namespace LeanSemanticWeb.Specs.JsonLdRdf.DefectProofs

open LeanSemanticWeb.Specs.JsonLdRdf
open LeanSemanticWeb.Specs.JsonLdRdf.Tests
open JValue

set_option maxHeartbeats 4000000

/-! ## NJLD-33: "ordered by property" -/

/-- One node whose two properties `p2`, `p1` stand in this document order, each with a blank node
object (expanded form). -/
def njld33Both : JValue := arr [obj [("@id", str "http://ex/s"),
  ("http://ex/p2", arr [ref "_:y"]), ("http://ex/p1", arr [ref "_:x"])]]

/-- The same node split in two node objects, so that Node Map Generation visits `p2` before `p1`
(document order). -/
def njld33Split : JValue := arr [obj [("@id", str "http://ex/s"), ("http://ex/p2", arr [ref "_:y"])],
  obj [("@id", str "http://ex/s"), ("http://ex/p1", arr [ref "_:x"])]]

/-- NJLD-33 (API §7.2.2 step 6.12, "for each key-value pair property-value in element ordered by
property"): the text does not say which order, and the order decides blank node numbering.
The module's algorithm (code-point order, step 6.12) gives the object of `p1` the label `_:b0`;
visiting `p2` first (document order, here by splitting the node object, `njld33Split`, whose
parts are visited in array order) gives `_:b0` to the object of `p2`.  Both datasets are the same
up to renaming `_:b0` and `_:b1`, yet they are different datasets. -/
theorem njld_33_property_order :
    toRdfApi P alreadyExpanded njld33Both {} =
      .ok { defaultGraph := [tr "http://ex/s" "http://ex/p1" (.node "_:b0"),
                              tr "http://ex/s" "http://ex/p2" (.node "_:b1")] } ∧
    toRdfApi P alreadyExpanded njld33Split {} =
      .ok { defaultGraph := [tr "http://ex/s" "http://ex/p1" (.node "_:b1"),
                              tr "http://ex/s" "http://ex/p2" (.node "_:b0")] } ∧
    ([tr "http://ex/s" "http://ex/p1" (.node "_:b0"), tr "http://ex/s" "http://ex/p2" (.node "_:b1")]
      ≠ [tr "http://ex/s" "http://ex/p1" (.node "_:b1"), tr "http://ex/s" "http://ex/p2" (.node "_:b0")]) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## NJLD-42: active context as an array of term definitions, or a map -/

/-- A term definition for the IRI `http://ex/p`. -/
def tdP : TermDefinition := { iriMapping := some "http://ex/p" }

/-- NJLD-42 (API §4.3.2 step 3; §4.1): the text calls the active term definitions an "array of
term definitions" but step 3 iterates "key term and value term definition".  The module's term
definitions carry no term name, so contexts with the same array of definitions but different
keys (`a` against `b`) have different inverse contexts: the array does not determine what the
algorithm computes; the keys are needed. -/
theorem njld_42_array_vs_map :
    ∃ c1 c2 : ActiveContext,
      c1.termDefinitions.map (·.2) = c2.termDefinitions.map (·.2) ∧
      inverseContextCreation c1 ≠ inverseContextCreation c2 := by
  refine ⟨{ termDefinitions := [("a", some tdP)] }, { termDefinitions := [("b", some tdP)] },
    rfl, ?_⟩
  intro h
  have : (inverseContextCreation { termDefinitions := [("a", some tdP)] } ==
      inverseContextCreation { termDefinitions := [("b", some tdP)] }) = false := by
    decide +kernel
  have h2 := h ▸ this
  simp at h2

/-! ## ODRL-SEMANTICS-O16: `{ "@id": "1000", "@type": "xsd:integer" }` -/

/-- The value of the test-suite requests B11 and B12 as written there
(`"value": { "@id": "1000", "@type": "xsd:integer" }`), in expanded form: a node object with
`@id` and `@type` (the relative IRI `1000` taken as `http://example.com/1000`, the base of the
examples). -/
def odrlValueAsWritten : JValue := arr [obj [("@id", str "http://ex/s"),
  ("http://ex/value", arr [obj [("@id", str "http://example.com/1000"),
    ("@type", arr [str xsdInteger])]])]]

/-- What the requests mean: a typed value object `{ "@value": "1000", "@type": "xsd:integer" }`. -/
def odrlValueIntended : JValue := arr [obj [("@id", str "http://ex/s"),
  ("http://ex/value", arr [obj [("@value", str "1000"), ("@type", str xsdInteger)]])]]

/-- ODRL-SEMANTICS-O16 (Evaluation Request; test suite B11/B12): under JSON-LD to RDF
conversion the value as written is an IRI node (typed `xsd:integer` as a class) and no literal,
while the intended typed value object is the literal `"1000"^^xsd:integer`.  The first dataset
is hand-expanded (the module has no expansion wired in): the stated input is expanded form. -/
theorem odrl_semantics_o16_id_with_type_is_not_literal :
    toRdfApi P alreadyExpanded odrlValueAsWritten {} =
      .ok { defaultGraph := [tr "http://ex/s" "http://ex/value" (.node "http://example.com/1000"),
                              tr "http://example.com/1000" rdfType (.node xsdInteger)] } ∧
    toRdfApi P alreadyExpanded odrlValueIntended {} =
      .ok { defaultGraph := [tr "http://ex/s" "http://ex/value" (lit "1000" xsdInteger)] } := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end LeanSemanticWeb.Specs.JsonLdRdf.DefectProofs
