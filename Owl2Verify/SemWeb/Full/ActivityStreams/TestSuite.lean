import Owl2Verify.SemWeb.Full.ActivityStreams.TestData
import Owl2Verify.SemWeb.Full.ActivityStreams.ExCheck1
/-!
# The test suite against the translation

A document is accepted by the translation when it violates no MUST-level clause (`checkSerialized`
with the raw bytes when they are kept). The suite's verdicts are those of the repository (`fail/`
holds "documents that are known bad").

Result: the translation agrees with the suite on 39 of the 45 documents. It accepts four documents
of `fail/` whose fault is a SHOULD in the text (an OrderedCollection with `items`, a Collection
with `orderedItems`, a relative `url`, a context other than the normative one), and it rejects
`simple0011` and `simple0012`, whose `name` is a JSON object, which Core 4.7 assigns to `nameMap`
(the suite itself rejects the same shape in `fail/namemap-as-name.json`). See the coverage file,
Observations.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- MUST-level clauses of a test document. -/
def testMust (t : TestDoc) : List Code :=
  ofSev .must (match t.bytes with
    | some bs => checkSerialized Config.std bs t.doc
    | none => checkDoc Config.std t.doc)

/-- Accepted by the translation. -/
def accepted (t : TestDoc) : Bool := (testMust t).isEmpty

/-- 45 documents: 20 known bad and 25 accepted ones. -/
theorem test_counts : testDocs.length = 45 := by decide +kernel

/-- Failing documents whose fault is MUST-level: the clause named by the file. -/
theorem t_array_at_top_must : testMust t_array_at_top = [.rootNotObject] := by decide +kernel
theorem t_bad_character_set_must : testMust t_bad_character_set = [.notUtf8] := by decide +kernel
theorem t_collection_with_non_page_first_must : testMust t_collection_with_non_page_first = [.rangeViolation] := by decide +kernel
theorem t_content_map_with_invalid_language_tag_must : testMust t_content_map_with_invalid_language_tag = [.nlMapKey] := by decide +kernel
theorem t_name_as_namemap_must : testMust t_name_as_namemap = [.nlForm] := by decide +kernel
theorem t_namemap_as_name_must : testMust t_namemap_as_name = [.nlForm] := by decide +kernel
theorem t_number_as_actor_must : testMust t_number_as_actor = [.rangeViolation] := by decide +kernel
theorem t_number_as_content_must : testMust t_number_as_content = [.nlForm] := by decide +kernel
theorem t_number_as_context_must : testMust t_number_as_context = [.contextBadValue] := by decide +kernel
theorem t_number_as_id_must : testMust t_number_as_id = [.idNotString] := by decide +kernel
theorem t_number_as_name_must : testMust t_number_as_name = [.nlForm] := by decide +kernel
theorem t_number_as_object_must : testMust t_number_as_object = [.rangeViolation] := by decide +kernel
theorem t_number_as_type_must : testMust t_number_as_type = [.typeNotString] := by decide +kernel
theorem t_number_at_top_must : testMust t_number_at_top = [.rootNotObject] := by decide +kernel
theorem t_string_at_top_must : testMust t_string_at_top = [.rootNotObject] := by decide +kernel
theorem t_ordered_collection_with_non_page_first_must : testMust t_ordered_collection_with_non_page_first = [.rangeViolation] := by decide +kernel

/-- Failing documents whose fault is SHOULD-level in the text: accepted, with the SHOULD reported. -/
theorem t_ordered_collection_with_items_should : (accepted t_ordered_collection_with_items && (shouldOf t_ordered_collection_with_items.doc).contains .itemsForm) = true := by decide +kernel
theorem t_unordered_collection_with_ordered_items_should : (accepted t_unordered_collection_with_ordered_items && (shouldOf t_unordered_collection_with_ordered_items.doc).contains .itemsForm) = true := by decide +kernel
theorem t_relative_uri_for_url_should : (accepted t_relative_uri_for_url && (shouldOf t_relative_uri_for_url.doc).contains .relativeIri) = true := by decide +kernel
theorem t_other_context_should : (accepted t_other_context && (shouldOf t_other_context.doc).contains .contextNoNormative) = true := by decide +kernel

/-- Accepted documents of the suite: accepted by the translation, except `simple0011` and
`simple0012`, which put a language map under `name` (Core 4.7: that is the `nameMap` form). -/
theorem t_simple0001_accepted : accepted t_simple0001 = true := by decide +kernel
theorem t_simple0002_accepted : accepted t_simple0002 = true := by decide +kernel
theorem t_simple0003_accepted : accepted t_simple0003 = true := by decide +kernel
theorem t_simple0004_accepted : accepted t_simple0004 = true := by decide +kernel
theorem t_simple0005_accepted : accepted t_simple0005 = true := by decide +kernel
theorem t_simple0006_accepted : accepted t_simple0006 = true := by decide +kernel
theorem t_simple0007_accepted : accepted t_simple0007 = true := by decide +kernel
theorem t_simple0008_accepted : accepted t_simple0008 = true := by decide +kernel
theorem t_simple0009_accepted : accepted t_simple0009 = true := by decide +kernel
theorem t_simple0010_accepted : accepted t_simple0010 = true := by decide +kernel
theorem t_simple0011_rejected : testMust t_simple0011 = [.nlForm] := by decide +kernel
theorem t_simple0012_rejected : testMust t_simple0012 = [.nlForm] := by decide +kernel
theorem t_simple0013_accepted : accepted t_simple0013 = true := by decide +kernel
theorem t_simple0014_accepted : accepted t_simple0014 = true := by decide +kernel
theorem t_simple0015_accepted : accepted t_simple0015 = true := by decide +kernel
theorem t_simple0016_accepted : accepted t_simple0016 = true := by decide +kernel
theorem t_simple0017_accepted : accepted t_simple0017 = true := by decide +kernel
theorem t_simple0018_accepted : accepted t_simple0018 = true := by decide +kernel
theorem t_simple0019_accepted : accepted t_simple0019 = true := by decide +kernel
theorem t_simple0020_accepted : accepted t_simple0020 = true := by decide +kernel
theorem t_simple0021_accepted : accepted t_simple0021 = true := by decide +kernel
theorem t_simple0022_accepted : accepted t_simple0022 = true := by decide +kernel
theorem t_simple0023_accepted : accepted t_simple0023 = true := by decide +kernel
theorem t_simple0024_accepted : accepted t_simple0024 = true := by decide +kernel
theorem t_simple0025_accepted : accepted t_simple0025 = true := by decide +kernel

/-- Every document of the sample is covered by one theorem above: 16 + 4 + 25 = 45. -/
theorem coverage_of_suite : 16 + 4 + 25 = testDocs.length := by decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
