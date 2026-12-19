import LeanSemanticWeb.Specs.ActivityStreams

/-!
# Activity Streams 2.0: defect statements (batch d8)

Entries O1, O5, O8 and O12 of the audit are already stated by theorems of the module (recorded in
the batch output as "existing"); this file adds O7 and O9.
-/

namespace LeanSemanticWeb.Specs.ActivityStreams.DefectProofs

open LeanSemanticWeb.Specs.ActivityStreams

/-- ACTIVITY-STREAMS-O7, Vocab 4 `formerType` and Example 60: the vocabulary gives `formerType` the
range `Object` and the normative context coerces its values to `@id`; a value coerced to `@id` is
expanded as a document-relative IRI (JSON-LD 6.3), so Example 60's `"formerType": "Image"` is the
relative reference `Image`, with no scheme, whereas the same string as a `type` value expands to the
vocabulary IRI `https://www.w3.org/ns/activitystreams#Image` that was meant. Uses the module's
`termInfo`, `ctxCoerce`, `expandIri`, `normative` (the context) and `hasScheme`. -/
theorem as_o7_formerType_example60 :
    (termInfo .formerType).range = [.cls Cls.Object] ∧
    ctxCoerce .formerType = some "@id" ∧
    expandIri normative false "Image" = "Image" ∧
    hasScheme "Image" = false ∧
    expandIri normative true "Image" = "https://www.w3.org/ns/activitystreams#Image" := by
  decide +kernel

/-- ACTIVITY-STREAMS-O9, Core 4.7 and the test suite: `fail/namemap-as-name.json` (suite verdict:
known bad) and `simple0011.json` (suite verdict: accepted) both give `name` a JSON object whose keys
are language tags; the translation of Core 4.7 reports the same single violation for both (`nlForm`),
so the suite's two verdicts on documents of this shape contradict each other. Uses `TestDoc`,
`testMust`, `suitePass` of the module. -/
theorem as_o9_suite_inconsistent_on_name_object :
    t_namemap_as_name.suitePass = false ∧ t_simple0011.suitePass = true ∧
    t_simple0012.suitePass = true ∧
    testMust t_namemap_as_name = testMust t_simple0011 ∧
    testMust t_namemap_as_name = testMust t_simple0012 ∧
    testMust t_namemap_as_name = [.nlForm] := by
  decide +kernel

end LeanSemanticWeb.Specs.ActivityStreams.DefectProofs
