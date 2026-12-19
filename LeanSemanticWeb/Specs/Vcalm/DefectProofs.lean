import LeanSemanticWeb.Specs.Vcalm.Findings
/-!
  LeanSemanticWeb.Specs.Vcalm.DefectProofs

  Lean statements of audit defects in VCALM 1.0 over the existing translation.
-/

namespace LeanSemanticWeb.Specs.Vcalm.DefectProofs

open LeanSemanticWeb.Specs.Vcalm LeanSemanticWeb.Specs.Vcalm.Examples

/-- VCALM-O6, 3.1 vs 3.6.5: `GET /workflows/{localWorkflowId}/exchanges/{localExchangeId}/request`
is defined as an endpoint (3.6.5), but no row of the 3.1 tables lists it. -/
theorem vcalm_o6_request_endpoint_defined_but_unlisted :
    definedEndpoints.any (fun d =>
      d.1 == (.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/request")) = true ∧
    componentOverview.all (fun r =>
      (r.method, r.path) != (.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/request")) = true := by
  decide +kernel

/-- The `recognizedIn` alternative of an `acceptedIssuers` item as the linked `qbe.json` states
it: an object whose only member is `recognizedIn`, an object with exactly the required members
`id` (a string) and `type`, where `type` is the constant `VerifiableRecognitionCredential`. -/
def qbeJsonRecognizedBranch (j : Json) : Bool :=
  j.isObj && j.keys == ["recognizedIn"] &&
  (match j.get? "recognizedIn" with
   | some ri => ri.isObj && ri.keys.all (fun k => k == "id" || k == "type") &&
       (ri.str? "id").isSome && ri.str? "type" == some "VerifiableRecognitionCredential"
   | none => false)

/-- VCALM-O12, 3.4.2 vs `qbe.json`: the item that 3.4.2 gives as a valid `recognizedIn` value
(`type` `RecognizedEntityCredential`) is accepted by the prose rule and rejected by the schema
file; the example that the schema file prints (`type` `VerifiableRecognitionCredential`) is
accepted by the schema file and rejected by the prose rule. -/
theorem vcalm_o12_recognizedIn_type_prose_vs_schema :
    let prose : Json := .obj [("recognizedIn", .obj [("id", .str "https://url.example/list.vc"),
        ("type", .str "RecognizedEntityCredential")])]
    let schemaEx : Json := .obj [("recognizedIn", .obj [("id", .str "https://url.example/list.vc"),
        ("type", .str "VerifiableRecognitionCredential")])]
    acceptedIssuerItemOk exUrl prose = true ∧ qbeJsonRecognizedBranch prose = false ∧
    acceptedIssuerItemOk exUrl schemaEx = false ∧ qbeJsonRecognizedBranch schemaEx = true := by
  decide +kernel

/-- The issue request schema of 3.6.1 exactly as the table prints it: `credentialTemplateId
[string]` or `credentialTemplateIndex [string]`. -/
def issueRequestAsPrinted : Schema :=
  .oneOf [ .obj [("credentialTemplateId", .str), ("result", .str)] ["credentialTemplateId"]
         , .obj [("credentialTemplateIndex", .str), ("result", .str)] ["credentialTemplateIndex"] ]

/-- VCALM-O19, 3.6.1 vs Example 31: the issue request of Example 31 (`credentialTemplateIndex`
the integer 0) is rejected by the schema as printed in the table and accepted by the schema of
the translation, which allows a string or an integer. -/
theorem vcalm_o19_template_index_integer_vs_table :
    let req : Json := .obj [("credentialTemplateIndex", .num 0),
                            ("result", .str "issuedExampleNameCredentialResult")]
    issueRequestAsPrinted.ok req = false ∧ issueRequestS.ok req = true := by
  decide +kernel

/-- VCALM-X1, 3.6.1 tables vs 3.4.1: the tables print a query's `type` as `type [array]`; the
valid VPRs of Examples 18 and 19 (query `type` the string `QueryByExample`) satisfy the prose
rule for a VPR but not the schema printed in the tables for the VPR. -/
theorem vcalm_x1_query_type_array_vs_string :
    let v18 := (ex18.get? "verifiablePresentationRequest").getD Json.empty
    let v19 := (ex19.get? "verifiablePresentationRequest").getD Json.empty
    vprOk v18 = true ∧ vprOk v19 = true ∧ vprApiS.ok v18 = false ∧ vprApiS.ok v19 = false := by
  decide +kernel

end LeanSemanticWeb.Specs.Vcalm.DefectProofs
