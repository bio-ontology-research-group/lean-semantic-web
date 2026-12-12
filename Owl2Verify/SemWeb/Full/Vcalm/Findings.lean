import Owl2Verify.SemWeb.Full.Vcalm.Examples
/-!
# VCALM v1.0: consistency checks between the conformance clauses and the endpoint tables

Facts about the text itself, proved on the data of `Vcalm.Architecture` (they back the
Observations of the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.Vcalm.Findings

open Owl2Verify.SemWeb.Full.Vcalm

/-- 1.3 requires a conforming holder service to provide 3.6.4 and 3.6.6, but 3.1 lists neither
endpoint among those of the holder service; both are workflow service endpoints. -/
theorem holder_conformance_vs_table :
    (requiredEndpoints .holderService).all (fun e => !(exposedBy .holderService).contains e) = true ∧
    (requiredEndpoints .holderService).all (fun e => (exposedBy .workflowService).contains e) = true := by
  decide +kernel

/-- So an implementation of exactly the holder service endpoints of 3.1 does not conform to the
holder service class of 1.3. -/
theorem holder_table_not_conforming : ¬ Conforms .holderService (exposedBy .holderService) := by
  decide +kernel

/-- 1.3: "A conforming status service implementation MUST provide the interface described in
Section E.3 Update Status", while appendix E says "The status list operations described in this
specification (create list, get list, and set status) are non-normative". -/
theorem status_conformance_nonnormative :
    (requiredEndpoints .statusService).all (fun e =>
      (definedEndpoints.filter (fun d => d.1 == e)).all (fun d => nonNormativeSections.contains d.2)) = true := by
  decide +kernel

/-- 3.6.5 defines `GET .../exchanges/{localExchangeId}/request`, which no table of 3.1 lists. -/
theorem request_endpoint_unlisted :
    (componentOverview.all (fun r =>
      (r.method, r.path) != (.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/request"))) = true := by
  decide +kernel

/-- Read literally, "all interfaces Section 3.6" includes the 3.6.8 callback endpoint, which 3.1
places on the coordinators (called by the workflow service), and the 3.6.5 endpoint. -/
theorem workflow_conformance_includes_callbacks :
    (requiredEndpoints .workflowService).contains (.post, "/callbacks/{localCallbackId}") = true ∧
    (exposedBy .workflowService).contains (.post, "/callbacks/{localCallbackId}") = false := by
  decide +kernel

/-- The 3.1 row `POST /{inviteId}/invite-request/response` (cited as 3.7.4) has no endpoint
definition in the document; every other row has one. -/
theorem invite_row_undefined :
    (componentOverview.filter (fun r => !(definedEndpoints.map (·.1)).contains (r.method, r.path))).map
      (·.path) = ["/{inviteId}/invite-request/response"] := by
  decide +kernel

/-- The conformance classes that the 3.1 tables do satisfy. -/
theorem table_conformance :
    Conforms .issuerService (exposedBy .issuerService) ∧
    Conforms .verifierService (exposedBy .verifierService) ∧
    Conforms .statusService (exposedBy .statusService) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Vcalm.Findings
