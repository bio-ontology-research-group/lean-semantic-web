import LeanSemanticWeb.Specs.SparqlProtocol.CompletionExamples
/-!
  LeanSemanticWeb.Specs.SparqlProtocol.DefectProofs

  Statement of audit defect NSPP-20.  NSPP-34 is already stated by the existing theorems
  `comment_endpoint` (and its siblings) of `SparqlServiceDescription.Core`, and NSPP-12 and
  NSPP-21 have no transcribed content to state them over.
-/

namespace LeanSemanticWeb.Specs.SparqlProtocol.DefectProofs

open LeanSemanticWeb.Specs.SparqlProtocol

/-- RFC 2616 5.1.1, the methods the RFC defines (`OPTIONS | GET | HEAD | POST | PUT | DELETE |
TRACE | CONNECT`).  Helper written for this file (the module only transcribed the status
codes of RFC 2616, in `Http.lean`). -/
def rfc2616Methods : List String :=
  ["OPTIONS", "GET", "HEAD", "POST", "PUT", "DELETE", "TRACE", "CONNECT"]

/-- The request line name of the methods the Graph Store protocol uses (helper). -/
def methodName : Method → String
  | .get => "GET" | .post => "POST" | .put => "PUT" | .delete => "DELETE"
  | .head => "HEAD" | .patch => "PATCH" | .options => "OPTIONS" | .other n => n

/-- NSPP-20, Graph Store 5.7: the module's transcription of 5.7 answers a PATCH that touches
another graph with status 422 and accepts 422 for PATCH only (`gsStatusOk`), yet 422 is not a
status code of RFC 2616 (`Status.definedInRfc2616`) and PATCH is not one of its methods, the
only HTTP reference of the document.  Uses my helper list `rfc2616Methods`. -/
theorem nspp_20_422_and_patch_outside_rfc2616 :
    (gsHandle cfgS stG (patchReq gsUpdOther)).1.status = 422 ∧
    gsStatusOk .patch 422 = true ∧ gsStatusOk .put 422 = false ∧
    Status.definedInRfc2616 422 = false ∧
    rfc2616Methods.contains (methodName .patch) = false := by
  decide +kernel

end LeanSemanticWeb.Specs.SparqlProtocol.DefectProofs
