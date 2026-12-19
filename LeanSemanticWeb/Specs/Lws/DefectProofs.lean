import LeanSemanticWeb.Specs.Lws.Notify

/-!
  LeanSemanticWeb.Specs.Lws.DefectProofs

  Statements of audited defects of the Linked Web Storage text over the existing transcription.
-/

namespace LeanSemanticWeb.Specs.Lws.DefectProofs

open LeanSemanticWeb.Specs.Lws

/-- The reading of the AS2 `id` requirement the defect is about: the `id` of an Activity Streams
2.0 object is an IRI (here: a URI per `U.isUri`). Own helper; the premise that AS2 requires an
IRI is not in the saved LWS text, it is the content of the defect report. -/
def activityIdIsIri (U : UriSyntax) (a : Json) : Bool :=
  match a.get? "id" with | some (.str u) => U.isUri u | _ => false

/-- The activities of a notification envelope (single object or array). -/
def activitiesOf (n : Json) : List Json :=
  match n.get? "activity" with
  | some (.arr xs) => xs
  | some a => [a]
  | none => []

/-- LWS-O14, 9.2.2 and Examples 5-6: the transcribed property list ("id — REQUIRED. A string
uniquely identifying the activity") accepts Examples 5 and 6 (existing `example5_valid`,
`example6_valid`), but their activity ids are bare UUIDs, which are not IRIs; so the examples
fail the other requirement of 9.2.2, conformance to the AS2 data model, under the reading that
AS2 `id` is an IRI. Depends on my helper `activityIdIsIri`. -/
theorem lws_o14_activity_id_not_iri :
    validNotification toyUri (fun _ => true) example5 = true ∧
    validNotification toyUri (fun _ => true) example6 = true ∧
    (activitiesOf example5).all (activityIdIsIri toyUri) = false ∧
    (activitiesOf example6).any (activityIdIsIri toyUri) = false := by
  decide +kernel

end LeanSemanticWeb.Specs.Lws.DefectProofs
