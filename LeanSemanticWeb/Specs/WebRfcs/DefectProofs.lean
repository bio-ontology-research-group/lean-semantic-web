import LeanSemanticWeb.Specs.WebRfcs.UriTemplateExamples
import LeanSemanticWeb.Specs.WebRfcs.LinkingExamples
/-!
  LeanSemanticWeb.Specs.WebRfcs.DefectProofs

  Statements of audit defects WEB-RFCS-O4, O5, O6, O13 (X1 is a citation error that nothing
  transcribed depends on).  O4, O5 and O6 are already stated by existing theorems of
  `UriTemplateExamples` (`appendixA_differs_empty_member`, `appendixA_differs_name_encoding`,
  `appendixA_lenient_empty_varspec`) and are not restated.
-/

namespace LeanSemanticWeb.Specs.WebRfcs.DefectProofs

open LeanSemanticWeb.Specs.WebRfcs LeanSemanticWeb.Specs.WebRfcs.Linking

/-! ## WEB-RFCS-O13: RFC 8288 B.2 steps 9 - 10 on an absent `rel` -/

/-- RFC 8288 B.2 steps 9 - 17 with the splitting of `relations_string` left as a parameter:
`keepEmpty = false` is the module's reading (`Linking.b2`, empty pieces dropped);
`keepEmpty = true` is the literal reading (split of the empty string yields one empty
relation type).  Copy of `Linking.b2`; only the line computing `relTypes` differs. -/
def b2Split (keepEmpty : Bool) (d : Delegates) (supportsStar : List Char → Bool)
    (step18 : Bool) (base : List Char) (ctxUrl : Option (List Char)) :
    Nat → List Char → List BLink
  | 0, _ => []
  | f + 1, fv =>
    match skipOWS fv with
    | '<' :: r =>
      match splitGt r with
      | (_, none) => []
      | (targetString, some r1) =>
        let (params, r2) := b3 d r1.length r1
        let targetUri := d.resolve base targetString
        let relations := ((params.find? fun p => p.1 == "rel".toList).map (·.2)).getD []
        let relTypes :=
          if keepEmpty then relations.splitOn ' '
          else (relations.splitOn ' ').filter (fun x => !x.isEmpty)
        let contextString : Option (List Char) :=
          match params.find? fun p => p.1 == "anchor".toList with
          | some p => some p.2
          | none => ctxUrl
        let contextUri := contextString.map (d.resolve base)
        let ta := b2Star supportsStar (b2Attrs [] params)
        let links := relTypes.map fun t =>
          { target := targetUri, relType := lowerL t, context := contextUri, attrs := ta : BLink }
        let r3 := if step18 then (match r2 with | ',' :: x => x | x => x) else r2
        links ++ b2Split keepEmpty d supportsStar step18 base ctxUrl f r3
    | _ => []

/-- WEB-RFCS-O13, RFC 8288 B.2 steps 9 - 10 and 17: for a link value without a `rel`
parameter, `Linking.b2` (empty pieces dropped) gives no link, while the literal reading of
"Split relations_string on RWS" (the empty string splits to one empty string) gives one link
with an empty relation type; both are consistent with the transcribed steps.  Uses the helper
`b2Split` defined in this file. -/
theorem web_rfcs_o13_empty_rel :
    b2Split false refDelegates (fun _ => true) false "http://example.com/".toList none 10
      "<http://a.example/>; title=\"t\"".toList = [] ∧
    (b2Split true refDelegates (fun _ => true) false "http://example.com/".toList none 10
      "<http://a.example/>; title=\"t\"".toList).map BLink.relType = [[]] := by
  decide +kernel

/-- WEB-RFCS-O13: the module's `b2` is the `keepEmpty = false` reading of `b2Split`, as seen on
the same input. -/
theorem web_rfcs_o13_module_reading :
    b2 refDelegates (fun _ => true) false "http://example.com/".toList none 10
      "<http://a.example/>; title=\"t\"".toList = [] := by
  decide +kernel

end LeanSemanticWeb.Specs.WebRfcs.DefectProofs
