import LeanSemanticWeb.Specs.ShaclFull.Completion
/-!
  Defect statements for the SHACL module (batch d3; XQS-14, listed under SparqlAlgebra in the
  batch file but about SHACL 2.1.5).
-/
namespace LeanSemanticWeb.Specs.ShaclFull.DefectProofs
open LeanSemanticWeb.Specs.ShaclFull LeanSemanticWeb.Specs.ShaclFull.Examples

/-- Helper of mine: the second reading of 2.1.5, in which plain (language-less) literals all
    count as having the same, empty, language tag, so two plain-string messages clash. -/
def messageClashesPlainSame (P : Params) (SG : Graph) : List Term :=
  (shapesOf P.sparqlOn SG).filter (fun s =>
    let tags := (values SG s (sh "message")).filterMap (fun v => match v with
      | .lit l => some l.lang
      | _ => none)
    decide ((dedup tags).length < tags.length))

/-- XQS-14, SHACL 2.1.5: "A shape should not have more than one value for sh:message with the
    same language tag". For a shape with two different plain-string messages, the module's
    reading (only non-empty tags count) reports no clash, the reading that gives plain strings
    the same empty tag (my helper `messageClashesPlainSame`) reports the shape; both agree on
    the document's 2.1.4 example (no clash) and on two messages with the tag `en`. -/
theorem xqs_14_plain_messages_same_tag :
    let SG := sevShapes ++ [tr (b "b2") (sh "message") (strLit "Too long"),
                            tr (b "b2") (sh "message") (strLit "Far too long")]
    messageLangClashes P0 SG = [] ∧ messageClashesPlainSame P0 SG = [b "b2"] ∧
    messageClashesPlainSame P0 sevShapes = [] ∧
    messageClashesPlainSame P0 (sevShapes ++ [tr (b "b2") (sh "message") (langLit "Far too long" "en")]) = [b "b2"] := by
  decide +kernel

end LeanSemanticWeb.Specs.ShaclFull.DefectProofs
