import LeanSemanticWeb.Specs.JsonLdFraming.Examples

/-!
# JSON-LD 1.1 Framing: defect statements (batch d7)

NJLDF-2, 17, 18, 19 (NJLDF-22 is an empty numbered step and has no transcribed content; NJLDF-33
and 34 are about the Syntax §9 grammar and are in `JsonLdExpand/DefectProofs.lean`).
Readings that the module does not contain are HELPER definitions and are marked so.
-/

namespace LeanSemanticWeb.Specs.JsonLdFraming.DefectProofs

open LeanSemanticWeb.Specs.JsonLdFraming LeanSemanticWeb.Specs.JsonLdFraming.Examples

/-- NJLDF-2 (Framing §2.2 Example 25): the output derivable from Examples 23 and 24 passes the
module's framing check, the output as printed in Example 25 (it contains "A great book.", which only the frame of Example 21 supplies) does not; restates the module's own `example25_derived` and
`example25_printed_differs` as one statement. -/
theorem njldf_2_example25 :
    checkFrame opts false ex24 ex23 ex25derived = true ∧
    checkFrame opts false ex24 ex23 ex25printed = false :=
  ⟨example25_derived, example25_printed_differs⟩

/-- HELPER (literal numbering of §4.1.2 7.4-7.6): steps 7.4-7.6 sit inside the loop "For each
property and objects in node", so "add output to parent" (7.6) runs once per property of the
node. `n` is the number of iterations. -/
def addToParentPerProperty (parent : JValue) (ap : Option String) (out : JValue) (n : Nat) :
    JValue :=
  (List.range n).foldl (fun p _ => addToParent p ap out) parent

/-- A node with two properties besides its `@id`. -/
def twoPropNode : JObj :=
  [("@id", .str "http://ex/a"), ("http://ex/p", .arr [.str "x"]), ("http://ex/q", .arr [.str "y"])]

/-- The framed output of that node. -/
def outNode : JValue := .obj twoPropNode

/-- NJLDF-17 (Framing §4.1.2 7.4-7.6): with the numbering read literally (HELPER
`addToParentPerProperty`, one execution of "add output to parent" per property of the node) the
parent receives the output three times for a node with three entries, whereas the algorithm as
transcribed (and as every processor behaves) adds it once. -/
theorem njldf_17_add_to_parent_once :
    addToParentPerProperty (.arr []) none outNode twoPropNode.length ==
      .arr [outNode, outNode, outNode] ∧
    addToParent (.arr []) none outNode == .arr [outNode] := by
  decide

/-- HELPER (literal reading of §4.1.2 7.4 as written): "For each non-keyword property" only. -/
def defaultEligibleLiteral (_frame : JObj) (property : String) : Bool := !isKeyword property

/-- A frame with a default type, as in Example 23: `"@type": [{"@default": Book}]`. -/
def typeDefaultFrame : JObj := [("@type", .arr [.obj [("@default", .str tBook)]])]

/-- NJLDF-18 (Framing §4.1.2 7.4): "(other than `@type)" excepts something that "non-keyword"
already excludes (`@type` is a keyword), and the literal reading (HELPER
`defaultEligibleLiteral`) never gives `@type` a default, although §2.2 and Example 23 supply a
default type; the module's `defaultEligible` accepts `@type` with a default object. -/
theorem njldf_18_type_default :
    isKeyword "@type" = true ∧
    defaultEligibleLiteral typeDefaultFrame "@type" = false ∧
    defaultEligible typeDefaultFrame "@type" = true := by
  decide

/-- HELPER (literal reading of §4.1.2 7.4.4): the default is "the value of @default in frame",
the *enclosing* frame, not in the property frame. Same as `addDefault` otherwise (omitDefault
handling dropped). -/
def addDefaultLiteral (frame : JObj) (output : JObj) (pe : String × JValue) : JObj :=
  match pe.2 with
  | .arr (.obj _ :: _) | .obj _ =>
    JObj.set output pe.1
      (.arr [.obj [("@preserve", (JObj.get? frame "@default").getD (.str "@null"))]])
  | _ => output

/-- A frame for a book with a default description, as in Example 21: the `@default` is inside the
property frame of `http://ex/p`. -/
def bookFrame : JObj :=
  [("@type", .arr [.str tBook]),
   ("http://ex/p", .arr [.obj [("@default", .str "A great book.")]])]

/-- NJLDF-19 (Framing §4.1.2 7.4.4): on the Example 21 shape (default in the property frame)
the module's `addDefault` (property frame) yields the default "A great book.", while the literal
reading "@default in frame" (HELPER `addDefaultLiteral`, the enclosing frame) yields `@null`;
the examples need the former. -/
theorem njldf_19_default_in_property_frame :
    (match addDefault checkState bookFrame [("@id", .str "http://ex/a")]
        ("http://ex/p", .arr [.obj [("@default", .str "A great book.")]]) with
      | .ok o => JValue.obj o == .obj [("@id", .str "http://ex/a"),
          ("http://ex/p", .arr [.obj [("@preserve", .str "A great book.")]])]
      | .error _ => false) = true ∧
    JValue.obj (addDefaultLiteral bookFrame [("@id", .str "http://ex/a")]
        ("http://ex/p", .arr [.obj [("@default", .str "A great book.")]])) ==
      .obj [("@id", .str "http://ex/a"),
          ("http://ex/p", .arr [.obj [("@preserve", .str "@null")]])] := by
  decide

end LeanSemanticWeb.Specs.JsonLdFraming.DefectProofs
