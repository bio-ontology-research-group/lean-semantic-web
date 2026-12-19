import LeanSemanticWeb.Specs.Shacl12.Facts

/-!
# SHACL 1.2: defect statements (batch d10)

SHACL12-O2, O7, O8, O11 and O12. `Facts.lean` has anonymous `example`s for O2 and O11 (no
theorem names); they are restated here as named theorems.
-/

namespace LeanSemanticWeb.Specs.Shacl12.DefectProofs
open LeanSemanticWeb.Specs.Shacl12 LeanSemanticWeb.Specs.Shacl12.Facts

/-- A shape that is used only as the value of `sh:targetWhere`, has no constraints. -/
def whereOnly : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetWhere") (b "w")]

/-- SHACL12-O2, Core 3.1 and 3.1.3.6: the definition of "shape" does not list the values of
`sh:targetWhere` among the nodes that are shapes, while 3.1.3.6 requires those values to be
well-formed shapes. In `whereOnly` the node `_:w` is the value of `sh:targetWhere` of the shape
`ex:S` and has no triple of its own, and it is not a shape by the transcribed definition (the
module has the same fact as an anonymous `example` in `Facts.lean`). -/
theorem shacl12_o2_where_shape_not_a_shape :
    isShape whereOnly (paramsInUse {} whereOnly) (b "w") = false := by
  decide +kernel

/-- The data graph of O7: `ex:x ex:p (1)`. -/
def listDG : Graph :=
  [tr (ex "x") (ex "p") (b "l0"), tr (b "l0") (rdf "first") (intLit 1), tr (b "l0") (rdf "rest") (rdf "nil")]

/-- The shapes graph of O7: the property shape `ex:P` for `ex:p` has the member shape / node
shape `ex:M`, whose property shape `ex:Q` has an ill-formed path (`_:bad`), so the conformance
check of any member against `ex:M` produces a failure. `comp` is `memberShape` or `node`. -/
def failingMemberSG (comp : String) : Graph :=
  [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetNode") (ex "x"),
   tr (ex "S") (sh "property") (ex "P"), a (ex "P") (sh "PropertyShape"), tr (ex "P") (sh "path") (ex "p"),
   tr (ex "P") (sh comp) (ex "M"), a (ex "M") (sh "NodeShape"), tr (ex "M") (sh "property") (ex "Q"),
   a (ex "Q") (sh "PropertyShape"), tr (ex "Q") (sh "path") (b "bad")]

/-- SHACL12-O7, Core 6.10.5.1: with a member shape whose conformance check produces a failure,
`sh:memberShape` (which does not say what a failure does) is read by the module as
non-conformance and gives one validation result, while `sh:node` on the same shape (which says a
failure must be produced) makes the whole validation a failure. -/
theorem shacl12_o7_member_shape_failure :
    okIs ((validateGraph {} (failingMemberSG "memberShape") listDG).map (·.2.length)) 1 = true ∧
    isFail (validateGraph {} (failingMemberSG "node") listDG) = true := by
  decide +kernel

/-- O8: `ex:x ex:p v` with the shape `ex:S` / `ex:P` and the constraint triple `c`. -/
def valueDG (v : Term) : Graph := [tr (ex "x") (ex "p") v]
def lenSG (c : Triple) : Graph :=
  [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetNode") (ex "x"),
   tr (ex "S") (sh "property") (ex "P"), a (ex "P") (sh "PropertyShape"), tr (ex "P") (sh "path") (ex "p"), c]

/-- The triple term of O8. -/
def tripleVal : Term := .triple (ex "a") (ex "q") (ex "c")

/-- SHACL12-O8, Core 6.10.4: the string-based components speak of the lexical form or of the
"string representation (as defined by the SPARQL str function)", which a triple term does not
have. For the value node `<<( ex:a ex:q ex:c )>>` the module gives no result for `sh:minLength
1000` and none for `sh:maxLength 0`, but one result for `sh:pattern "x"`; a blank node, for which
the 1.0 wording said "violation", gets a result for `sh:minLength 1000` and for `sh:pattern`. The
text fixes none of the triple-term outcomes. -/
theorem shacl12_o8_triple_term_string_components :
    okIs ((validateGraph {} (lenSG (tr (ex "P") (sh "minLength") (intLit 1000))) (valueDG tripleVal)).map (·.2.length)) 0 = true ∧
    okIs ((validateGraph {} (lenSG (tr (ex "P") (sh "maxLength") (intLit 0))) (valueDG tripleVal)).map (·.2.length)) 0 = true ∧
    okIs ((validateGraph {} (lenSG (tr (ex "P") (sh "pattern") (strLit "x"))) (valueDG tripleVal)).map (·.2.length)) 1 = true ∧
    okIs ((validateGraph {} (lenSG (tr (ex "P") (sh "minLength") (intLit 1000))) (valueDG (b "bn"))).map (·.2.length)) 1 = true ∧
    okIs ((validateGraph {} (lenSG (tr (ex "P") (sh "pattern") (strLit "x"))) (valueDG (b "bn"))).map (·.2.length)) 1 = true := by
  decide +kernel

/-- `ex:S a sh:NodeShape; sh:targetNode ex:x; sh:in ()` (O11) in the same form as `Facts`. -/
def inNilSG : Graph := [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetNode") (rdf "nil"),
  tr (ex "S") (sh "in") (rdf "nil")]

/-- SHACL12-O11, Node Expressions 8 and Core 6.10.9.3: for the empty list `sh:in ()` (= `sh:in
rdf:nil`) the statically evaluated Core component allows no value, so the value node `rdf:nil`
gives one validation result; in Dynamic SHACL the same triple is the IRI expression `rdf:nil`
whose output is `( rdf:nil )`, so the value node `rdf:nil` is allowed (no result). (The module
has the same facts as anonymous `example`s in `Facts.lean`.) -/
theorem shacl12_o11_empty_in_list :
    okIs ((validateGraph {} inNilSG []).map (·.2.length)) 1 = true ∧
    okIs ((validateGraph { lib := true, dynamic := true } inNilSG []).map (·.2.length)) 0 = true := by
  decide +kernel

/-- HELPER (O12): the second reading of "focus nodes ... of the linked and non-deactivated
shapes": deactivation of a linked shape is evaluated per target node (as in 3.1.6 for
validation), i.e. only the target nodes for which the shape is not deactivated count. -/
def ruleFocusNodesPerNode (P : Params) (SG : Graph) (o : Ops) (evalG : Graph) (r : Term) :
    Outcome (List Term) := do
  let env := mkEnv P SG o
  let ts ← mapM' (fun s => do
      let tg ← o.targets evalG s
      filterM' (fun n => do
        let ds ← mapM' (fun e => isTrueOut (evalExprD env evalG (some n) [] e)) (values SG s (sh "deactivated"))
        pure (!ds.any id)) tg) (subjectsOf SG (sh "rule") r)
  let conds := conditionsOf SG r
  filterM' (fun n => do let bs ← mapM' (fun c => o.conforms evalG n c) conds; pure (bs.all id)) (dedup ts.flatten)

/-- The shape of O12: linked to the rule `ex:r`, targets the literal `true` and `ex:y`, and
`sh:deactivated` is the node expression `[ shnex:var "focusNode" ]`, i.e. it is true exactly for
the focus node `true`. -/
def deactSG : Graph :=
  [a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "rule") (ex "r"),
   tr (ex "S") (sh "targetNode") trueT, tr (ex "S") (sh "targetNode") (ex "y"),
   tr (ex "S") (sh "nodeKind") (sh "BlankNode"),
   tr (ex "S") (sh "deactivated") (b "e"), tr (b "e") (shnex "var") (strLit "focusNode")]

/-- SHACL12-O12, Inference Rules 3.3 and Core 3.1.6: shape deactivation is evaluated per focus
node, but the rule's focus nodes are the targets of the "non-deactivated" shapes. For a shape
whose `sh:deactivated` expression depends on the focus node, validation of the focus node `true`
gives no result (deactivated) and of `ex:y` one result; the module's `ruleFocusNodes` (deactivation
evaluated without focus node) fails, while the per-target-node reading (HELPER
`ruleFocusNodesPerNode`) gives the focus nodes `[ex:y]`. -/
theorem shacl12_o12_deactivation_before_focus_nodes :
    okIs ((validateFocus { lib := true, dynamic := true } deactSG [] (ex "S") trueT).map (·.length)) 0 = true ∧
    okIs ((validateFocus { lib := true, dynamic := true } deactSG [] (ex "S") (ex "y")).map (·.length)) 1 = true ∧
    isFail (ruleFocusNodes { lib := true, dynamic := true } deactSG
      (opsD { lib := true, dynamic := true } deactSG) [] (ex "r")) = true ∧
    okIs (ruleFocusNodesPerNode { lib := true, dynamic := true } deactSG
      (opsD { lib := true, dynamic := true } deactSG) [] (ex "r")) [ex "y"] = true := by
  decide +kernel

end LeanSemanticWeb.Specs.Shacl12.DefectProofs
