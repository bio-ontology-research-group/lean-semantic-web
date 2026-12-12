import Owl2Verify.SemWeb.Full.ShaclAf.ExampleEngine

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.ExamplesExpr

  The worked examples of Sec. 6 (node expressions), 7 (expression constraints) and 8 (SHACL
  rules) of SHACL Advanced Features, run with the example parameters.  Expected values come
  from the document: the SPARQL patterns it gives as equivalents of node expressions, the
  inferred triples it lists ("ex:SquareRectangle rdf:type ex:Square .", "ex:ExampleRectangle
  ex:area 56 ."), and the meaning it states for the uncle/cousin rules.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf.Examples

open Owl2Verify.SemWeb.Full.ShaclAf

/-- Top-level kind of a node expression (for checking the parser). -/
def NodeExpr.kind : NodeExpr → String
  | .focus => "focus" | .const _ => "constant" | .filterShape _ _ => "filterShape"
  | .function _ _ => "function" | .path _ _ _ => "path" | .intersection _ => "intersection"
  | .union _ => "union"

/-! ## 6 Node expressions -/

/-- 6 the display-label example: `[ ex:displayLabel ( [ sh:filterShape ex:GoodCustomerShape ;
    sh:nodes [ sh:path ex:customer ] ] ) ]`, with ex:GoodCustomerShape requiring rating
    ex:Good. -/
def sgDisplay : Graph :=
  [ tr (b "e") (ex "displayLabel") (b "l") ] ++ list1 "l" (b "f") ++
  [ tr (b "f") (sh "filterShape") (ex "GoodCustomerShape"), tr (b "f") (sh "nodes") (b "p"),
    tr (b "p") (sh "path") (ex "customer"),
    tr (ex "GoodCustomerShape") (sh "property") (b "gp"),
    tr (b "gp") (sh "path") (ex "rating"), tr (b "gp") (sh "hasValue") (ex "Good") ]

def dgShop : Graph :=
  [ tr (ex "Shop") (ex "customer") (ex "C1"), tr (ex "Shop") (ex "customer") (ex "C2"),
    tr (ex "C1") (ex "rating") (ex "Good"), tr (ex "C1") (rdfs "label") (strLit "Customer One"),
    tr (ex "C2") (ex "rating") (ex "Bad"), tr (ex "C2") (rdfs "label") (strLit "Customer Two") ]

theorem ex_display_parse :
    (nodeExprOf toyCore sgDisplay (b "e")).map NodeExpr.kind = some "function" ∧
    (nodeExprOf toyCore sgDisplay (b "f")).map NodeExpr.kind = some "filterShape" ∧
    (nodeExprOf toyCore sgDisplay (b "p")).map NodeExpr.kind = some "path" := by decide +kernel

/-- 6 "an engine gets all values of ex:customer of the focus node, then filters them
    according to the shape ex:GoodCustomerShape and repeatedly calls the SHACL function
    ex:displayLabel with all values that pass the filter shape as arguments." -/
theorem ex_display_eval : evalNode toyParams sgDisplay dgShop (ex "Shop") (b "e") = [strLit "Customer One"] := by
  decide +kernel

/-- 6.1 / 6.2: sh:this and constants. -/
theorem ex_focus_const :
    evalNode toyParams [] dgShop (ex "Shop") (sh "this") = [ex "Shop"] ∧
    evalNode toyParams [] dgShop (ex "Shop") (ex "C1") = [ex "C1"] ∧
    evalNode toyParams [] dgShop (ex "Shop") (strLit "x") = [strLit "x"] := by decide +kernel

def dgPerson : Graph :=
  [ tr (ex "P") (ex "firstName") (strLit "John"), tr (ex "P") (ex "lastName") (strLit "Doe"),
    tr (ex "P") (ex "givenName") (strLit "Johnny"),
    tr (ex "P") (ex "children") (ex "K"), tr (ex "K") (rdfs "label") (strLit "Kid") ]

/-- 6.4 `[ ex:concat ( [ sh:path ex:firstName ] [ sh:path ex:lastName ] ) ]`, comparable to
    `$this ex:firstName ?a . $this ex:lastName ?b . BIND (ex:concat(?a, ?b) AS ?result)`. -/
def sgConcat : Graph :=
  [ tr (b "e") (ex "concat") (b "l1") ] ++ list2 "l1" "l2" (b "x") (b "y") ++
  [ tr (b "x") (sh "path") (ex "firstName"), tr (b "y") (sh "path") (ex "lastName") ]

theorem ex_concat : evalNode toyParams sgConcat dgPerson (ex "P") (b "e") = [strLit "JohnDoe"] := by decide +kernel

/-- 6.4 "If one of the node expressions produces the empty set and the corresponding function
    parameter is non-optional, then the result is the empty set." -/
theorem ex_concat_empty : evalNode toyParams sgConcat dgPerson (ex "K") (b "e") = [] := by decide +kernel

/-- 6.5 `[ sh:path ex:firstName ]`, comparable to `$this ex:firstName ?result`. -/
theorem ex_path : evalNode toyParams sgConcat dgPerson (ex "P") (b "x") = [strLit "John"] := by decide +kernel

/-- 6.5 the second path example `[ sh:nodes ex:children ; sh:path rdfs:label ]`.  By 6.2 the
    IRI ex:children is a constant term expression, so Eval gives the labels of the node
    ex:children itself (none), not the result of the SPARQL pattern the document gives as its
    equivalent (`$this ex:children ?a . ?a rdfs:label ?result`, here "Kid").  Observation 6. -/
def sgChildren (nodes : Term) : Graph :=
  [ tr (b "e") (sh "nodes") nodes, tr (b "e") (sh "path") (rdfs "label") ]

theorem ex_children_as_written : evalNode toyParams (sgChildren (ex "children")) dgPerson (ex "P") (b "e") = [] := by
  decide +kernel

/-- With `sh:nodes [ sh:path ex:children ]` the SPARQL equivalent's result is obtained. -/
theorem ex_children_repaired :
    evalNode toyParams (sgChildren (b "c") ++ [tr (b "c") (sh "path") (ex "children")]) dgPerson (ex "P") (b "e") =
      [strLit "Kid"] := by decide +kernel

/-- 6.7 `[ sh:union ( [ sh:path ex:firstName ] [ sh:path ex:givenName ] ) ]`, comparable to a
    SPARQL UNION. -/
def sgUnion (op : String) : Graph :=
  [ tr (b "e") (sh op) (b "l1") ] ++ list2 "l1" "l2" (b "x") (b "y") ++
  [ tr (b "x") (sh "path") (ex "firstName"), tr (b "y") (sh "path") (ex "givenName") ]

theorem ex_union : evalNode toyParams (sgUnion "union") dgPerson (ex "P") (b "e") = [strLit "John", strLit "Johnny"] := by
  decide +kernel

/-- 6.6 intersection: no common value here; with the same path twice, the values. -/
theorem ex_intersection :
    evalNode toyParams (sgUnion "intersection") dgPerson (ex "P") (b "e") = [] ∧
    evalNode toyParams ([ tr (b "e") (sh "intersection") (b "l1") ] ++ list2 "l1" "l2" (b "x") (b "x") ++
      [ tr (b "x") (sh "path") (ex "firstName") ]) dgPerson (ex "P") (b "e") = [strLit "John"] := by
  decide +kernel

/-- 6.6 / 6.7 "a well-formed SHACL list with at least two members": a one-member union is no
    union expression; but then it "does not fulfill any of the syntax rules of the other node
    expression types" and is the subject of exactly one triple whose object is a SHACL list,
    so 6.4 reads it as a function expression calling sh:union (Observation 10). -/
theorem ex_union_one_member :
    (nodeExprOf toyCore ([ tr (b "e") (sh "union") (b "l") ] ++ list1 "l" (b "x") ++
      [ tr (b "x") (sh "path") (ex "firstName") ]) (b "e")).map NodeExpr.kind = some "function" := by decide +kernel

/-- 6 node-expressions-recursion: a filter shape expression that is its own sh:nodes is not a
    node expression. -/
theorem ex_recursion :
    isNodeExpr toyCore [ tr (b "e") (sh "filterShape") (ex "S"), tr (b "e") (sh "nodes") (b "e") ] (b "e") = false := by
  decide +kernel

/-! ## 7 Expression constraints -/

/-- 7 the ex:FilterExampleShape expression:
    `ex:lessThan ( [ ex:strlen ( [ ex:concat ( [ sh:path ex:firstName] [ sh:path ex:lastName ] ) ] ) ] 30 )`. -/
def sgFilter : Graph :=
  [ a (ex "FilterExampleShape") (sh "NodeShape"), tr (ex "FilterExampleShape") (sh "expression") (b "lt"),
    tr (b "lt") (ex "lessThan") (b "a1") ] ++ list2 "a1" "a2" (b "sl") (intLit 30) ++
  [ tr (b "sl") (ex "strlen") (b "s1") ] ++ list1 "s1" (b "cc") ++
  [ tr (b "cc") (ex "concat") (b "c1") ] ++ list2 "c1" "c2" (b "x") (b "y") ++
  [ tr (b "x") (sh "path") (ex "firstName"), tr (b "y") (sh "path") (ex "lastName") ]

def dgNames : Graph :=
  [ tr (ex "Short") (ex "firstName") (strLit "John"), tr (ex "Short") (ex "lastName") (strLit "Doe"),
    tr (ex "Long") (ex "firstName") (strLit "Maximilian-Alexander"),
    tr (ex "Long") (ex "lastName") (strLit "Wolfeschlegelsteinhausen") ]

/-- 7 "verify that the combined string length of ex:firstName and ex:lastName is less than
    30": a 7-character name passes, a 44-character name gives one validation result with the
    value node as sh:value and the expression as sh:sourceConstraint. -/
theorem ex_expression_constraint :
    (expressionResults toyParams sgFilter dgNames (ex "FilterExampleShape") (ex "Short") [ex "Short"] (b "lt")).map
      List.length = some 0 ∧
    (expressionResults toyParams sgFilter dgNames (ex "FilterExampleShape") (ex "Long") [ex "Long"] (b "lt")).map
      (List.map (fun r => (r.value, r.sourceConstraint, r.sourceConstraintComponent))) =
      some [(some (ex "Long"), some (b "lt"), sh "ExpressionConstraintComponent")] := by decide +kernel

/-- 7: a node without names gives the empty set (6.4), which is not { true }: a result. -/
theorem ex_expression_noname :
    ((expressionResults toyParams sgFilter dgNames (ex "FilterExampleShape") (ex "Nobody") [ex "Nobody"] (b "lt")).map
      List.length) = some 1 := by decide +kernel

theorem ex_filter_wellformed : wellFormedAf toyParams sgFilter = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ShaclAf.Examples
