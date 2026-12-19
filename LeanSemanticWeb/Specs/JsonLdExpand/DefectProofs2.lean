import LeanSemanticWeb.Specs.JsonLdExpand.TestsMore

/-!
# JSON-LD terminology versus syntax (batch d14)
-/

namespace LeanSemanticWeb.Specs.JsonLdExpand.DefectProofs2

open LeanSemanticWeb.Specs.JsonLdExpand LeanSemanticWeb.Specs.JsonLdExpand.Tests

/-- The map consists of no other entries than `@graph` and `@context`. -/
def onlyGraphContext (v : JValue) : Bool :=
  match v with
  | .obj m => JObj.has m "@graph" && JObj.keysWithin m ["@graph", "@context"]
  | _ => false

/-- API §1.4 / Syntax §3 terminology entry, transcribed with "or" as printed: a map outside a
    context is a node object if it does not contain `@value`, `@list` or `@set`, or it is not the
    top-most map consisting of no other entries than `@graph` and `@context`.  `top` says whether
    the map is the top-most map of the document.  Own helper (the `top` flag models the document
    position). -/
def nodeObjectTerminology (top : Bool) (v : JValue) : Bool :=
  (!v.has "@value" && !v.has "@list" && !v.has "@set") || !(top && onlyGraphContext v)

/-- Syntax §9.2 with "and": it is not the top-most map consisting of no other entries than
    `@graph` and `@context`, it does not contain `@value`, `@list` or `@set`, and it is not a
    graph object.  Own helper. -/
def nodeObjectSyntax (top : Bool) (v : JValue) : Bool :=
  !(top && onlyGraphContext v) && (!v.has "@value" && !v.has "@list" && !v.has "@set") &&
    !isGraphObject v

/-- NJLD-9, API §1.4 / Syntax §3 against Syntax §9.2: the "or" of the terminology entry makes a
    nested value object `{"@value": 1}` and a list object `{"@list": []}` node objects, the
    "and" of §9.2 does not; a nested graph object differs too (a node object under "or"). -/
theorem njld_9_node_object_or_vs_and :
    nodeObjectTerminology false (jo [("@value", ji 1)]) = true ∧
    nodeObjectSyntax false (jo [("@value", ji 1)]) = false ∧
    nodeObjectTerminology false (jo [("@list", ja [])]) = true ∧
    nodeObjectSyntax false (jo [("@list", ja [])]) = false ∧
    nodeObjectTerminology false (jo [("@graph", ja [])]) = true ∧
    nodeObjectSyntax false (jo [("@graph", ja [])]) = false := by
  decide +kernel

end LeanSemanticWeb.Specs.JsonLdExpand.DefectProofs2
