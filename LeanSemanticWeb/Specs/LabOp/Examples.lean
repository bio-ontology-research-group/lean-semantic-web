import LeanSemanticWeb.Specs.LabOp.Execution
/-!
  LeanSemanticWeb.Specs.LabOp.Examples

  The examples that the specification gives, evaluated on the translation, and checks of the
  generated tables against the text.
-/

namespace LeanSemanticWeb.Specs.LabOp.Examples
open LeanSemanticWeb.Specs.LabOp

/-! ## Tables -/

/-- §4 has 49 class descriptions with 55 property statements, §5 has 14 with 24. -/
theorem table_sizes :
    umlClasses.length = 49 ∧ labopClasses.length = 14 ∧
    (allStatements umlClasses).length = 55 ∧ (allStatements labopClasses).length = 24 := by
  decide +kernel

/-- Class names are unique, so that `specOf` finds the description meant. -/
theorem class_ids_unique : (allClasses.map (·.id)).Nodup := by decide +kernel

/-- Every stated parent is itself described (the root `sbol:Identified` has none). -/
theorem parents_described :
    allClasses.all (fun c => match c.parent with
      | some p => (specOf allClasses p).isSome
      | none => true) = true := by decide +kernel

/-- "includes the following specializations" lists exactly the classes of §4 and §5 that are
derived from the class, except that the LabOP classes derived from UML classes (Primitive from
Behavior, Protocol from Activity) are not listed in §4. -/
theorem specializations_match_parents :
    ((umlClasses ++ labopClasses).filter fun c =>
      c.specializations != ((umlClasses ++ labopClasses).filter fun d => d.parent == some c.id).map (·.id.name)
    ).map (·.id) = [cUml (lcs% "Behavior"), cUml (lcs% "Activity")] := by decide +kernel

/-! ## §2 -/

/-- §2.1 "MUST", "REQUIRED" and "SHALL" have one level; lower-case "shall" has none. -/
example : levelOf (lcs% "REQUIRED") = some .must ∧ levelOf (lcs% "SHALL") = some .must ∧
    levelOf (lcs% "shall") = none := by decide

/-- §2.2 The five cardinalities. -/
example : Card.required.admits 1 ∧ ¬ Card.required.admits 0 ∧ ¬ Card.required.admits 2 ∧
    Card.optional.admits 0 ∧ ¬ Card.optional.admits 2 ∧ Card.zeroOrMore.admits 5 ∧
    ¬ Card.oneOrMore.admits 0 ∧ (Card.atLeast 3).admits 3 ∧ ¬ (Card.atLeast 3).admits 2 := by decide

/-! ## §3.1 URIs -/

def igemProtocol : URI := lcs% "https://igem.org/protocols/OD/calibration_2018"

/-- §3.1 "a Protocol might have the URL https://igem.org/protocols/OD/calibration_2018, where
namespace is https://igem.org, local is protocols/OD, and displayId is calibration_2018." -/
example : topLevelUrl (lcs% "https://igem.org") [lcs% "protocols", lcs% "OD"] (lcs% "calibration_2018")
    = igemProtocol := by decide

/-- §3.1 "the run102 ProtocolExecution object cannot have a URL of
https://igem.org/protocols/OD/calibration_2018/run102": a conflict under both readings. -/
example : prefixConflictLiteral igemProtocol (lcs% "https://igem.org/protocols/OD/calibration_2018/run102") = true ∧
    prefixConflictPath igemProtocol (lcs% "https://igem.org/protocols/OD/calibration_2018/run102") = true := by
  decide

/-- §3.1 "a CallBehaviorAction object owned by the calibration_2018 Protocol and having a displayId
of CallBehaviorAction1 will have a URL of …/calibration_2018/CallBehaviorAction1", and its
InputPin child "…/CallBehaviorAction1/InputPin1". -/
example : childUrl igemProtocol (lcs% "CallBehaviorAction1")
      = lcs% "https://igem.org/protocols/OD/calibration_2018/CallBehaviorAction1" ∧
    nestedChildUrl igemProtocol [lcs% "CallBehaviorAction1", lcs% "InputPin1"]
      = lcs% "https://igem.org/protocols/OD/calibration_2018/CallBehaviorAction1/InputPin1" := by
  decide

/-- §3.1.1 The decomposition of "https://igem.org/engineering/protocols/platereader/OD/calibration_2018":
domain, root, collection, displayId. -/
example :
    namespaceOf (lcs% "https://igem.org") [lcs% "engineering", lcs% "protocols"]
      = lcs% "https://igem.org/engineering/protocols" ∧
    compliantTopLevelUri (lcs% "https://igem.org/engineering/protocols")
      [lcs% "platereader", lcs% "OD"] (lcs% "calibration_2018")
      = lcs% "https://igem.org/engineering/protocols/platereader/OD/calibration_2018" := by decide

/-- §3.1.1 "(e.g., ⟨parent_uri⟩/Parameter7)": the next counter after 1 to 6 is 7; "numbering is
independent for each type, so a Protocol can have children CallBehaviorAction7 and
ControlFlow7". -/
example : nextCounter [1, 2, 3, 4, 5, 6] = 7 ∧ nextCounter [] = 1 ∧
    compliantChildUri igemProtocol (lcs% "Parameter") 7
      = lcs% "https://igem.org/protocols/OD/calibration_2018/Parameter7" ∧
    compliantChildUri igemProtocol (lcs% "CallBehaviorAction") 7
      ≠ compliantChildUri igemProtocol (lcs% "ControlFlow") 7 := by decide

/-! ## §3.2 to §3.6 -/

/-- §3.2 "the URI of the type Protocol is http://bioprotocols.org/labop/v1#Protocol". -/
example : (cLabop (lcs% "Protocol")).uri = lcs% "http://bioprotocols.org/labop/v1#Protocol" := by decide

/-- §3.3 The five types; a string literal is a literal, a URI is not. -/
example : (Value.lit (Prim.string.datatype) (lcs% "LacI coding sequence")).isLiteral = true ∧
    (Value.lit (Prim.long.datatype) (lcs% "9223372036854775806")).isLiteral = true ∧
    (Value.ref igemProtocol).isLiteral = false := by decide

/-- §3.4 "an object cannot have both the rdfType of Protocol and SampleCollection", under both
readings of disjointness. -/
example :
    typesOk disjointLiteral ⟨igemProtocol, [cLabop (lcs% "Protocol"), cLabop (lcs% "SampleCollection")], []⟩ = false ∧
    typesOk disjointIntended ⟨igemProtocol, [cLabop (lcs% "Protocol"), cLabop (lcs% "SampleCollection")], []⟩ = false := by
  decide +kernel

/-- §3.4 "a Protocol would have this rdfType and not also include rdfTypes for classes that it
inherits from, such as uml:Activity and sbol:Identified": those two are redundant types. -/
example :
    redundantTypes ⟨igemProtocol, [cLabop (lcs% "Protocol"), cUml (lcs% "Activity"), cIdentified], []⟩
      = [cUml (lcs% "Activity"), cIdentified] ∧
    hasMostSpecificType ⟨igemProtocol, [cLabop (lcs% "Protocol"), cUml (lcs% "Activity"), cIdentified], []⟩ = true := by
  decide +kernel

/-- §3.2 A property in the LabOP namespace that the specification does not define
(`initial_contents`) may not be used; `contents` may. -/
example :
    labopNamespaceUseOk ⟨igemProtocol, [cLabop (lcs% "SampleArray")],
      [(pLabop (lcs% "contents"), .lit Prim.string.datatype [])]⟩ = true ∧
    labopNamespaceUseOk ⟨igemProtocol, [cLabop (lcs% "SampleArray")],
      [(pLabop (lcs% "initial_contents"), .lit Prim.string.datatype [])]⟩ = false := by decide +kernel

/-- §3.6.1 displayId: letters, digits, underscore; no leading digit. -/
example : validDisplayId (lcs% "calibration_2018") = true ∧ validDisplayId (lcs% "2018_calibration") = false ∧
    validDisplayId (lcs% "run-102") = false := by decide

/-- §3.6.2 The namespace "https://igem.org/engineering/protocols" prefix-matches the URL. -/
example : namespaceOk ⟨lcs% "https://igem.org/engineering/protocols/platereader/OD/calibration_2018", [],
    [(pHasNamespace, .ref (lcs% "https://igem.org/engineering/protocols"))]⟩ = true := by decide

/-! ## §2.2, §3.1 on a small document -/

def xsdString : URI := Prim.string.datatype

/-- A `uml:LiteralString` with its required value. -/
def litOk : Obj := ⟨lcs% "https://example.org/p/LiteralString1", [cUml (lcs% "LiteralString")],
  [(pUml (lcs% "stringValue"), .lit xsdString (lcs% "600 nm"))]⟩

/-- The same without the value. -/
def litMissing : Obj := ⟨lcs% "https://example.org/p/LiteralString2", [cUml (lcs% "LiteralString")], []⟩

/-- A `uml:ValuePin` that refers to a literal, and one that refers to an edge. -/
def pinOk : Obj := ⟨lcs% "https://example.org/p/ValuePin1", [cUml (lcs% "ValuePin")],
  [(pUml (lcs% "value"), .ref litOk.uri), (pUml (lcs% "isOrdered"), .lit Prim.boolean.datatype (lcs% "true")),
   (pUml (lcs% "isUnique"), .lit Prim.boolean.datatype (lcs% "true"))]⟩

example : docOk allClasses [litOk, pinOk] = true := by decide +kernel
/-- "REQUIRED: there MUST be exactly one value for this property." -/
example : docOk allClasses [litMissing] = false := by decide +kernel
/-- The value of an association property must belong to "the class at the tip of the arrow":
a ValuePin whose value is another ValuePin is rejected. -/
example : docOk allClasses [pinOk, ⟨lcs% "https://example.org/p/ValuePin2", [cUml (lcs% "ValuePin")],
    [(pUml (lcs% "value"), .ref pinOk.uri), (pUml (lcs% "isOrdered"), .lit Prim.boolean.datatype (lcs% "true")),
     (pUml (lcs% "isUnique"), .lit Prim.boolean.datatype (lcs% "true"))]⟩] = false := by decide +kernel

/-! ## §4.7.1 control nodes -/

def nInit : Obj := ⟨lcs% "ex:p/InitialNode1", [cUml (lcs% "InitialNode")], []⟩
def nDec : Obj := ⟨lcs% "ex:p/DecisionNode1", [cUml (lcs% "DecisionNode")], []⟩
def nFinal : Obj := ⟨lcs% "ex:p/FlowFinalNode1", [cUml (lcs% "FlowFinalNode")], []⟩
def edge (n : Str) (a b : Obj) : Obj := ⟨lcs% "ex:p/" ++ n, [cUml (lcs% "ControlFlow")],
  [(pUml (lcs% "source"), .ref a.uri), (pUml (lcs% "target"), .ref b.uri)]⟩
def act (edges : List Obj) : Obj := ⟨lcs% "ex:p", [cLabop (lcs% "Protocol")],
  [nInit, nDec, nFinal].map (fun n => (pUml (lcs% "node"), Value.ref n.uri)) ++
  edges.map (fun e => (pUml (lcs% "edge"), Value.ref e.uri))⟩

def goodEdges : List Obj :=
  [edge (lcs% "ControlFlow1") nInit nDec, edge (lcs% "ControlFlow2") nDec nFinal, edge (lcs% "ControlFlow3") nDec nFinal]

/-- Initial node, decision node, two branches to a final node: all statements of §4.7.1 hold. -/
example : controlNodesOk ([nInit, nDec, nFinal] ++ goodEdges) (act goodEdges) = true := by decide +kernel

/-- "A FinalNode shall not have outgoing ActivityEdges": an edge that leaves the final node. -/
example :
    let es := goodEdges ++ [edge (lcs% "ControlFlow4") nFinal nDec]
    controlNodesOk ([nInit, nDec, nFinal] ++ es) (act es) = false := by decide +kernel

/-- A DecisionNode needs an outgoing edge. -/
example :
    let es := [edge (lcs% "ControlFlow1") nInit nDec]
    controlNodesOk ([nInit, nDec, nFinal] ++ es) (act es) = false := by decide +kernel

/-! ## §5 -/

/-- §5.3 "consuming 5.0 mL of PBS and 2.0 mL of PBS should be recorded as consuming 7.0 mL of PBS"
(amounts in tenths of a millilitre). -/
example : consolidate [(lcs% "ex:PBS", 50), (lcs% "ex:glucose", 3), (lcs% "ex:PBS", 20)]
    = [(lcs% "ex:PBS", 70), (lcs% "ex:glucose", 3)] := by decide

/-- §5.6 An object-flow record with a value and a control-flow record without one satisfy the
prose. -/
example : flowProseOk ⟨[.objectFlow], [.ref (lcs% "ex:v")], [lcs% "ex:n"]⟩ = true ∧
    flowProseOk ⟨[.controlFlow], [], [lcs% "ex:n"]⟩ = true ∧
    flowProseOk ⟨[.controlFlow], [.ref (lcs% "ex:v")], [lcs% "ex:n"]⟩ = false := by decide

/-- §5.8.1 "a 2x4 array of samples": eight positions; a mask over it keeps the dimensions. -/
example : positions [2, 4] = 8 ∧
    (Samples.mask (.array [2, 4]) [2, 4] [true, true, false, false, true, false, false, false]).wellFormed = true ∧
    (Samples.mask (.array [2, 4]) [2, 4] [true, true, false, false, true, false, false, false]).dims = [2, 4] ∧
    (Samples.mask (.array [2, 4]) [8] [true, true, false, false, true, false, false, false]).wellFormed = false := by
  decide

/-- §5.8.1 "four factors with 3, 3, 4, and 5 values per factor, for a total of 180
combinations". -/
example : positions [3, 3, 4, 5] = 180 := by decide

/-- §5.9 The dimensions of the data must equal those of the samples. -/
example : sampleDataOk [2, 4] (.array [2, 4]) = true ∧ sampleDataOk [8] (.array [2, 4]) = false := by decide

end LeanSemanticWeb.Specs.LabOp.Examples
