import LeanSemanticWeb.Specs.LabOp.Imports
/-!
  LeanSemanticWeb.Specs.LabOp.Uml

  §4 "Imported UML Classes": the requirements that the class descriptions state in prose, beyond
  the property tables of `LabOp.Tables`:

  * §4.7.1 the numbers of incoming and outgoing edges of FinalNode, ForkNode, JoinNode, MergeNode
    and DecisionNode;
  * §4.6 OrderedPropertyValue as the encoding of ordered values;
  * §4.2, §4.3 the first-event flags of observations and constraints.

  The behaviour of tokens is left to UML 2.5.1, to which every description refers.
-/

namespace LeanSemanticWeb.Specs.LabOp

def cUml (n : Str) : ClassId := ⟨.uml, n⟩
def pUml (n : Str) : PropId := ⟨.uml, n⟩

/-- §4.5.1 The nodes of an activity: the objects its `uml:node` property refers to. -/
def activityNodes (d : Doc) (activity : Obj) : List Obj :=
  (activity.values (pUml (lcs% "node"))).filterMap fun v => match v with
    | .ref u => d.lookup u
    | .lit _ _ => none

/-- §4.5.1 The edges of an activity: the objects its `uml:edge` property refers to. -/
def activityEdges (d : Doc) (activity : Obj) : List Obj :=
  (activity.values (pUml (lcs% "edge"))).filterMap fun v => match v with
    | .ref u => d.lookup u
    | .lit _ _ => none

/-- §4.8 The number of edges whose `uml:target` is the node. -/
def inDegree (edges : List Obj) (node : URI) : Nat :=
  (edges.filter fun e => (e.values (pUml (lcs% "target"))).contains (.ref node)).length

/-- §4.8 The number of edges whose `uml:source` is the node. -/
def outDegree (edges : List Obj) (node : URI) : Nat :=
  (edges.filter fun e => (e.values (pUml (lcs% "source"))).contains (.ref node)).length

/-- Is the object given a class derived from the named UML class? -/
def hasUmlType (o : Obj) (n : Str) : Bool := o.types.any fun c => isA allClasses c (cUml n)

/-- §4.7.1.2 "A FinalNode shall not have outgoing ActivityEdges." -/
def finalNodeOk (edges : List Obj) (n : Obj) : Bool :=
  !hasUmlType n (lcs% "FinalNode") || outDegree edges n.uri == 0

/-- §4.7.1.3 "A ForkNode shall have exactly one incoming ActivityEdge, though it may have multiple
outgoing ActivityEdges." -/
def forkNodeOk (edges : List Obj) (n : Obj) : Bool :=
  !hasUmlType n (lcs% "ForkNode") || inDegree edges n.uri == 1

/-- §4.7.1.4 "A JoinNode shall have exactly one outgoing ActivityEdge but may have multiple
incoming ActivityEdges." -/
def joinNodeOk (edges : List Obj) (n : Obj) : Bool :=
  !hasUmlType n (lcs% "JoinNode") || outDegree edges n.uri == 1

/-- §4.7.1.5 "A MergeNode shall have exactly one outgoing ActivityEdge but may have multiple
incoming ActivityEdges." -/
def mergeNodeOk (edges : List Obj) (n : Obj) : Bool :=
  !hasUmlType n (lcs% "MergeNode") || outDegree edges n.uri == 1

/-- §4.7.1.6 "A DecisionNode shall have at least one and at most two incoming ActivityEdges, and
at least one outgoing ActivityEdge." -/
def decisionNodeOk (edges : List Obj) (n : Obj) : Bool :=
  !hasUmlType n (lcs% "DecisionNode") ||
  (decide (1 ≤ inDegree edges n.uri) && decide (inDegree edges n.uri ≤ 2) &&
   decide (1 ≤ outDegree edges n.uri))

/-- §4.7.1.6 decisionInputFlow: "An additional ActivityEdge incoming to the DecisionNode": if
given, it is one of the edges that end at the node. -/
def decisionInputFlowOk (edges : List Obj) (n : Obj) : Bool :=
  (n.values (pUml (lcs% "decisionInputFlow"))).all fun v => match v with
    | .ref u => edges.any fun e => decide (e.uri = u) &&
        (e.values (pUml (lcs% "target"))).contains (.ref n.uri)
    | .lit _ _ => false

/-- §4.7.1 All statements on the control nodes of one activity. -/
def controlNodesOk (d : Doc) (activity : Obj) : Bool :=
  let es := activityEdges d activity
  (activityNodes d activity).all fun n =>
    finalNodeOk es n && forkNodeOk es n && joinNodeOk es n && mergeNodeOk es n &&
    decisionNodeOk es n && decisionInputFlowOk es n

/-- §4.6 `uml:OrderedPropertyValue`: an index and a value. The section has no text; §4.5 calls
the values of `ownedParameter` "a list of Parameters". The members of an ordered property,
sorted by index, as (index, value) pairs. -/
def orderedValues (d : Doc) (o : Obj) (p : PropId) : List (Str × Value) :=
  (o.values p).filterMap fun v => match v with
    | .ref u => (d.lookup u).bind fun w =>
        match w.values (pUml (lcs% "indexValue")), w.values (pUml (lcs% "propertyValue")) with
        | [.lit _ i], [x] => some (i, x)
        | _, _ => none
    | .lit _ _ => none

/-- §4.2.1, §4.2.2, §4.3.1.1, §4.3.1.2 The four classes that have a `firstEventValue` property,
with the cardinality each states. -/
def firstEventStatements : List (ClassId × PropSpec) :=
  (allStatements umlClasses).filter fun cp => decide (cp.2.id = pUml (lcs% "firstEventValue"))

end LeanSemanticWeb.Specs.LabOp
