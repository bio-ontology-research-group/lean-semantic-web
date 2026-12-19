import LeanSemanticWeb.Specs.LabOp.Model
/-!
  LeanSemanticWeb.Specs.LabOp.Tables

  The class descriptions of §4 (Imported UML Classes) and §5 (LabOP Data Model): one
  `ClassSpec` per class, with the parent ("It is derived from"), the listed specializations
  and every property statement ("The … property is REQUIRED/OPTIONAL and …") as printed.
  Generated from the LaTeX source by `labop/scripts/extract_spec.py` and
  `labop/scripts/gen_tables.py`; do not edit by hand.
-/

namespace LeanSemanticWeb.Specs.LabOp

/-- §4.1 `uml:ValueSpecification`. "It is derived from sbol:Identified" "and includes the following specializations: LiteralSpecification, Expression, TimeExpression, Duration, Interval".
"The type property is OPTIONAL and has a singleton value of type URI". -/
def umlValueSpecification : ClassSpec where
  id := ⟨.uml, lcs% "ValueSpecification"⟩
  sec := lcs% "4.1"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "LiteralSpecification", lcs% "Expression", lcs% "TimeExpression", lcs% "Duration", lcs% "Interval"]
  props := [⟨⟨.uml, lcs% "type"⟩, .optional, .value, .uri⟩]

/-- §4.1.1 `uml:LiteralSpecification`. "It is derived from uml:ValueSpecification" "and includes the following specializations: LiteralNull, LiteralString, LiteralInteger, LiteralBoolean, LiteralReal, LiteralIdentified, LiteralReference". -/
def umlLiteralSpecification : ClassSpec where
  id := ⟨.uml, lcs% "LiteralSpecification"⟩
  sec := lcs% "4.1.1"
  parent := some ⟨.uml, lcs% "ValueSpecification"⟩
  specializations := [lcs% "LiteralNull", lcs% "LiteralString", lcs% "LiteralInteger", lcs% "LiteralBoolean", lcs% "LiteralReal", lcs% "LiteralIdentified", lcs% "LiteralReference"]
  props := []

/-- §4.1.1.1 `uml:LiteralNull`. "It is derived from uml:LiteralSpecification". -/
def umlLiteralNull : ClassSpec where
  id := ⟨.uml, lcs% "LiteralNull"⟩
  sec := lcs% "4.1.1.1"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := []

/-- §4.1.1.2 `uml:LiteralString`. "It is derived from uml:LiteralSpecification".
"The stringValue property is REQUIRED and has a singleton value of type string". -/
def umlLiteralString : ClassSpec where
  id := ⟨.uml, lcs% "LiteralString"⟩
  sec := lcs% "4.1.1.2"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "stringValue"⟩, .required, .value, .prim .string⟩]

/-- §4.1.1.3 `uml:LiteralInteger`. "It is derived from uml:LiteralSpecification".
"The integerValue property is REQUIRED and has a singleton value of type integer". -/
def umlLiteralInteger : ClassSpec where
  id := ⟨.uml, lcs% "LiteralInteger"⟩
  sec := lcs% "4.1.1.3"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "integerValue"⟩, .required, .value, .prim .integer⟩]

/-- §4.1.1.4 `uml:LiteralBoolean`. "It is derived from uml:LiteralSpecification".
"The booleanValue property is REQUIRED and has a singleton value of type boolean". -/
def umlLiteralBoolean : ClassSpec where
  id := ⟨.uml, lcs% "LiteralBoolean"⟩
  sec := lcs% "4.1.1.4"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "booleanValue"⟩, .required, .value, .prim .boolean⟩]

/-- §4.1.1.5 `uml:LiteralReal`. "It is derived from uml:LiteralSpecification".
"The realValue property is REQUIRED and has a singleton value of type float". -/
def umlLiteralReal : ClassSpec where
  id := ⟨.uml, lcs% "LiteralReal"⟩
  sec := lcs% "4.1.1.5"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "realValue"⟩, .required, .value, .prim .float⟩]

/-- §4.1.1.6 `uml:LiteralIdentified`. "It is derived from uml:LiteralSpecification".
"The identifiedValue property is REQUIRED and contains a URI reference to an associated object of type Identified". -/
def umlLiteralIdentified : ClassSpec where
  id := ⟨.uml, lcs% "LiteralIdentified"⟩
  sec := lcs% "4.1.1.6"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "identifiedValue"⟩, .required, .reference, .cls ⟨.sbol, lcs% "Identified"⟩⟩]

/-- §4.1.1.7 `uml:LiteralReference`. "It is derived from uml:LiteralSpecification".
"The referenceValue property is REQUIRED and contains a URI reference to an associated object of type Identified". -/
def umlLiteralReference : ClassSpec where
  id := ⟨.uml, lcs% "LiteralReference"⟩
  sec := lcs% "4.1.1.7"
  parent := some ⟨.uml, lcs% "LiteralSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "referenceValue"⟩, .required, .reference, .cls ⟨.sbol, lcs% "Identified"⟩⟩]

/-- §4.1.2 `uml:Expression`. "It is derived from uml:ValueSpecification".
"The operandValue property is OPTIONAL and contains URI references to associated objects of type OrderedPropertyValue".
"The isOrdered property is REQUIRED and has a singleton value of type boolean".
"The symbolValue property is OPTIONAL and has a singleton value of type string". -/
def umlExpression : ClassSpec where
  id := ⟨.uml, lcs% "Expression"⟩
  sec := lcs% "4.1.2"
  parent := some ⟨.uml, lcs% "ValueSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "operandValue"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩,
    ⟨⟨.uml, lcs% "isOrdered"⟩, .required, .value, .prim .boolean⟩,
    ⟨⟨.uml, lcs% "symbolValue"⟩, .optional, .value, .prim .string⟩]

/-- §4.1.3 `uml:TimeExpression`. "It is derived from uml:ValueSpecification".
"The observationValue property is OPTIONAL and contains URI references to associated objects of type Observation".
"The exprValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification". -/
def umlTimeExpression : ClassSpec where
  id := ⟨.uml, lcs% "TimeExpression"⟩
  sec := lcs% "4.1.3"
  parent := some ⟨.uml, lcs% "ValueSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "observationValue"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "Observation"⟩⟩,
    ⟨⟨.uml, lcs% "exprValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩]

/-- §4.1.4 `uml:Duration`. "It is derived from uml:ValueSpecification".
"The observationValue property is OPTIONAL and contains URI references to associated objects of type Observation".
"The exprValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification". -/
def umlDuration : ClassSpec where
  id := ⟨.uml, lcs% "Duration"⟩
  sec := lcs% "4.1.4"
  parent := some ⟨.uml, lcs% "ValueSpecification"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "observationValue"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "Observation"⟩⟩,
    ⟨⟨.uml, lcs% "exprValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩]

/-- §4.1.5 `uml:Interval`. "It is derived from uml:ValueSpecification" "and includes the following specializations: TimeInterval, DurationInterval". -/
def umlInterval : ClassSpec where
  id := ⟨.uml, lcs% "Interval"⟩
  sec := lcs% "4.1.5"
  parent := some ⟨.uml, lcs% "ValueSpecification"⟩
  specializations := [lcs% "TimeInterval", lcs% "DurationInterval"]
  props := []

/-- §4.1.5.1 `uml:TimeInterval`. "It is derived from uml:Interval".
"The minTimeValue property is REQUIRED and contains a URI reference to an associated object of type ValueSpecification".
"The maxTimeValue property is REQUIRED and contains a URI reference to an associated object of type ValueSpecification". -/
def umlTimeInterval : ClassSpec where
  id := ⟨.uml, lcs% "TimeInterval"⟩
  sec := lcs% "4.1.5.1"
  parent := some ⟨.uml, lcs% "Interval"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "minTimeValue"⟩, .required, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "maxTimeValue"⟩, .required, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩]

/-- §4.1.5.2 `uml:DurationInterval`. "It is derived from uml:Interval".
"The minDurationValue property is REQUIRED and contains a URI reference to an associated object of type ValueSpecification".
"The maxDurationValue property is REQUIRED and contains a URI reference to an associated object of type ValueSpecification". -/
def umlDurationInterval : ClassSpec where
  id := ⟨.uml, lcs% "DurationInterval"⟩
  sec := lcs% "4.1.5.2"
  parent := some ⟨.uml, lcs% "Interval"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "minDurationValue"⟩, .required, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "maxDurationValue"⟩, .required, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩]

/-- §4.2 `uml:Observation`. "It is derived from sbol:Identified" "and includes the following specializations: TimeObservation, DurationObservation". -/
def umlObservation : ClassSpec where
  id := ⟨.uml, lcs% "Observation"⟩
  sec := lcs% "4.2"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "TimeObservation", lcs% "DurationObservation"]
  props := []

/-- §4.2.1 `uml:TimeObservation`. "It is derived from uml:Observation".
"The timeObservationValue property is REQUIRED and contains a URI reference to an associated object of type Identified".
"The firstEventValue property is REQUIRED and contains a URI reference to an associated object of type OrderedPropertyValue". -/
def umlTimeObservation : ClassSpec where
  id := ⟨.uml, lcs% "TimeObservation"⟩
  sec := lcs% "4.2.1"
  parent := some ⟨.uml, lcs% "Observation"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "timeObservationValue"⟩, .required, .reference, .cls ⟨.sbol, lcs% "Identified"⟩⟩,
    ⟨⟨.uml, lcs% "firstEventValue"⟩, .required, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩]

/-- §4.2.2 `uml:DurationObservation`. "It is derived from uml:Observation".
"The durationObservationValue property is REQUIRED and contains URI references to associated objects of type Identified".
"The firstEventValue property is OPTIONAL and contains URI references to associated objects of type OrderedPropertyValue". -/
def umlDurationObservation : ClassSpec where
  id := ⟨.uml, lcs% "DurationObservation"⟩
  sec := lcs% "4.2.2"
  parent := some ⟨.uml, lcs% "Observation"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "durationObservationValue"⟩, .oneOrMore, .reference, .cls ⟨.sbol, lcs% "Identified"⟩⟩,
    ⟨⟨.uml, lcs% "firstEventValue"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩]

/-- §4.3 `uml:Constraint`. "It is derived from sbol:Identified" "and includes the following specializations: IntervalConstraint".
"The constrainedElement property is OPTIONAL and contains URI references to associated objects of type OrderedPropertyValue". -/
def umlConstraint : ClassSpec where
  id := ⟨.uml, lcs% "Constraint"⟩
  sec := lcs% "4.3"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "IntervalConstraint"]
  props := [⟨⟨.uml, lcs% "constrainedElement"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩]

/-- §4.3.1 `uml:IntervalConstraint`. "It is derived from uml:Constraint" "and includes the following specializations: TimeConstraint, DurationConstraint". -/
def umlIntervalConstraint : ClassSpec where
  id := ⟨.uml, lcs% "IntervalConstraint"⟩
  sec := lcs% "4.3.1"
  parent := some ⟨.uml, lcs% "Constraint"⟩
  specializations := [lcs% "TimeConstraint", lcs% "DurationConstraint"]
  props := []

/-- §4.3.1.1 `uml:TimeConstraint`. "It is derived from uml:IntervalConstraint".
"The timeSpecification property is REQUIRED and contains a URI reference to an associated object of type TimeInterval".
"The firstEventValue property is OPTIONAL and contains a URI reference to an associated object of type OrderedPropertyValue". -/
def umlTimeConstraint : ClassSpec where
  id := ⟨.uml, lcs% "TimeConstraint"⟩
  sec := lcs% "4.3.1.1"
  parent := some ⟨.uml, lcs% "IntervalConstraint"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "timeSpecification"⟩, .required, .reference, .cls ⟨.uml, lcs% "TimeInterval"⟩⟩,
    ⟨⟨.uml, lcs% "firstEventValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩]

/-- §4.3.1.2 `uml:DurationConstraint`. "It is derived from uml:IntervalConstraint".
"The durationSpecification property is REQUIRED and contains a URI reference to an associated object of type DurationInterval".
"The firstEventValue property is OPTIONAL and contains URI references to associated objects of type OrderedPropertyValue". -/
def umlDurationConstraint : ClassSpec where
  id := ⟨.uml, lcs% "DurationConstraint"⟩
  sec := lcs% "4.3.1.2"
  parent := some ⟨.uml, lcs% "IntervalConstraint"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "durationSpecification"⟩, .required, .reference, .cls ⟨.uml, lcs% "DurationInterval"⟩⟩,
    ⟨⟨.uml, lcs% "firstEventValue"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩]

/-- §4.4 `uml:Parameter`. "It is derived from sbol:Identified".
"The upperValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification".
"The defaultValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification".
"The lowerValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification".
"The direction property is REQUIRED and has a singleton value of type URI".
"The type property is OPTIONAL and has a singleton value of type URI".
"The isOrdered property is REQUIRED and has a singleton value of type boolean".
"The isUnique property is REQUIRED and has a singleton value of type boolean". -/
def umlParameter : ClassSpec where
  id := ⟨.uml, lcs% "Parameter"⟩
  sec := lcs% "4.4"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "upperValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "defaultValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "lowerValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "direction"⟩, .required, .value, .uri⟩,
    ⟨⟨.uml, lcs% "type"⟩, .optional, .value, .uri⟩,
    ⟨⟨.uml, lcs% "isOrdered"⟩, .required, .value, .prim .boolean⟩,
    ⟨⟨.uml, lcs% "isUnique"⟩, .required, .value, .prim .boolean⟩]

/-- §4.5 `uml:Behavior`. "It is derived from sbol:TopLevel" "and includes the following specializations: Activity".
"The ownedParameter property is OPTIONAL and contains URI references to associated objects of type OrderedPropertyValue".
"The postcondition property is OPTIONAL and contains URI references to associated objects of type Constraint".
"The precondition property is OPTIONAL and contains URI references to associated objects of type Constraint". -/
def umlBehavior : ClassSpec where
  id := ⟨.uml, lcs% "Behavior"⟩
  sec := lcs% "4.5"
  parent := some ⟨.sbol, lcs% "TopLevel"⟩
  specializations := [lcs% "Activity"]
  props := [⟨⟨.uml, lcs% "ownedParameter"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "OrderedPropertyValue"⟩⟩,
    ⟨⟨.uml, lcs% "postcondition"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "Constraint"⟩⟩,
    ⟨⟨.uml, lcs% "precondition"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "Constraint"⟩⟩]

/-- §4.5.1 `uml:Activity`. "It is derived from uml:Behavior".
"The edge property is OPTIONAL and contains URI references to associated objects of type ActivityEdge".
"The node property is OPTIONAL and contains URI references to associated objects of type ActivityNode". -/
def umlActivity : ClassSpec where
  id := ⟨.uml, lcs% "Activity"⟩
  sec := lcs% "4.5.1"
  parent := some ⟨.uml, lcs% "Behavior"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "edge"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "ActivityEdge"⟩⟩,
    ⟨⟨.uml, lcs% "node"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "ActivityNode"⟩⟩]

/-- §4.6 `uml:OrderedPropertyValue`. "It is derived from sbol:Identified".
"The propertyValue property is REQUIRED and contains a URI reference to an associated object of type Identified".
"The indexValue property is REQUIRED and has a singleton value of type integer". -/
def umlOrderedPropertyValue : ClassSpec where
  id := ⟨.uml, lcs% "OrderedPropertyValue"⟩
  sec := lcs% "4.6"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "propertyValue"⟩, .required, .reference, .cls ⟨.sbol, lcs% "Identified"⟩⟩,
    ⟨⟨.uml, lcs% "indexValue"⟩, .required, .value, .prim .integer⟩]

/-- §4.7 `uml:ActivityNode`. "It is derived from sbol:Identified" "and includes the following specializations: ControlNode, ObjectNode, ExecutableNode". -/
def umlActivityNode : ClassSpec where
  id := ⟨.uml, lcs% "ActivityNode"⟩
  sec := lcs% "4.7"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "ControlNode", lcs% "ObjectNode", lcs% "ExecutableNode"]
  props := []

/-- §4.7.1 `uml:ControlNode`. "It is derived from uml:ActivityNode" "and includes the following specializations: InitialNode, FinalNode, ForkNode, JoinNode, MergeNode, DecisionNode". -/
def umlControlNode : ClassSpec where
  id := ⟨.uml, lcs% "ControlNode"⟩
  sec := lcs% "4.7.1"
  parent := some ⟨.uml, lcs% "ActivityNode"⟩
  specializations := [lcs% "InitialNode", lcs% "FinalNode", lcs% "ForkNode", lcs% "JoinNode", lcs% "MergeNode", lcs% "DecisionNode"]
  props := []

/-- §4.7.1.1 `uml:InitialNode`. "It is derived from uml:ControlNode". -/
def umlInitialNode : ClassSpec where
  id := ⟨.uml, lcs% "InitialNode"⟩
  sec := lcs% "4.7.1.1"
  parent := some ⟨.uml, lcs% "ControlNode"⟩
  specializations := []
  props := []

/-- §4.7.1.2 `uml:FinalNode`. "It is derived from uml:ControlNode" "and includes the following specializations: FlowFinalNode". -/
def umlFinalNode : ClassSpec where
  id := ⟨.uml, lcs% "FinalNode"⟩
  sec := lcs% "4.7.1.2"
  parent := some ⟨.uml, lcs% "ControlNode"⟩
  specializations := [lcs% "FlowFinalNode"]
  props := []

/-- §4.7.1.2.1 `uml:FlowFinalNode`. "It is derived from uml:FinalNode". -/
def umlFlowFinalNode : ClassSpec where
  id := ⟨.uml, lcs% "FlowFinalNode"⟩
  sec := lcs% "4.7.1.2.1"
  parent := some ⟨.uml, lcs% "FinalNode"⟩
  specializations := []
  props := []

/-- §4.7.1.3 `uml:ForkNode`. "It is derived from uml:ControlNode". -/
def umlForkNode : ClassSpec where
  id := ⟨.uml, lcs% "ForkNode"⟩
  sec := lcs% "4.7.1.3"
  parent := some ⟨.uml, lcs% "ControlNode"⟩
  specializations := []
  props := []

/-- §4.7.1.4 `uml:JoinNode`. "It is derived from uml:ControlNode". -/
def umlJoinNode : ClassSpec where
  id := ⟨.uml, lcs% "JoinNode"⟩
  sec := lcs% "4.7.1.4"
  parent := some ⟨.uml, lcs% "ControlNode"⟩
  specializations := []
  props := []

/-- §4.7.1.5 `uml:MergeNode`. "It is derived from uml:ControlNode". -/
def umlMergeNode : ClassSpec where
  id := ⟨.uml, lcs% "MergeNode"⟩
  sec := lcs% "4.7.1.5"
  parent := some ⟨.uml, lcs% "ControlNode"⟩
  specializations := []
  props := []

/-- §4.7.1.6 `uml:DecisionNode`. "It is derived from uml:ControlNode".
"The decisionInput property is OPTIONAL and contains a URI reference to an associated object of type Behavior".
"The decisionInputFlow property is OPTIONAL and contains a URI reference to an associated object of type ObjectFlow". -/
def umlDecisionNode : ClassSpec where
  id := ⟨.uml, lcs% "DecisionNode"⟩
  sec := lcs% "4.7.1.6"
  parent := some ⟨.uml, lcs% "ControlNode"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "decisionInput"⟩, .optional, .reference, .cls ⟨.uml, lcs% "Behavior"⟩⟩,
    ⟨⟨.uml, lcs% "decisionInputFlow"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ObjectFlow"⟩⟩]

/-- §4.7.2 `uml:ObjectNode`. "It is derived from uml:ActivityNode" "and includes the following specializations: ActivityParameterNode, Pin".
"The type property is OPTIONAL and has a singleton value of type URI". -/
def umlObjectNode : ClassSpec where
  id := ⟨.uml, lcs% "ObjectNode"⟩
  sec := lcs% "4.7.2"
  parent := some ⟨.uml, lcs% "ActivityNode"⟩
  specializations := [lcs% "ActivityParameterNode", lcs% "Pin"]
  props := [⟨⟨.uml, lcs% "type"⟩, .optional, .value, .uri⟩]

/-- §4.7.2.1 `uml:ActivityParameterNode`. "It is derived from uml:ObjectNode".
"The parameter property is REQUIRED and contains a URI reference to an associated object of type Parameter". -/
def umlActivityParameterNode : ClassSpec where
  id := ⟨.uml, lcs% "ActivityParameterNode"⟩
  sec := lcs% "4.7.2.1"
  parent := some ⟨.uml, lcs% "ObjectNode"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "parameter"⟩, .required, .reference, .cls ⟨.uml, lcs% "Parameter"⟩⟩]

/-- §4.7.2.2 `uml:Pin`. "It is derived from uml:ObjectNode" "and includes the following specializations: InputPin, OutputPin".
"The upperValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification".
"The lowerValue property is OPTIONAL and contains a URI reference to an associated object of type ValueSpecification".
"The isOrdered property is REQUIRED and has a singleton value of type boolean".
"The isUnique property is REQUIRED and has a singleton value of type boolean". -/
def umlPin : ClassSpec where
  id := ⟨.uml, lcs% "Pin"⟩
  sec := lcs% "4.7.2.2"
  parent := some ⟨.uml, lcs% "ObjectNode"⟩
  specializations := [lcs% "InputPin", lcs% "OutputPin"]
  props := [⟨⟨.uml, lcs% "upperValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "lowerValue"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩,
    ⟨⟨.uml, lcs% "isOrdered"⟩, .required, .value, .prim .boolean⟩,
    ⟨⟨.uml, lcs% "isUnique"⟩, .required, .value, .prim .boolean⟩]

/-- §4.7.2.2.1 `uml:InputPin`. "It is derived from uml:Pin" "and includes the following specializations: ValuePin". -/
def umlInputPin : ClassSpec where
  id := ⟨.uml, lcs% "InputPin"⟩
  sec := lcs% "4.7.2.2.1"
  parent := some ⟨.uml, lcs% "Pin"⟩
  specializations := [lcs% "ValuePin"]
  props := []

/-- §4.7.2.2.2 `uml:ValuePin`. "It is derived from uml:InputPin".
"The value property is REQUIRED and contains a URI reference to an associated object of type ValueSpecification". -/
def umlValuePin : ClassSpec where
  id := ⟨.uml, lcs% "ValuePin"⟩
  sec := lcs% "4.7.2.2.2"
  parent := some ⟨.uml, lcs% "InputPin"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "value"⟩, .required, .reference, .cls ⟨.uml, lcs% "ValueSpecification"⟩⟩]

/-- §4.7.2.2.3 `uml:OutputPin`. "It is derived from uml:Pin". -/
def umlOutputPin : ClassSpec where
  id := ⟨.uml, lcs% "OutputPin"⟩
  sec := lcs% "4.7.2.2.3"
  parent := some ⟨.uml, lcs% "Pin"⟩
  specializations := []
  props := []

/-- §4.7.3 `uml:ExecutableNode`. "It is derived from uml:ActivityNode" "and includes the following specializations: Action". -/
def umlExecutableNode : ClassSpec where
  id := ⟨.uml, lcs% "ExecutableNode"⟩
  sec := lcs% "4.7.3"
  parent := some ⟨.uml, lcs% "ActivityNode"⟩
  specializations := [lcs% "Action"]
  props := []

/-- §4.7.3.1 `uml:Action`. "It is derived from uml:ExecutableNode" "and includes the following specializations: InvocationAction".
"The output property is OPTIONAL and contains URI references to associated objects of type OutputPin".
"The input property is OPTIONAL and contains URI references to associated objects of type InputPin". -/
def umlAction : ClassSpec where
  id := ⟨.uml, lcs% "Action"⟩
  sec := lcs% "4.7.3.1"
  parent := some ⟨.uml, lcs% "ExecutableNode"⟩
  specializations := [lcs% "InvocationAction"]
  props := [⟨⟨.uml, lcs% "output"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "OutputPin"⟩⟩,
    ⟨⟨.uml, lcs% "input"⟩, .zeroOrMore, .reference, .cls ⟨.uml, lcs% "InputPin"⟩⟩]

/-- §4.7.3.1.1 `uml:InvocationAction`. "It is derived from uml:Action" "and includes the following specializations: CallAction". -/
def umlInvocationAction : ClassSpec where
  id := ⟨.uml, lcs% "InvocationAction"⟩
  sec := lcs% "4.7.3.1.1"
  parent := some ⟨.uml, lcs% "Action"⟩
  specializations := [lcs% "CallAction"]
  props := []

/-- §4.7.3.1.2 `uml:CallAction`. "It is derived from uml:InvocationAction" "and includes the following specializations: CallBehaviorAction". -/
def umlCallAction : ClassSpec where
  id := ⟨.uml, lcs% "CallAction"⟩
  sec := lcs% "4.7.3.1.2"
  parent := some ⟨.uml, lcs% "InvocationAction"⟩
  specializations := [lcs% "CallBehaviorAction"]
  props := []

/-- §4.7.3.1.3 `uml:CallBehaviorAction`. "It is derived from uml:CallAction".
"The behavior property is REQUIRED and contains a URI reference to an associated object of type Behavior". -/
def umlCallBehaviorAction : ClassSpec where
  id := ⟨.uml, lcs% "CallBehaviorAction"⟩
  sec := lcs% "4.7.3.1.3"
  parent := some ⟨.uml, lcs% "CallAction"⟩
  specializations := []
  props := [⟨⟨.uml, lcs% "behavior"⟩, .required, .reference, .cls ⟨.uml, lcs% "Behavior"⟩⟩]

/-- §4.8 `uml:ActivityEdge`. "It is derived from sbol:Identified" "and includes the following specializations: ControlFlow, ObjectFlow".
"The source property is REQUIRED and contains a URI reference to an associated object of type ActivityNode".
"The target property is REQUIRED and contains a URI reference to an associated object of type ActivityNode". -/
def umlActivityEdge : ClassSpec where
  id := ⟨.uml, lcs% "ActivityEdge"⟩
  sec := lcs% "4.8"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "ControlFlow", lcs% "ObjectFlow"]
  props := [⟨⟨.uml, lcs% "source"⟩, .required, .reference, .cls ⟨.uml, lcs% "ActivityNode"⟩⟩,
    ⟨⟨.uml, lcs% "target"⟩, .required, .reference, .cls ⟨.uml, lcs% "ActivityNode"⟩⟩]

/-- §4.8.1 `uml:ControlFlow`. "It is derived from uml:ActivityEdge". -/
def umlControlFlow : ClassSpec where
  id := ⟨.uml, lcs% "ControlFlow"⟩
  sec := lcs% "4.8.1"
  parent := some ⟨.uml, lcs% "ActivityEdge"⟩
  specializations := []
  props := []

/-- §4.8.2 `uml:ObjectFlow`. "It is derived from uml:ActivityEdge". -/
def umlObjectFlow : ClassSpec where
  id := ⟨.uml, lcs% "ObjectFlow"⟩
  sec := lcs% "4.8.2"
  parent := some ⟨.uml, lcs% "ActivityEdge"⟩
  specializations := []
  props := []

/-- §5.1 `labop:Protocol`. "It is derived from uml:Activity". -/
def labopProtocol : ClassSpec where
  id := ⟨.labop, lcs% "Protocol"⟩
  sec := lcs% "5.1"
  parent := some ⟨.uml, lcs% "Activity"⟩
  specializations := []
  props := []

/-- §5.2 `labop:Primitive`. "It is derived from uml:Behavior". -/
def labopPrimitive : ClassSpec where
  id := ⟨.labop, lcs% "Primitive"⟩
  sec := lcs% "5.2"
  parent := some ⟨.uml, lcs% "Behavior"⟩
  specializations := []
  props := []

/-- §5.3 `labop:BehaviorExecution`. "It is derived from prov:Activity" "and includes the following specializations: ProtocolExecution".
"The parameterValuePair property is OPTIONAL and contains URI references to associated objects of type ParameterValue".
"The consumedMaterial property is OPTIONAL and contains URI references to associated objects of type Material".
"The completedNormally property is REQUIRED and has a singleton value of type boolean". -/
def labopBehaviorExecution : ClassSpec where
  id := ⟨.labop, lcs% "BehaviorExecution"⟩
  sec := lcs% "5.3"
  parent := some ⟨.prov, lcs% "Activity"⟩
  specializations := [lcs% "ProtocolExecution"]
  props := [⟨⟨.labop, lcs% "parameterValuePair"⟩, .zeroOrMore, .reference, .cls ⟨.labop, lcs% "ParameterValue"⟩⟩,
    ⟨⟨.labop, lcs% "consumedMaterial"⟩, .zeroOrMore, .reference, .cls ⟨.labop, lcs% "Material"⟩⟩,
    ⟨⟨.labop, lcs% "completedNormally"⟩, .required, .value, .prim .boolean⟩]

/-- §5.3.1 `labop:ProtocolExecution`. "It is derived from labop:BehaviorExecution".
"The execution property is OPTIONAL and contains URI references to associated objects of type ActivityNodeExecution".
"The protocol property is REQUIRED and contains a URI reference to an associated object of type Protocol".
"The flow property is OPTIONAL and contains URI references to associated objects of type ActivityEdgeFlow". -/
def labopProtocolExecution : ClassSpec where
  id := ⟨.labop, lcs% "ProtocolExecution"⟩
  sec := lcs% "5.3.1"
  parent := some ⟨.labop, lcs% "BehaviorExecution"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "execution"⟩, .zeroOrMore, .reference, .cls ⟨.labop, lcs% "ActivityNodeExecution"⟩⟩,
    ⟨⟨.labop, lcs% "protocol"⟩, .required, .reference, .cls ⟨.labop, lcs% "Protocol"⟩⟩,
    ⟨⟨.labop, lcs% "flow"⟩, .zeroOrMore, .reference, .cls ⟨.labop, lcs% "ActivityEdgeFlow"⟩⟩]

/-- §5.4 `labop:ParameterValue`. "It is derived from sbol:Identified".
"The parameter property is REQUIRED and contains a URI reference to an associated object of type Parameter".
"The parameterValue property is REQUIRED and contains a URI reference to an associated object of type LiteralSpecification". -/
def labopParameterValue : ClassSpec where
  id := ⟨.labop, lcs% "ParameterValue"⟩
  sec := lcs% "5.4"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "parameter"⟩, .required, .reference, .cls ⟨.uml, lcs% "Parameter"⟩⟩,
    ⟨⟨.labop, lcs% "parameterValue"⟩, .required, .reference, .cls ⟨.uml, lcs% "LiteralSpecification"⟩⟩]

/-- §5.5 `labop:Material`. "It is derived from sbol:Identified".
"The amount property is REQUIRED and contains a URI reference to an associated object of type Measure".
"The specification property is REQUIRED and contains a URI reference to an associated object of type TopLevel". -/
def labopMaterial : ClassSpec where
  id := ⟨.labop, lcs% "Material"⟩
  sec := lcs% "5.5"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "amount"⟩, .required, .reference, .cls ⟨.om, lcs% "Measure"⟩⟩,
    ⟨⟨.labop, lcs% "specification"⟩, .required, .reference, .cls ⟨.sbol, lcs% "TopLevel"⟩⟩]

/-- §5.6 `labop:ActivityEdgeFlow`. "It is derived from sbol:Identified".
"The tokenSource property is REQUIRED and contains a URI reference to an associated object of type ActivityNodeExecution".
"The edge property is OPTIONAL and contains a URI reference to an associated object of type ActivityEdge".
"The edgeValue property is REQUIRED and contains a URI reference to an associated object of type Identified". -/
def labopActivityEdgeFlow : ClassSpec where
  id := ⟨.labop, lcs% "ActivityEdgeFlow"⟩
  sec := lcs% "5.6"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "tokenSource"⟩, .required, .reference, .cls ⟨.labop, lcs% "ActivityNodeExecution"⟩⟩,
    ⟨⟨.labop, lcs% "edge"⟩, .optional, .reference, .cls ⟨.uml, lcs% "ActivityEdge"⟩⟩,
    ⟨⟨.labop, lcs% "edgeValue"⟩, .required, .reference, .cls ⟨.sbol, lcs% "Identified"⟩⟩]

/-- §5.7 `labop:ActivityNodeExecution`. "It is derived from sbol:Identified" "and includes the following specializations: CallBehaviorExecution".
"The node property is REQUIRED and contains a URI reference to an associated object of type ActivityNode".
"The incomingFlow property is OPTIONAL and contains URI references to associated objects of type ActivityEdgeFlow". -/
def labopActivityNodeExecution : ClassSpec where
  id := ⟨.labop, lcs% "ActivityNodeExecution"⟩
  sec := lcs% "5.7"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "CallBehaviorExecution"]
  props := [⟨⟨.labop, lcs% "node"⟩, .required, .reference, .cls ⟨.uml, lcs% "ActivityNode"⟩⟩,
    ⟨⟨.labop, lcs% "incomingFlow"⟩, .zeroOrMore, .reference, .cls ⟨.labop, lcs% "ActivityEdgeFlow"⟩⟩]

/-- §5.7.1 `labop:CallBehaviorExecution`. "It is derived from labop:ActivityNodeExecution".
"The call property is REQUIRED and contains a URI reference to an associated object of type BehaviorExecution". -/
def labopCallBehaviorExecution : ClassSpec where
  id := ⟨.labop, lcs% "CallBehaviorExecution"⟩
  sec := lcs% "5.7.1"
  parent := some ⟨.labop, lcs% "ActivityNodeExecution"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "call"⟩, .required, .reference, .cls ⟨.labop, lcs% "BehaviorExecution"⟩⟩]

/-- §5.8 `labop:SampleCollection`. "It is derived from sbol:Identified" "and includes the following specializations: SampleArray, SampleMask". -/
def labopSampleCollection : ClassSpec where
  id := ⟨.labop, lcs% "SampleCollection"⟩
  sec := lcs% "5.8"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := [lcs% "SampleArray", lcs% "SampleMask"]
  props := []

/-- §5.8.1 `labop:SampleArray`. "It is derived from labop:SampleCollection".
"The contents property is REQUIRED and has a singleton value of type string".
"The containerType property is REQUIRED and has a singleton value of type URI". -/
def labopSampleArray : ClassSpec where
  id := ⟨.labop, lcs% "SampleArray"⟩
  sec := lcs% "5.8.1"
  parent := some ⟨.labop, lcs% "SampleCollection"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "contents"⟩, .required, .value, .prim .string⟩,
    ⟨⟨.labop, lcs% "containerType"⟩, .required, .value, .uri⟩]

/-- §5.8.2 `labop:SampleMask`. "It is derived from labop:SampleCollection".
"The source property is REQUIRED and contains a URI reference to an associated object of type SampleCollection".
"The mask property is REQUIRED and has a singleton value of type string". -/
def labopSampleMask : ClassSpec where
  id := ⟨.labop, lcs% "SampleMask"⟩
  sec := lcs% "5.8.2"
  parent := some ⟨.labop, lcs% "SampleCollection"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "source"⟩, .required, .reference, .cls ⟨.labop, lcs% "SampleCollection"⟩⟩,
    ⟨⟨.labop, lcs% "mask"⟩, .required, .value, .prim .string⟩]

/-- §5.9 `labop:SampleData`. "It is derived from sbol:Identified".
"The fromSamples property is REQUIRED and contains a URI reference to an associated object of type SampleCollection".
"The sampleDataValues property is REQUIRED and contains a URI reference to an associated object of type string". -/
def labopSampleData : ClassSpec where
  id := ⟨.labop, lcs% "SampleData"⟩
  sec := lcs% "5.9"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "fromSamples"⟩, .required, .reference, .cls ⟨.labop, lcs% "SampleCollection"⟩⟩,
    ⟨⟨.labop, lcs% "sampleDataValues"⟩, .required, .reference, .prim .string⟩]

/-- §5.10 `labop:ContainerSpec`. "It is derived from sbol:Identified".
"The prefixMap property is REQUIRED and has a singleton value of type string".
"The queryString property is REQUIRED and has a singleton value of type string". -/
def labopContainerSpec : ClassSpec where
  id := ⟨.labop, lcs% "ContainerSpec"⟩
  sec := lcs% "5.10"
  parent := some ⟨.sbol, lcs% "Identified"⟩
  specializations := []
  props := [⟨⟨.labop, lcs% "prefixMap"⟩, .required, .value, .prim .string⟩,
    ⟨⟨.labop, lcs% "queryString"⟩, .required, .value, .prim .string⟩]

/-- §4: the 49 imported UML classes, in document order. -/
def umlClasses : List ClassSpec :=
  [umlValueSpecification, umlLiteralSpecification, umlLiteralNull, umlLiteralString, umlLiteralInteger, umlLiteralBoolean, umlLiteralReal, umlLiteralIdentified, umlLiteralReference, umlExpression, umlTimeExpression, umlDuration, umlInterval, umlTimeInterval, umlDurationInterval, umlObservation, umlTimeObservation, umlDurationObservation, umlConstraint, umlIntervalConstraint, umlTimeConstraint, umlDurationConstraint, umlParameter, umlBehavior, umlActivity, umlOrderedPropertyValue, umlActivityNode, umlControlNode, umlInitialNode, umlFinalNode, umlFlowFinalNode, umlForkNode, umlJoinNode, umlMergeNode, umlDecisionNode, umlObjectNode, umlActivityParameterNode, umlPin, umlInputPin, umlValuePin, umlOutputPin, umlExecutableNode, umlAction, umlInvocationAction, umlCallAction, umlCallBehaviorAction, umlActivityEdge, umlControlFlow, umlObjectFlow]

/-- §5: the 14 LabOP classes, in document order. -/
def labopClasses : List ClassSpec :=
  [labopProtocol, labopPrimitive, labopBehaviorExecution, labopProtocolExecution, labopParameterValue, labopMaterial, labopActivityEdgeFlow, labopActivityNodeExecution, labopCallBehaviorExecution, labopSampleCollection, labopSampleArray, labopSampleMask, labopSampleData, labopContainerSpec]

end LeanSemanticWeb.Specs.LabOp
