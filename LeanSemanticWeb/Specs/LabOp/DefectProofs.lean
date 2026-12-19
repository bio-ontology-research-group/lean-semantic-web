import LeanSemanticWeb.Specs.LabOp.Examples
/-!
  LeanSemanticWeb.Specs.LabOp.DefectProofs

  Defect statements for the LabOP module. Identifiers `LABOP-n` are those of the report
  `defects/labop.md`. LABOP-1 to LABOP-8 are the major defects, the others minor.
-/

namespace LeanSemanticWeb.Specs.LabOp.DefectProofs
open LeanSemanticWeb.Specs.LabOp

/-! ## Major -/

/-- LABOP-1, §5.6: the prose says that the value of a control-flow record MUST NOT be set, the
property list that `edgeValue` is REQUIRED. No record of a token moving along a ControlFlow
satisfies both. -/
theorem labop_1_control_flow_record_impossible (f : FlowRecord) (h : f.edges = [.controlFlow]) :
    ¬ (flowProseOk f = true ∧ flowTableOk f = true) := by
  rcases f with ⟨es, vs, ts⟩
  simp only at h
  subst h
  cases vs <;> simp [flowProseOk, flowTableOk, Card.admits, Card.required]

/-- LABOP-1, §5.6, second half (the TODO in the text: "edgeValue is supposed to be optional, not
edge"): a record that names no edge at all satisfies the prose and the property list, although
it "records one movement of a UML token along a uml:ActivityEdge". -/
theorem labop_1_record_without_edge_accepted :
    let f : FlowRecord := ⟨[], [.ref (lcs% "ex:v")], [lcs% "ex:n"]⟩
    flowProseOk f = true ∧ flowTableOk f = true ∧ flowNamesEdge f = false := by decide

/-- LABOP-2, §5.3 with §3.7.1: a record that satisfies the stated cardinalities and the rule
"if startedAtTime is present, endedAtTime is REQUIRED" cannot show a start time while the
execution is in progress. -/
theorem labop_2_in_progress_has_no_start (r : ExecRecord) (ok : recordOk r = true)
    (h : inProgress r = true) : r.started = [] := by
  simp only [recordOk, startNeedsEnd, inProgress, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.isEmpty_iff] at ok h
  rcases ok with ⟨⟨_, hs⟩, _⟩
  rcases hs with hs | hs
  · exact hs
  · rw [h] at hs; simp at hs

/-- LABOP-2, §5.3: `completedNormally` is REQUIRED with one value and values "are only added to
and never changed", so the value an in-progress record must already carry is the final one:
whether the execution completes normally has to be recorded before it has completed. -/
theorem labop_2_completed_normally_fixed_from_the_start (r r' : ExecRecord)
    (ok : recordOk r = true) (ok' : recordOk r' = true) (g : grows r r' = true) :
    r'.completedNormally = r.completedNormally := by
  have h : completedCardOk r = true := by
    simp only [recordOk, Bool.and_eq_true] at ok; exact ok.2
  have h' : completedCardOk r' = true := by
    simp only [recordOk, Bool.and_eq_true] at ok'; exact ok'.2
  have gc : r.completedNormally.all (r'.completedNormally.contains ·) = true := by
    simp only [grows, Bool.and_eq_true] at g; exact g.1.1.1.2
  rcases hc : r.completedNormally with _ | ⟨b, _ | ⟨b₂, t⟩⟩ <;>
    rcases hc' : r'.completedNormally with _ | ⟨c, _ | ⟨c₂, t'⟩⟩ <;>
    simp_all [completedCardOk, Card.admits, Card.required]

/-- LABOP-3, §5.3: the "prov:type field inherited from prov:Activity" is the name of no property
in any class description, and it differs from the `type` property that §3.7.1 takes from SBOL. -/
theorem labop_3_prov_type_not_defined :
    (allStatements allClasses).all (fun cp => decide (cp.2.id ≠ ⟨.prov, lcs% "type"⟩)) = true ∧
    pActivityType.uri ≠ (⟨.prov, lcs% "type"⟩ : PropId).uri := by decide +kernel

/-- LABOP-3, §5.3.1: nothing relates the REQUIRED `protocol` of a ProtocolExecution to the one
behaviour that its type property must name; a record may name protocol A as its type and
protocol B as its `protocol`. -/
theorem labop_3_protocol_and_type_may_disagree :
    let r : ExecRecord := ⟨[lcs% "ex:A"], [], [], [true], [], [], []⟩
    recordOk r = true ∧ behaviorTypeOk (fun _ => true) r = true ∧
    protocolAgreesWithType (lcs% "ex:B") r = false := by decide

/-- The namespace of the ontology file that the reference implementation loads and writes. -/
def implLabopNS : URI := lcs% "http://bioprotocols.org/labop#"
def implUmlNS : URI := lcs% "http://bioprotocols.org/uml#"

/-- LABOP-4, §3.2: the namespaces of the text are not those of the ontology files, so the class
URI that the text gives for Protocol is not the one found in any file the implementation
writes. -/
theorem labop_4_namespaces_differ :
    labopNS ≠ implLabopNS ∧ umlNS ≠ implUmlNS ∧
    (cLabop (lcs% "Protocol")).uri ≠ implLabopNS ++ lcs% "Protocol" := by decide

/-- A ProtocolExecution with one flow record, and the protocol it executed. -/
def exProtocol : Obj := ⟨lcs% "ex:p", [cLabop (lcs% "Protocol")], []⟩
def exFlow : Obj := ⟨lcs% "ex:run/ActivityEdgeFlow1", [cLabop (lcs% "ActivityEdgeFlow")], []⟩
def exRun : Obj := ⟨lcs% "ex:run", [cLabop (lcs% "ProtocolExecution")],
  [(pLabop (lcs% "flow"), .ref exFlow.uri), (pLabop (lcs% "protocol"), .ref exProtocol.uri)]⟩

/-- LABOP-5, §2.2 with §3.5: the class descriptions state every association in the same words
("contains a URI reference to an associated object"), and every association arrow of the
diagram sources has an open diamond. If accordingly no property owns its value, the document
cut out for a ProtocolExecution loses its flow records, against "a document containing an
ProtocolExecution … is guaranteed to contain every ActivityEdgeFlow for the execution". If
every reference owns its value, the same document must contain the Protocol, against "the
document might not contain the Protocol that was executed". Which properties own their value
is stated nowhere. -/
theorem labop_5_ownership_undetermined :
    (subDocument (fun _ => false) [exProtocol, exFlow, exRun] [exRun.uri]).map (·.uri) = [exRun.uri] ∧
    (subDocument (fun _ => true) [exProtocol, exFlow, exRun] [exRun.uri]).map (·.uri)
      = [exProtocol.uri, exFlow.uri, exRun.uri] := by decide

/-- LABOP-6, §5.9: "The sampleDataValues property is REQUIRED and contains a URI reference to an
associated object of type string". Read as written, no value fits (a reference is not a string,
and no object has type string), so the statement can never be satisfied. -/
theorem labop_6_sample_data_values_unsatisfiable (d : Doc) (o : Obj) :
    (⟨pLabop (lcs% "sampleDataValues"), .required, .reference, .prim .string⟩ : PropSpec) ∈ labopSampleData.props ∧
    propOk allClasses d o ⟨pLabop (lcs% "sampleDataValues"), .required, .reference, .prim .string⟩ = false := by
  refine ⟨by decide, ?_⟩
  unfold propOk
  rcases o.values (pLabop (lcs% "sampleDataValues")) with _ | ⟨v, vs⟩
  · rfl
  · have : valueFits allClasses d .reference (.prim .string) v = false := by cases v <;> rfl
    simp [this]

/-- LABOP-6, §5.8.2 and §5.9: the two "dimensions MUST be identical/equal" rules speak of the
dimensions of a SampleArray, of a mask and of data values. A SampleArray has two properties,
neither a dimension; the mask and the contents are single strings. -/
theorem labop_6_no_dimension_property :
    labopSampleArray.props.map (fun p => (p.id.name, p.type))
      = [(lcs% "contents", .prim .string), (lcs% "containerType", .uri)] ∧
    labopSampleMask.props.map (fun p => (p.id.name, p.type))
      = [(lcs% "source", .cls (cLabop (lcs% "SampleCollection"))), (lcs% "mask", .prim .string)] := by
  decide

/-- LABOP-7, §3.6.2: "The TopLevel classes defined in LabOP are Protocol and Primitive." By the
stated derivations BehaviorExecution and ProtocolExecution are TopLevel too (through
`prov:Activity`), as §3.1 and §3.5 assume in their examples. -/
theorem labop_7_top_level_classes :
    (labopClasses.map (·.id)).filter isTopLevelClass
      = topLevelClassesStated ++ [cLabop (lcs% "BehaviorExecution"), cLabop (lcs% "ProtocolExecution")] := by
  decide +kernel

/-- LABOP-7, §5.9 and §5.10: SampleData and ContainerSpec are not TopLevel, and no property
statement names them (or a class they derive from, other than Identified itself) as the type of
its value. They have no stated place in a document. -/
theorem labop_7_classes_without_a_place :
    ((labopClasses ++ umlClasses).map (·.id)).filter (fun c =>
      !isTopLevelClass c && !(allStatements allClasses).any fun cp => match cp.2.type with
        | .cls t => isA allClasses c t && decide (t ≠ cIdentified)
        | _ => false)
      = [cLabop (lcs% "SampleData"), cLabop (lcs% "ContainerSpec")] := by decide +kernel

/-- LABOP-8, §4.7.1.6 with §4.8: the DecisionNode description relies on "guard
ValueSpecifications on ActivityEdges outgoing from the DecisionNode"; an ActivityEdge has a
source and a target, and no class has a property named guard. -/
theorem labop_8_no_guard_property :
    umlActivityEdge.props.map (·.id.name) = [lcs% "source", lcs% "target"] ∧
    (allStatements allClasses).all (fun cp => decide (cp.2.id.name ≠ lcs% "guard")) = true := by
  decide +kernel

/-! ## Minor -/

/-- LABOP-9, §3.4: read literally ("all LabOP classes are disjoint except with respect to their
abstract parent classes"), a class is disjoint from a parent that the text does not call
abstract. ProtocolExecution is derived from BehaviorExecution and disjoint from it; the same
holds for Protocol and uml:Activity. Nineteen classes have subclasses without being called
abstract. -/
theorem labop_9_disjoint_from_own_parent :
    isA allClasses (cLabop (lcs% "ProtocolExecution")) (cLabop (lcs% "BehaviorExecution")) = true ∧
    disjointLiteral (cLabop (lcs% "ProtocolExecution")) (cLabop (lcs% "BehaviorExecution")) = true ∧
    disjointLiteral (cLabop (lcs% "Protocol")) (cUml (lcs% "Activity")) = true ∧
    disjointIntended (cLabop (lcs% "Protocol")) (cUml (lcs% "Activity")) = false ∧
    (allClasses.filter fun c => !abstractInText.contains c.id &&
      allClasses.any fun d => d.parent == some c.id).length = 19 := by decide +kernel

/-- LABOP-10, §3.4: "LabOP does not use multiple inheritance", and "The same rules apply to …
all unions" of the namespaces. BehaviorExecution is derived from `prov:Activity`, while §3.6.1
says that all LabOP classes derive from `sbol:Identified`; the link is supplied only by SBOL
(the text does not state a parent for `prov:Activity`). -/
theorem labop_10_behavior_execution_parent :
    labopBehaviorExecution.parent = some cActivity ∧ cActivity.ns ≠ .sbol := by decide

/-- LABOP-11, §3.2, §3.6.1, §3.7: the PROV namespace is printed with `https`; PROV-O's namespace
is `http://www.w3.org/ns/prov#`. -/
theorem labop_11_prov_namespace : provNS ≠ lcs% "http://www.w3.org/ns/prov#" := by decide

/-- LABOP-12, §3.1 rule 2: read as a statement about strings, two TopLevel objects whose
displayIds are `calibration_2018` and `calibration_2018b` conflict; read by path segments, as in
the example, they do not. -/
theorem labop_12_prefix_rule_two_readings :
    prefixConflictLiteral Examples.igemProtocol (Examples.igemProtocol ++ lcs% "b") = true ∧
    prefixConflictPath Examples.igemProtocol (Examples.igemProtocol ++ lcs% "b") = false := by decide

/-- LABOP-13, §3.6.1: the rule on displayId admits the empty string, which gives a child URL
that ends in `/`. -/
theorem labop_13_empty_display_id :
    validDisplayId [] = true ∧ childUrl (lcs% "ex:p") [] = lcs% "ex:p/" := by decide

/-- LABOP-14, §4.2, §4.3: `firstEventValue` is stated four times with three different
cardinalities, and its values are OrderedPropertyValue objects whose `propertyValue` is a
reference to an Identified object, while the description speaks of true and false. -/
theorem labop_14_first_event_value :
    firstEventStatements.map (fun cp => (cp.1.name, cp.2.card)) =
      [(lcs% "TimeObservation", .required), (lcs% "DurationObservation", .zeroOrMore),
       (lcs% "TimeConstraint", .optional), (lcs% "DurationConstraint", .zeroOrMore)] ∧
    firstEventStatements.all (fun cp => decide (cp.2.type = .cls (cUml (lcs% "OrderedPropertyValue")))) = true ∧
    umlOrderedPropertyValue.props.map (fun p => (p.id.name, p.kind, p.type)) =
      [(lcs% "propertyValue", .reference, .cls cIdentified), (lcs% "indexValue", .value, .prim .integer)] := by
  decide +kernel

/-- LABOP-15, §2.3: "When a property is pointing to a class using the same name, it uses the
hasName convention". Five properties are named like the class they point to without `has`. -/
theorem labop_15_naming_convention_not_followed :
    ((allStatements allClasses).filter fun cp => match cp.2.type with
      | .cls t => (match cp.2.id.name, t.name with
          | a :: as, b :: bs => a.toUpper == b && as == bs
          | _, _ => false)
      | _ => false).map (fun cp => (cp.1.name, cp.2.id.name)) =
    [(lcs% "Association", lcs% "agent"), (lcs% "ActivityParameterNode", lcs% "parameter"),
     (lcs% "CallBehaviorAction", lcs% "behavior"), (lcs% "ProtocolExecution", lcs% "protocol"),
     (lcs% "ParameterValue", lcs% "parameter")] := by decide +kernel

/-- LABOP-16, §2.3: the properties used to explain the naming conventions (`hasActivity`,
`inputActivity`, `hasParameters`) are properties of no class; no property of §4 or §5 starts
with `has`. -/
theorem labop_16_convention_examples_do_not_exist :
    (allStatements allClasses).all (fun cp =>
      !([lcs% "hasActivity", lcs% "inputActivity", lcs% "hasParameters"].contains cp.2.id.name)) = true ∧
    (allStatements (umlClasses ++ labopClasses)).all (fun cp => !(lcs% "has").isPrefixOf cp.2.id.name) = true := by
  decide +kernel

/-- LABOP-17, §3.3 with §3.7.1: startedAtTime and endedAtTime contain "a DateTime value";
DateTime is not one of the five primitive types to which §3.3 limits literals. -/
theorem labop_17_date_time_not_a_primitive :
    Prim.all.all (fun p => decide (p.datatype ≠ xsdNS ++ lcs% "dateTime")) = true ∧
    (Value.lit (xsdNS ++ lcs% "dateTime") (lcs% "2021-01-01T00:00:00Z")).isLiteral = false := by decide

/-- LABOP-18, §4.1.5: the bounds of a TimeInterval "refer to the TimeExpression" and those of a
DurationInterval to "the Duration", but all four are typed ValueSpecification, so that a
TimeInterval bounded by Durations is accepted. -/
theorem labop_18_interval_bounds_untyped :
    (umlTimeInterval.props ++ umlDurationInterval.props).all
      (fun p => decide (p.type = .cls (cUml (lcs% "ValueSpecification")))) = true := by decide

/-- LABOP-19, §4.7.3.1: "The ordered set of InputPins" and "The ordered set of OutputPins" are
plain multi-valued references, while §4.5 orders the parameters of a Behavior through
OrderedPropertyValue. The order of pins is not represented. -/
theorem labop_19_pins_not_ordered :
    umlAction.props.map (fun p => (p.id.name, p.type)) =
      [(lcs% "output", .cls (cUml (lcs% "OutputPin"))), (lcs% "input", .cls (cUml (lcs% "InputPin")))] ∧
    (umlBehavior.props.filter fun p => decide (p.id.name = lcs% "ownedParameter")).map (·.type) =
      [.cls (cUml (lcs% "OrderedPropertyValue"))] := by decide

/-- LABOP-20, §5.5: a Material's `specification` must be a TopLevel, and the section's own example
is "1 96-well flat-bottom microplate", which §5.10 describes with a ContainerSpec; ContainerSpec
is not a TopLevel (the TODO of §5.5 says so). -/
theorem labop_20_material_cannot_be_a_container :
    (labopMaterial.props.filter fun p => decide (p.id.name = lcs% "specification")).map (·.type) = [.cls cTopLevel] ∧
    isTopLevelClass (cLabop (lcs% "ContainerSpec")) = false := by decide +kernel

/-- LABOP-21, §5.6, §5.7: a trace in which a flow's token source did not execute the source node
of the edge, and in which one flow record is consumed by two executions, breaks no stated
rule; the two coherence conditions that the wording suggests are not required. -/
theorem labop_21_incoherent_trace_not_excluded :
    let execs : List NodeExecRecord :=
      [⟨lcs% "ex:e1", lcs% "ex:nodeA", [], none⟩, ⟨lcs% "ex:e2", lcs% "ex:nodeB", [lcs% "ex:f1"], none⟩,
       ⟨lcs% "ex:e3", lcs% "ex:nodeC", [lcs% "ex:f1"], none⟩]
    let flows : List FlowLink := [⟨lcs% "ex:f1", lcs% "ex:e2", lcs% "ex:nodeA", lcs% "ex:nodeB"⟩]
    traceCoherent execs flows = false ∧ flowsConsumedOnce execs = false := by decide

/-- LABOP-22, §3.5 rule 4 with §5.3: two snapshots of one in-progress BehaviorExecution have the
same identity and different property values, so they "MUST be considered different (possibly
conflicting) versions", although §5.3 presents the later one as the earlier one grown. -/
theorem labop_22_snapshots_are_conflicting_versions :
    let early : Obj := ⟨lcs% "ex:run", [cLabop (lcs% "BehaviorExecution")], []⟩
    let late : Obj := ⟨lcs% "ex:run", [cLabop (lcs% "BehaviorExecution")],
      [(pLabop (lcs% "consumedMaterial"), .ref (lcs% "ex:run/Material1"))]⟩
    differentVersions early late = true ∧ mayMerge early late = false := by decide

/-- LABOP-23, §4.4: `direction` is "REQUIRED and has a singleton value of type URI"; the text
names no URI for in or out, so any URI satisfies the statement. -/
theorem labop_23_any_direction_accepted (d : Doc) (u : URI) :
    (umlParameter.props.filter fun p => decide (p.id.name = lcs% "direction")).map (fun p => (p.kind, p.type))
      = [(.value, .uri)] ∧
    valueFits allClasses d .value .uri (.ref u) = true := ⟨by decide, rfl⟩

/-- LABOP-24, §5.3: which parameters are "non-optional" is not defined (`lowerValue` is itself
OPTIONAL and no default is given). With a parameter that has no `lowerValue`, a record without
parameter values is acceptable under one reading and a violation under the other. -/
theorem labop_24_non_optional_undefined :
    let r : ExecRecord := ⟨[], [], [], [true], [], [], []⟩
    requiredParametersOk [lcs% "ex:p/Parameter1"] (fun _ => false) r = true ∧
    requiredParametersOk [lcs% "ex:p/Parameter1"] (fun _ => true) r = false ∧
    (umlParameter.props.filter fun p => decide (p.id.name = lcs% "lowerValue")).map (·.card) = [.optional] := by
  decide

end LeanSemanticWeb.Specs.LabOp.DefectProofs
