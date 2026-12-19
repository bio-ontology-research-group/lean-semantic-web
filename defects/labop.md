# LabOP 1.0.0-alpha: defects found by the Lean translation, and tests on the reference implementation

## Summary

Target: Laboratory Open Protocol language (LabOP, formerly PAML), "Version 1.0.0-alpha", the
LaTeX source in Bioprotocols/labop-specification (commit 8bde3ce, 16 January 2023). The document
is a draft of a community specification, not a ratified standard; it uses RFC 2119 key words
throughout, and its class descriptions are generated from the ontology files of the
implementation as they were at the time.

36 defects (ids LABOP-1 to LABOP-36): 8 major, 28 minor.

- Major: a contradiction, a requirement that cannot be met or checked, or a gap that leaves a
  conforming writer and reader without a common reading, in normative text.
- Minor: a slip with a clear intended reading, an under-constrained rule, or an editorial fault.

Of the 8 major defects, 5 are contradictions (LABOP-1, 2, 5, 6, 7), 2 are gaps (LABOP-3, 8) and
1 is a wrong statement (LABOP-4). 24 defects have a Lean statement in
`LeanSemanticWeb/Specs/LabOp/DefectProofs.lean` (29 theorems); the other 12 are editorial and
are documented by the passage.

There is one implementation, `labop` 1.0a2 (Bioprotocols/labop, commit 2e2bd88, January 2024).
All 8 major defects were tested on it. Effects:

| Effect | Major defects |
|---|---|
| The implementation follows one of two contradictory statements | LABOP-1, 5 |
| The implementation departs from the text | LABOP-3, 4, 7, 8 |
| The implementation's own output fails the text while a run is in progress | LABOP-2 |
| The rule is not checked at all | LABOP-6 |

Prior knowledge: the text itself carries TODO notes for LABOP-1, LABOP-2 (in part), LABOP-4 and
LABOP-6 (in part). The specification repository has 20 issues; issue 12 ("Formulaic errors in
PAML property descriptions", open) concerns LABOP-26. No issue was found for the others.

Commands, versions and raw outputs: `tests/labop/`.

## Table

| Id | Section | Statement | Severity | Kind | Effect on the implementation |
|---|---|---|---|---|---|
| LABOP-1 | 5.6 | A control-flow record must not have a value, and `edgeValue` is REQUIRED; `edge` is OPTIONAL | major | contradictory | follows the table: every control-flow record gets a value |
| LABOP-2 | 5.3, 3.7.1 | An in-progress execution cannot be recorded: start time needs end time, `completedNormally` is REQUIRED and may never change | major | contradictory | in-progress record fails its own validation |
| LABOP-3 | 5.3, 3.7.1, 5.3.1 | "prov:type" is no property; nothing ties it to the REQUIRED `protocol` | major | ambiguous | no type value is written at all |
| LABOP-4 | 3.2 | Namespaces of the text are not those of the ontology (and the diagrams say `paml:`) | major | wrong | writes `http://bioprotocols.org/labop#`, `…/uml#` |
| LABOP-5 | 2.2, 3.1, 3.5 | Which properties own their value is stated nowhere; all 69 diagram arrows are open diamonds | major | contradictory | 36 properties own their value, known only from the ontology file |
| LABOP-6 | 5.8.1, 5.8.2, 5.9 | "Dimensions MUST be identical" for values that are strings of undecided format; `sampleDataValues` is "a URI reference … of type string" | major | contradictory / uncheckable | wrong dimensions and non-arrays accepted |
| LABOP-7 | 3.6.2, 3.1, 3.5, 5 | "The TopLevel classes defined in LabOP are Protocol and Primitive" against the derivation and the examples; SampleData and ContainerSpec have no place | major | contradictory | four TopLevel execution and behaviour classes plus ContainerSpec |
| LABOP-8 | 4.7.1.6, 4.8 | Decision nodes rely on guards; edges have no guard property | major | gap | uses `uml:guard`, a property absent from the text |
| LABOP-9 | 3.4 | Literal disjointness makes a class disjoint from its non-abstract parent | minor | contradictory | not tested (no reasoner involved) |
| LABOP-10 | 3.4, 5.3 | "No multiple inheritance … all unions" against BehaviorExecution from `prov:Activity` | minor | ambiguous | - |
| LABOP-11 | 3.2, 3.6.1, 3.7 | PROV namespace printed with `https` | minor | wrong | uses `http://www.w3.org/ns/prov#` |
| LABOP-12 | 3.1 | Prefix rule: string prefix or path prefix | minor | ambiguous | neither is enforced; the text's own forbidden example is accepted |
| LABOP-13 | 3.6.1 | Empty displayId satisfies the rule | minor | gap | rejected |
| LABOP-14 | 4.2, 4.3 | `firstEventValue`: three cardinalities, Boolean flags typed as object references | minor | ambiguous | wraps a LiteralBoolean in an OrderedPropertyValue |
| LABOP-15 | 2.3 | Five properties break the `hasName` convention | minor | inconsistent | - |
| LABOP-16 | 2.3 | The example properties do not exist | minor | wrong | - |
| LABOP-17 | 3.3, 3.7.1 | DateTime is not among the primitive types | minor | inconsistent | - |
| LABOP-18 | 4.1.5 | Interval bounds typed ValueSpecification | minor | under-constrained | - |
| LABOP-19 | 4.7.3.1 | "Ordered set" of pins without an order | minor | inconsistent | - |
| LABOP-20 | 5.5 | Material specification must be TopLevel; the example is a container | minor | contradictory | ContainerSpec made TopLevel |
| LABOP-21 | 5.6, 5.7 | Token source, edge and consumer are not related | minor | under-constrained | - |
| LABOP-22 | 3.5, 5.3 | Snapshots of a growing record "MUST be considered different versions" | minor | inconsistent | - |
| LABOP-23 | 4.4 | Values of `direction` not given | minor | gap | `http://bioprotocols.org/uml#in` / `#out` |
| LABOP-24 | 5.3 | "Non-optional" parameter not defined; several values per parameter left open | minor | ambiguous | - |
| LABOP-25 | 4, 5 | Wrong prefixes in running text (`prov:Activity`, `sbol:Constraint`, `sbol:one`, `sbol:sample`) | minor | editorial | - |
| LABOP-26 | 4, 5 | Type and description run together in all 79 property statements | minor | editorial, known | - |
| LABOP-27 | 4.1.1.2, 4.1.3 | Descriptions copied from another class | minor | editorial | - |
| LABOP-28 | 4.1.1.6, 4.1.1.7 | "child object" and "reference" swapped | minor | editorial | - |
| LABOP-29 | 4.7.1 | Lower-case "shall" | minor | ambiguous | - |
| LABOP-30 | 4.6 | OrderedPropertyValue has no description; index base | minor | gap | counts from 0; the text speaks of 1 and 2 |
| LABOP-31 | 5.10, 5.8.1 | ContainerSpec: self-reference; REQUIRED properties | minor | wrong | both properties optional |
| LABOP-32 | 5 | 13 TODO notes in normative descriptions | minor | editorial | - |
| LABOP-33 | title, README, figures | Version, date and name disagree | minor | editorial | - |
| LABOP-34 | 3.6, 3.7, 3.8 | Parents of imported classes missing; five properties announced, six listed | minor | gap | - |
| LABOP-35 | 3.7.1 | `sbol:URI`; "MAY have one or more" | minor | editorial | - |
| LABOP-36 | 4.2.2, 4.3.1.2 | "A single event … or … a second" with unbounded cardinality | minor | under-constrained | ontology limits both to 2 |

## Major defects

### LABOP-1: a control-flow record must have a value and must not have one

- Text, §5.6: "If the edge is a uml:ObjectFlow, then the value MUST be set. If the edge is a
  uml:ControlFlow, then the value MUST NOT be set." Property list of the same section: "The edge
  property is OPTIONAL …", "The edgeValue property is REQUIRED and contains a URI reference to an
  associated object of type Identified". The description ends with "TODO: correct the
  cardinality: edgeValue is supposed to be optional, not edge".
- Why: by §2.2 REQUIRED means exactly one value. A record of a token on a ControlFlow can satisfy
  the prose or the property list, never both. And a record with no edge is allowed, although the
  class "records one movement of a UML token along a uml:ActivityEdge".
- Lean: `labop_1_control_flow_record_impossible` (for every record whose edge is a ControlFlow,
  prose and table cannot both hold), `labop_1_record_without_edge_accepted`.
- Known: yes, by the TODO in the text; the generated ontology still has the cardinalities.
- Test (`run_execution.py`): 13 flow records. All 11 on a `uml:ControlFlow` carry one
  `edgeValue`, a `uml:LiteralString` with the text `uml.ControlFlow`; the 2 on a `uml:ObjectFlow`
  carry a `uml:LiteralBoolean`. The ontology file states `edgeValue` minimum 1 (no maximum) and
  `edge` maximum 1.
- Effect: the implementation follows the property list and invents a placeholder value, against
  the MUST NOT of the prose.

### LABOP-2: an execution in progress cannot be recorded

- Text, §5.3: "a BehaviorExecution can be used to record both the state of an in-progress
  execution as well as an execution that has completed. As a BehaviorExecution proceeds, all
  values of its properties are monotonic, i.e., they are only added to and never changed."
  "The completedNormally property is REQUIRED and has a singleton value of type boolean …
  set to true if the Behavior completed normally and false if there was some exception".
  §3.7.1, which BehaviorExecution inherits: "The startedAtTime property is OPTIONAL … If this
  property is present, then the endedAtTime property is REQUIRED." §5.3 also has "TODO: need to
  changing completedNormally to allow indication of an in-progress BehaviorExecution".
- Why: (a) a record that shows the start time must show the end time, which an execution in
  progress does not have; so the start cannot be recorded "as this becomes available". (b) The
  one REQUIRED value of `completedNormally` must be present from the first snapshot and may
  never change, so the outcome has to be written before it is known.
- Lean: `labop_2_in_progress_has_no_start`, `labop_2_completed_normally_fixed_from_the_start`.
- Known: (b) by the TODO; (a) not found.
- Test (`run_execution.py`, state captured while a primitive of the protocol was running): start
  time set, end time absent, `completedNormally` absent; the implementation's own validation
  reports "Too few values for property completed_normally. Expected 1, found 0". After the run
  all three are set.
- Effect: the record is invalid by the text (and by the implementation's validator) for the
  whole duration of a run.

### LABOP-3: "prov:type" does not exist, and nothing ties it to `protocol`

- Text, §5.3: "the prov:type field inherited from prov:Activity is used to indicate the
  uml:Behavior whose execution is being recorded. Precisely one value of prov:type MUST be a URI
  for a uml:Behavior." §3.7.1 gives prov:Activity "one or more type properties" without a
  namespace (in SBOL 3 it is `sbol:type`; PROV-O has no `prov:type`). §5.3.1: "The protocol
  property is REQUIRED … appears to be redundant with the use of prov:type …, and is likely to be
  deleted".
- Why: the property that carries the MUST is not identified; three candidates exist
  (`prov:type` as printed, `sbol:type`, `rdf:type`). For a ProtocolExecution two REQUIRED
  statements name the behaviour, and no rule says they agree.
- Lean: `labop_3_prov_type_not_defined`, `labop_3_protocol_and_type_may_disagree`.
- Known: the redundancy by the TODO; the missing property not found.
- Test (`run_execution.py`): the ProtocolExecution and both BehaviorExecution records have no
  `sbol:type` and no `prov:type`; their `rdf:type` values are the LabOP class and
  `sbol:TopLevel`. The ProtocolExecution has `labop:protocol`; a plain BehaviorExecution names
  its behaviour nowhere on the record itself.
- Effect: the implementation violates the MUST under every reading.

### LABOP-4: the namespaces of the text are not those in use

- Text, §3.2: "The LabOP namespace, which is http://bioprotocols.org/labop/v1#"; "a sibling
  namespace, http://bioprotocols.org/uml/v251#"; "The LabOP namespace MUST NOT be used for any
  entities or properties not defined in this specification." Above it, a note: "The actual
  ontology implementations aren't currently versioned correctly". The diagrams, by which "the
  LabOP data model is specified" (§2), label the classes `paml:`.
- Why: a file written to the text and a file written by the implementation share no class or
  property URI.
- Lean: `labop_4_namespaces_differ`.
- Known: yes, by the note.
- Test (`run_execution.py`, `diff_spec_ontology.py`): 27 objects typed in
  `http://bioprotocols.org/labop#`, 41 in `http://bioprotocols.org/uml#`, none in the namespaces
  of §3.2. The ontology also defines, in those namespaces, 4 classes that the text does not
  (Dataset, PrimitiveArray, SampleMap, SampleMetadata, with their properties) and 4 further
  properties on classes that the text does describe (`guard`, `activityCallEdge`,
  `activityCallNode`, `initial_contents`).
- Effect: no interoperability between the document and the only implementation.

### LABOP-5: ownership of child objects is undefined

- Text, §2.2: "filled diamonds indicate composite aggregation … in which the value of the
  association property MUST NOT exist independently of its owner"; "it is REQUIRED that the value
  of each composite aggregation property is a unique LabOP object". §3.1: "The URL of any child or
  nested object MUST use the following pattern: [parent]/[displayId]". §3.5: "any document
  containing an object also contains all of its child objects"; "a document containing an
  ProtocolExecution … is guaranteed to contain every ActivityEdgeFlow for the execution, but the
  document might not contain the Protocol that was executed."
- Why: four MUST-level rules depend on which properties are composite. Every property statement
  uses the same words ("contains a URI reference to an associated object"), and all 69
  association arrows in the diagram sources are open diamonds (`arrowtail=odiamond`), which §2.2
  defines as references. Taken as printed there are no children, which contradicts the examples
  of §3.1 and §3.5; no other source in the document settles it.
- Lean: `labop_5_ownership_undetermined` (with no owning property the document of an execution
  loses its flow records; with all references owning it must contain the protocol).
- Known: not found.
- Test (`diff_spec_ontology.py`): the ontology marks 36 properties as owning their value
  (`rdfs:subPropertyOf sbol:directlyComprises`), among them `flow`, `execution`, `node`, `edge`,
  `edgeValue`, and not `protocol`, `source`, `target`, `behavior`. `run_uris.py`: children get
  URLs `…/calibration_2018/InitialNode1`.
- Effect: the implementation has a definite answer that cannot be derived from the text.

### LABOP-6: dimension rules on values without dimensions; a string that is a URI reference

- Text, §5.8.2: "The dimensions of the mask MUST be identical to the dimensions of the source
  SampleCollection." §5.9: "The dimensions of the sampleDataValues MUST equal the dimensions of
  the SampleCollection linked with fromSamples." But `contents` and `mask` are each "a singleton
  value of type string" ("Currently set to string as a 'dummy' value that can serialize
  anything"; "format to be determined"), a SampleArray has no property for its dimensions, and
  "The sampleDataValues property is REQUIRED and contains a URI reference to an associated
  object of type string". §5.8.1 also says of the one string: "Wells may be … empty, in which
  case the contents should be null."
- Why: two MUST rules compare quantities that no property carries and no format defines, so
  they cannot be checked or met in an interoperable way. The statement for `sampleDataValues`
  cannot be satisfied as written.
- Lean: `labop_6_sample_data_values_unsatisfiable`, `labop_6_no_dimension_property`; the rules
  themselves on explicit arrays: `Samples.wellFormed`, `sampleDataOk`, and the stated
  consequences `mask_composition`, `mask_commutative`, `mask_idempotent` (these hold).
- Known: the open format by four TODO notes; the uncheckable MUST and the reference to a string
  not found.
- Test (`run_samples.py`): a mask of 2 values, a mask of 96 values and the mask "this is not an
  array" on a source of 4 samples are all accepted without a validation error; so are sample
  data "[0.1]" and "not an array". The implementation has `initial_contents` instead of
  `contents` (`SampleArray(contents=…)` is rejected) and writes a percent-encoded xarray JSON
  document. The ontology declares `sampleDataValues` twice, as object and as datatype property,
  both with range `xsd:string`.
- Effect: neither rule is enforced; the stored format is implementation-defined.

### LABOP-7: which classes are TopLevel

- Text, §3.6.2: "TopLevel objects are never nested inside of any other object as a child object.
  The TopLevel classes defined in LabOP are Protocol and Primitive." §5.3: BehaviorExecution "is
  derived from prov:Activity" (a TopLevel in SBOL 3). §3.1: "the run102 ProtocolExecution object
  cannot have a URL of …" under the rule for TopLevel URLs. §3.5 treats a ProtocolExecution as
  the unit of a document. §5.8 to §5.10: SampleCollection, SampleData and ContainerSpec are
  "derived from sbol:Identified".
- Why: the list of §3.6.2 omits BehaviorExecution and ProtocolExecution, which the derivation and
  two examples make TopLevel. SampleData and ContainerSpec are neither TopLevel nor the stated
  type of any property, so the text gives them no place in a document and no URL.
- Lean: `labop_7_top_level_classes`, `labop_7_classes_without_a_place`.
- Known: not found (a TODO in §5.5 mentions "non-TopLevel descriptions, such as a
  ContainerSpec").
- Test (`run_execution.py`, `diff_spec_ontology.py`): in the implementation Protocol, Primitive,
  BehaviorExecution, ProtocolExecution and ContainerSpec are TopLevel; the ontology derives
  ContainerSpec from `sbol:TopLevel` where the text says `sbol:Identified`. SampleArray,
  SampleMask and SampleData are not TopLevel; in `run_samples.py` they only obtain a URI once
  wrapped in a `uml:LiteralIdentified` (`…/pe/ParameterValue1/LiteralIdentified1/SampleArray1`).
- Effect: the implementation departs from the text for ContainerSpec and from the list for the
  execution classes.

### LABOP-8: decision nodes need guards that edges cannot have

- Text, §4.7.1.6: `decisionInput` is "A Behavior that is executed to provide an input to guard
  ValueSpecifications on ActivityEdges outgoing from the DecisionNode"; `decisionInputFlow`
  "provides a decision input value for the guards ValueSpecifications on ActivityEdges outgoing
  from the DecisionNode". §4.8: "This class includes the following properties: source, target."
- Why: the only construct for branching depends on a property that the document does not
  define; a protocol with a decision cannot be written from the text. §3.2 (applied to the
  sibling namespace) would forbid adding the property.
- Lean: `labop_8_no_guard_property`.
- Known: not found.
- Test (`run_execution.py`, `diff_spec_ontology.py`): the ontology has `uml:guard` (0..1, range
  ValueSpecification, owning); the two edges leaving the decision node carry guards
  `uml:LiteralBoolean` true and false.
- Effect: the implementation uses a property outside the text.

## Minor defects

Lean statements are named `labop_<n>_…` in `DefectProofs.lean`.

- **LABOP-9**, §3.4: "all LabOP classes are disjoint except with respect to their abstract parent
  classes". Nineteen classes have subclasses without being called abstract (BehaviorExecution,
  uml:Activity, FinalNode, InputPin, …), so the sentence makes ProtocolExecution disjoint from
  BehaviorExecution. The example in the same section shows the intended reading.
  Lean: `labop_9_disjoint_from_own_parent`. Related: §2.2 says abstract classes are italicised in
  the diagrams; the diagram sources set no italics.
- **LABOP-10**, §3.4: "LabOP does not use multiple inheritance … The same rules apply to the UML
  namespace, the SBOL namespace, and all unions thereof", while BehaviorExecution derives from a
  PROV class whose own parent the text does not give. Lean: `labop_10_behavior_execution_parent`.
- **LABOP-11**, §3.2, §3.6.1, §3.7: "https://www.w3.org/ns/prov#" three times; the namespace is
  `http://www.w3.org/ns/prov#`. §3 defers to SBOL in case of conflict, which gives the right
  one. Lean: `labop_11_prov_namespace`. Test: the implementation uses the `http` form.
- **LABOP-12**, §3.1: "A TopLevel object's URL MUST NOT be included as prefix for any other
  TopLevel object" forbids `…/calibration_2018b` next to `…/calibration_2018` if read on
  strings. Lean: `labop_12_prefix_rule_two_readings`. Test (`run_uris.py`): both
  `…/calibration_2018b` and the text's forbidden `…/calibration_2018/run102` are accepted.
- **LABOP-13**, §3.6.1: the empty string satisfies "composed of only alphanumeric or underscore
  characters and MUST NOT begin with a digit". Lean: `labop_13_empty_display_id`. Test: rejected.
- **LABOP-14**, §4.2.1, §4.2.2, §4.3.1.1, §4.3.1.2: `firstEventValue` is REQUIRED with one value
  for TimeObservation, OPTIONAL with one for TimeConstraint, OPTIONAL with many for the two
  Duration classes; its values are OrderedPropertyValue objects, whose `propertyValue` refers to
  an Identified, while the description speaks of true and false. Lean:
  `labop_14_first_event_value`. Test (`run_samples.py`): the timing extension stores
  `uml:LiteralBoolean` objects.
- **LABOP-15**, §2.3: `agent`, `parameter` (twice), `behavior`, `protocol` point to the class of
  the same name without `has`. Lean: `labop_15_naming_convention_not_followed`.
- **LABOP-16**, §2.3: `hasActivity`, `inputActivity` and `hasParameters`, used to explain the
  conventions, exist nowhere ("the Protocol class uses hasActivity to point to a Activity
  object"); no property of §4 or §5 starts with `has`. Lean:
  `labop_16_convention_examples_do_not_exist`.
- **LABOP-17**, §3.3 against §3.7.1: "a DateTime value" is not one of the five types "literal"
  denotes. Lean: `labop_17_date_time_not_a_primitive`.
- **LABOP-18**, §4.1.5.1, §4.1.5.2: bounds described as TimeExpression and Duration, typed
  ValueSpecification. Lean: `labop_18_interval_bounds_untyped`.
- **LABOP-19**, §4.7.3.1: "The ordered set of InputPins" as an unordered multi-valued property;
  §4.5 uses OrderedPropertyValue for the same need. Lean: `labop_19_pins_not_ordered`.
- **LABOP-20**, §5.5: specification "of type TopLevel" with the example "1 96-well flat-bottom
  microplate"; ContainerSpec is not TopLevel in the text. Lean:
  `labop_20_material_cannot_be_a_container`. The implementation resolves it by making
  ContainerSpec TopLevel (LABOP-7).
- **LABOP-21**, §5.6, §5.7: no rule says that the token source executed the edge's source node,
  that a consuming execution executed its target node, or that a flow is consumed once. Lean:
  `labop_21_incoherent_trace_not_excluded`.
- **LABOP-22**, §3.5 rule 4 against §5.3: two snapshots of a growing record have "the same
  identity but different property values" and so "MUST be considered different (possibly
  conflicting) versions". Lean: `labop_22_snapshots_are_conflicting_versions`.
- **LABOP-23**, §4.4: `direction` is a URI; no URI for in, out or return is given. Lean:
  `labop_23_any_direction_accepted`. Test: the implementation writes
  `http://bioprotocols.org/uml#out`.
- **LABOP-24**, §5.3: "every non-optional uml:Parameter … MUST have an associated parameter
  value"; non-optional is not defined (`lowerValue` is OPTIONAL, no default), and "TODO: are
  multiple values allowed". Lean: `labop_24_non_optional_undefined`.
- **LABOP-25**, §4 and §5: `prov:Activity` for `uml:Activity` (11 times, e.g. §4.5.1 "An
  prov:Activity coordinates and groups steps in a protocol"), `sbol:Constraint` for
  `uml:Constraint` (4), and the words "one" and "sample" set as `sbol:one` (9) and `sbol:sample`
  (5). The first two name real, different classes.
- **LABOP-26**, §4 and §5: every property statement runs the type into the description ("of
  type URISpecifies a set of …", "of type stringThe specified String value"). Known: issue 12.
- **LABOP-27**, §4.1.1.2: LiteralString carries the sentence of LiteralSpecification; §4.1.3:
  the properties of TimeExpression are described as those "of the Duration".
- **LABOP-28**, §4.1.1.6, §4.1.1.7: LiteralIdentified "is used for linking SBOL objects as a
  child object", LiteralReference "for embedding SBOL objects as a reference"; linking and
  embedding are exchanged.
- **LABOP-29**, §4.7.1: five requirements with lower-case "shall" ("A FinalNode shall not have
  outgoing ActivityEdges"); §2.1 defines the upper-case key words only. Lean: the example on
  `levelOf` in `Examples.lean`.
- **LABOP-30**, §4.6: OrderedPropertyValue has no description; whether indices start at 0 or 1,
  and whether they must differ, is open. §4.2 speaks of "firstEvent[i] … (where i is 1 or 2)".
  Test (`run_samples.py`): the implementation uses 0 and 1.
- **LABOP-31**, §5.10: queryString is "to be used to find matching containers in the
  ContainerSpec" (the object itself); prefixMap and queryString are REQUIRED. Test: both are
  optional in the ontology, and a ContainerSpec without them validates. §5.8.1: containerType
  is a bare URI, not a reference to a ContainerSpec.
- **LABOP-32**, §5: 13 TODO notes inside the normative class descriptions.
- **LABOP-33**: the title says "Version 1.0.0-alpha", the header "Version 1.0-alpha", the date
  "TBD, 2021"; the README calls the document PAML and its main file `paml.tex`; the diagrams
  use the prefix `paml:`.
- **LABOP-34**, §3.6.1: "includes the following properties: displayId, name, description,
  prov:wasDerivedFrom, and prov:wasGeneratedBy", followed by six items (hasMeasure). §3.6.3,
  §3.7, §3.8: the parents of Component, prov:Activity, Association, Agent and om:Measure are
  not given, although the section exists "to make this document more self-contained".
- **LABOP-35**, §3.7.1: "each of type sbol:URI" (elsewhere URI is a LabOP primitive); "MAY have
  one or more" is not one of the five cardinalities of §2.2.
- **LABOP-36**, §4.2.2, §4.3.1.2: durationObservationValue is 1 or more and firstEventValue any
  number, although the description allows "a single event … or … a second". Test
  (`diff_spec_ontology.py`): the ontology bounds both by 2.

## Not tested

- LABOP-9 and LABOP-10 (disjointness, inheritance): they would show in an OWL reasoner run over
  an ontology written to the text; the published ontology states no disjointness, so there is
  nothing to run.
- LABOP-15 to LABOP-18, 21, 22, 24 to 29, 32 to 35: nothing an implementation could do
  differently, or editorial.
- LABOP-24 on real behaviour (an execution with a required parameter left without a value): the
  execution engine was only run on protocols whose parameters all had values.
- The other repositories of the organisation (`labop-check`, `laboped`, the converters to
  Autoprotocol, Opentrons and Markdown in `labop_convert`) were not tested.
- No second implementation exists, so no divergence between implementations could be observed.
