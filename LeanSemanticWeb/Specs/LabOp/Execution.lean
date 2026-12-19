import LeanSemanticWeb.Specs.LabOp.Uml
/-!
  LeanSemanticWeb.Specs.LabOp.Execution

  §5 "LabOP Data Model": the requirements stated in the prose of the class descriptions.

  * §5.3 BehaviorExecution: the type that names the behaviour, times, the agent, monotonic
    growth of an in-progress record, parameter values, consumed materials;
  * §5.3.1 ProtocolExecution, §5.6 ActivityEdgeFlow, §5.7 ActivityNodeExecution,
    §5.7.1 CallBehaviorExecution;
  * §5.8 sample collections and masks, §5.9 SampleData.

  Records are abstracted from documents so that each rule can be stated on exactly the fields it
  mentions.
-/

namespace LeanSemanticWeb.Specs.LabOp

def cLabop (n : Str) : ClassId := ⟨.labop, n⟩
def pLabop (n : Str) : PropId := ⟨.labop, n⟩

/-! ## §5.3 BehaviorExecution -/

/-- The fields of a `labop:BehaviorExecution` that the prose of §5.3 and §3.7.1 constrains. -/
structure ExecRecord where
  /-- values of the type property "inherited from prov:Activity" -/
  types : List URI
  /-- `prov:startedAtTime` values -/
  started : List Str
  /-- `prov:endedAtTime` values -/
  ended : List Str
  /-- `labop:completedNormally` values -/
  completedNormally : List Bool
  /-- (parameter, value) pairs of the `parameterValuePair` objects -/
  parameterValues : List (URI × Value)
  /-- (specification, amount) pairs of the `consumedMaterial` objects -/
  consumed : List (URI × Nat)
  /-- agents recorded through `prov:qualifiedAssociation` -/
  agents : List URI
  deriving DecidableEq, Repr

/-- §5.3 "Precisely one value of prov:type MUST be a URI for a uml:Behavior." Which URIs name
behaviours is an input. -/
def behaviorTypeOk (isBehavior : URI → Bool) (r : ExecRecord) : Bool :=
  (r.types.filter isBehavior).length == 1

/-- §5.3 "The prov:startedAtTime and prov:endedAtTime fields SHOULD be used to record timing
information as this becomes available": each has at most one value (§3.7.1, OPTIONAL). -/
def timesCardOk (r : ExecRecord) : Bool :=
  Card.optional.admits r.started.length && Card.optional.admits r.ended.length

/-- §3.7.1 "If this property is present, then the endedAtTime property is REQUIRED", which a
BehaviorExecution inherits from `prov:Activity`. -/
def startNeedsEnd (r : ExecRecord) : Bool := r.started.isEmpty || !r.ended.isEmpty

/-- §5.3 "the entity carrying out the execution SHOULD be recorded as a prov:Agent indicated using
a prov:Association." -/
def agentRecorded (r : ExecRecord) : Bool := !r.agents.isEmpty

/-- §5.3 "The completedNormally property is REQUIRED and has a singleton value of type
boolean". -/
def completedCardOk (r : ExecRecord) : Bool := Card.required.admits r.completedNormally.length

/-- §5.3 "As a BehaviorExecution proceeds, all values of its properties are monotonic, i.e., they
are only added to and never changed": every value of the earlier record is a value of the later
one. -/
def grows (r r' : ExecRecord) : Bool :=
  r.types.all (r'.types.contains ·) && r.started.all (r'.started.contains ·) &&
  r.ended.all (r'.ended.contains ·) &&
  r.completedNormally.all (r'.completedNormally.contains ·) &&
  r.parameterValues.all (r'.parameterValues.contains ·) &&
  r.consumed.all (r'.consumed.contains ·) && r.agents.all (r'.agents.contains ·)

/-- §5.3 "a BehaviorExecution can be used to record both the state of an in-progress execution
as well as an execution that has completed". An execution that has not ended has no end time to
record. -/
def inProgress (r : ExecRecord) : Bool := r.ended.isEmpty

/-- The requirements on a record that do not depend on the behaviour: the cardinalities of
§5.3 and §3.7.1 and the start/end rule. -/
def recordOk (r : ExecRecord) : Bool :=
  timesCardOk r && startNeedsEnd r && completedCardOk r

/-- §5.3 parameterValuePair: "every non-optional uml:Parameter for the uml:Behavior MUST have an
associated parameter value." The text does not say which parameters are non-optional; the test
is an input. -/
def requiredParametersOk (params : List URI) (nonOptional : URI → Bool) (r : ExecRecord) : Bool :=
  params.all fun p => !nonOptional p || r.parameterValues.any fun pv => decide (pv.1 = p)

/-- §5.3 "Any uml:Parameter that is not listed is assumed to have had no value assigned." -/
def valuesOf (r : ExecRecord) (p : URI) : List Value :=
  (r.parameterValues.filter fun pv => decide (pv.1 = p)).map (·.2)

/-- §5.3 consumedMaterial: "the list of materials SHOULD NOT contain two materials with the same
specification." -/
def consolidated (r : ExecRecord) : Bool := decide ((r.consumed.map (·.1)).Nodup)

/-- §5.3 "consuming 5.0 mL of PBS and 2.0 mL of PBS should be recorded as consuming 7.0 mL of
PBS": add the amounts of materials with the same specification (amounts in one unit). -/
def consolidateAux : Nat → List (URI × Nat) → List (URI × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, (s, a) :: rest =>
    let same := rest.filter fun m => decide (m.1 = s)
    let other := rest.filter fun m => !decide (m.1 = s)
    (s, a + (same.map (·.2)).foldl (· + ·) 0) :: consolidateAux n other

@[inherit_doc consolidateAux]
def consolidate (l : List (URI × Nat)) : List (URI × Nat) := consolidateAux l.length l

/-! ## §5.3.1 ProtocolExecution -/

/-- §5.3.1 "The protocol property is REQUIRED … This property appears to be redundant with the use
of prov:type specified by BehaviorExecution": the two agree when the protocol is the behaviour
named by the type property. The text does not require it. -/
def protocolAgreesWithType (protocol : URI) (r : ExecRecord) : Bool := r.types.contains protocol

/-! ## §5.6 ActivityEdgeFlow, §5.7 ActivityNodeExecution -/

/-- §4.8.1, §4.8.2 The two kinds of activity edge. -/
inductive EdgeKind where
  | controlFlow | objectFlow
  deriving DecidableEq, Repr

/-- The fields of a `labop:ActivityEdgeFlow`: the kinds of the edges it names (`labop:edge`), its
`edgeValue` values and its `tokenSource` values. -/
structure FlowRecord where
  edges : List EdgeKind
  values : List Value
  tokenSources : List URI
  deriving DecidableEq, Repr

/-- §5.6 prose: "If the edge is a uml:ObjectFlow, then the value MUST be set. If the edge is a
uml:ControlFlow, then the value MUST NOT be set." -/
def flowProseOk (f : FlowRecord) : Bool :=
  f.edges.all fun k => match k with
    | .objectFlow => !f.values.isEmpty
    | .controlFlow => f.values.isEmpty

/-- §5.6 property statements: tokenSource REQUIRED, edge OPTIONAL, edgeValue REQUIRED. -/
def flowTableOk (f : FlowRecord) : Bool :=
  Card.required.admits f.tokenSources.length && Card.optional.admits f.edges.length &&
  Card.required.admits f.values.length

/-- §5.6 "An ActivityEdgeFlow records one movement of a UML token along a uml:ActivityEdge": the
record names an edge. -/
def flowNamesEdge (f : FlowRecord) : Bool := f.edges.length == 1

/-- §5.7 An `ActivityNodeExecution`: the node executed and the flows that "delivered a token
consumed during the execution". -/
structure NodeExecRecord where
  uri : URI
  node : URI
  incoming : List URI
  /-- §5.7.1 `call`, for a CallBehaviorExecution -/
  call : Option URI
  deriving DecidableEq, Repr

/-- An `ActivityEdgeFlow` with the edge's end points resolved. -/
structure FlowLink where
  uri : URI
  tokenSource : URI
  edgeSource : URI
  edgeTarget : URI
  deriving DecidableEq, Repr

/-- What "the ActivityNodeExecution that produced the token" (§5.6) and "an ActivityEdgeFlow that
delivered a token consumed during the execution of the uml:ActivityNode" (§5.7) suggest, and the
text does not state: the token source executed the edge's source node, and a consuming execution
executed the edge's target node. -/
def traceCoherent (execs : List NodeExecRecord) (flows : List FlowLink) : Bool :=
  (flows.all fun f => execs.any fun e => decide (e.uri = f.tokenSource) && decide (e.node = f.edgeSource)) &&
  (execs.all fun e => e.incoming.all fun u => flows.any fun f => decide (f.uri = u) && decide (f.edgeTarget = e.node))

/-- §5.6 "records one movement of a UML token": a flow is consumed by at most one execution.
Suggested by the wording, not stated. -/
def flowsConsumedOnce (execs : List NodeExecRecord) : Bool :=
  decide ((execs.flatMap (·.incoming)).Nodup)

/-! ## §5.8 SampleCollection, §5.9 SampleData -/

/-- §5.8 "There are two types of SampleCollection. A SampleArray specifies an n-dimensional
rectangular array of samples … A SampleMask specifies a subset of a SampleCollection by means of
an array of Boolean values". Arrays are given by their dimensions; the Boolean array of a mask
is given flattened, together with the dimensions it claims. (The specification gives both
arrays as strings whose format is "to be determined".) -/
inductive Samples where
  | array (dims : List Nat)
  | mask (source : Samples) (dims : List Nat) (bits : List Bool)
  deriving DecidableEq, Repr

/-- §5.8.2 "the dimensions of a masked subset are not reduced, but remain the same as the original
SampleArray". -/
def Samples.dims : Samples → List Nat
  | .array ds => ds
  | .mask s _ _ => s.dims

/-- Number of positions of an array with the given dimensions. -/
def positions (ds : List Nat) : Nat := ds.foldl (· * ·) 1

/-- §5.8.2 "The dimensions of the mask MUST be identical to the dimensions of the source
SampleCollection." -/
def Samples.wellFormed : Samples → Bool
  | .array _ => true
  | .mask s ds bits => s.wellFormed && decide (ds = s.dims) && bits.length == positions ds

/-- §5.8.2 "true values indicate that a sample is included and false values indicate that it is
excluded": which positions of the underlying array a collection includes. -/
def Samples.included : Samples → List Bool
  | .array ds => List.replicate (positions ds) true
  | .mask s _ bits => List.zipWith (· && ·) s.included bits

/-- §5.8.2 "mask1 AND mask2". -/
def maskAnd (m₁ m₂ : List Bool) : List Bool := List.zipWith (· && ·) m₁ m₂

theorem zipWith_and_assoc (a b c : List Bool) :
    List.zipWith (· && ·) (List.zipWith (· && ·) a b) c =
    List.zipWith (· && ·) a (List.zipWith (· && ·) b c) := by
  induction a generalizing b c with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      cases c with
      | nil => simp
      | cons z zs => simp [ih, Bool.and_assoc]

/-- §5.8.2 "SampleMask(source=SampleMask(source=X,mask=mask1),mask=mask2) is equivalent to
SampleMask(source=X,mask=mask1 AND mask2)". -/
theorem mask_composition (x : Samples) (ds : List Nat) (m₁ m₂ : List Bool) :
    (Samples.mask (.mask x ds m₁) ds m₂).included = (Samples.mask x ds (maskAnd m₁ m₂)).included := by
  simp [Samples.included, maskAnd, zipWith_and_assoc]

theorem zipWith_and_comm (a b : List Bool) :
    List.zipWith (· && ·) a b = List.zipWith (· && ·) b a := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys => simp [ih, Bool.and_comm]

/-- §5.8.2 "Note that this implies masks are commutative": the order of two masks does not
matter. -/
theorem mask_commutative (x : Samples) (ds : List Nat) (m₁ m₂ : List Bool) :
    (Samples.mask (.mask x ds m₁) ds m₂).included = (Samples.mask (.mask x ds m₂) ds m₁).included := by
  simp only [Samples.included, zipWith_and_assoc]
  rw [zipWith_and_comm m₁ m₂]

theorem zipWith_and_self (a : List Bool) : List.zipWith (· && ·) a a = a := by
  induction a with
  | nil => rfl
  | cons x xs _ => simp

/-- §5.8.2 "… and idempotent": applying the same mask twice is applying it once. -/
theorem mask_idempotent (x : Samples) (ds : List Nat) (m : List Bool) :
    (Samples.mask (.mask x ds m) ds m).included = (Samples.mask x ds m).included := by
  simp only [Samples.included, zipWith_and_assoc, zipWith_and_self]

/-- §5.9 "The dimensions of the sampleDataValues MUST equal the dimensions of the
SampleCollection linked with fromSamples." -/
def sampleDataOk (valueDims : List Nat) (s : Samples) : Bool := decide (valueDims = s.dims)

/-- §5.8.1 "Wells may be full, in which case the contents property should contain a URI to a
description of the sample, or empty, in which case the contents should be null": the contents
of an array position by position. (The property itself is one string, §5.8.1.) -/
abbrev Contents := List (Option URI)

/-- §5.8.1 The contents cover the array. -/
def contentsOk (ds : List Nat) (c : Contents) : Bool := c.length == positions ds

end LeanSemanticWeb.Specs.LabOp
