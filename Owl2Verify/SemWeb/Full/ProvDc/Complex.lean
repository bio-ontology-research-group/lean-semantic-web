import Owl2Verify.SemWeb.Full.ProvDc.Direct

/-!
  Owl2Verify.SemWeb.Full.ProvDc.Complex

  PROV-DC Sections 3.3 (complex mappings), 3.4 (cleanup) and 3.6 (mapping from PROV to DC): the
  SPARQL CONSTRUCT queries as data, and an interpreter for CONSTRUCT queries whose WHERE clause is
  a basic graph pattern.

  Modelling notes.
  * SPARQL is delegated to SPARQL 1.1 Query; only what these queries use is modelled: basic graph
    pattern matching (all solutions, in graph order) and template instantiation (SPARQL 1.1 Query
    16.2: one copy of the template per solution, blank nodes of the template fresh for each
    solution, triples with an unbound variable or that are not valid RDF left out). The result
    graph is a list without duplicate triples.
  * The queries are transcribed as the triples they evidently denote. Several are not valid SPARQL
    as printed (missing or extra `;` / `.`, Observation 7); this is recorded, not reproduced.
    Anonymous `[ ... ]` nodes become labelled template blank nodes (`assoc`, `role`, `gen`).
  * Fresh blank nodes of solution `i` are `Node.bnode (base + i) label`, where `base` is one more
    than the largest blank-node number of the input graph.
-/

namespace Owl2Verify.SemWeb.Full.ProvDc

/-! ## CONSTRUCT queries -/

/-- Template / pattern terms: a variable, a template blank node, or a constant. -/
inductive TNode where
  | var (v : String)
  | bn (label : String)
  | const (n : Node)
deriving DecidableEq, Repr

abbrev TTriple := TNode × TNode × TNode

/-- A CONSTRUCT query with a basic graph pattern as WHERE clause. -/
structure Construct where
  template : List TTriple
  pattern : List TTriple
deriving Repr

abbrev Binding := List (String × Node)

def Binding.get (b : Binding) (v : String) : Option Node := (b.find? (·.1 == v)).map (·.2)

/-- Bind a variable, or check an existing binding. -/
def bindVar (b : Binding) (v : String) (n : Node) : Option Binding :=
  match b.get v with
  | some m => if m = n then some b else none
  | none => some ((v, n) :: b)

/-- Match one pattern term against a node (pattern blank nodes act as variables, SPARQL 1.1
Query 18.4: blank nodes in a basic graph pattern are like non-distinguished variables). -/
def matchNode (b : Binding) : TNode → Node → Option Binding
  | .const c, n => if c = n then some b else none
  | .var v, n => bindVar b v n
  | .bn l, n => bindVar b ("_:" ++ l) n

def matchTriple (b : Binding) (p : TTriple) (t : Triple) : Option Binding := do
  let b ← matchNode b p.1 t.1
  let b ← matchNode b p.2.1 t.2.1
  matchNode b p.2.2 t.2.2

/-- All solutions of a basic graph pattern over a graph. -/
def evalBGP (G : Graph) : List TTriple → List Binding
  | [] => [[]]
  | p :: ps => (evalBGP G ps).flatMap fun b => G.filterMap fun t => matchTriple b p t

/-- Largest blank-node number in a graph. -/
def maxBnode (G : Graph) : Nat :=
  G.foldl (fun m t =>
    let f : Node → Nat := fun n => match n with | .bnode k _ => k | _ => 0
    max m (max (f t.1) (max (f t.2.1) (f t.2.2)))) 0

/-- Instantiate a template term for solution number `k`. -/
def instNode (b : Binding) (k : Nat) : TNode → Option Node
  | .const c => some c
  | .var v => b.get v
  | .bn l => some (.bnode k l)

/-- A triple is valid RDF: the subject is not a literal and the predicate is an IRI. -/
def validRdf (t : Triple) : Bool :=
  (match t.1 with | .lit _ _ => false | _ => true) &&
  (match t.2.1 with | .iri _ => true | _ => false)

def instTriple (b : Binding) (k : Nat) (t : TTriple) : Option Triple := do
  let s ← instNode b k t.1
  let p ← instNode b k t.2.1
  let o ← instNode b k t.2.2
  if validRdf (s, p, o) then some (s, p, o) else none

/-- Instantiate the template for solutions numbered from `k`. -/
def instAll (tmpl : List TTriple) : Nat → List Binding → Graph
  | _, [] => []
  | k, b :: bs => tmpl.filterMap (instTriple b k) ++ instAll tmpl (k + 1) bs

/-- Run a CONSTRUCT query, keeping only solutions accepted by `keep` (a FILTER; `fun _ => true`
for the queries as printed). -/
def Construct.runIf (q : Construct) (keep : Binding → Bool) (G : Graph) : Graph :=
  addNew [] (instAll q.template (maxBnode G + 1) ((evalBGP G q.pattern).filter keep))

/-- Run a CONSTRUCT query as printed. -/
def Construct.run (q : Construct) (G : Graph) : Graph := q.runIf (fun _ => true) G

/-! ## Notation for transcribing the queries -/

def V (v : String) : TNode := .var v
def B (l : String) : TNode := .bn l
def P (t : ProvTerm) : TNode := .const (.iri (.prov t))
def D (p : DctProp) : TNode := .const (.iri (.dctP p))
def A : TNode := .const Node.type

/-! ## Section 3.3.1, Entity-Agent mappings (Who) -/

/-- The common Who template (Figure 1 pattern) for activity class `act` and role class `role`;
when `withUsed` holds the activity also uses a prior specialization named `used` and the result
`result` was derived from it (publisher, rightsHolder). -/
def whoTemplate (act role : ProvTerm) (used result : String) (withUsed : Bool) : List TTriple :=
  [(V "document", A, P .Entity), (V "document", P .wasAttributedTo, V "agent"),
   (V "agent", A, P .Agent)] ++
  (if withUsed then [(B used, A, P .Entity), (B used, P .specializationOf, V "document")] else []) ++
  [(B "activity", A, P .Activity), (B "activity", A, P act)] ++
  (if withUsed then [(B "activity", P .used, B used)] else []) ++
  [(B "activity", P .wasAssociatedWith, V "agent"),
   (B "activity", P .qualifiedAssociation, B "assoc"),
   (B "assoc", A, P .Association), (B "assoc", P .agent, V "agent"),
   (B "assoc", P .hadRole, B "role"), (B "role", A, P role),
   (B result, A, P .Entity), (B result, P .specializationOf, V "document")] ++
  (if withUsed then [(B result, P .wasDerivedFrom, B used)] else []) ++
  [(B result, P .wasGeneratedBy, B "activity"), (B result, P .wasAttributedTo, V "agent")]

/-- Section 3.3.1.1 dct:creator: "A creator is the agent in charge of the prov:Create activity
that generated a specialization of the entity ?document. The agent is assigned the role
prov:Creator." -/
def qCreator : Construct :=
  { template := whoTemplate .Create .Creator "" "resultingEntity" false
    pattern := [(V "document", D .creator, V "agent")] }

/-- Section 3.3.1.2 dct:contributor: "Only the roles and activities change". -/
def qContributor : Construct :=
  { template := whoTemplate .Contribute .Contributor "" "resultingEntity" false
    pattern := [(V "document", D .contributor, V "agent")] }

/-- Section 3.3.1.3 dct:publisher: "a second specialization representing the entity before the
publication is necessary". -/
def qPublisher : Construct :=
  { template := whoTemplate .Publish .Publisher "usedEntity" "resultingEntity" true
    pattern := [(V "document", D .publisher, V "agent")] }

/-- Section 3.3.1.4 dct:rightsHolder. -/
def qRightsHolder : Construct :=
  { template := whoTemplate .RightsAssignment .RightsHolder "oldRightsEntity" "newRightsEntity" true
    pattern := [(V "document", D .rightsHolder, V "agent")] }

/-! ## Section 3.3.2, Entity-Date mappings (When) -/

/-- Section 3.3.2: "the mapping is only valid for those literals that have the datatype
xsd:dateTime" -- as a filter on the solutions (the printed queries have no FILTER). -/
def dateTimeOk (b : Binding) : Bool :=
  match b.get "date" with
  | some (.lit _ (some .xsdDateTime)) => true
  | _ => false

/-- Section 3.3.2.1 dct:date. -/
def qDate : Construct :=
  { template := [(B "event", A, P .InstantaneousEvent), (B "event", P .atTime, V "date")]
    pattern := [(V "document", D .date, V "date")] }

/-- The common When template: activity class `act`, output name `out`; with `withUsed` the
activity uses an input specialization `_:usedEntity` and the output was derived from it.
`prov:wasGeneratedAtTime` is transcribed as printed (Observation 8). -/
def whenTemplate (act : ProvTerm) (out : String) (withUsed : Bool) : List TTriple :=
  [(V "document", A, P .Entity),
   (B "activity", A, P .Activity), (B "activity", A, P act)] ++
  (if withUsed then
    [(B "activity", P .used, B "usedEntity"),
     (B "usedEntity", A, P .Entity), (B "usedEntity", P .specializationOf, V "document")]
   else []) ++
  [(B out, A, P .Entity), (B out, P .specializationOf, V "document"),
   (B out, P .wasGeneratedBy, B "activity"), (B out, P .wasGeneratedAtTime, V "date")] ++
  (if withUsed then [(B out, P .wasDerivedFrom, B "usedEntity")] else []) ++
  [(B out, P .qualifiedGeneration, B "gen"), (B "gen", A, P .Generation),
   (B "gen", P .atTime, V "date"), (B "gen", P .activity, B "activity")]

/-- Section 3.3.2.2 dct:created. -/
def qCreated : Construct :=
  { template := whenTemplate .Create "createdEntity" false
    pattern := [(V "document", D .created, V "date")] }

/-- Section 3.3.2.3 dct:issued. -/
def qIssued : Construct :=
  { template := whenTemplate .Publish "issEntity" true
    pattern := [(V "document", D .issued, V "date")] }

/-- Section 3.3.2.4 dct:modified. -/
def qModified : Construct :=
  { template := whenTemplate .Modify "modifiedEntity" true
    pattern := [(V "document", D .modified, V "date")] }

/-- Section 3.3.2.5 dct:dateAccepted. -/
def qDateAccepted : Construct :=
  { template := whenTemplate .Accept "acceptedEntity" true
    pattern := [(V "document", D .dateAccepted, V "date")] }

/-- Section 3.3.2.6 dct:dateCopyrighted: "_:usedEntity is not required in this complex
mapping". -/
def qDateCopyrighted : Construct :=
  { template := whenTemplate .Copyright "copyrightedEntity" false
    pattern := [(V "document", D .dateCopyrighted, V "date")] }

/-- Section 3.3.2.7 dct:dateSubmitted. -/
def qDateSubmitted : Construct :=
  { template := whenTemplate .Submit "submittedEntity" true
    pattern := [(V "document", D .dateSubmitted, V "date")] }

/-! ## Section 3.3.3, Entity-Entity mappings (How) -/

/-- The replace template with the replacing resource `newDoc` and the replaced one `oldDoc`. -/
def replaceTemplate (newDoc oldDoc : String) : List TTriple :=
  [(V newDoc, A, P .Entity), (V oldDoc, A, P .Entity),
   (B "activity", A, P .Activity), (B "activity", A, P .Replace),
   (B "activity", P .used, B "oldEntity"),
   (B "oldEntity", A, P .Entity), (B "oldEntity", P .specializationOf, V oldDoc),
   (B "newEntity", A, P .Entity), (B "newEntity", P .specializationOf, V newDoc),
   (B "newEntity", P .wasGeneratedBy, B "activity"),
   (B "newEntity", P .wasDerivedFrom, B "oldEntity"),
   (B "newEntity", P .alternateOf, B "oldEntity")]

/-- Section 3.3.3.1 dct:replaces. -/
def qReplaces : Construct :=
  { template := replaceTemplate "document" "document2"
    pattern := [(V "document", D .replaces, V "document2")] }

/-- Section 3.3.3.1: "The term dct:isReplacedBy would produce a similar mapping, inverting the
roles of document and document2." (Derived from this sentence; no query is printed.) -/
def qIsReplacedBy : Construct :=
  { template := replaceTemplate "document2" "document"
    pattern := [(V "document", D .isReplacedBy, V "document2")] }

/-- All complex mappings of Section 3.3, with the DC property each is triggered by. -/
def complexMappings : List (DctProp × Construct) :=
  [(.creator, qCreator), (.contributor, qContributor), (.publisher, qPublisher),
   (.rightsHolder, qRightsHolder), (.date, qDate), (.created, qCreated), (.issued, qIssued),
   (.modified, qModified), (.dateAccepted, qDateAccepted),
   (.dateCopyrighted, qDateCopyrighted), (.dateSubmitted, qDateSubmitted),
   (.replaces, qReplaces), (.isReplacedBy, qIsReplacedBy)]

/-- The activity class (refinement) each complex mapping types its `_:activity` with. -/
def activityClass (q : Construct) : Option ProvTerm :=
  q.template.findSome? fun t =>
    match t with
    | (.bn "activity", .const (.iri .rdfType), .const (.iri (.prov c))) =>
      if c = .Activity then none else some c
    | _ => none

/-- Apply every complex mapping to a graph, one after the other; each query sees the input graph
plus the output so far, so blank nodes stay distinct. -/
def runAll (qs : List Construct) (G : Graph) : Graph :=
  qs.foldl (fun acc q => addNew acc (q.run (G ++ acc))) []

/-! ## Section 3.4, Cleanup -/

/-- Section 3.4, suggestion 1: the query conflating dct:creator and dct:created. -/
def qCreatorCreated : Construct :=
  { template :=
      [(V "document", A, P .Entity),
       (B "activity", A, P .Activity), (B "activity", A, P .Create),
       (B "activity", P .wasAssociatedWith, V "agent"),
       (B "activity", P .qualifiedAssociation, B "assoc"),
       (B "assoc", A, P .Association), (B "assoc", P .agent, V "agent"),
       (B "assoc", P .hadRole, B "role"), (B "role", A, P .Creator),
       (B "createdEntity", A, P .Entity), (B "createdEntity", P .specializationOf, V "document"),
       (B "createdEntity", P .wasGeneratedBy, B "activity"),
       (B "createdEntity", P .wasGeneratedAtTime, V "date"),
       (B "createdEntity", P .qualifiedGeneration, B "gen"), (B "gen", A, P .Generation),
       (B "gen", P .atTime, V "date"), (B "gen", P .activity, B "activity")]
    pattern := [(V "document", D .creator, V "agent"), (V "document", D .created, V "date")] }

/-- Section 3.4, suggestion 1: "certain properties refer to the same activity (e.g., creator and
created, publisher and issued, modified and contributor, etc.)". -/
def sameActivityPairs : List (DctProp × DctProp) :=
  [(.creator, .created), (.publisher, .issued), (.modified, .contributor)]

/-- Replace a node by another everywhere in a graph (the conflation step). -/
def renameNode (G : Graph) (old new : Node) : Graph :=
  let r : Node → Node := fun n => if n = old then new else n
  addNew [] (G.map fun t => (r t.1, r t.2.1, r t.2.2))

/-- Section 3.4, suggestion 2: given the activities "according to their logical order", conflate
the specialized entity resulting from one activity with the specialized entity used by the next.
The pairs (result of activity i, input of activity i+1) are supplied by the caller, since the
order is "if known" and comes from outside the data. -/
def conflateInOrder (G : Graph) : List (Node × Node) → Graph
  | [] => G
  | (result, nextInput) :: rest => conflateInOrder (renameNode G nextInput result) rest

/-! ## Section 3.6, Mapping from PROV to DC -/

/-- Section 3.6: "If the refinements proposed in Section 3.2 are used, then the inverse of the
complex mapping patterns can be applied." The inverse of a complex mapping: its template, with
template blank nodes read as variables, becomes the pattern, and its pattern becomes the
template. -/
def Construct.inverse (q : Construct) : Construct :=
  { template := q.pattern
    pattern := q.template.map fun (s, p, o) =>
      let f : TNode → TNode := fun n => match n with | .bn l => .var ("_" ++ l) | n => n
      (f s, f p, f o) }

end Owl2Verify.SemWeb.Full.ProvDc
