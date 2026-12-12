import Owl2Verify.SemWeb.Full.Rml.Eval

/-!
  Owl2Verify.SemWeb.Full.Rml.Output

  Part 4:
  * RML-Core §12.1.1 adding triples to the output dataset, §12 the output dataset, §4.2 the data
    validator;
  * RML-CC §6.3 merging of named collections / containers, rendering of collections
    (`rdf:first` / `rdf:rest` / `rdf:nil`) and containers (`rdf:_n`), §3.4 the collection and
    container validator (RMLCCV);
  * RML-IO §6 and §8 routing of generated triples to logical targets and the default target;
  * RML-star §4: non-asserted triples maps contribute no asserted triples;
  * the MUST / SHOULD conditions on abstract mappings stated in the five documents.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-! ## RML-Core §12.1.1 "Add triples to the output dataset" -/

/-- §12.1.1, with inputs Subject (IRI, blank node, or empty), Predicate (IRI or empty), Object
    (RDF term or empty) and Target graphs:
    "1. If Subject, Predicate, or Object is empty, abort these steps. 2. Otherwise, generate an RDF
    triple <Subject, Predicate, Object>. 3. If the set of target graphs includes
    rml:defaultGraph, add the triple to the default graph of the output dataset. 4. For each IRI
    in the set of target graphs not equal to rml:defaultGraph, add the triple to the named graph
    identified by that IRI in the output dataset. If the named graph does not yet exist, create
    it."  Blank-node graph names (Core §10) are treated like IRIs; literals are skipped. -/
def addTriples (d : Dataset) (s p o : Option Term) (graphs : List Term) : Dataset :=
  match s, p, o with
  | some s, some p, some o =>
    let t : Triple := ⟨s, p, o⟩
    let d := if graphs.contains defaultGraphTerm then d.addDefault t else d
    graphs.foldl (fun d g =>
      if g = defaultGraphTerm then d
      else if g.isIRI || g.isBNode then d.addToNamed g t else d) d
  | _, _, _ => d

theorem addTriples_empty_subject (d : Dataset) (p o : Option Term) (gs : List Term) :
    addTriples d none p o gs = d := by
  cases p <;> cases o <;> rfl

/-- Add one generated quad. -/
def addQuad (d : Dataset) (q : Quad) : Dataset := addTriples d (some q.t.s) (some q.t.p) (some q.t.o) [q.g]

/-! ## RML-CC §6.3 merging and rendering -/

/-- CC §6.3 "when a gather map creates a named collection or container, the processor must first
    check whether a named collection or container with the same head node IRI or blank node
    identifier already exists, and if so, it must append the terms to the existing one", in the
    order of the iterations (§6.3.1).  Unnamed records are kept as they are. -/
def mergeColls : List Coll → List Coll → List Coll
  | [], acc => acc
  | c :: cs, acc =>
    if c.named then
      match acc.find? (fun a => a.named && a.head = c.head) with
      | some _ =>
        mergeColls cs (acc.map fun a =>
          if a.named && a.head = c.head then
            { a with members := a.members ++ c.members, graphs := nub' (a.graphs ++ c.graphs) }
          else a)
      | none => mergeColls cs (acc ++ [c])
    else mergeColls cs (acc ++ [c])

def gatherAsIRI : GatherAs → String
  | .list => rdf "List" | .bag => rdf "Bag" | .seq => rdf "Seq" | .alt => rdf "Alt"

/-- `rdf:first` / `rdf:rest` cells of an RDF collection whose cell nodes are `nodes`. -/
def listTriples : List Term → List Term → List Triple
  | n :: ns, m :: ms =>
    ⟨n, .iri (rdf "first"), m⟩ ::
      ⟨n, .iri (rdf "rest"), (ns.head?.getD (.iri (rdf "nil")))⟩ :: listTriples ns ms
  | _, _ => []

/-- Render one collection or container record as RDF triples.  Lists: the head node is the
    subject of the first `rdf:first` (CC §6.1); inner cells are fresh blank nodes; the last cell
    has `rdf:rest rdf:nil`; the empty list is `rdf:nil` with no triples.  Containers:
    `rdf:_1 ... rdf:_n` membership triples, and an `rdf:type` triple when `typeContainers`
    (CC §7.2 shows one, §6.2 and §7.4 do not: Observation 18). -/
def renderColl (typeContainers : Bool) (c : Coll) : List Triple :=
  match c.kind with
  | .list =>
    let cells : List Term := c.head ::
      ((List.range (c.members.length - 1)).map fun i => .bnode (c.fresh ++ "_" ++ toString (i + 1)))
    listTriples cells c.members
  | k =>
    (if typeContainers then [⟨c.head, .iri rdfType, .iri (gatherAsIRI k)⟩] else []) ++
    (c.members.zipIdx.map fun (m, i) => ⟨c.head, .iri (rdf ("_" ++ toString (i + 1))), m⟩)

/-! ## RML-Core §12 The output dataset -/

/-- Options of the processor model. -/
structure Options where
  fuel : Nat := 12
  /-- emit `rdf:type rdf:Bag/Seq/Alt` for containers (Observation 18) -/
  typeContainers : Bool := false

section Out
variable {I V : Type} (env : Env I V) (M : Mapping) (opt : Options)

/-- RML-star §4: "A Triples Map of subclass non-asserted Triples Map does not generate asserted
    triples". -/
def assertedMaps : List TriplesMap := M.triplesMaps.filter (·.assertion ≠ .nonAsserted)

/-- Everything the mapping process generates: quads, data errors, collection records. -/
def generateAll : IterOut :=
  IterOut.concat ((assertedMaps M).map (genTriplesMap env M opt.fuel))

/-- The merged collection records (CC §6.3). -/
def allColls : List Coll := mergeColls (generateAll env M opt).colls []

/-- Collection triples with their graphs. -/
def collQuads : List Quad :=
  ((allColls env M opt).map fun c => (renderColl opt.typeContainers c).map fun t =>
    c.graphs.map fun g => ({ t, g, targets := [] } : Quad)).flatten.flatten

/-- RML-Core §12 "The output dataset of an RML mapping is an RDF dataset that contains the
    generated RDF triples for each of the triples maps of the RML mapping. The output dataset
    MUST NOT contain any other RDF triples or named graphs besides these."  (Extended with the
    collection triples of RML-CC.) -/
def outputDataset : Dataset :=
  ((generateAll env M opt).quads ++ collQuads env M opt).foldl addQuad Dataset.empty

/-- RML-Core §4.2 "A data validator MUST report any data errors that are raised in the mapping
    process." -/
def dataValidator : List DataError := (generateAll env M opt).errs

/-- §4.3 "The presence of data errors does not make an RML mapping non-conforming": a mapping
    with data errors still has an output dataset (the partial one, §4.3 MAY). -/
def hasDataErrors : Bool := !(dataValidator env M opt).isEmpty

/-! ## RML-IO §6, §8 routing to logical targets -/

/-- IO §6 "when generating a triple t, if any of the term maps involved in the generation of t
    contains a Logical Target LT, then triple t exported to target LT. If none of those Term Maps
    contains a Logical Target, then the triple t is sent to the default target"; §8 "If multiple
    Term Maps of an RDF triple refer multiple times to the same Target, the RDF triple is written
    only once".  Returns the quads (triple, graph) exported to logical target `lt`; `none` is the
    processor's default target. -/
def exportedTo (lt : Option String) : List (Triple × Term) :=
  nub' (((generateAll env M opt).quads.filter fun q =>
    match lt with
    | some n => q.targets.contains n
    | none => q.targets.isEmpty).map (fun q => (q.t, q.g)))

end Out

/-! ## Data-structure facts -/

theorem foldl_addQuad_noEmpty (qs : List Quad) (d : Dataset) (h : d.NoEmptyNamed) :
    (qs.foldl addQuad d).NoEmptyNamed := by
  induction qs generalizing d with
  | nil => exact h
  | cons q qs ih =>
    apply ih
    unfold addQuad addTriples
    simp only
    have hd : (if [q.g].contains defaultGraphTerm = true then
        d.addDefault ⟨q.t.s, q.t.p, q.t.o⟩ else d).NoEmptyNamed := by
      split
      · exact h
      · exact h
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · exact hd
    · split
      · exact addNamed_noEmpty _ _ _ hd
      · exact hd

/-- §12 note "RDF datasets may contain empty named graphs. RML cannot generate such output
    datasets." -/
theorem outputDataset_noEmptyNamed {I V : Type} (env : Env I V) (M : Mapping) (opt : Options) :
    (outputDataset env M opt).NoEmptyNamed := by
  unfold outputDataset
  apply foldl_addQuad_noEmpty
  intro p hp; simp [Dataset.empty] at hp

/-! ## RML-CC §3.4 RMLCCV: well-formedness of collections and containers -/

def countPred (g : Graph) (n : Term) (p : String) : Nat :=
  (g.filter (fun t => t.s = n && t.p = .iri p)).length

/-- CC §3.4: a node is an ill-formed cons-pair if it has more than one `rdf:first` or more than
    one `rdf:rest`; an ill-formed container node has "multiple times the same rdf:_n property".
    "The RMLCCV MUST report on any ill-formed collections and containers". -/
def illFormedNodes (g : Graph) : List Term :=
  nub' (g.filterMap fun t =>
    match t.p with
    | .iri p =>
      if (p = rdf "first" || p = rdf "rest") && countPred g t.s p > 1 then some t.s
      else if strStartsWith p (rdf "_") && countPred g t.s p > 1 then some t.s
      else none
    | _ => none)

/-- The RMLCCV over all graphs of a dataset. -/
def rmlccv (d : Dataset) : List Term :=
  illFormedNodes d.dflt ++ (d.named.map (fun (_, g) => illFormedNodes g)).flatten

/-! ## Conditions on mappings (MUST / SHOULD) -/

/-- RML-Core §8.4.2 note "Constant-valued term maps are only allowed to be IRIs and literals.
    Blank nodes are explicitly not allowed"; §8.1 "The constant expression MUST be a valid RDF
    term" (quoted triples are not RDF 1.1 terms). -/
def constantOk : Term → Bool
  | .iri _ => true
  | .lit .. => true
  | _ => false

mutual
/-- The MUST conditions on one term map at position `pos` (fuel bounds nesting):
    * §7.1 exactly one expression property (structural);
    * §7.1.3 "The template expression MUST be a valid string template";
    * §8.1 constant is a valid RDF term, not a blank node;
    * §8 "a subject map MUST generate either an IRI, or a blank node; a predicate map MUST
      generate an IRI; ... a datatype map MUST generate an IRI" (for constants);
    * §8.4 "The value MUST be an IRI and MUST be one of the following options" (term types);
    * §8 "0 or 1 datatype map or 0 or 1 language map" (not both);
    * §8.5 / §8.6 language maps only on language-taggable, datatype maps only on datatypeable
      term maps ("A term map that is not a datatypeable term map MUST NOT have an
      rml:datatypeMap or rml:datatype property");
    * CC §5.2.1 the gather list is non-empty. -/
def termMapErrors : Nat → Position → TermMap → List String
  | 0, _, _ => []
  | n + 1, pos, tm =>
    let tt := termTypeOf pos tm
    let exprErrs : List String :=
      match tm.expr with
      | .template s => if (parseTemplate s).isNone then ["§7.1.3 invalid string template"] else []
      | .constant t =>
        (if constantOk t then [] else ["§8.1 constant is not an IRI or literal"]) ++
        (match pos, t with
         | .subject, .lit .. => ["§8 subject map generates a literal"]
         | .predicate, .lit .. => ["§8 predicate map generates a literal"]
         | .graph, .lit .. => ["§8 graph map generates a literal"]
         | .datatype, .lit .. => ["§8 datatype map generates a literal"]
         | _, _ => [])
      | .function (.mk _ fm ins) ret =>
        termMapErrors n .predicate fm ++
        (ins.map fun | .mk pm iv => termMapErrors n .predicate pm ++ termMapErrors n .value iv).flatten ++
        ((ret.map (termMapErrors n .predicate)).getD [])
      | _ => []
    let ttErrs := match tm.termType with
      | some t => if allowedTermType pos t then [] else ["§8.4 term type not allowed here"]
      | none => []
    let both := if tm.languageMap.isSome && tm.datatypeMap.isSome
      then ["§8 both a language map and a datatype map"] else []
    let langErrs := if tm.languageMap.isSome && tt ≠ .literal
      then ["§8.5 language map on a term map that is not language-taggable"] else []
    let dtErrs := if tm.datatypeMap.isSome && tt ≠ .literal
      then ["§8.6 datatype map on a term map that is not datatypeable"] else []
    let nested := ((tm.languageMap.map (termMapErrors n .language)).getD []) ++
      ((tm.datatypeMap.map (termMapErrors n .datatype)).getD []) ++
      ((tm.condition.map (termMapErrors n .value)).getD [])
    let gErrs := match tm.gather with
      | some (.mk ms _ _ _) =>
        (if ms.isEmpty then ["CC §5.2.1 empty rml:gather list"] else []) ++
        (ms.map fun | .termMap m => termMapErrors n .object m | .refObjectMap .. => []).flatten
      | none => []
    exprErrs ++ ttErrs ++ both ++ langErrs ++ dtErrs ++ nested ++ gErrs
end

/-- MUST conditions on a mapping:
    * Core §3.1 "one or more triples maps";
    * Core §4.1.1 "The base IRI MUST be a valid IRI";
    * Core §6.3 "One or more predicate maps", "One or more object maps";
    * Core §9.1 the parent triples map exists;
    * Core §9.2 "If the logical source of the triples map that contains the referencing object
      map and the logical source of the referencing object map's parent triples map are not
      effectively equal, then the referencing object map MUST have one or more join
      conditions";
    * star §5 "If the logical source of Triples Map in which a star map occurs and the logical
      source of star map's Quoted Triples Map are not identical, then the star map must have at
      least one join condition"; §4 "rml:NonAssertedTriplesMap must always be called with
      rml:quotedTriplesMap";
    * IO §3.1 CSV / TSV: "the value of rml:iterator is considered a "row" and must not be
      specified";
    * IO §6: logical targets used by term maps are declared. -/
def mappingErrors (S : SyntaxEnv) (M : Mapping) (fuel : Nat := 8) : List String :=
  let tms := M.triplesMaps
  let lsOf : String → Option (Option LogicalSource) := fun n => (M.find? n).map (·.logicalSource)
  let refChecks (t : TriplesMap) (p : String) (joins : List JoinCondition) : List String :=
    match lsOf p with
    | none => ["§9.1 unknown parent triples map " ++ p]
    | some pls => if pls ≠ t.logicalSource && joins.isEmpty
        then ["§9.2 join condition required for " ++ t.name ++ " -> " ++ p] else []
  let starChecks (t : TriplesMap) (tm : TermMap) : List String :=
    match tm.expr with
    | .quoted q joins =>
      match lsOf q with
      | none => ["star: unknown quoted triples map " ++ q]
      | some qls => if qls ≠ t.logicalSource && joins.isEmpty
          then ["star §5 join condition required for star map in " ++ t.name] else []
    | _ => []
  let quotedNames : List String := (tms.map fun t =>
    ((t.subjectMap.tm :: (t.predicateObjectMaps.map fun p =>
        p.objectMaps.filterMap fun | .term o => some o | .ref .. => none).flatten).filterMap
      fun tm => match tm.expr with | .quoted q _ => some q | _ => none)).flatten
  let allTermMaps (t : TriplesMap) : List (Position × TermMap) :=
    (.subject, t.subjectMap.tm) :: t.subjectMap.graphMaps.map (fun g => (.graph, g)) ++
    (t.predicateObjectMaps.map fun p =>
      p.predicateMaps.map (fun x => (.predicate, x)) ++
      (p.objectMaps.filterMap fun | .term o => some (.object, o) | .ref .. => none) ++
      p.graphMaps.map (fun g => (.graph, g))).flatten
  (if tms.isEmpty then ["§3.1 no triples map"] else []) ++
  (tms.map fun t =>
    (match t.baseIRI with
     | some b => if baseIRIMust S b then [] else ["§4.1.1 base IRI is not a valid IRI"]
     | none => []) ++
    (match t.logicalSource with
     | some ls =>
       if ls.referenceFormulation = some .csv && ls.iterator.isSome
       then ["IO §3.1 rml:iterator specified for a CSV source"] else []
     | none => []) ++
    (if t.assertion = .nonAsserted && !quotedNames.contains t.name
     then ["star §4 non-asserted triples map " ++ t.name ++ " is not quoted"] else []) ++
    (allTermMaps t).flatMap (fun (pos, tm) => termMapErrors fuel pos tm ++ starChecks t tm) ++
    (t.predicateObjectMaps.map fun p =>
      (if p.predicateMaps.isEmpty then ["§6.3 no predicate map"] else []) ++
      (if p.objectMaps.isEmpty then ["§6.3 no object map"] else []) ++
      (p.objectMaps.map fun | .ref q joins => refChecks t q joins | .term _ => []).flatten).flatten ++
    ((allTermMaps t).map (fun (_, tm) => tm.targets.filter
      (fun n => !(M.logicalTargets.map (·.1)).contains n))).flatten.map
      (fun n => "IO §6 undeclared logical target " ++ n)).flatten

/-- A mapping is valid if no MUST condition is violated. -/
def mappingValid (S : SyntaxEnv) (M : Mapping) : Bool := (mappingErrors S M).isEmpty

end Owl2Verify.SemWeb.Full.Rml
