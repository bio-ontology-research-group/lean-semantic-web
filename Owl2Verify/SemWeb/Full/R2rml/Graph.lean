import Owl2Verify.SemWeb.Full.R2rml.Output

/-!
  Owl2Verify.SemWeb.Full.R2rml.Graph

  R2RML translation, part 4 of 5: R2RML mapping graphs (§4.1).
  * §7.1 / §9 / §6 constant shortcut properties, expanded exactly by the §7.1 table;
  * reading an R2RML mapping graph into the abstract `Mapping` (§5, §6, §7, §8, §9:
    which properties represent which component, with the "exactly one" / "at most one"
    clauses as checks);
  * Appendix B.1 minimum class conditions, the B.1 disjointness statements, and the §4.1
    SHOULD / SHOULD NOT clauses on mapping graphs.
  Turtle parsing (§4.2) is not transcribed: a mapping graph is given as a list of triples.
-/

namespace Owl2Verify.SemWeb.Full.R2rml

/-- Values of property `p` (an IRI string) on subject `s`. -/
def objs (g : Graph) (s : Term) (p : String) : List Term :=
  g.filterMap fun t => if t.s = s ∧ t.p = .iri p then some t.o else none

def hasProp (g : Graph) (s : Term) (p : String) : Bool := !(objs g s p).isEmpty

/-- Is `n` the value of property `p` on some subject? -/
def isValueOf (g : Graph) (n : Term) (p : String) : Bool :=
  g.any fun t => t.o = n ∧ t.p = .iri p

/-! ## §7.1 Constant shortcut properties -/

/-- §7.1 table "Triple involving constant shortcut property / Replacement triples":
    `?x rr:subject ?y.` ↦ `?x rr:subjectMap [ rr:constant ?y ].`, and likewise for
    rr:predicate / rr:predicateMap, rr:object / rr:objectMap, rr:graph / rr:graphMap. -/
def shortcutTable : List (String × String) :=
  [(rr "subject", rr "subjectMap"), (rr "predicate", rr "predicateMap"),
   (rr "object", rr "objectMap"), (rr "graph", rr "graphMap")]

/-- Prefix for the fresh blank nodes `[ ... ]` introduced by shortcut expansion. -/
def freshPrefix : String := "r2rml-shortcut-"

/-- The expansion is well defined when no blank node of the input uses the fresh prefix. -/
def freshOk (g : Graph) : Bool :=
  !g.any fun t => [t.s, t.o].any fun | .bnode l => strStartsWith l freshPrefix | _ => false

/-- §7.1 "Occurrences of these properties MUST be treated exactly as if the following
    triples were present in the mapping graph instead".  The `i`-th triple gets the fresh
    blank node `r2rml-shortcut-i`. -/
def expandShortcuts (g : Graph) : Graph :=
  ((List.range g.length).zip g).flatMap fun (i, t) =>
    match shortcutTable.find? (fun p => t.p = .iri p.1) with
    | some (_, full) =>
      let b := Term.bnode (freshPrefix ++ toString i)
      [⟨t.s, .iri full, b⟩, ⟨b, .iri (rr "constant"), t.o⟩]
    | none => [t]

/-! ## Reading a mapping graph -/

/-- A literal used as a string value (plain literal without language tag, or xsd:string). -/
def litString? : Term → Option String
  | .plain s none => some s
  | .typed s dt => if dt = xsd "string" then some s else none
  | _ => none

def iriString? : Term → Option String
  | .iri s => some s
  | _ => none

abbrev R := Except String

def atMostOne (g : Graph) (n : Term) (p : String) : R (Option Term) :=
  match objs g n p with
  | [] => .ok none
  | [x] => .ok (some x)
  | _ => .error ("more than one value of " ++ p)

def exactlyOne (g : Graph) (n : Term) (p : String) : R Term :=
  match objs g n p with
  | [x] => .ok x
  | [] => .error ("missing " ++ p)
  | _ => .error ("more than one value of " ++ p)

def asLit (p : String) (t : Term) : R String :=
  match litString? t with | some s => .ok s | none => .error (p ++ " value is not a string literal")

def asIRI (p : String) (t : Term) : R String :=
  match iriString? t with | some s => .ok s | none => .error (p ++ " value is not an IRI")

def optMap {α β : Type} (f : α → R β) : Option α → R (Option β)
  | none => .ok none
  | some a => some <$> f a

/-- §7 "A term map MUST be exactly one of the following: constant-valued (exactly one
    rr:constant, §7.1), column-valued (exactly one rr:column, §7.2), template-valued (exactly
    one rr:template, §7.3)"; optional rr:termType (§7.4, an IRI), rr:language (§7.5),
    rr:datatype (§7.6 "MUST NOT have more than one", an IRI), rr:inverseExpression (§7.7 "MUST
    NOT be more than one"). -/
def readTermMap (g : Graph) (n : Term) : R TermMap := do
  let v ← match objs g n (rr "constant"), objs g n (rr "column"), objs g n (rr "template") with
    | [c], [], [] => pure (TermMapValue.constant c)
    | [], [c], [] => TermMapValue.column <$> asLit "rr:column" c
    | [], [], [t] => TermMapValue.template <$> asLit "rr:template" t
    | _, _, _ => throw "§7 a term map must have exactly one of rr:constant, rr:column, rr:template"
  let tt ← (atMostOne g n (rr "termType")) >>= optMap (asIRI "rr:termType")
  let lang ← (atMostOne g n (rr "language")) >>= optMap (asLit "rr:language")
  let dt ← (atMostOne g n (rr "datatype")) >>= optMap (asIRI "rr:datatype")
  let ie ← (atMostOne g n (rr "inverseExpression")) >>= optMap (asLit "rr:inverseExpression")
  pure { value := v, termType := tt, language := lang, datatype := dt, inverseExpression := ie }

/-- §6.1, §6.2 (rr:class values MUST be IRIs), §9 (rr:graphMap values MUST be graph maps). -/
def readSubjectMap (g : Graph) (n : Term) : R SubjectMap := do
  let tm ← readTermMap g n
  let cls ← (objs g n (rr "class")).mapM (asIRI "rr:class")
  let gms ← (objs g n (rr "graphMap")).mapM (readTermMap g)
  pure { tm := tm, classes := cls, graphMaps := gms }

/-- §8 "A join condition is represented by a resource that has exactly one value for each of
    the following two properties: rr:child ... rr:parent". -/
def readJoin (g : Graph) (n : Term) : R JoinCondition := do
  let c ← exactlyOne g n (rr "child") >>= asLit "rr:child"
  let p ← exactlyOne g n (rr "parent") >>= asLit "rr:parent"
  pure ⟨c, p⟩

/-- §6.3 "using the rr:objectMap property, whose value MUST be either an object map, or a
    referencing object map"; §8 a referencing object map "has exactly one rr:parentTriplesMap
    property" and "MAY have one or more rr:joinCondition properties".  A node with
    rr:parentTriplesMap is read as a referencing object map (B.1 minimum condition). -/
def readObjectMap (g : Graph) (n : Term) : R ObjectMapOrRef := do
  if hasProp g n (rr "parentTriplesMap") then
    let p ← exactlyOne g n (rr "parentTriplesMap")
    let js ← (objs g n (rr "joinCondition")).mapM (readJoin g)
    pure (.refObjectMap ⟨p, js⟩)
  else
    .objectMap <$> readTermMap g n

/-- §6.3 "One or more predicate maps ... One or more object maps or referencing object maps",
    §9 graph maps of a predicate-object map. -/
def readPOM (g : Graph) (n : Term) : R PredicateObjectMap := do
  let pms ← (objs g n (rr "predicateMap")).mapM (readTermMap g)
  let oms ← (objs g n (rr "objectMap")).mapM (readObjectMap g)
  let gms ← (objs g n (rr "graphMap")).mapM (readTermMap g)
  if pms.isEmpty then throw "§6.3 predicate-object map needs one or more predicate maps"
  if oms.isEmpty then throw "§6.3 predicate-object map needs one or more object maps"
  pure { predicateMaps := pms, objectMaps := oms, graphMaps := gms }

/-- §5.1 "represented by a resource that has exactly one rr:tableName property"; §5.2
    "represented by a resource that has exactly one rr:sqlQuery property, whose value is a
    literal"; rr:sqlVersion values "MUST be valid IRIs". -/
def readLogicalTable (g : Graph) (n : Term) : R LogicalTable := do
  match objs g n (rr "tableName"), objs g n (rr "sqlQuery") with
  | [t], [] => LogicalTable.baseTableOrView <$> asLit "rr:tableName" t
  | [], [q] => do
    let q ← asLit "rr:sqlQuery" q
    let vs ← (objs g n (rr "sqlVersion")).mapM (asIRI "rr:sqlVersion")
    pure (.r2rmlView q vs)
  | _, _ => throw "§5 a logical table has exactly one rr:tableName or exactly one rr:sqlQuery"

/-- §6 "It MUST have exactly one rr:logicalTable property"; "It MUST have exactly one subject
    map ... using the rr:subjectMap property ... or using the constant shortcut property
    rr:subject" (after shortcut expansion: exactly one rr:subjectMap); "zero or more
    rr:predicateObjectMap properties". -/
def readTriplesMap (g : Graph) (n : Term) : R TriplesMap := do
  let lt ← exactlyOne g n (rr "logicalTable") >>= readLogicalTable g
  let sm ← exactlyOne g n (rr "subjectMap") >>= readSubjectMap g
  let poms ← (objs g n (rr "predicateObjectMap")).mapM (readPOM g)
  pure { node := n, logicalTable := lt, subjectMap := sm, predicateObjectMaps := poms }

/-- The resources representing triples maps: those with an rr:logicalTable property (B.1;
    §4.1 "The mapping component represented by any given resource in a mapping graph is
    defined by the presence or absence of certain properties"). -/
def triplesMapNodes (g : Graph) : List Term :=
  (g.filterMap fun t => if t.p = .iri (rr "logicalTable") then some t.s else none).eraseDups

/-- Read an R2RML mapping graph into an R2RML mapping (§4.1 "An RDF graph that represents an
    R2RML mapping is called an R2RML mapping graph"). -/
def readMapping (g : Graph) : R Mapping := do
  if !freshOk g then throw "input uses the reserved blank node prefix"
  let g := expandShortcuts g
  let tms ← (triplesMapNodes g).mapM (readTriplesMap g)
  if tms.isEmpty then throw "§4 a mapping consists of one or more triples maps"
  pure ⟨tms⟩

/-! ## Appendix B.1: minimum conditions for class membership, disjointness -/

def countOf (g : Graph) (n : Term) (ps : List String) : Nat :=
  (ps.filter (hasProp g n)).length

/-- B.1 "Minimum conditions" column, evaluated on the mapping graph as written. -/
def meetsClass (g : Graph) (n : Term) : RrClass → Bool
  | .BaseTableOrView => hasProp g n (rr "tableName")
  | .R2RMLView => hasProp g n (rr "sqlQuery")
  | .LogicalTable => hasProp g n (rr "tableName") || hasProp g n (rr "sqlQuery")
  | .TermMap => countOf g n [rr "constant", rr "column", rr "template"] == 1
  | .GraphMap => countOf g n [rr "constant", rr "column", rr "template"] == 1 &&
      isValueOf g n (rr "graphMap")
  | .ObjectMap => countOf g n [rr "constant", rr "column", rr "template"] == 1 &&
      isValueOf g n (rr "objectMap")
  | .PredicateMap => countOf g n [rr "constant", rr "column", rr "template"] == 1 &&
      isValueOf g n (rr "predicateMap")
  | .SubjectMap => countOf g n [rr "constant", rr "column", rr "template"] == 1 &&
      isValueOf g n (rr "subjectMap")
  | .Join => hasProp g n (rr "parent") && hasProp g n (rr "child")
  | .PredicateObjectMap => (hasProp g n (rr "predicate") || hasProp g n (rr "predicateMap")) &&
      (hasProp g n (rr "object") || hasProp g n (rr "objectMap"))
  | .RefObjectMap => hasProp g n (rr "parentTriplesMap")
  | .TriplesMap => hasProp g n (rr "logicalTable") &&
      countOf g n [rr "subject", rr "subjectMap"] == 1

def allNodes (g : Graph) : List Term := (g.flatMap fun t => [t.s, t.o]).eraseDups

/-- B.1 "the following classes are disjoint: rr:TermMap and rr:RefObjectMap; rr:BaseTableOrView
    and rr:SQLQuery [read: rr:R2RMLView, see Observations]; constant-valued, column-valued and
    template valued term maps".  Returns the offending nodes. -/
def disjointnessViolations (g : Graph) : List Term :=
  (allNodes g).filter fun n =>
    (meetsClass g n .TermMap && meetsClass g n .RefObjectMap) ||
    (meetsClass g n .BaseTableOrView && meetsClass g n .R2RMLView) ||
    countOf g n [rr "constant", rr "column", rr "template"] > 1

/-! ## §4.1 SHOULD / SHOULD NOT / MAY clauses on mapping graphs -/

def rrIRIsOf (g : Graph) : List String :=
  ((g.flatMap fun t => [t.s, t.p, t.o]).filterMap fun
    | .iri s => if strStartsWith s rrNs then some s else none
    | _ => none).eraseDups

/-- §4.1 "SHOULD NOT include any IRIs that start with the rr: namespace IRI, but are not
    defined in the R2RML vocabulary." -/
def undefinedRrIRIs (g : Graph) : List String :=
  (rrIRIsOf g).filter fun s => !rrVocabulary.contains s

/-- §4.1 "SHOULD NOT include IRIs from the R2RML vocabulary where such use is not explicitly
    allowed or required by a clause in this specification."  The clauses that allow or
    require an rr: IRI, collected by walking §5–§9, §11 and Appendix B.3:
    (a) as predicate, if it is an R2RML property (B.2; §5–§9 define each property);
    (b) as object of rdf:type, if it is an R2RML class (§4.1 "Explicit typing ... is
        OPTIONAL");
    (c) rr:IRI, rr:BlankNode, rr:Literal as object of rr:termType (§7.4);
    (d) rr:SQL2008 as object of rr:sqlVersion (§5.2);
    (e) rr:defaultGraph as object of rr:graph, or of rr:constant on a node that is the value
        of an rr:graphMap (§9 "If a graph map generates the special IRI rr:defaultGraph";
        B.3 "used with property rr:graph").
    No clause allows an rr: IRI as subject, so every other occurrence is reported. -/
def disallowedRrUses (g : Graph) : List Triple :=
  g.filter fun t =>
    let isRr : Term → Bool := fun | .iri s => strStartsWith s rrNs | _ => false
    let pOk := match t.p with
      | .iri s => !strStartsWith s rrNs || (rrProperties.map RrProperty.iri).contains s
      | _ => true
    let oOk := !isRr t.o ||
      (t.p = .iri rdfType && (RrClass.all.map RrClass.iri).any (fun c => t.o = .iri c)) ||
      (t.p = .iri (rr "termType") &&
        [rr "IRI", rr "BlankNode", rr "Literal"].any (fun c => t.o = .iri c)) ||
      (t.p = .iri (rr "sqlVersion") && t.o = .iri (rr "SQL2008")) ||
      ((t.p = .iri (rr "graph") || (t.p = .iri (rr "constant") && isValueOf g t.s (rr "graphMap")))
        && t.o = .iri (rr "defaultGraph"))
    !(pOk && oOk && !isRr t.s)

/-- Nodes reachable from `n` along rr: properties, with fuel (the number of triples bounds
    the depth needed). -/
def reachable (g : Graph) : Nat → List Term → List Term
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := (g.filter fun t =>
      seen.contains t.s && (match t.p with | .iri s => strStartsWith s rrNs | _ => false)).map (·.o)
    let new := next.filter (fun x => !seen.contains x)
    if new.isEmpty then seen else reachable g fuel (seen ++ new.eraseDups)

/-- §4.1 "SHOULD contain only mapping components that are referenced by some triples map":
    subjects of rr: properties not reachable from any triples map node.  Modelling note:
    fuel = number of triples + 1, enough since each round adds a new node. -/
def unusedComponents (g : Graph) : List Term :=
  let used := reachable g (g.length + 1) (triplesMapNodes g)
  ((g.filter fun t => match t.p with | .iri s => strStartsWith s rrNs | _ => false).map (·.s)).eraseDups
    |>.filter (fun n => !used.contains n)

/-- §4.1 "Explicit typing of the resources in a mapping graph with R2RML classes is OPTIONAL
    and has no effect ... A resource SHOULD NOT be typed as an R2RML class if it does not meet
    the definition of that class."  Returns (node, class) pairs violating the SHOULD NOT. -/
def badTypings (g : Graph) : List (Term × RrClass) :=
  g.filterMap fun t =>
    if t.p = .iri rdfType then
      match RrClass.all.find? (fun c => t.o = .iri c.iri) with
      | some c => if meetsClass g t.s c then none else some (t.s, c)
      | none => none
    else none

/-- §4.1 "Explicit typing ... has no effect on the behaviour of an R2RML processor": removing
    all rdf:type triples whose object is an R2RML class. -/
def stripRrTyping (g : Graph) : Graph :=
  g.filter fun t => !(t.p = .iri rdfType && (RrClass.all.map RrClass.iri).any (fun c => t.o = .iri c))

/-- §4.1 "Explicit typing ... has no effect": every property lookup the reader performs
    (`objs` for a property other than rdf:type) is the same on the graph without R2RML
    typing triples.  (The reader `readMapping` reads the graph only through `objs` with rr:
    properties, `triplesMapNodes` and `freshOk`; an end-to-end check is in
    `Completion.typing_has_no_effect_2`.) -/
theorem objs_filter (g : Graph) (s : Term) (p : String) (keep : Triple → Bool)
    (hk : ∀ t, keep t = false → t.p ≠ .iri p) : objs (g.filter keep) s p = objs g s p := by
  induction g with
  | nil => rfl
  | cons t ts ih =>
    unfold objs at ih ⊢
    cases hkt : keep t with
    | true => simp [List.filter_cons, hkt, List.filterMap_cons, ih]
    | false =>
      have hne := hk t hkt
      simp [List.filter_cons, hkt, List.filterMap_cons, hne, ih]

theorem objs_stripRrTyping (g : Graph) (s : Term) (p : String) (hp : p ≠ rdfType) :
    objs (stripRrTyping g) s p = objs g s p := by
  unfold stripRrTyping
  apply objs_filter
  intro t h heq
  rw [heq] at h
  have : Term.iri p ≠ Term.iri rdfType := fun e => hp (by cases e; rfl)
  simp [this] at h

end Owl2Verify.SemWeb.Full.R2rml
