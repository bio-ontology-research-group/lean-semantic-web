import Owl2Verify.SemWeb.Full.Rml.Output

/-!
  Owl2Verify.SemWeb.Full.Rml.Graph

  Part 7: RML mapping graphs.
  * RML-Core §3.2 "An RDF graph that represents an RML mapping is called an RML mapping graph";
    reading a mapping graph into the abstract syntax of `Syntax.lean` (Core, IO, CC, FNML and
    star properties);
  * RML-Core §8.1.1 and §9.2.1 shortcut properties ("MUST be treated exactly as if the following
    triples were present in the mapping graph instead"), and the FNML constant shortcuts
    `rml:function`, `rml:parameter`, `rml:inputValue`, `rml:return` (FNML §4.1.1, §4.3, §4.4);
  * RML-Core §9.2 effective equality of mapping components, on the graph;
  * RML-Core §3.2 SHOULD conditions on mapping graphs and on typing with RML classes.
  §3.3 (Turtle syntax) is not transcribed: mapping documents are given as RDF graphs.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-! ## Graph access -/

def objs (g : Graph) (n : Term) (p : String) : List Term :=
  g.filterMap fun t => if t.s = n ∧ t.p = .iri p then some t.o else none

def obj1 (g : Graph) (n : Term) (p : String) : Option Term := (objs g n (rml p)).head?

def hasProp (g : Graph) (n : Term) (p : String) : Bool := !(objs g n (rml p)).isEmpty

def hasType (g : Graph) (n : Term) (cl : String) : Bool := (objs g n rdfType).contains (.iri cl)

def litVal : Term → Option String
  | .lit l _ _ => some l
  | _ => none

/-- Name of a mapping component node (IRI, or `_:` + blank node identifier). -/
def nodeName : Term → String
  | .iri s => s
  | .bnode b => "_:" ++ b
  | .lit l _ _ => l
  | .quoted .. => ""

/-- An RDF collection (`rdf:first` / `rdf:rest`), with fuel. -/
def readList (g : Graph) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, x =>
    if x = .iri (rdf "nil") then []
    else match (objs g x (rdf "first")).head?, (objs g x (rdf "rest")).head? with
      | some f, some r => f :: readList g n r
      | _, _ => []

/-! ## §8.1.1, §9.2.1 shortcut properties -/

/-- The shortcut table: (shortcut property, map property, expression property).
    Core §8.1.1: `?x rml:subject ?y.` ↦ `?x rml:subjectMap [ rml:constant ?y ].` and likewise
    for `rml:predicate`, `rml:object`, `rml:graph`, `rml:datatype`, `rml:language`;
    Core §9.2.1: `?x rml:child ?y.` ↦ `?x rml:childMap [ rml:reference ?y ].`, and `rml:parent`;
    FNML: `rml:function` / `rml:functionMap`, `rml:parameter` / `rml:parameterMap`,
    `rml:inputValue` / `rml:inputValueMap`, `rml:return` / `rml:returnMap` (constant). -/
def shortcutTable : List (String × String × String) :=
  [ ("subject", "subjectMap", "constant"), ("predicate", "predicateMap", "constant"),
    ("object", "objectMap", "constant"), ("graph", "graphMap", "constant"),
    ("datatype", "datatypeMap", "constant"), ("language", "languageMap", "constant"),
    ("child", "childMap", "reference"), ("parent", "parentMap", "reference"),
    ("function", "functionMap", "constant"), ("parameter", "parameterMap", "constant"),
    ("inputValue", "inputValueMap", "constant"), ("return", "returnMap", "constant") ]

/-- Replace every shortcut triple by its replacement triples; the new blank nodes are named
    `sc<i>` after the position of the replaced triple (fresh in the graph if no blank node in it
    has such a name). -/
def expandShortcuts (g : Graph) : Graph :=
  (g.zipIdx.map fun (t, i) =>
    match t.p with
    | .iri p =>
      match shortcutTable.find? (fun e => rml e.1 = p) with
      | some (_, mp, ep) =>
        let b := Term.bnode ("sc" ++ toString i)
        [⟨t.s, .iri (rml mp), b⟩, ⟨b, .iri (rml ep), t.o⟩]
      | none => [t]
    | _ => [t]).flatten

/-- No shortcut property remains after expansion. -/
def noShortcuts (g : Graph) : Bool :=
  g.all fun t => !shortcutTable.any (fun e => t.p = .iri (rml e.1))

/-! ## Reading the abstract syntax -/

def readTermType : Term → Option TermType
  | .iri s =>
    if s = rml "IRI" then some .iri else if s = rml "URI" then some .uri
    else if s = rml "UnsafeIRI" then some .unsafeIri else if s = rml "UnsafeURI" then some .unsafeUri
    else if s = rml "BlankNode" then some .blankNode else if s = rml "Literal" then some .literal
    else none
  | _ => none

def readGatherAs : Term → Option GatherAs
  | .iri s =>
    if s = rdf "List" then some .list else if s = rdf "Bag" then some .bag
    else if s = rdf "Seq" then some .seq else if s = rdf "Alt" then some .alt else none
  | _ => none

def readEncoding : Term → Encoding
  | .iri s => if s = rml "UTF-8" then .utf8 else if s = rml "UTF-16" then .utf16 else .other s
  | t => .other (nodeName t)

def readCompression : Term → Compression
  | .iri s =>
    if s = rml "none" then .none else if s = rml "gzip" then .gzip else if s = rml "zip" then .zip
    else if s = rml "tarxz" then .tarxz else if s = rml "targz" then .targz else .other s
  | t => .other (nodeName t)

def readMode : Term → Option Mode
  | .iri s =>
    if s = rml "Read" then some .read else if s = rml "ReadWrite" then some .readWrite
    else if s = rml "Write" then some .write else if s = rml "WriteRead" then some .writeRead
    else if s = rml "Append" then some .append else if s = rml "AppendRead" then some .appendRead
    else none
  | _ => none

/-- IO §3.3 / §4.2.5: an `rml:FilePath` (the RML-Core examples write `rml:RelativePathSource`,
    read the same way) or any other access description. -/
def readAccess (g : Graph) (n : Term) : Access :=
  if hasType g n (rml "FilePath") || hasType g n (rml "RelativePathSource") || hasProp g n "path" then
    let root : Option Root := (obj1 g n "root").map fun
      | .iri s => if s = rml "MappingDirectory" then .mappingDirectory else .currentWorkingDirectory
      | t => .absolute ((litVal t).getD "")
    .filePath root (((obj1 g n "path").bind litVal).getD "")
  else
    let cls := ((objs g n rdfType).filter (· ≠ .iri (rml "Source"))).head?
    .other ((cls.map nodeName).getD "")
      (g.filterMap fun t => if t.s = n ∧ t.p ≠ .iri rdfType then
        (match t.p with | .iri p => some (p, t.o) | _ => none) else none)

/-- IO §3.2 Source. -/
def readSource (g : Graph) (n : Term) : Source :=
  { access := readAccess g n
    encoding := (obj1 g n "encoding").map readEncoding
    nulls := (objs g n (rml "null")).filterMap litVal
    compression := (obj1 g n "compression").map readCompression }

/-- IO §3.1.1 reference formulations. -/
def readRefFormulation (g : Graph) : Term → RefFormulation
  | .iri s =>
    if s = rml "CSV" then .csv else if s = rml "JSONPath" then .jsonPath
    else if s = rml "XPath" then .xpath [] else if s = rml "SQL2008Query" then .sql2008Query
    else if s = rml "SQL2008Table" then .sql2008Table else .other s
  | n =>
    if hasType g n (rml "XPathReferenceFormulation") then
      .xpath ((objs g n (rml "namespace")).map fun ns =>
        (((obj1 g ns "namespacePrefix").bind litVal).getD "",
         ((obj1 g ns "namespaceURL").bind litVal).getD ""))
    else .other (nodeName n)

/-- Core §5 / IO §3.1 logical source. -/
def readLogicalSource (g : Graph) (n : Term) : LogicalSource :=
  { source := match obj1 g n "source" with
      | some s => readSource g s
      | none => { access := .other "" [] }
    referenceFormulation := (obj1 g n "referenceFormulation").map (readRefFormulation g)
    iterator := (obj1 g n "iterator").bind litVal }

mutual
/-- Read a term map / expression map (Core §7–§8, FNML §4, CC §5, star §4, IO §6). -/
def readTermMap (g : Graph) : Nat → Term → TermMap
  | 0, _ => .ofExpr .none
  | n + 1, x =>
    let expr : Expr :=
      match obj1 g x "constant" with
      | some c => .constant c
      | none =>
      match (obj1 g x "reference").bind litVal with
      | some r => .reference r
      | none =>
      match (obj1 g x "template").bind litVal with
      | some t => .template t
      | none =>
      match obj1 g x "functionExecution" with
      | some fe => .function (readFE g n fe) ((obj1 g x "returnMap").map (readTermMap g n))
      | none =>
      match obj1 g x "quotedTriplesMap" with
      | some q => .quoted (nodeName q) ((objs g x (rml "joinCondition")).map (readJoin g n))
      | none => .none
    let gather : Option Gather :=
      match obj1 g x "gather" with
      | none => none
      | some l =>
        some (.mk ((readList g 1000 l).map (readMember g n))
          (((obj1 g x "gatherAs").bind readGatherAs).getD .list)
          (if obj1 g x "strategy" = some (.iri (rml "cartesianProduct")) then .cartesianProduct
           else .append)
          ((obj1 g x "allowEmptyListAndContainer").bind litVal = some "true"))
    .mk expr ((obj1 g x "termType").bind readTermType)
      ((obj1 g x "languageMap").map (readTermMap g n))
      ((obj1 g x "datatypeMap").map (readTermMap g n))
      ((obj1 g x "condition").map (readTermMap g n))
      gather
      ((objs g x (rml "logicalTarget")).map nodeName)

/-- FNML §4.3 function execution. -/
def readFE (g : Graph) : Nat → Term → FunctionExecution
  | 0, _ => .mk none (.ofExpr .none) []
  | n + 1, x =>
    .mk (match x with | .iri s => some s | _ => none)
      (match obj1 g x "functionMap" with | some f => readTermMap g n f | none => .ofExpr .none)
      ((objs g x (rml "input")).map fun i =>
        .mk (match obj1 g i "parameterMap" with | some p => readTermMap g n p | none => .ofExpr .none)
            (match obj1 g i "inputValueMap" with | some v => readTermMap g n v | none => .ofExpr .none))

/-- Core §9.2 join condition. -/
def readJoin (g : Graph) : Nat → Term → JoinCondition
  | 0, _ => .mk (.ofExpr .none) (.ofExpr .none)
  | n + 1, x =>
    .mk (match obj1 g x "childMap" with | some c => readTermMap g n c | none => .ofExpr .none)
        (match obj1 g x "parentMap" with | some p => readTermMap g n p | none => .ofExpr .none)

/-- CC §5.2.1 member of a gather list: a term map or (CC §7.3) a referencing object map. -/
def readMember (g : Graph) : Nat → Term → GatherMember
  | 0, _ => .termMap (.ofExpr .none)
  | n + 1, x =>
    match obj1 g x "parentTriplesMap" with
    | some p => .refObjectMap (nodeName p) ((objs g x (rml "joinCondition")).map (readJoin g n))
    | none => .termMap (readTermMap g n x)
end

/-- Core §6.3 object maps: a referencing object map is recognised by `rml:parentTriplesMap`. -/
def readObjectMap (g : Graph) (fuel : Nat) (x : Term) : ObjectMap :=
  match obj1 g x "parentTriplesMap" with
  | some p => .ref (nodeName p) ((objs g x (rml "joinCondition")).map (readJoin g fuel))
  | none => .term (readTermMap g fuel x)

def readPOM (g : Graph) (fuel : Nat) (x : Term) : PredicateObjectMap :=
  { predicateMaps := (objs g x (rml "predicateMap")).map (readTermMap g fuel)
    objectMaps := (objs g x (rml "objectMap")).map (readObjectMap g fuel)
    graphMaps := (objs g x (rml "graphMap")).map (readTermMap g fuel) }

/-- Core §6 triples maps are the resources with a subject map ("MUST have exactly one subject
    map"); star §3 asserted / non-asserted by `rdf:type`. -/
def readTriplesMap (g : Graph) (fuel : Nat) (x : Term) : TriplesMap :=
  let sm := (obj1 g x "subjectMap").getD (.iri "")
  { name := nodeName x
    logicalSource := (obj1 g x "logicalSource").map (readLogicalSource g)
    baseIRI := match obj1 g x "baseIRI" with
      | some (.iri b) => some b
      | some t => litVal t
      | none => none
    subjectMap := { tm := readTermMap g fuel sm
                    classes := (objs g sm (rml "class")).filterMap fun | .iri c => some c | _ => none
                    graphMaps := (objs g sm (rml "graphMap")).map (readTermMap g fuel) }
    predicateObjectMaps := (objs g x (rml "predicateObjectMap")).map (readPOM g fuel)
    assertion := if hasType g x (rml "NonAssertedTriplesMap") then .nonAsserted
      else if hasType g x (rml "AssertedTriplesMap") then .asserted else .plain }

def triplesMapNodes (g : Graph) : List Term :=
  nub' (g.filterMap fun t => if t.p = .iri (rml "subjectMap") then some t.s else none)

/-- IO §4 logical targets: the values of `rml:logicalTarget`. -/
def readLogicalTarget (g : Graph) (x : Term) : LogicalTarget :=
  let tg := (obj1 g x "target").getD (.iri "")
  { target := { access := readAccess g tg
                mode := (obj1 g tg "mode").bind readMode
                compression := (obj1 g tg "compression").map readCompression
                encoding := (obj1 g tg "encoding").map readEncoding }
    serialization := (obj1 g x "serialization").map nodeName }

/-- Read an RML mapping graph (after shortcut expansion) into an abstract mapping. -/
def readMapping (g0 : Graph) (fuel : Nat := 8) : Mapping :=
  let g := expandShortcuts g0
  { triplesMaps := (triplesMapNodes g).map (readTriplesMap g fuel)
    logicalTargets := (nub' (g.filterMap fun t =>
        if t.p = .iri (rml "logicalTarget") then some t.o else none)).map
      fun x => (nodeName x, readLogicalTarget g x) }

/-! ## §9.2 Effective equality, on the mapping graph -/

/-- §9.2 "An effective property of a mapping component is a property that has an effect on the
    mapping process."  Modelling choice: every property except `rdf:type` (Core §3.2 "Explicit
    typing ... has no effect on the behaviour of an RML processor") and the properties in the
    `rdfs:` namespace (documentation, Core §3.2 item 4 and Example 17). -/
def isEffectiveProp : Term → Bool
  | .iri p => p ≠ rdfType && !strStartsWith p rdfsNs
  | _ => false

def effProps (g : Graph) (n : Term) : List Term :=
  nub' (g.filterMap fun t => if t.s = n ∧ isEffectiveProp t.p then some t.p else none)

def objsT (g : Graph) (n p : Term) : List Term :=
  g.filterMap fun t => if t.s = n ∧ t.p = p then some t.o else none

/-- §9.2 "A mapping component is effectively equal to another mapping component if they are
    identical, or if all their corresponding effective properties have the same values,
    recursively comparing values that are resources that have properties as well." -/
def effEq (g : Graph) : Nat → Term → Term → Bool
  | 0, a, b => a == b
  | n + 1, a, b =>
    a == b ||
    (let pa := effProps g a
     let pb := effProps g b
     !pa.isEmpty &&
     pa.all (fun p => pb.contains p) && pb.all (fun p => pa.contains p) &&
     pa.all fun p =>
       let va := objsT g a p
       let vb := objsT g b p
       va.length == vb.length &&
       va.all (fun x => vb.any (effEq g n x)) && vb.all (fun y => va.any (effEq g n · y)))

/-! ## §3.2 SHOULD conditions on mapping graphs -/

def allTerms (g : Graph) : List Term := (g.map fun t => [t.s, t.p, t.o]).flatten

/-- §3.2 (1) "SHOULD NOT include any IRIs that start with the rml: namespace IRI, but are not
    defined in the RML vocabulary." -/
def undefinedRmlIRIs (g : Graph) : List String :=
  nub' ((allTerms g).filterMap fun
    | .iri s => if strStartsWith s rmlNs && !isRmlVocab s then some s else none
    | _ => none)

def vocabKindOf (s : String) : Option VocabKind :=
  (rmlVocabulary.find? (fun e => rml e.name = s)).map (·.kind)

/-- §3.2 (2) "SHOULD NOT include IRIs from the RML vocabulary where such use is not explicitly
    allowed or required by a clause in this specification."  SIMPLIFIED to positional misuse:
    an RML property used other than as predicate, an RML class used other than as object of
    `rdf:type`, an RML "other term" used as subject or predicate. -/
def misusedRmlIRIs (g : Graph) : List String :=
  nub' (g.filterMap fun t =>
    let bad (x : Term) (pos : Nat) : Option String :=
      match x with
      | .iri s =>
        match vocabKindOf s with
        | some .prop => if pos = 1 then none else some s
        | some .cls => if pos = 2 && t.p = .iri rdfType then none else some s
        | some .other => if pos = 2 then none else some s
        | none => none
      | _ => none
    (bad t.s 0).orElse (fun _ => (bad t.p 1).orElse (fun _ => bad t.o 2)))

/-- Nodes reachable from `start` along triples (fuel = number of rounds). -/
def reachable (g : Graph) : Nat → List Term → List Term
  | 0, acc => acc
  | n + 1, acc =>
    let next := nub' (acc ++ g.filterMap (fun t => if acc.contains t.s then some t.o else none))
    if next.length = acc.length then acc else reachable g n next

/-- §3.2 (3) "SHOULD contain only mapping components that are referenced by some triples map":
    resources that carry an RML property but are not reachable from any triples map. -/
def unusedComponents (g0 : Graph) : List Term :=
  let g := expandShortcuts g0
  let comps := nub' (g.filterMap fun t =>
    match t.p with
    | .iri p => if isRmlVocab p then some t.s else none
    | _ => none)
  let r := reachable g (g.length + 1) (triplesMapNodes g)
  comps.filter (fun c => !r.contains c)

/-- §3.2 "The mapping component represented by any given resource in a mapping graph is defined
    by the presence or absence of certain properties ... A resource SHOULD NOT be typed as an RML
    class if it does not meet the definition of that class."  The definition used per class
    (minimal conditions of the defining sections). -/
def meetsClass (g : Graph) (n : Term) (cl : String) : Bool :=
  let has := hasProp g n
  let isTM := has "constant" || has "reference" || has "template" || has "functionExecution" ||
    has "quotedTriplesMap" || has "gather" ||
    obj1 g n "termType" = some (.iri (rml "BlankNode"))
  if cl = rml "TriplesMap" || cl = rml "AssertedTriplesMap" || cl = rml "NonAssertedTriplesMap" then has "subjectMap"
  else if cl = rml "LogicalSource" then has "source"
  else if cl = rml "TermMap" || cl = rml "SubjectMap" || cl = rml "PredicateMap" ||
          cl = rml "ObjectMap" || cl = rml "GraphMap" || cl = rml "DatatypeMap" ||
          cl = rml "ReturnMap" || cl = rml "FunctionMap" || cl = rml "ParameterMap" then isTM
  else if cl = rml "ExpressionMap" || cl = rml "LanguageMap" || cl = rml "ChildMap" ||
          cl = rml "ParentMap" then isTM
  else if cl = rml "PredicateObjectMap" then has "predicateMap" && has "objectMap"
  else if cl = rml "RefObjectMap" || cl = rml "ReferencingObjectMap" then has "parentTriplesMap"
  else if cl = rml "Join" then has "childMap" && has "parentMap"
  else if cl = rml "GatherMap" then has "gather" && has "gatherAs"
  else if cl = rml "FunctionExecution" then has "functionMap"
  else if cl = rml "Input" then has "parameterMap" && has "inputValueMap"
  else if cl = rml "StarMap" then has "quotedTriplesMap"
  else if cl = rml "LogicalTarget" then has "target"
  else true

/-- Resources typed with an RML class whose definition they do not meet. -/
def mistypedResources (g0 : Graph) : List (Term × String) :=
  let g := expandShortcuts g0
  g.filterMap fun t =>
    match t.o with
    | .iri cl =>
      if t.p = .iri rdfType && vocabKindOf cl = some .cls && !meetsClass g t.s cl
      then some (t.s, cl) else none
    | _ => none

/-- §3.3 "The media type for RML mapping documents is the same as for Turtle documents in
    general: text/turtle. ... the charset parameter on the media type SHOULD always be used:
    text/turtle;charset=utf-8. The file extension .ttl SHOULD be used." -/
def mappingMediaType : String := "text/turtle;charset=utf-8"
def mappingFileExtension : String := ".ttl"

end Owl2Verify.SemWeb.Full.Rml
