/-
JSON-LD 1.1 API, Part 6: §8.5 RDF to Object Conversion, §8.4 Serialize RDF as JSON-LD
Algorithm, and the fromRdf() method of §9.1.

Modelling note on references. §8.4 keeps references to maps inside the node maps ("append a
reference to value to the array", "a new map consisting of three entries, node, property, and
value ... The node entry is set to a reference to node ... and value to a reference to value")
and later mutates the referenced maps (step 6.1.6, step 6.4.4/6.4.6). Here:
* a reference to a value is a `ValueRef`: graph name, node identifier, property and position
  in that property's array (positions never change, because arrays are only appended to). A
  reference to a value that step 5.7.8 did not append (an equivalent item was already there)
  is "detached" (`attached := false`): like a reference to a map that is in no array, writing
  through it changes nothing visible;
* a reference to a node is the pair (graph name, node identifier);
* "remove the node id entry from graph object" (steps 6.1.5, 6.4.7) is deferred to the output
  phase (`removed`), because a removed node can still be reached through references;
* the items collected into a `list` (step 6.4.3.1, "the only item of rdf:first entry of node")
  are stored as references and resolved when the result is built, so later mutations of those
  items (a nested list head) are visible, as they would be through a reference.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.ToRdf

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## §8.5 RDF to Object Conversion -/

/-- §8.5.2 RDF to Object Conversion. "This algorithm takes three required inputs: a value to be
converted to a map, rdfDirection, and a flag useNativeTypes."

Step 2.4 ("If useNativeTypes is true ... 5. Otherwise, if processing mode is not json-ld-1.0
...") is an if-branch whose "Otherwise" holds steps 2.5–2.8, so read literally a literal
converted with `useNativeTypes` true never gets its language tag, JSON value or datatype, and
"converted value", initialised to the RDF literal itself, stays that literal when no sub-step
of 2.4 applies. This is erratum json-ld-api#670 (fixed in the JSON-LD 1.2 draft, fromRdf test
t0028). With `literalStep2_4 := false` (the default) steps 2.5–2.8 apply whenever no sub-step
of 2.4 applied, as in the erratum; with `literalStep2_4 := true` the text is followed as
written, the RDF literal standing for itself by its lexical form (Observation 8). -/
def rdfToObject (P : RdfParams) (processingMode : String) (value : RdfObject)
    (rdfDirection : Option RdfDirection) (useNativeTypes : Bool)
    (literalStep2_4 : Bool := false) : Except JsonLdError JValue :=
  match value with
  -- 1.
  | .node s => .ok (.obj [("@id", .str s)])
  -- 2.
  | .literal l => do
    -- 2.1 – 2.3
    let mut result : JMap := []
    let mut convertedValue : JValue := .str l.value
    let mut type : Option String := none
    let mut handled := false
    -- 2.4 useNativeTypes
    if useNativeTypes then
      if l.datatype == xsdString then
        convertedValue := .str l.value
        handled := true
      else if l.datatype == xsdBoolean then
        handled := true
        if l.value == "true" then convertedValue := .bool true
        else if l.value == "false" then convertedValue := .bool false
        else type := some xsdBoolean
      else if l.datatype == xsdInteger || l.datatype == xsdDouble then
        if let some n := P.numFmt.lexicalToNumber l.datatype l.value then
          convertedValue := .num n
          handled := true
      if literalStep2_4 then handled := true
    if !handled then
      -- 2.5 JSON literal
      if processingMode != "json-ld-1.0" && l.datatype == rdfJSON then
        match P.parseJson l.value with
        | some j =>
          convertedValue := j
          type := some "@json"
        | none => throw JsonLdError.invalidJsonLiteral
      -- 2.6 i18n datatype
      else if startsWith l.datatype i18nBase && rdfDirection == some .i18nDatatype then
        convertedValue := .str l.value
        let fragment := dropChars l.datatype i18nBase.length
        let langPart := (beforeChar fragment '_').getD ""
        if langPart != "" then result := mset result "@language" (.str langPart)
        result := mset result "@direction" (.str ((afterChar fragment '_').getD ""))
      -- 2.7 language-tagged string
      else if let some lang := l.language then
        result := mset result "@language" (.str lang)
      -- 2.8
      else if l.datatype != xsdString then
        type := some l.datatype
    -- 2.9
    result := mset result "@value" convertedValue
    -- 2.10
    if let some t := type then result := mset result "@type" (.str t)
    -- 2.11
    return .obj result

/-! ## §8.4 Serialize RDF as JSON-LD Algorithm -/

/-- A reference to a value in a node map: "a reference to value". -/
structure ValueRef where
  graph : String
  node : String
  property : String
  idx : Nat
  /-- `false` for a reference to a value that was not appended (step 5.7.8). -/
  attached : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- The value of an entry of "referenced once": `false` or a usage map (node, property,
value). -/
inductive RefOnce where
  | notOnce
  | once (u : ValueRef)
deriving Repr, DecidableEq, Inhabited

/-- The state of §8.4: graph map (step 2), referenced once (step 3), compound literal subjects
(step 4), the `usages` entries of the `rdf:nil` nodes (step 5.7.9, kept per graph name here
rather than inside the node), and deferred removals. -/
structure SerState where
  graphMap : NodeMap := [("@default", .obj [])]
  referencedOnce : List (String × RefOnce) := []
  compoundLiteralSubjects : List (String × List String) := []
  usages : List (String × List ValueRef) := []
  removed : List (String × String) := []
deriving Inhabited

/-- Look up a referenced value. -/
def SerState.getRef (st : SerState) (r : ValueRef) : Option JValue :=
  if !r.attached then none else
  match st.graphMap.node? r.graph r.node with
  | some n => ((mget n r.property).map JValue.asArray).bind (fun xs => xs[r.idx]?)
  | none => none

/-- Modify a referenced value in place. -/
def SerState.modifyRef (st : SerState) (r : ValueRef) (f : JValue → JValue) : SerState :=
  if !r.attached then st else
  { st with graphMap := st.graphMap.modifyNode r.graph r.node (fun n =>
      match mget n r.property with
      | some v => mset n r.property (.arr (v.asArray.mapIdx (fun i x => if i == r.idx then f x else x)))
      | none => n) }

/-- "If node map does not have an x entry, create one and initialize its value to a new map
consisting of a single entry @id whose value is set to x" (in graph `g` of the graph map). -/
def SerState.ensureNode (st : SerState) (g x : String) : SerState :=
  let gm := msetIfAbsent (st.graphMap.graph g) x (.obj [("@id", .str x)])
  { st with graphMap := mset st.graphMap g (.obj gm) }

/-- Entry of referenced once. -/
def SerState.refOnce? (st : SerState) (id : String) : Option RefOnce :=
  (st.referencedOnce.find? (fun p => p.1 == id)).map (·.2)

/-- Set an entry of referenced once. -/
def SerState.setRefOnce (st : SerState) (id : String) (r : RefOnce) : SerState :=
  { st with referencedOnce :=
      if st.referencedOnce.any (fun p => p.1 == id) then
        st.referencedOnce.map (fun p => if p.1 == id then (id, r) else p)
      else st.referencedOnce ++ [(id, r)] }

/-- Marker standing for a reference to a value inside a collected `@list` array (resolved by
`resolveRefs`). -/
def refMarker (r : ValueRef) : JValue :=
  .obj [("@ref", .arr [.str r.graph, .str r.node, .str r.property, .num ⟨r.idx, 0⟩])]

/-- Read a marker back. -/
def markerRef? (v : JValue) : Option ValueRef :=
  match v with
  | .obj [("@ref", .arr [.str g, .str n, .str p, .num ⟨i, 0⟩])] =>
    some { graph := g, node := n, property := p, idx := i.toNat }
  | _ => none

/-- An RDF term that is an IRI or blank node identifier. -/
def RdfObject.nodeId? : RdfObject → Option String
  | .node s => some s
  | .literal _ => none

/-- §8.4 step 5.7: process one triple of graph `name`. -/
def serializeTriple (P : RdfParams) (processingMode : String)
    (rdfDirection : Option RdfDirection) (useNativeTypes useRdfType : Bool) (name : String)
    (st : SerState) (t : RdfTriple) (literalStep2_4 : Bool := false) :
    Except JsonLdError SerState := do
  let subject := t.subject
  let predicate := t.predicate
  let object := t.object
  -- 5.7.1 / 5.7.2
  let mut st := st.ensureNode name subject
  -- 5.7.3
  if rdfDirection == some .compoundLiteral && predicate == rdfDirectionIri then
    let cur := ((st.compoundLiteralSubjects.find? (fun p => p.1 == name)).map (·.2)).getD []
    let cur := if cur.contains subject then cur else cur ++ [subject]
    st := { st with compoundLiteralSubjects :=
      (st.compoundLiteralSubjects.filter (fun p => p.1 != name)) ++ [(name, cur)] }
  -- 5.7.4
  if let some o := object.nodeId? then
    st := st.ensureNode name o
  -- 5.7.5 rdf:type
  if predicate == rdfType && !useRdfType && object.nodeId?.isSome then
    let o := (object.nodeId?).getD ""
    return { st with graphMap := st.graphMap.modifyNode name subject (fun node =>
      let ts := ((mget node "@type").getD (.arr [])).asArray
      if ts.any (fun x => jEquiv x (.str o)) then mset node "@type" (.arr ts)
      else mset node "@type" (.arr (ts ++ [.str o]))) }
  -- 5.7.6
  let value ← rdfToObject P processingMode object rdfDirection useNativeTypes literalStep2_4
  -- 5.7.7 "If node does not have a predicate entry, create one and initialize its value to an
  -- empty array."  5.7.8 "If there is no item equivalent to value in the array ..., append a
  -- reference to value to the array." The usages of 5.7.9–5.7.11 reference value itself: when
  -- it was not appended, that reference is detached (Observation 10).
  let node := (st.graphMap.node? name subject).getD []
  let arr := ((mget node predicate).getD (.arr [])).asArray
  let (arr, idx, attached) := match indexOfEquiv arr value with
    | some _ => (arr, arr.length, false)
    | none => (arr ++ [value], arr.length, true)
  st := { st with graphMap := st.graphMap.setNode name subject (mset node predicate (.arr arr)) }
  let ref : ValueRef :=
    { graph := name, node := subject, property := predicate, idx := idx, attached := attached }
  -- 5.7.9 rdf:nil
  if object == .node rdfNil then
    let cur := ((st.usages.find? (fun p => p.1 == name)).map (·.2)).getD []
    return { st with usages := (st.usages.filter (fun p => p.1 != name)) ++ [(name, cur ++ [ref])] }
  -- 5.7.10
  if let some o := object.nodeId? then
    if (st.refOnce? o).isSome then return st.setRefOnce o .notOnce
    -- 5.7.11
    else if isBlankNodeId o then return st.setRefOnce o (.once ref)
  return st

/-- First `@value` of the values of entry `p` of a compound-literal node (§8.4 steps
6.1.6.2–4 "the value taken from the rdf:value entry in cl node"). -/
def firstValueOf (node : JMap) (p : String) : Option JValue :=
  match mget node p with
  | some v => (v.asArray.head?).bind (fun x => x.get? "@value")
  | none => none

/-- §8.4 step 6.1.6 for one cl reference: "Delete the @id entry in cl reference. Add an entry
to cl reference for @value with the value taken from the rdf:value entry in cl node. Add an
entry to cl reference for @language ... If that value is not well-formed according to section
2.2.9 of [BCP47], an invalid language-tagged string error ... Add an entry to cl reference for
@direction ... If that value is not "ltr" or "rtl", an invalid base direction error". -/
def rewriteClReference (P : RdfParams) (cl : String) (clNode : JMap) (clRef : JValue) :
    Except JsonLdError JValue := do
  if clRef.getStr? "@id" != some cl then return clRef
  -- 6.1.6.1 / 6.1.6.2
  let m := mset (mremove clRef.asMap "@id") "@value" ((firstValueOf clNode rdfValue).getD .null)
  -- 6.1.6.3
  let m ← match firstValueOf clNode rdfLanguage with
    | some (.str l) =>
      if P.isWellFormedLang l then pure (mset m "@language" (.str l))
      else throw JsonLdError.invalidLanguageTaggedString
    | some _ => throw JsonLdError.invalidLanguageTaggedString
    | none => pure m
  -- 6.1.6.4
  let m ← match firstValueOf clNode rdfDirectionIri with
    | some (.str d) =>
      if d == "ltr" || d == "rtl" then pure (mset m "@direction" (.str d))
      else throw JsonLdError.invalidBaseDirection
    | some _ => throw JsonLdError.invalidBaseDirection
    | none => pure m
  return .obj m

/-- §8.4 step 6.1 for one cl. -/
def processCompoundLiteral (P : RdfParams) (name : String) (st : SerState) (cl : String) :
    Except JsonLdError SerState :=
  -- 6.1.1 cl entry must be a map
  match st.refOnce? cl with
  | some (.once clEntry) =>
    -- 6.1.5 cl node, removed from graph object
    match st.graphMap.node? name cl with
    | none => pure st
    | some clNode =>
      let st := { st with removed := st.removed ++ [(name, cl)] }
      -- 6.1.2 – 6.1.4 node, property, value
      match st.graphMap.node? clEntry.graph clEntry.node with
      | none => pure st
      | some node => do
        -- 6.1.6 each cl reference in the value of property in node
        let items := ((mget node clEntry.property).getD (.arr [])).asArray
        let items' ← items.mapM (rewriteClReference P cl clNode)
        let gm := st.graphMap.setNode clEntry.graph clEntry.node
          (mset node clEntry.property (.arr items'))
        pure { st with graphMap := gm }
  | _ => pure st

/-- §8.4 step 6.1: "If compound literal subjects has an entry for name, then for each cl which
is a key in that entry: ...". -/
def processCompoundLiterals (P : RdfParams) (name : String) (st : SerState) :
    Except JsonLdError SerState :=
  let cls := ((st.compoundLiteralSubjects.find? (fun p => p.1 == name)).map (·.2)).getD []
  cls.foldlM (processCompoundLiteral P name) st

/-- §8.4 step 6.4.3: "node represents a well-formed list node". -/
def isWellFormedListNode (st : SerState) (nodeG nodeId property : String) : Bool :=
  match st.graphMap.node? nodeG nodeId with
  | none => false
  | some node =>
    let single (k : String) : Bool := match mget node k with
      | some (.arr [_]) => true
      | _ => false
    let typeOk : Bool := match mget node "@type" with
      | none => true
      | some (.arr [.str t]) => t == rdfList
      | _ => false
    property == rdfRest && isBlankNodeId nodeId &&
      (match st.refOnce? nodeId with
       | some (.once _) => true
       | _ => false) &&
      single rdfFirst && single rdfRest && typeOk &&
      (mkeys node).all (fun k => k == "@id" || k == "@type" || k == rdfFirst || k == rdfRest)

/-- §8.4 step 6.4.3: traverse a list backwards from the usage of `rdf:nil`, with fuel. Returns
the list items (as references, in traversal order), list node identifiers and the head. -/
def traverseList (st : SerState) : Nat → ValueRef → List JValue → List String →
    List JValue × List String × ValueRef
  | 0, head, list, listNodes => (list, listNodes, head)
  | fuel + 1, head, list, listNodes =>
    -- node = head.graph/head.node, property = head.property
    if isWellFormedListNode st head.graph head.node head.property then
      -- 6.4.3.1 / 6.4.3.2
      let list := list ++ [refMarker { graph := head.graph, node := head.node, property := rdfFirst, idx := 0 }]
      let listNodes := listNodes ++ [head.node]
      -- 6.4.3.3 / 6.4.3.4
      match st.refOnce? head.node with
      | some (.once usage) =>
        -- 6.4.3.5
        if !isBlankNodeId usage.node then (list, listNodes, usage)
        else traverseList st fuel usage list listNodes
      | _ => (list, listNodes, head)
    else (list, listNodes, head)

/-- §8.4 step 6.4: convert the lists ending in `rdf:nil` of graph `name`. -/
def processLists (name : String) (fuel : Nat) (st : SerState) : SerState :=
  -- 6.2
  if !mhas (st.graphMap.graph name) rdfNil then st else
  -- 6.3 / 6.4
  let us := ((st.usages.find? (fun p => p.1 == name)).map (·.2)).getD []
  us.foldl (fun st usage =>
    -- 6.4.1 – 6.4.3
    let (list, listNodes, head) := traverseList st fuel usage [] []
    -- 6.4.4 – 6.4.6
    let st := st.modifyRef head (fun h =>
      .obj (mset (mremove h.asMap "@id") "@list" (.arr list.reverse)))
    -- 6.4.7
    { st with removed := st.removed ++ listNodes.map (fun n => (name, n)) }) st

/-- Resolve the reference markers collected into `@list` arrays (with fuel). -/
def resolveRefs (st : SerState) : Nat → JValue → JValue
  | 0, v => v
  | fuel + 1, v =>
    match v with
    | .obj m =>
      match mget m "@list" with
      | some (.arr items) =>
        .obj (mset m "@list" (.arr (items.map (fun it =>
          match markerRef? it with
          | some r => resolveRefs st fuel ((st.getRef r).getD .null)
          | none => resolveRefs st fuel it))))
      | _ => v
    | _ => v

/-- Resolve references in every property value of a node. -/
def resolveNode (st : SerState) (fuel : Nat) (node : JMap) : JMap :=
  node.map (fun p => match p.2 with
    | .arr xs => (p.1, .arr (xs.map (resolveRefs st fuel)))
    | other => (p.1, other))

/-- §8.4.2 Serialize RDF as JSON-LD Algorithm. "The algorithm takes one required and four
optional inputs: an RDF dataset dataset and the four optional arguments are the ordered flag,
defaulting to false, ..., rdfDirection defaulting to null, the useNativeTypes flag, defaulting
to false, and the useRdfType flag, defaulting to false." The processing mode (used by §8.5 step
2.5) is an extra input. -/
def serializeRdfAsJsonLd (P : RdfParams) (dataset : RdfDataset) (ordered : Bool := false)
    (rdfDirection : Option RdfDirection := none) (useNativeTypes : Bool := false)
    (useRdfType : Bool := false) (processingMode : String := "json-ld-1.1")
    (literalStep2_4 : Bool := false) :
    Except JsonLdError JValue := do
  -- 1. – 4.
  let st0 : SerState := {}
  -- 5. for each graph in dataset (default graph first)
  let graphs : List (String × RdfGraph) := ("@default", dataset.defaultGraph) :: dataset.namedGraphs
  let st ← graphs.foldlM (fun st gr => do
    let name := gr.1
    -- 5.2
    let st := { st with graphMap := msetIfAbsent st.graphMap name (.obj []) }
    -- 5.3
    let st := { st with compoundLiteralSubjects :=
      if st.compoundLiteralSubjects.any (fun p => p.1 == name) then st.compoundLiteralSubjects
      else st.compoundLiteralSubjects ++ [(name, [])] }
    -- 5.4
    let st := if name != "@default" then st.ensureNode "@default" name else st
    -- 5.7 "For each triple in graph": an RDF graph is a set, so a list given with repeated
    -- triples is read without the repetitions.
    (gr.2.foldl RdfGraph.add []).foldlM
      (fun st t => serializeTriple P processingMode rdfDirection useNativeTypes useRdfType name
        st t literalStep2_4) st) st0
  let fuel := (dataset.defaultGraph.length + (dataset.namedGraphs.map (·.2.length)).sum) + 2
  -- 6.
  let st ← (mkeys st.graphMap).foldlM (fun st name => do
    -- 6.1
    let st ← processCompoundLiterals P name st
    -- 6.2 – 6.4
    return processLists name fuel st) st
  -- 7. / 8.
  let isRemoved (g n : String) : Bool := st.removed.any (fun p => p.1 == g && p.2 == n)
  let defaultGraph := (st.graphMap.graph "@default").filter (fun p => !isRemoved "@default" p.1)
  let result := (orderedIf ordered defaultGraph).foldl (fun (result : List JValue) sn =>
    let subject := sn.1
    let node := resolveNode st fuel sn.2.asMap
    -- 8.1
    let node :=
      if mhas st.graphMap subject then
        let g := (st.graphMap.graph subject).filter (fun p => !isRemoved subject p.1)
        let ns := (orderedIf ordered g).filterMap (fun p =>
          let n := resolveNode st fuel p.2.asMap
          if mkeys n == ["@id"] then none else some (JValue.obj n))
        mset node "@graph" (.arr ns)
      else node
    -- 8.2
    if mkeys node == ["@id"] then result else result ++ [.obj node]) []
  -- 9.
  return .arr result

/-- §9.1 `fromRdf()`: "Set expanded result to the result of invoking the Serialize RDF as
JSON-LD Algorithm method using dataset and options." -/
def fromRdfApi (P : RdfParams) (input : RdfDataset) (options : JsonLdOptions) :
    Except JsonLdError JValue :=
  serializeRdfAsJsonLd P input options.ordered options.rdfDirection options.useNativeTypes
    options.useRdfType options.processingMode

end Owl2Verify.SemWeb.Full.JsonLdRdf
