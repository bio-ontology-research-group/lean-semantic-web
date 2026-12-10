/-
JSON-LD 1.1 API, Part 4: §7 Flattening Algorithms — §7.4 Generate Blank Node Identifier,
§7.2 Node Map Generation, §7.3 Merge Node Maps, §7.1 Flattening Algorithm, and the flatten()
method of §9.1.

Modelling note. The algorithms of §7.2 work on references into a shared node map ("Reference
the active subject entry of graph using the variable subject node"). Here the node map is
threaded as state and every write goes through `NodeMap.modifyNode`, which re-reads the node
from the current state; this gives the same result as writing through a reference, because the
node map is the only shared structure and every reference in §7.2 points into it (or is the
`list` accumulator, which is threaded explicitly).
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Compaction

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## §7.4 Generate Blank Node Identifier -/

/-- The state of §7.4: "The algorithm maintains an identifier map to relabel existing blank
node identifiers to new blank node identifiers, which is reset when the invoking algorithm is
initialized", together with the counter suggested by the note ("maintain a counter and increment
it when generating a new identifier and appending it to a string such as _:b"). -/
structure IdentifierIssuer where
  counter : Nat := 0
  identifierMap : List (String × String) := []
deriving Repr, Inhabited

/-- "generate a new unique blank node identifier" (counter scheme of the §7.4 note). -/
def IdentifierIssuer.fresh (g : IdentifierIssuer) : String × IdentifierIssuer :=
  ("_:b" ++ natToStr g.counter, { g with counter := g.counter + 1 })

/-- §7.4.2 Generate Blank Node Identifier. "The algorithm takes a single input variable
identifier which may be null.
1. If identifier is not null and has an entry in the identifier map, return the mapped
   identifier.
2. Otherwise, generate a new unique blank node identifier.
3. If identifier is not null, create a new entry for identifier in identifier map and set its
   value to the new blank node identifier.
4. Return the new blank node identifier." -/
def generateBlankNodeIdentifier (g : IdentifierIssuer) (identifier : Option String) :
    String × IdentifierIssuer :=
  match identifier with
  | some id =>
    match g.identifierMap.find? (fun p => p.1 == id) with
    | some (_, m) => (m, g)                                       -- 1.
    | none =>
      let (n, g) := g.fresh                                       -- 2.
      (n, { g with identifierMap := g.identifierMap ++ [(id, n)] })  -- 3.
  | none => g.fresh                                               -- 2. / 4.

/-! ## Node maps -/

/-- §7.2 "node map": a map from graph names to maps from node identifiers to node objects. -/
abbrev NodeMap := JMap

/-- The graph `g` of a node map (empty if absent). -/
def NodeMap.graph (nm : NodeMap) (g : String) : JMap := ((mget nm g).getD (.obj [])).asMap

/-- Node `id` of graph `g`. -/
def NodeMap.node? (nm : NodeMap) (g id : String) : Option JMap :=
  (mget (nm.graph g) id).bind JValue.asMap?

/-- Replace node `id` of graph `g`. -/
def NodeMap.setNode (nm : NodeMap) (g id : String) (node : JMap) : NodeMap :=
  mset nm g (.obj (mset (nm.graph g) id (.obj node)))

/-- Modify node `id` of graph `g` (no effect if there is no such node). -/
def NodeMap.modifyNode (nm : NodeMap) (g id : String) (f : JMap → JMap) : NodeMap :=
  match nm.node? g id with
  | some node => nm.setNode g id (f node)
  | none => nm

/-- "If node does not have an active property entry, create one and initialize its value to an
array containing x. Otherwise, compare x against every item in the array associated with the
active property entry of node. If there is no item equivalent to x, append x to the array."
(§7.2 steps 4.1.1–2, 6.5.1–2, 6.6.2.1–2) -/
def addUnlessEquivalent (node : JMap) (property : String) (x : JValue) : JMap :=
  match mget node property with
  | none => mset node property (.arr [x])
  | some v =>
    let xs := v.asArray
    if containsEquiv xs x then node else mset node property (.arr (xs ++ [x]))

/-- Append without comparison ("append result to the value of the active property entry",
§7.2 step 5.3). -/
def appendTo (node : JMap) (property : String) (x : JValue) : JMap :=
  match mget node property with
  | none => mset node property (.arr [x])
  | some v => mset node property (.arr (v.asArray ++ [x]))

/-- State threaded through Node Map Generation: the node map and the blank node issuer. -/
structure NMState where
  nodeMap : NodeMap
  issuer : IdentifierIssuer
deriving Inhabited

/-- Modify a node of the node map in the state. -/
def NMState.modify (st : NMState) (g id : String) (f : JMap → JMap) : NMState :=
  { st with nodeMap := st.nodeMap.modifyNode g id f }

/-- Relabel one blank node identifier (§7.2 steps 3.1, 6.1, 6.12.1: "replace it with a newly
generated blank node identifier passing item for identifier"). -/
def NMState.relabel (st : NMState) (s : String) : String × NMState :=
  if isBlankNodeId s then
    let (n, g) := generateBlankNodeIdentifier st.issuer (some s)
    (n, { st with issuer := g })
  else (s, st)

/-- §7.2 step 3: "For each item in the @type entry of element, if any, or for the value of
@type, if the value of @type exists and is not an array: If item is a blank node identifier,
replace it with a newly generated blank node identifier passing item for identifier." -/
def relabelTypes (st : NMState) (elementMap : JMap) : JMap × NMState :=
  match mget elementMap "@type" with
  | some (.arr items) =>
    let (items', st) := items.foldl (fun (acc : List JValue × NMState) it =>
      match it with
      | .str s => let (n, st) := acc.2.relabel s; (acc.1 ++ [.str n], st)
      | other => (acc.1 ++ [other], acc.2)) ([], st)
    (mset elementMap "@type" (.arr items'), st)
  | some (.str s) =>
    let (n, st) := st.relabel s
    (mset elementMap "@type" (.str n), st)
  | _ => (elementMap, st)

/-- §7.2.2 Node Map Generation, with fuel. "The algorithm takes as input an expanded JSON-LD
document element and a reference to a map node map. Furthermore it has the optional parameters
active graph (which defaults to @default), an active subject, active property, and a reference
to a map list." The active subject is a string (node identifier) or a map (the referenced node
of a reverse property); the `list` reference is threaded: the function returns its new value.

Where the text references a graph that is not yet an entry of node map (step 2 after the
recursive call of step 6.10), the graph is created empty (see Observations). Where step 4 or 5
has no subject node (a free-floating value), nothing is recorded. -/
def nodeMapGenerationF : Nat → JValue → NMState → String → Option JValue → Option String →
    Option (List JValue) → Except JsonLdError (NMState × Option (List JValue))
  | 0, _, _, _, _, _, _ => .error .outOfFuel
  | fuel + 1, element, st, activeGraph, activeSubject, activeProperty, list =>
    match element with
    -- 1. array
    | .arr items =>
      items.foldlM (fun (acc : NMState × Option (List JValue)) item =>
        nodeMapGenerationF fuel item acc.1 activeGraph activeSubject activeProperty acc.2)
        (st, list)
    -- 2. map
    | .obj elementMap0 => do
      let st := { st with nodeMap := msetIfAbsent st.nodeMap activeGraph (.obj []) }
      let subjectId : Option String := match activeSubject with
        | some (.str s) => some s
        | _ => none
      -- 3. relabel @type
      let (elementMap, st) := relabelTypes st elementMap0
      let element := JValue.obj elementMap
      -- 4. value object
      if element.has "@value" then
        match list with
        | none =>
          match subjectId, activeProperty with
          | some sid, some ap =>
            return (st.modify activeGraph sid (fun sn => addUnlessEquivalent sn ap element), none)
          | _, _ => return (st, none)
        | some l => return (st, some (l ++ [element]))
      -- 5. list object
      else if element.has "@list" then
        let (st, r) ← nodeMapGenerationF fuel ((element.get? "@list").getD (.arr [])) st
          activeGraph activeSubject activeProperty (some [])
        let result := JValue.obj [("@list", .arr (r.getD []))]
        match list with
        | none =>
          match subjectId, activeProperty with
          | some sid, some ap =>
            return (st.modify activeGraph sid (fun sn => appendTo sn ap result), none)
          | _, _ => return (st, none)
        | some l => return (st, some (l ++ [result]))
      -- 6. node object
      else
        -- 6.1 / 6.2
        let (id, st) := match mget elementMap "@id" with
          | some (.str i) => st.relabel i
          | _ =>
            let (n, g) := generateBlankNodeIdentifier st.issuer none
            (n, { st with issuer := g })
        let elementMap := mremove elementMap "@id"
        -- 6.3
        let g6 := msetIfAbsent (st.nodeMap.graph activeGraph) id (.obj [("@id", .str id)])
        let st := { st with nodeMap := mset st.nodeMap activeGraph (.obj g6) }
        -- 6.5 / 6.6
        let (st, list) := match activeSubject with
          | some (.obj subj) =>
            match activeProperty with
            | some ap => (st.modify activeGraph id (fun node => addUnlessEquivalent node ap (.obj subj)), list)
            | none => (st, list)
          | _ =>
            match activeProperty with
            | some ap =>
              let reference := JValue.obj [("@id", .str id)]
              match list with
              | none =>
                match subjectId with
                | some sid => (st.modify activeGraph sid (fun sn => addUnlessEquivalent sn ap reference), none)
                | none => (st, none)
              | some l => (st, some (l ++ [reference]))
            | none => (st, list)
        -- 6.7 @type
        let st := match mget elementMap "@type" with
          | some tv =>
            st.modify activeGraph id (fun node =>
              let existing := ((mget node "@type").getD (.arr [])).asArray
              let added := tv.asArray.foldl (fun (acc : List JValue) t =>
                if acc.any (fun x => jEquiv x t) then acc else acc ++ [t]) existing
              mset node "@type" (.arr added))
          | none => st
        let elementMap := mremove elementMap "@type"
        -- 6.8 @index
        let st ← match mget elementMap "@index" with
          | some iv =>
            match st.nodeMap.node? activeGraph id with
            | some node =>
              match mget node "@index" with
              | some existing =>
                if jEquiv existing iv then pure st else throw JsonLdError.conflictingIndexes
              | none => pure (st.modify activeGraph id (fun n => mset n "@index" iv))
            | none => pure st
          | none => pure st
        let elementMap := mremove elementMap "@index"
        -- 6.9 @reverse
        let st ← match mget elementMap "@reverse" with
          | some rv => do
            let referencedNode := JValue.obj [("@id", .str id)]
            rv.asMap.foldlM (fun st (pv : String × JValue) =>
              pv.2.asArray.foldlM (fun st value => do
                let (st, _) ← nodeMapGenerationF fuel value st activeGraph (some referencedNode)
                  (some pv.1) none
                return st) st) st
          | none => pure st
        let elementMap := mremove elementMap "@reverse"
        -- 6.10 @graph
        let st ← match mget elementMap "@graph" with
          | some gv => do
            let (st, _) ← nodeMapGenerationF fuel gv st id none none none
            pure st
          | none => pure st
        let elementMap := mremove elementMap "@graph"
        -- 6.11 @included
        let st ← match mget elementMap "@included" with
          | some iv => do
            let (st, _) ← nodeMapGenerationF fuel iv st activeGraph none none none
            pure st
          | none => pure st
        let elementMap := mremove elementMap "@included"
        -- 6.12 remaining properties, ordered by property
        let st ← (sortByKey elementMap).foldlM (fun st (pv : String × JValue) => do
          -- 6.12.1
          let (property, st) := st.relabel pv.1
          -- 6.12.2
          let st := st.modify activeGraph id (fun node => msetIfAbsent node property (.arr []))
          -- 6.12.3
          let (st, _) ← nodeMapGenerationF fuel pv.2 st activeGraph (some (.str id))
            (some property) none
          return st) st
        return (st, list)
    | _ => return (st, list)

/-- Fuel for Node Map Generation: one call per nesting level. -/
def nodeMapFuel (element : JValue) : Nat := element.depth + 2

/-- §7.2 Node Map Generation with the defaults "active graph (which defaults to @default)" and
null active subject, active property and list. -/
def nodeMapGeneration (element : JValue) (st : NMState) (activeGraph : String := "@default") :
    Except JsonLdError NMState := do
  let (st, _) ← nodeMapGenerationF (nodeMapFuel element) element st activeGraph none none none
  return st

/-! ## §7.3 Merge Node Maps -/

/-- §7.3 Merge Node Maps.
1. Create result as an empty map
2. For each graph name and node map in graph map and for each id and node in node map:
   1. Initialize merged node to the value for id in result, initializing it with a new map
      consisting of a single entry @id whose value is id, if it does not exist.
   2. For each property and values in node:
      1. If property is a keyword other than @type, add property and values to merged node.
      2. Otherwise, merge each element from values into the values for property in merged node,
         initializing it to an empty array if necessary.
3. Return result.
("merge" is read as: append unless an equivalent element is present.) -/
def mergeNodeMaps (graphMap : NodeMap) : JMap :=
  graphMap.foldl (fun result g =>
    g.2.asMap.foldl (fun result idNode =>
      let id := idNode.1
      let merged := ((mget result id).getD (.obj [("@id", .str id)])).asMap
      let merged := idNode.2.asMap.foldl (fun merged pv =>
        if isKeyword pv.1 && pv.1 != "@type" then mset merged pv.1 pv.2
        else
          let merged := msetIfAbsent merged pv.1 (.arr [])
          pv.2.asArray.foldl (fun m v =>
            let cur := ((mget m pv.1).getD (.arr [])).asArray
            if containsEquiv cur v then m else mset m pv.1 (.arr (cur ++ [v]))) merged) merged
      mset result id (.obj merged)) result) []

/-! ## §7.1 Flattening Algorithm -/

/-- A node whose only entry is `@id` ("unless the only entry of node is @id"). -/
def onlyId (node : JValue) : Bool := node.keys == ["@id"]

/-- §7.1.2 Flattening Algorithm. "The required input is an element to flatten. The optional
input is the ordered flag". The identifier map is reset ("before this algorithm is run, the
identifier map is reset"): a fresh `IdentifierIssuer` is used.
1. Initialize node map to a map consisting of a single entry whose key is @default and whose
   value is an empty map.
2. Perform the Node Map Generation algorithm, passing element and node map.
3. Initialize default graph to the value of the @default entry of node map.
4. For each key-value pair graph name-graph in node map where graph name is not @default,
   ordered lexicographically by graph name if ordered is true: ...
5. Initialize an empty array flattened.
6. For each id-node pair in default graph ordered lexicographically by id if ordered is true,
   add node to flattened, unless the only entry of node is @id.
7. Return flattened. -/
def flattening (element : JValue) (ordered : Bool := false) : Except JsonLdError JValue := do
  -- 1. / 2.
  let st ← nodeMapGeneration element { nodeMap := [("@default", .obj [])], issuer := {} }
  let nodeMap := st.nodeMap
  -- 3.
  let defaultGraph0 := nodeMap.graph "@default"
  -- 4.
  let defaultGraph := (orderedIf ordered (nodeMap.filter (fun p => p.1 != "@default"))).foldl
    (fun dg g =>
      let graphName := g.1
      -- 4.1
      let dg := msetIfAbsent dg graphName (.obj [("@id", .str graphName)])
      -- 4.2
      let entry := ((mget dg graphName).getD (.obj [])).asMap
      -- 4.3 / 4.4
      let nodes := (orderedIf ordered g.2.asMap).filterMap (fun p =>
        if onlyId p.2 then none else some p.2)
      mset dg graphName (.obj (mset entry "@graph" (.arr nodes)))) defaultGraph0
  -- 5. / 6.
  let flattened := (orderedIf ordered defaultGraph).filterMap (fun p =>
    if onlyId p.2 then none else some p.2)
  -- 7.
  return .arr flattened

/-- §9.1 `flatten()`, steps 4–6: expansion is the parameter `expand`; step 5 "Initialize an
empty identifier map" is the fresh issuer inside `flattening`; step 6.1 compacts with the
compact() method when a context is given. -/
def flattenApi (P : CompactParams) (expand : JValue → Except JsonLdError JValue)
    (input : JValue) (context : JValue) (options : JsonLdOptions)
    (documentIri : Option String := none) : Except JsonLdError JValue := do
  -- 4.
  let expandedInput ← expand input
  -- 6.
  let flattenedOutput ← flattening expandedInput options.ordered
  -- 6.1
  match context with
  | .null => return flattenedOutput
  | c => compactApi P expand flattenedOutput c options documentIri

end Owl2Verify.SemWeb.Full.JsonLdRdf
