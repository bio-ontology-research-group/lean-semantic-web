import Owl2Verify.SemWeb.Full.JsonLdFraming.Grammar

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.NodeMap

  Part 3 of the Lean translation of JSON-LD 1.1 Framing.  §4 "Framing makes use of the Node
  Map Generation algorithm to place each object defined in the JSON-LD document into a map
  of flattened subjects", and §5.1 step 14.7.1 uses Merge Node Maps.  Both belong to JSON-LD
  1.1 Processing Algorithms and API (§7.2, §7.3, §7.4); they are transcribed here, locally,
  as far as framing needs them (all of their steps, in fact).

  Modelling note.  §7.2 writes through references into a shared node map ("Reference the
  active subject entry of graph using the variable subject node").  Here the node map is
  threaded as state and every write re-reads the node from the current state, which gives the
  same result because the node map is the only shared structure (the `list` reference is
  threaded explicitly as a returned value).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming

/-! ## API §7.4 Generate Blank Node Identifier -/

/-- API §7.4.2: "The algorithm maintains an identifier map to relabel existing blank node
identifiers to new blank node identifiers, which is reset when the invoking algorithm is
initialized", with the counter of the §7.4 note ("maintain a counter and increment it when
generating a new identifier and appending it to a string such as _:b"). -/
structure IdentifierIssuer where
  counter : Nat := 0
  identifierMap : List (String × String) := []
  deriving Repr, Inhabited

/-- "generate a new unique blank node identifier" (`_:b` followed by the counter). -/
def IdentifierIssuer.fresh (g : IdentifierIssuer) : String × IdentifierIssuer :=
  ("_:b" ++ natToStr g.counter, { g with counter := g.counter + 1 })

/-- API §7.4.2 Generate Blank Node Identifier.
1. If identifier is not null and has an entry in the identifier map, return the mapped
   identifier.  2. Otherwise, generate a new unique blank node identifier.  3. If identifier
   is not null, create a new entry for identifier in identifier map ...  4. Return the new
   blank node identifier. -/
def generateBlankNodeIdentifier (g : IdentifierIssuer) (identifier : Option String) :
    String × IdentifierIssuer :=
  match identifier with
  | some id =>
    match g.identifierMap.find? (fun p => p.1 == id) with
    | some (_, m) => (m, g)
    | none =>
      let (n, g) := g.fresh
      (n, { g with identifierMap := g.identifierMap ++ [(id, n)] })
  | none => g.fresh

/-! ## API §7.2 Node Map Generation -/

/-- The nodes of graph `g` of a node map (empty if absent). -/
def nmGraph (nm : JObj) (g : String) : JObj := ((JObj.get? nm g).getD (.obj [])).asMap

/-- Node `id` of graph `g`. -/
def nmNode? (nm : JObj) (g id : String) : Option JObj :=
  (JObj.get? (nmGraph nm g) id).bind JValue.asMap?

/-- Replace node `id` of graph `g`. -/
def nmSetNode (nm : JObj) (g id : String) (node : JObj) : JObj :=
  JObj.set nm g (.obj (JObj.set (nmGraph nm g) id (.obj node)))

/-- Modify node `id` of graph `g` (no effect if absent). -/
def nmModify (nm : JObj) (g id : String) (f : JObj → JObj) : JObj :=
  match nmNode? nm g id with
  | some node => nmSetNode nm g id (f node)
  | none => nm

/-- "If node does not have an active property entry, create one and initialize its value to an
array containing x.  Otherwise, compare x against every item in the array ... If there is no
item equivalent to x, append x to the array" (API §7.2 steps 4.1, 6.5, 6.6.2). -/
def addUnlessEquivalent (node : JObj) (property : String) (x : JValue) : JObj :=
  match JObj.get? node property with
  | none => JObj.set node property (.arr [x])
  | some v =>
    let xs := v.asArray
    if containsEquiv xs x then node else JObj.set node property (.arr (xs ++ [x]))

/-- "append result to the value of the active property entry of subject node" (step 5.3). -/
def appendTo (node : JObj) (property : String) (x : JValue) : JObj :=
  match JObj.get? node property with
  | none => JObj.set node property (.arr [x])
  | some v => JObj.set node property (.arr (v.asArray ++ [x]))

/-- The state of Node Map Generation: the node map and the identifier issuer. -/
structure NMState where
  nodeMap : JObj
  issuer : IdentifierIssuer
  deriving Inhabited

/-- Modify node `id` of graph `g` in the state. -/
def NMState.modify (st : NMState) (g id : String) (f : JObj → JObj) : NMState :=
  { st with nodeMap := nmModify st.nodeMap g id f }

/-- Relabel a blank node identifier ("replace it with a newly generated blank node identifier
passing item for identifier"); other strings are unchanged. -/
def NMState.relabel (st : NMState) (s : String) : String × NMState :=
  if isBlankNodeId s then
    let (n, g) := generateBlankNodeIdentifier st.issuer (some s)
    (n, { st with issuer := g })
  else (s, st)

/-- API §7.2.2 step 3: "For each item in the @type entry of element, if any, or for the value
of @type, if the value of @type exists and is not an array: If item is a blank node identifier,
replace it with a newly generated blank node identifier passing item for identifier." -/
def relabelTypes (st : NMState) (element : JObj) : JObj × NMState :=
  match JObj.get? element "@type" with
  | some (.arr items) =>
    let (items', st) := items.foldl (fun (acc : List JValue × NMState) it =>
      match it with
      | .str s => let (n, st') := acc.2.relabel s; (acc.1 ++ [.str n], st')
      | other => (acc.1 ++ [other], acc.2)) ([], st)
    (JObj.set element "@type" (.arr items'), st)
  | some (.str s) =>
    let (n, st) := st.relabel s
    (JObj.set element "@type" (.str n), st)
  | _ => (element, st)

/-- Active subject of API §7.2: null, a node identifier, or a map ("Passing a map for active
subject indicates to the algorithm that a reverse property relationship is being
processed"). -/
inductive ActiveSubject where
  | none
  | id (s : String)
  | map (m : JObj)
  deriving Inhabited

/-- API §7.2.2 Node Map Generation (with fuel: one unit per nesting level).  "The algorithm
takes as input an expanded JSON-LD document element and a reference to a map node map.
Furthermore it has the optional parameters active graph (which defaults to @default), an active
subject, active property, and a reference to a map list."  The new value of `list` is
returned with the state.

Where step 4.1 or 5.3 has no subject node (a free-floating value), nothing is recorded. -/
def nodeMapGenerationF : Nat → JValue → NMState → String → ActiveSubject → Option String →
    Option (List JValue) → M (NMState × Option (List JValue))
  | 0, _, _, _, _, _, _ => .error .outOfFuel
  | fuel + 1, element, st, activeGraph, activeSubject, activeProperty, list =>
    match element with
    -- 1. "If element is an array, process each item in element as follows and then return"
    | .arr items =>
      items.foldlM (fun (acc : NMState × Option (List JValue)) item =>
        nodeMapGenerationF fuel item acc.1 activeGraph activeSubject activeProperty acc.2)
        (st, list)
    -- 2. "Otherwise element is a map."
    | .obj element0 => do
      let st := { st with nodeMap := JObj.setIfAbsent st.nodeMap activeGraph (.obj []) }
      let subjectId : Option String := match activeSubject with
        | .id s => some s
        | _ => Option.none
      -- 3.
      let (element, st) := relabelTypes st element0
      -- 4. "If element has an @value entry"
      if JObj.has element "@value" then
        match list with
        | Option.none =>
          match subjectId, activeProperty with
          | some sid, some ap =>
            return ((st.modify activeGraph sid
                      (fun sn => addUnlessEquivalent sn ap (.obj element)) ), Option.none)
          | _, _ => return (st, Option.none)
        | some l => return (st, some (l ++ [.obj element]))
      -- 5. "Otherwise, if element has an @list entry"
      else if JObj.has element "@list" then
        let (st, r) ← nodeMapGenerationF fuel ((JObj.get? element "@list").getD (.arr [])) st
          activeGraph activeSubject activeProperty (some [])
        let result := JValue.obj [("@list", .arr (r.getD []))]
        match list with
        | Option.none =>
          match subjectId, activeProperty with
          | some sid, some ap =>
            return ((st.modify activeGraph sid
                      (fun sn => appendTo sn ap result) ), Option.none)
          | _, _ => return (st, Option.none)
        | some l => return (st, some (l ++ [result]))
      -- 6. "Otherwise element is a node object"
      else
        -- 6.1 / 6.2
        let (id, st) := match JObj.get? element "@id" with
          | some (.str i) => st.relabel i
          | _ =>
            let (n, g) := generateBlankNodeIdentifier st.issuer Option.none
            (n, { st with issuer := g })
        let element := JObj.erase element "@id"
        -- 6.3 "If graph does not contain an entry id, create one ... @id whose value is id."
        let g6 := JObj.setIfAbsent (nmGraph st.nodeMap activeGraph) id (.obj [("@id", .str id)])
        let st := { st with nodeMap := JObj.set st.nodeMap activeGraph (.obj g6) }
        -- 6.5 reverse relationship / 6.6 forward
        let (st, list) := match activeSubject with
          | .map subj =>
            match activeProperty with
            | some ap => ((st.modify activeGraph id
                            (fun node => addUnlessEquivalent node ap (.obj subj)) ), list)
            | Option.none => (st, list)
          | _ =>
            match activeProperty with
            | some ap =>
              let reference := JValue.obj [("@id", .str id)]
              match list with
              | Option.none =>
                match subjectId with
                | some sid => ((st.modify activeGraph sid
                                  (fun sn => addUnlessEquivalent sn ap reference) ), Option.none)
                | Option.none => (st, Option.none)
              | some l => (st, some (l ++ [reference]))
            | Option.none => (st, list)
        -- 6.7 "@type": append each item unless already present
        let st := match JObj.get? element "@type" with
          | some tv =>
            (st.modify activeGraph id (fun node =>
                let existing := ((JObj.get? node "@type").getD (.arr [])).asArray
                let added := tv.asArray.foldl (fun (acc : List JValue) t =>
                  if acc.any (fun x => x == t) then acc else acc ++ [t]) existing
                JObj.set node "@type" (.arr added)) )
          | Option.none => st
        let element := JObj.erase element "@type"
        -- 6.8 "@index"
        let st ← match JObj.get? element "@index" with
          | some iv =>
            match nmNode? st.nodeMap activeGraph id with
            | some node =>
              match JObj.get? node "@index" with
              | some existing =>
                if jEquiv existing iv then pure st else throw (Err.api "conflicting indexes")
              | Option.none => pure (st.modify activeGraph id
                                        (fun n => JObj.set n "@index" iv) )
            | Option.none => pure st
          | Option.none => pure st
        let element := JObj.erase element "@index"
        -- 6.9 "@reverse"
        let st ← match JObj.get? element "@reverse" with
          | some rv => do
            let referencedNode : JObj := [("@id", .str id)]
            rv.asMap.foldlM (fun st (pv : String × JValue) =>
              pv.2.asArray.foldlM (fun st value => do
                let (st, _) ← nodeMapGenerationF fuel value st activeGraph (.map referencedNode)
                  (some pv.1) Option.none
                return st) st) st
          | Option.none => pure st
        let element := JObj.erase element "@reverse"
        -- 6.10 "@graph": recurse with id as active graph
        let st ← match JObj.get? element "@graph" with
          | some gv => do
            let (st, _) ← nodeMapGenerationF fuel gv st id .none Option.none Option.none
            pure st
          | Option.none => pure st
        let element := JObj.erase element "@graph"
        -- 6.11 "@included"
        let st ← match JObj.get? element "@included" with
          | some iv => do
            let (st, _) ← nodeMapGenerationF fuel iv st activeGraph .none Option.none Option.none
            pure st
          | Option.none => pure st
        let element := JObj.erase element "@included"
        -- 6.12 remaining entries "ordered by property"
        let st ← (sortEntries element).foldlM (fun st (pv : String × JValue) => do
          -- 6.12.1
          let (property, st) := st.relabel pv.1
          -- 6.12.2
          let st := (st.modify activeGraph id
                        (fun node => JObj.setIfAbsent node property (.arr [])) )
          -- 6.12.3
          let (st, _) ← nodeMapGenerationF fuel pv.2 st activeGraph (.id id) (some property)
            Option.none
          return st) st
        return (st, list)
    | _ => return (st, list)

/-- Nesting depth of a JSON value (fuel bound for Node Map Generation). -/
def JValue.depth : JValue → Nat
  | .arr xs => 1 + depthList xs
  | .obj kvs => 1 + depthObj kvs
  | _ => 0
where
  depthList : List JValue → Nat
    | [] => 0
    | x :: xs => max (JValue.depth x) (depthList xs)
  depthObj : List (String × JValue) → Nat
    | [] => 0
    | (_, v) :: rest => max (JValue.depth v) (depthObj rest)

/-- API §7.2 Node Map Generation with the defaults ("active graph (which defaults to
@default)", null active subject, active property and list), on a node map initialised as in
API §7.1 step 1 ("a single entry whose key is @default and whose value is an empty map") and a
fresh identifier map ("reset when the invoking algorithm is initialized").  Fuel: depth + 2,
one unit per nesting level (each recursive call is on a proper sub-value). -/
def nodeMapGeneration (element : JValue) : M JObj := do
  let st0 : NMState := { nodeMap := [("@default", .obj [])], issuer := {} }
  let (st, _) ← nodeMapGenerationF (element.depth + 2) element st0 "@default" .none
    Option.none Option.none
  return st.nodeMap

/-! ## API §7.3 Merge Node Maps -/

/-- API §7.3 Merge Node Maps.
1. Create result as an empty map
2. For each graph name and node map in graph map and for each id and node in node map:
   1. Initialize merged node to the value for id in result, initializing it with a new map
      consisting of a single entry @id whose value is id, if it does not exist.
   2. For each property and values in node:
      1. If property is a keyword other than @type, add property and values to merged node.
      2. Otherwise, merge each element from values into the values for property in merged
         node, initializing it to an empty array if necessary.
3. Return result.
("add" in 2.2.1 is read as setting the entry; "merge" as appending each element not already
present, up to equivalence.) -/
def mergeNodeMaps (graphMap : JObj) : JObj :=
  graphMap.foldl (fun result g =>
    g.2.asMap.foldl (fun result idNode =>
      let id := idNode.1
      let merged := ((JObj.get? result id).getD (.obj [("@id", .str id)])).asMap
      let merged := idNode.2.asMap.foldl (fun merged pv =>
        if isKeyword pv.1 && pv.1 != "@type" then JObj.set merged pv.1 pv.2
        else
          let merged := JObj.setIfAbsent merged pv.1 (.arr [])
          pv.2.asArray.foldl (fun m v =>
            let cur := ((JObj.get? m pv.1).getD (.arr [])).asArray
            if containsEquiv cur v then m else JObj.set m pv.1 (.arr (cur ++ [v]))) merged)
          merged
      JObj.set result id (.obj merged)) result) []

/-! ## Checks -/

/-- A blank node without `@id` gets `_:b0`; a referenced node gets its own entry. -/
theorem nodeMap_simple :
    (match nodeMapGeneration (.arr [.obj [
        ("http://ex/p", .arr [.obj [("@id", .str "http://ex/o")]])]]) with
     | .ok nm => JValue.sameDoc (.obj nm) (.obj [("@default", .obj [
          ("_:b0", .obj [("@id", .str "_:b0"),
                         ("http://ex/p", .arr [.obj [("@id", .str "http://ex/o")]])]),
          ("http://ex/o", .obj [("@id", .str "http://ex/o")])])])
     | .error _ => false) = true := by decide

/-- Conflicting `@index` values raise "conflicting indexes" (API §7.2 step 6.8). -/
theorem nodeMap_conflictingIndexes :
    errorOf (nodeMapGeneration (.arr [
        .obj [("@id", .str "http://ex/a"), ("@index", .str "1")],
        .obj [("@id", .str "http://ex/a"), ("@index", .str "2")]])) =
      some (.api "conflicting indexes") := by decide

/-- Merging unions `@type` across graphs (API §7.3 step 2.2.2). -/
theorem merge_types :
    JValue.sameDoc (.obj (mergeNodeMaps [
        ("@default", .obj [("http://ex/a", .obj [("@id", .str "http://ex/a"),
                                                 ("@type", .arr [.str "http://ex/T1"])])]),
        ("http://ex/g", .obj [("http://ex/a", .obj [("@id", .str "http://ex/a"),
                                                    ("@type", .arr [.str "http://ex/T2"])])])]))
      (.obj [("http://ex/a", .obj [("@id", .str "http://ex/a"),
                                   ("@type", .arr [.str "http://ex/T1", .str "http://ex/T2"])])])
      = true := by decide

end Owl2Verify.SemWeb.Full.JsonLdFraming
