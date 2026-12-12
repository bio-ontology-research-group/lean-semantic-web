import Owl2Verify.SemWeb.Full.JsonLdFraming.NodeMap

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.Algorithm

  Part 4 of the Lean translation of JSON-LD 1.1 Framing (W3C Recommendation 16 July 2020):
  §4.3 Value Pattern Matching Algorithm, §4.2 Frame Matching Algorithm, §4.1.2 Framing
  Algorithm.

  Where the text cannot be executed as written (see the coverage file, Observations), the
  choice made is documented at the step and, for the choices that change results, made
  switchable through `Readings`: the default values are the readings that reproduce the
  document's own examples and the official test suite; the alternative values are the
  literal readings, kept so that the difference can be stated as a theorem.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming

/-! ## Reading switches -/

/-- §4.3 step 3.2/3.3 "t1 is in t2, or t1 is not null and t2 is wildcard, or null, or t1 is
null and t2 is null or match none" has two parses (Observation O14). -/
inductive ValueReading where
  /-- "t1 is not null and t2 is wildcard" (", or null" belongs to the next clause): a typed
  value does not match a pattern without `@type`.  Reference-implementation reading; needed by
  test #t0045. -/
  | strict
  /-- "t1 is not null and t2 is wildcard or null": a pattern without `@type` matches values
  of any type. -/
  | lax
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Switches for the places where the text is ambiguous or contradicts the examples. -/
structure Readings where
  /-- §4.3 parse (O14). -/
  valueReading : ValueReading := .strict
  /-- §4.1.2 step 7.3.3 "Otherwise, append a copy of item to active property in output":
  `true` filters the item through §4.3 against the property's frame when that frame is a
  value pattern ("The Value Pattern Matching Algorithm is used as part of the Framing ...
  algorithms", §4.3; Example 14; test #t0045).  `false`: literal, every value is copied
  (O13). -/
  filterValues : Bool := true
  /-- §4.2 steps 2.4–2.10 never let match none `[]` match an absent property, although the
  definition of match none ("An empty array matches no values") and Examples 10/11 need it.
  `true`: "property matches if values is empty and the value of property in frame is match
  none" is added before step 2.7.  `false`: literal (O11). -/
  matchNoneOnAbsent : Bool := true
  /-- §4.1.2 step 6 "invoke the algorithm using ... subjects, frame, output as parent, and
  @included as active property".  `true`: the value of `@included` in frame is the frame of
  the recursive call (test #tin01).  `false`: literal, frame itself (O16). -/
  includedSubframe : Bool := true
  /-- §4.2 has no rule for list patterns (`{"@list": [...]}` as the value of a property in a
  frame; Observation O12).  `true` (added in the completion pass): the property matches when
  a list object in values has an item that matches the first element of the pattern's `@list`
  (value matching for a value pattern, recursive node matching for any other map), the rule of
  the reference implementation (jsonld.js `_filterSubject`) needed by tests #t0056, #t0057,
  #t0067.  `false`: literal, such a frame value is treated by step 2.9 and never matches. -/
  listPatterns : Bool := true
  /-- JSON-LD 1.1 §9.6 lets value patterns constrain `@direction`; §4.3 compares only `@value`,
  `@type` and `@language` (Observation O23).  `false` (default): §4.3 as written, which all
  tested processors follow (review NJLDF-23).  `true`: `@direction` compared like `@language`.
  Added in the completion pass. -/
  directionInPatterns : Bool := false
  /-- §4.2 step 2.1.2 (read with "@id" for "@type") makes `"@id": []` match every node, while
  the Note says it "would never match any node object" (Observation O10).  `false` (default):
  the Note.  `true`: the step, which jsonld.js, PyLD and Ruby follow (review NJLDF-10).  Added
  in the completion pass. -/
  idMatchNoneMatches : Bool := false
  deriving Repr, Inhabited

/-! ## §4.3 Value Pattern Matching Algorithm -/

/-- "x is in p" for a pattern entry `p` (an array of values or a single value). -/
def inPattern (x : JValue) (p : Option JValue) : Bool :=
  match p with
  | none => false
  | some v => v.asArray.any (fun y => y == x)

/-- The pattern entry is wildcard (`{}` or `[{}]`). -/
def patIsWildcard (p : Option JValue) : Bool :=
  match p with
  | some v => isWildcard v
  | none => false

/-- The pattern entry is match none (`[]`). -/
def patIsMatchNone (p : Option JValue) : Bool :=
  match p with
  | some v => isMatchNone v
  | none => false

/-- Step 2: "where string values of @language are normalized to lower case". -/
def lowerLangPattern : JValue → JValue
  | .str s => .str (toLowerAscii s)
  | .arr xs => .arr (xs.map (fun x => match x with
      | .str s => .str (toLowerAscii s)
      | y => y))
  | v => v

/-- §4.3 one component (steps 3.2 and 3.3): "x1 is in x2, or x1 is not null and x2 is
wildcard, or null, or x1 is null and x2 is null or match none", in the chosen parse. -/
def componentMatches (reading : ValueReading) (x1 : JValue) (x2 : Option JValue) : Bool :=
  inPattern x1 x2 ||
  (!x1.isNull && patIsWildcard x2) ||
  (reading == .lax && !x1.isNull && x2.isNone) ||
  (x1.isNull && (x2.isNone || patIsMatchNone x2))

/-- §4.3 Value Pattern Matching Algorithm.  "The algorithm takes a value pattern (pattern) and
value object (value) as parameters.
1. Let v1, t1, and l1 be the values of @value, @type, and @language in value, or null if none
   exists, where values of @language are normalized to lower case.
2. Let v2, t2, and l2 be the values of @value, @type, and @language in value pattern, or null
   if none exists, where string values of @language are normalized to lower case.
3. Value matches pattern when pattern is wildcard, or:
   1. v1 is in v2, or v1 is not null and v2 is wildcard, and
   2. t1 is in t2, or t1 is not null and t2 is wildcard, or null, or t1 is null and t2 is null
      or match none, and
   3. l1 is in l2, or l1 is not null and l2 is wildcard, or null, or l1 is null and l2 is null
      or match none." -/
def valuePatternMatchesDir (reading : ValueReading) (withDirection : Bool)
    (pattern value : JObj) : Bool :=
  -- 1.
  let v1 := (JObj.get? value "@value").getD .null
  let t1 := (JObj.get? value "@type").getD .null
  let l1 := match JObj.get? value "@language" with
    | some (.str s) => JValue.str (toLowerAscii s)
    | some v => v
    | none => .null
  -- 2.
  let v2 := JObj.get? pattern "@value"
  let t2 := JObj.get? pattern "@type"
  let l2 := (JObj.get? pattern "@language").map lowerLangPattern
  -- 3.
  -- (O23, switch `directionInPatterns`) d1, d2 for `@direction` (JSON-LD 1.1 §9.6)
  let d1 := (JObj.get? value "@direction").getD .null
  let d2 := JObj.get? pattern "@direction"
  isEmptyFrameMap pattern ||
  ((inPattern v1 v2 || (!v1.isNull && patIsWildcard v2)) &&
   componentMatches reading t1 t2 &&
   componentMatches reading l1 l2 &&
   (!withDirection || componentMatches reading d1 d2))

/-- §4.3 Value Pattern Matching Algorithm as written (`@direction` not compared). -/
def valuePatternMatches (reading : ValueReading) (pattern value : JObj) : Bool :=
  valuePatternMatchesDir reading false pattern value

/-! ## §4.2 Frame Matching Algorithm -/

/-- The outcome for one property of the frame (§4.2 step 2): "property matches", the default
match of step 2.5 (which counts only if "any other property in node has a non-default match"),
"property does not match", or "node does not match ... and processing is terminated /
further matching is aborted" (steps 2.3, 2.6). -/
inductive PropMatch where
  | matches
  | defaultMatch
  | noMatch
  | abort
  deriving Repr, BEq, DecidableEq, Inhabited

/-- §4.2 "All properties, including @id and @type, but no other keywords are considered when
matching a frame." -/
def matchingProperties (frame : JObj) : JObj :=
  frame.filter (fun e => !isKeyword e.1 || e.1 == "@id" || e.1 == "@type")

/-- §4.2 step 2.1 (@id).  "1. property matches if the @id property in frame includes any IRI in
values.  2. Otherwise, property matches if the @type property in frame is wildcard or match
none."  Step 2.1.2 is read with "@id" for "@type" (O10), and match none for `@id` does not
match (the Note: "the "@id": [] pattern would never match any node object").  Step 2.3: no
match aborts. -/
def matchId (frameValue : JValue) (values : List JValue) : PropMatch :=
  if (frameIris frameValue).any (fun i => values.any (fun v => v == .str i)) then .matches
  else if isWildcard frameValue then .matches
  else .abort

/-- §4.2 step 2.2 (@type).  "1. property matches if the @type property in frame includes any
IRI in values.  2. Otherwise, property matches if values is not empty and the @type property in
frame is wildcard.  3. Otherwise, property matches if values is empty and the @type property in
frame is match none.  4. Otherwise, property matches if the @type property in frame is a
default object.  5. Otherwise, property does not match."  Step 2.3: no match aborts. -/
def matchType (frameValue : JValue) (values : List JValue) : PropMatch :=
  if (frameIris frameValue).any (fun i => values.any (fun v => v == .str i)) then .matches
  else if !values.isEmpty && isWildcard frameValue then .matches
  else if values.isEmpty && isMatchNone frameValue then .matches
  else if frameValue.asArray.any isDefaultObject then .matches
  else .abort

/-- §4.2 step 2.5: "the value of property in frame is a map containing only the @default
entry with any value". -/
def onlyDefault (frameValue : JValue) : Bool :=
  match frameValue with
  | .arr [.obj [("@default", _)]] => true
  | .obj [("@default", _)] => true
  | _ => false

/-- Combine the per-property outcomes (§4.2 step 2): "If requireAll is true, node matches if all
properties (property) in frame match ...  Or, if requireAll is false, if any of the properties
(property) in frame match".  A default match (step 2.5) counts only together with a
non-default match of another property; an abort fails the node in both modes. -/
def combineMatches (requireAll : Bool) (rs : List PropMatch) : Bool :=
  !(rs.contains .abort) &&
  (!requireAll || !(rs.contains .noMatch)) &&
  rs.contains .matches

/-- The node object of `id` in a node map (the node reference itself if the map has no entry). -/
def lookupNode (nodes : JObj) (id : String) : JObj :=
  match JObj.get? nodes id with
  | some (.obj m) => m
  | _ => [("@id", .str id)]

/-- §4.2 Frame Matching Algorithm for one node (with fuel: one unit per level of node-pattern
nesting).  "The frame matching algorithm takes the framing state (state), a list of subjects to
match from the map of flattened subjects (subjects), a frame to match against (frame), and the
requireAll flag and returns a list of matched subjects by filtering each node in subjects as
follows" (steps 1–2 below). -/
def nodeMatchesF (R : Readings) : Nat → FramingState → JObj → Bool → JObj → M Bool
  | 0, _, _, _, _ => .error .outOfFuel
  | fuel + 1, st, frame, requireAll, node => do
    let props := matchingProperties frame
    -- 1. "node matches if frame has no properties."
    if props.isEmpty then return true
    -- 2.
    let rs ← props.mapM (fun (e : String × JValue) => do
      let property := e.1
      let frameValue := e.2
      -- "For the values of each property from frame in node"
      let values := JObj.values node property
      -- 2.1 @id
      if property == "@id" then
        return (if R.idMatchNoneMatches && isMatchNone frameValue then .matches
                else matchId frameValue values)
      -- 2.2 @type
      else if property == "@type" then return matchType frameValue values
      else
        -- 2.4 "the value of property in frame MUST be empty, or an array containing a valid
        -- frame" (expanded frames: an array of maps; a single map is accepted).
        let pats := frameValue.asArray
        if !(pats.all JValue.isMap) then invalidFrame
        -- 2.5 default match
        else if values.isEmpty && onlyDefault frameValue then return .defaultMatch
        -- 2.6 "node does not match if values is not empty and the value of property in frame
        -- is match none, and further matching is aborted."
        else if !values.isEmpty && isMatchNone frameValue then return .abort
        -- (O11) match none on an absent property
        else if R.matchNoneOnAbsent && values.isEmpty && isMatchNone frameValue then
          return .matches
        -- 2.7 "property matches if values is not empty and the value of property in frame is
        -- wildcard."
        else if !values.isEmpty && isWildcard frameValue then return .matches
        -- (O12, switch `listPatterns`) list pattern: some item of a list object in values
        -- matches the first element of the pattern's `@list`.
        else if R.listPatterns && pats.any isListObject then
          let items := (values.filter isListObject).flatMap
            (fun l => ((l.get? "@list").getD (.arr [])).asArray)
          let found ← pats.filter isListObject |>.anyM (fun lp =>
            match ((lp.get? "@list").getD (.arr [])).asArray with
            | lv :: _ =>
              if isValueObject lv then
                pure (items.any (fun it => isValueObject it &&
                  valuePatternMatchesDir R.valueReading R.directionInPatterns lv.asMap it.asMap))
              else if lv.isMap then
                (items.filterMap nodeReferenceId? |>.filter (fun s => JObj.has st.subjectMap s)).anyM
                  (fun s => nodeMatchesF R fuel st lv.asMap requireAll (lookupNode st.subjectMap s))
              else pure false
            | [] => pure false)
          return (if found then .matches else .noMatch)
        -- 2.8 value pattern: "property matching is determined using the Value matching
        -- algorithm" (some value matches some pattern).
        else if pats.any isValuePatternMap then
          return (if pats.any (fun p => isValuePatternMap p &&
                    values.any (fun v => isValueObject v &&
                      valuePatternMatchesDir R.valueReading R.directionInPatterns p.asMap v.asMap))
                  then .matches else .noMatch)
        else
          -- 2.9 "for any node pattern ... which is one of the values of property in frame:
          -- 1. Let value subjects be the list of subjects from the map of flattened subjects
          -- matching the node object values from values.  2. Let matched subjects be the
          -- result of calling this algorithm recursively ...  3. property matches if matched
          -- subjects is not empty."
          let valueSubjects := values.filterMap nodeReferenceId? |>.filter
            (fun s => JObj.has st.subjectMap s)
          let found ← pats.filter isNodePattern |>.anyM (fun np =>
            valueSubjects.anyM (fun s =>
              nodeMatchesF R fuel st np.asMap requireAll (lookupNode st.subjectMap s)))
          -- 2.10 "Otherwise, property does not match."
          return (if found then .matches else .noMatch))
    return combineMatches requireAll rs

/-- Fuel for §4.2: the nesting depth of the frame plus one. -/
def matchFuel (frame : JObj) : Nat := (JValue.obj frame).depth + 2

/-- §4.2 "returns a list of matched subjects": the subjects of the current graph whose node
object matches.  Each id is looked up in the graph named by the graph name in state
(Observation O8). -/
def matchSubjects (R : Readings) (st : FramingState) (subjects : List String) (frame : JObj)
    (requireAll : Bool) : M (List (String × JObj)) :=
  subjects.filterMapM (fun id => do
    let node := lookupNode (st.graph st.graphName) id
    let ok ← nodeMatchesF R (matchFuel frame) st frame requireAll node
    return (if ok then some (id, node) else none))

/-! ## §4.1.2 Framing Algorithm -/

/-- The embedded-node record of §4.1.2 steps 4.2 and 4.4 ("an existing embedded node in parent
associated with graph name and id in state"): the (graph name, id) pairs already embedded.
The document does not say when it is filled or reset (Observation O9); it is filled when a node
passes steps 4.2–4.4 and reset for every match of the top-level invocation. -/
abbrev Embeds := List (String × String)

/-- §4.1.2 "Note that if parent is an array, active property MUST be null, and if it is a map, it
MUST NOT be null."  Added in the completion pass; every invocation in `framingF` satisfies it
(frame() step 16 and step 7.5.2.2 pass an array and null; steps 5.3, 6, 7.3.1.1 and 7.3.2 pass
a map and a property). -/
def parentActiveOk (parent : JValue) (activeProperty : Option String) : Bool :=
  match parent, activeProperty with
  | .arr _, none => true
  | .obj _, some _ => true
  | _, _ => false

/-- §4.1.2 "The algorithm adds elements to parent either by appending the element to parent, if
it is an array, or by appending it to an array associated with active property in parent, if
it is a map."  Outside `parentActiveOk` the parent is returned unchanged. -/
def addToParent (parent : JValue) (activeProperty : Option String) (x : JValue) : JValue :=
  match parent, activeProperty with
  | .arr xs, _ => .arr (xs ++ [x])
  | .obj m, some p => .obj (addValue m p x true)
  | p, _ => p

/-- The name of an embed flag value. -/
def Embed.name : Embed → String
  | .always => "@always"
  | .once => "@once"
  | .never => "@never"

/-- §4.1.2 steps 7.3.1.1 and 7.3.2: "If frame does not exist, create a new frame using a new map
with properties for @embed, @explicit and @requireAll taken from embed, explicit and
requireAll." -/
def implicitFrame (embed : Embed) (explicit requireAll : Bool) : JValue :=
  .obj [("@embed", .str embed.name), ("@explicit", .bool explicit),
        ("@requireAll", .bool requireAll)]

/-- "the first value from property in frame". -/
def firstFrameValue? (frame : JObj) (p : String) : Option JValue :=
  match JObj.get? frame p with
  | some (.arr (x :: _)) => some x
  | some (.obj m) => some (.obj m)
  | _ => none

/-- §4.1.2 step 7.3.3 with the §4.3 filter (O13): keep `item` unless the property's frame is a
value pattern that `item` does not match.  A pattern without `@value`, `@type` and `@language`
keeps everything. -/
def keepValue (R : Readings) (subframe item : JValue) : Bool :=
  if !R.filterValues then true
  else
    let p := subframe.asMap
    if !(JObj.has p "@value" || JObj.has p "@type" || JObj.has p "@language") then true
    else valuePatternMatchesDir R.valueReading R.directionInPatterns p item.asMap

/-- §4.1.2 step 7.4 eligibility: "For each non-keyword property and objects in frame (other than
`@type) that is not in output".  Read as: non-keyword properties, and `@type` when its frame
value is a default object (§2.2 "Default values may also be used for @type"; O18). -/
def defaultEligible (frame : JObj) (property : String) : Bool :=
  !isKeyword property ||
  (property == "@type" && (match firstFrameValue? frame "@type" with
    | some v => isDefaultObject v
    | none => false))

/-- §4.1.2 steps 7.4.1–7.4.4 for one frame entry. -/
def addDefault (st : FramingState) (frame : JObj) (output : JObj) (pe : String × JValue) :
    M JObj :=
  let property := pe.1
  if !defaultEligible frame property || JObj.has output property then pure output
  else
    -- 7.4.1/7.4.2 "Set property frame to the first value in objects or a newly created frame
    -- object if value is objects.  property frame MUST be a map."
    let pf := match pe.2 with
      | .arr (x :: _) => x
      | .arr [] => .obj []
      | x => x
    match pf with
    | .obj pfm =>
      -- 7.4.3 "Skip property and property frame if property frame contains @omitDefault with a
      -- value of true, or does not contain @omitDefault and the value of the omit default flag
      -- in state is true."
      let skip := match JObj.get? pfm "@omitDefault" with
        | some v => boolFlag v
        | none => st.omitDefault
      if skip then pure output
      -- 7.4.4 "Add property to output with a new map having a property @preserve and a value
      -- that is a copy of the value of @default in frame if it exists, or the string @null
      -- otherwise."  ("in frame" read as: in property frame, O19.)
      else
        let dv := (JObj.get? pfm "@default").getD (.str "@null")
        pure (JObj.set output property (.arr [.obj [("@preserve", dv)]]))
    | _ => invalidFrame

/-- §4.1.2 Framing Algorithm, with fuel (one unit per level of recursion).

"The framing algorithm takes five required input variables and one optional input variable.
The required inputs are a framing state (state), a list of subjects to frame, an input frame
(expanded frame), a parent used to collect partial frame results, and an active property.  The
optional input variable is the ordered flag."

Modelling: `parent` is returned (with the record `embeds`, which is shared by all invocations,
unlike `state`, which is copied: "invoke the algorithm using a copy of state");  `topLevel`
marks the invocation from frame() step 16 (the record is reset for each of its matches, O9);
`isIRI` is the [RFC3987] IRI test used by step 1. -/
def framingF (R : Readings) (isIRI : String → Bool) :
    Nat → FramingState → List String → JValue → JValue → Option String → Bool → Bool → Embeds →
    M (JValue × Embeds)
  | 0, _, _, _, _, _, _, _, _ => .error .outOfFuel
  | fuel + 1, st, subjects, frame0, parent, activeProperty, ordered, topLevel, embeds => do
    -- 1. frame validation
    let frame ← validateFrame isIRI frame0
    -- 2. "Initialize flags embed, explicit, and requireAll from object embed flag, explicit
    -- inclusion flag, and require all flag in state overriding from any property values for
    -- @embed, @explicit, and @requireAll in frame."
    let embed ← match JObj.get? frame "@embed" with
      | some v => embedOfValue (flagScalar v)
      | none => pure st.embed
    let explicit := match JObj.get? frame "@explicit" with
      | some v => boolFlag v
      | none => st.explicit
    let requireAll := match JObj.get? frame "@requireAll" with
      | some v => boolFlag v
      | none => st.requireAll
    -- 3. "Create a list of matched subjects by filtering subjects against frame using the Frame
    -- Matching algorithm with state, subjects, frame, and requireAll."
    let matched ← matchSubjects R st subjects frame requireAll
    -- 4. "For each id and associated node object node from the set of matched subjects, ordered
    -- lexicographically by id if the optional ordered flag is true"
    let matched := if ordered then sortBy (·.1) matched else matched
    matched.foldlM (fun (acc : JValue × Embeds) (idNode : String × JObj) => do
      let parent := acc.1
      let embeds := if topLevel then [] else acc.2
      let id := idNode.1
      let node := idNode.2
      let g := st.graphName
      -- 4.1 "Initialize output to a new map with @id and id."
      let output : JObj := [("@id", .str id)]
      let known := embeds.contains (g, id)
      -- 4.2 "If the embedded flag in state is false and there is an existing embedded node in
      -- parent associated with graph name and id in state, do not perform additional processing
      -- for this node."
      if !st.embedded && known then return (parent, embeds)
      -- 4.3 "Otherwise, if the embedded flag in state is true and either embed is @never or if a
      -- circular reference would be created by an embed, add output to parent and do not
      -- perform additional processing for this node."
      else if st.embedded && (embed == .never || st.subjectStack.contains (g, id)) then
        return (addToParent parent activeProperty (.obj output), embeds)
      -- 4.4 "Otherwise, if the embedded flag in state is true, embed is @once, and there is an
      -- existing embedded node in parent associated with graph name and id in state, add output
      -- to parent and do not perform additional processing for this node."
      else if st.embedded && embed == .once && known then
        return (addToParent parent activeProperty (.obj output), embeds)
      else
        -- (O9) record the embedded node; (O1) push the subject being embedded
        let embeds := embeds ++ [(g, id)]
        let inner : FramingState := { st with subjectStack := st.subjectStack ++ [(g, id)] }
        -- 5. "If graph map in state has an entry for id"
        let (output, embeds) ← (if JObj.has st.graphMap id then do
            -- 5.1 / 5.2
            let (recurse, subframe) :=
              if !(JObj.has frame "@graph") then (g != "@merged", JValue.obj [])
              else (!(id == "@merged" || id == "@default"),
                    (firstFrameValue? frame "@graph").getD (.obj []))
            -- 5.3 "If recurse is true: ... Invoke the algorithm using a copy of state with the
            -- value of graph name set to id and the value of embedded flag set to false, the keys
            -- from the graph map in state associated with id as subjects, subframe as frame,
            -- output as parent, and @graph as active property."  (5.3.1/5.3.2 are read as
            -- describing the copy, O15.)
            if recurse then do
              let (o, e) ← framingF R isIRI fuel { inner with graphName := id, embedded := false }
                (JObj.keys (st.graph id)) subframe (.obj output) (some "@graph") ordered false
                embeds
              pure (o.asMap, e)
            else pure (output, embeds)
          else pure (output, embeds))
        -- 6. "If frame has an @included entry, invoke the algorithm using a copy of state with
        -- the value of embedded flag set to false, subjects, frame, output as parent, and
        -- @included as active property."
        let (output, embeds) ← (match JObj.get? frame "@included" with
          | some inc => do
            let sub := if R.includedSubframe then inc else .obj frame
            let (o, e) ← framingF R isIRI fuel { inner with embedded := false } subjects sub
              (.obj output) (some "@included") ordered false embeds
            pure (o.asMap, e)
          | none => pure (output, embeds))
        -- 7. "For each property and objects in node, ordered lexicographically by property if
        -- the optional ordered flag is true"
        let (output, embeds) ← (orderedIf ordered node).foldlM
          (fun (acc : JObj × Embeds) (po : String × JValue) => do
            let output := acc.1
            let embeds := acc.2
            let property := po.1
            let objects := po.2
            -- 7.1 "If property is a keyword, add property and objects to output."
            if isKeyword property then return (JObj.set output property objects, embeds)
            -- 7.2 "Otherwise, if property is not in frame, and explicit is true, processors MUST
            -- NOT add any values for property to output, and the following steps are skipped."
            else if explicit && !(JObj.has frame property) then return (output, embeds)
            else
              let implicit := implicitFrame embed explicit requireAll
              let subframe := (firstFrameValue? frame property).getD implicit
              -- 7.3 "For each item in objects"
              objects.asArray.foldlM (fun (acc : JObj × Embeds) (item : JValue) => do
                let output := acc.1
                let embeds := acc.2
                if isListObject item then
                  -- 7.3.1 "If item is a map with the property @list, then each listitem in the
                  -- list is processed in sequence and added to a new list map in output"
                  let listFrame := match firstFrameValue? frame property with
                    | some (.obj pm) => (JObj.get? pm "@list").getD implicit
                    | _ => implicit
                  let (lst, embeds) ← ((item.get? "@list").getD (.arr [])).asArray.foldlM
                    (fun (acc : JValue × Embeds) (listitem : JValue) =>
                      match nodeReferenceId? listitem with
                      -- 7.3.1.1 node reference: recurse with embedded true, list as parent,
                      -- @list as active property
                      | some lid =>
                        framingF R isIRI fuel { inner with embedded := true } [lid] listFrame
                          acc.1 (some "@list") ordered false acc.2
                      -- 7.3.1.2 "Otherwise, append a copy of listitem to @list in list."
                      | none => pure (addToParent acc.1 (some "@list") listitem, acc.2))
                    (JValue.obj [("@list", .arr [])], embeds)
                  return (addValue output property lst true, embeds)
                else match nodeReferenceId? item with
                  -- 7.3.2 "If item is a node reference, invoke the algorithm using a copy of state
                  -- with the value of embedded flag set to true, the value of @id from item as
                  -- the sole item in a new subjects array, the first value from property in frame
                  -- as frame, output as parent, and property as active property."
                  | some rid => do
                    let (o, e) ← framingF R isIRI fuel { inner with embedded := true } [rid]
                      subframe (.obj output) (some property) ordered false embeds
                    return (o.asMap, e)
                  -- 7.3.3 "Otherwise, append a copy of item to active property in output."
                  | none =>
                    if keepValue R subframe item then
                      return (addValue output property item true, embeds)
                    else return (output, embeds))
                (output, embeds))
          (output, embeds)
        -- 7.4 (performed once, after the loop of step 7: O17) defaults
        let output ← (orderedIf ordered frame).foldlM (addDefault st frame) output
        -- 7.5 "If frame has the property @reverse, then for each reverse property and sub frame
        -- that are the values of @reverse in frame"
        let (output, embeds) ← (match JObj.get? frame "@reverse" with
          | some rv =>
            (orderedIf ordered rv.asMap).foldlM (fun (acc : JObj × Embeds) (rs : String × JValue) => do
              let reverseProperty := rs.1
              let subFrame := rs.2
              -- 7.5.1 "Create a @reverse property in output with a new map reverse dict as its
              -- value." (created if absent, O20)
              let output := JObj.setIfAbsent acc.1 "@reverse" (.obj [])
              -- 7.5.2 "For each reverse id and node in the map of flattened subjects that has the
              -- property reverse property containing a node reference with an @id of id"
              st.subjectMap.foldlM (fun (acc : JObj × Embeds) (rn : String × JValue) => do
                let output := acc.1
                let embeds := acc.2
                let refs := (JObj.values rn.2.asMap reverseProperty).any
                  (fun v => nodeReferenceId? v == some id)
                if !refs then return (output, embeds)
                else
                  let rd := ((JObj.get? output "@reverse").getD (.obj [])).asMap
                  -- 7.5.2.1 "Add reverse property to reverse dict with a new empty array as its
                  -- value." (if absent, O20)
                  let rd := JObj.setIfAbsent rd reverseProperty (.arr [])
                  let arr := (JObj.get? rd reverseProperty).getD (.arr [])
                  -- 7.5.2.2 "Invoke the algorithm using a copy of state with the value of embedded
                  -- flag set to true, the reverse id as the sole item in a new subjects array, sub
                  -- frame as frame, null as active property, and the array value of reverse
                  -- property in reverse dict as parent."
                  let (arr, embeds) ← framingF R isIRI fuel { inner with embedded := true } [rn.1]
                    subFrame arr none ordered false embeds
                  return (JObj.set output "@reverse" (.obj (JObj.set rd reverseProperty arr)),
                          embeds))
                (output, acc.2))
              (output, embeds)
          | none => pure (output, embeds))
        -- 7.6 "Once output has been set are required in the previous steps, add output to
        -- parent."
        return (addToParent parent activeProperty (.obj output), embeds))
      (parent, embeds)

/-- Fuel for the Framing Algorithm: the number of (graph name, id) pairs of the graph map plus
two.  Modelling note: along any chain of recursive invocations the processed (graph name, id)
pairs are pairwise distinct (embedded invocations stop at a node already on the stack, step 4.3;
non-embedded ones stop at a node already recorded, step 4.2; every processed node is recorded and
stacked), so this bound suffices; the argument is not formalised, and running out of fuel is
reported as `Err.outOfFuel`, never as a result. -/
def framingFuel (graphMap : JObj) : Nat :=
  graphMap.foldl (fun n g => n + g.2.asMap.length) 0 + 2

/-! ## Checks of §4.2 and §4.3 -/

/-- §4.3: a wildcard pattern matches any value. -/
theorem vpm_wildcard : valuePatternMatches .strict [] [("@value", .str "x")] = true := by decide

/-- §4.3 step 3.3: language tags are compared without regard to case. -/
theorem vpm_language_case :
    valuePatternMatches .strict [("@value", .arr [.obj []]), ("@language", .arr [.str "EL-latn"])]
      [("@value", .str "Athína"), ("@language", .str "el-Latn")] = true := by decide

/-- §4.3 step 3.2, match none on @type: a plain value matches, a typed one does not. -/
theorem vpm_type_matchNone :
    (valuePatternMatches .strict [("@value", .arr [.obj []]), ("@type", .arr [])]
      [("@value", .str "P")],
     valuePatternMatches .strict [("@value", .arr [.obj []]), ("@type", .arr [])]
      [("@value", .str "P"), ("@type", .str "http://ex/t")]) = (true, false) := by decide

/-- The two parses of §4.3 step 3.2 differ on a typed value and a pattern without @type (O14). -/
theorem vpm_readings_differ :
    (valuePatternMatches .strict [("@value", .arr [.obj []])]
      [("@value", .str "P"), ("@type", .str "http://ex/t")],
     valuePatternMatches .lax [("@value", .arr [.obj []])]
      [("@value", .str "P"), ("@type", .str "http://ex/t")]) = (false, true) := by decide

/-- §4.2 step 2.2: @type match none matches only untyped nodes; a default object always. -/
theorem matchType_cases :
    (matchType (.arr []) [], matchType (.arr []) [.str "http://ex/T"],
     matchType (.arr [.obj [("@default", .str "http://ex/T")]]) []) =
    (.matches, .abort, .matches) := by decide

/-- §4.2 step 2.1: "@id": [] never matches (Note), "@id": [{}] always. -/
theorem matchId_cases :
    (matchId (.arr []) [.str "http://ex/a"], matchId (.arr [.obj []]) [.str "http://ex/a"]) =
    (.abort, .matches) := by decide

/-- §4.2 step 2.5: a default match alone does not make the node match; with a real match it
does (requireAll true). -/
theorem combine_default :
    (combineMatches true [.defaultMatch], combineMatches true [.defaultMatch, .matches],
     combineMatches true [.matches, .noMatch], combineMatches false [.matches, .noMatch]) =
    (false, true, false, true) := by decide

/-- An abort (steps 2.3, 2.6) fails the node even with requireAll false. -/
theorem combine_abort : combineMatches false [.matches, .abort] = false := by decide

/-- §4.3 with `@direction` (O23): as written, a pattern `"@direction": "rtl"` matches an `ltr`
value; under the JSON-LD 1.1 §9.6 reading it does not. -/
theorem vpm_direction_readings :
    (valuePatternMatchesDir .strict false [("@value", .arr [.obj []]), ("@direction", .arr [.str "rtl"])]
      [("@value", .str "x"), ("@direction", .str "ltr")],
     valuePatternMatchesDir .strict true [("@value", .arr [.obj []]), ("@direction", .arr [.str "rtl"])]
      [("@value", .str "x"), ("@direction", .str "ltr")],
     valuePatternMatchesDir .strict true [("@value", .arr [.obj []]), ("@direction", .arr [.str "rtl"])]
      [("@value", .str "x"), ("@direction", .str "rtl")]) = (true, false, true) := by decide

/-- The parent/active-property pairs of §4.1.2. -/
theorem parentActiveOk_cases :
    (parentActiveOk (.arr []) none, parentActiveOk (.obj []) (some "p"),
     parentActiveOk (.arr []) (some "p"), parentActiveOk (.obj []) none) =
    (true, true, false, false) := by decide

/-- A framing state with default flags and empty maps (for unit checks). -/
def checkState : FramingState :=
  { embed := .once, embedded := false, explicit := false, requireAll := false,
    omitDefault := false, graphName := "@merged", graphMap := [], subjectMap := [] }

/-- §4.1.1 "All other entries of a default object MUST be ignored": step 7.4.4 reads only
`@default` of the property frame. -/
theorem addDefault_ignores_other_entries :
    (match addDefault checkState [] [("@id", .str "http://ex/a")]
      ("http://ex/p", .arr [.obj [("@default", .str "d"), ("http://ex/other", .str "ignored")]]) with
     | .ok o => JValue.obj o ==
         .obj [("@id", .str "http://ex/a"), ("http://ex/p", .arr [.obj [("@preserve", .str "d")]])]
     | .error _ => false) = true := by
  decide

/-- Adding to an array parent appends; adding to a map parent appends to the property array. -/
theorem addToParent_cases :
    (addToParent (.arr []) none (.str "x") == .arr [.str "x"] &&
     addToParent (.obj [("@id", .str "a")]) (some "p") (.str "x") ==
       .obj [("@id", .str "a"), ("p", .arr [.str "x"])]) = true := by decide

end Owl2Verify.SemWeb.Full.JsonLdFraming
