import Owl2Verify.SemWeb.Full.JsonLdFraming.Algorithm

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.Api

  Part 5 of the Lean translation of JSON-LD 1.1 Framing (W3C Recommendation 16 July 2020):
  §5 The Application Programming Interface: §5.1 `JsonLdProcessor.frame()` (steps 1–22),
  `JsonLdInput`, `JsonLdRecord`, the post-processing of steps 17–21 (blank-node pruning,
  `@preserve` replacement, `@null` replacement, the omit graph flag).

  The algorithms of the JSON-LD 1.1 API that frame() calls (the expand method with the
  frameExpansion option, Context Processing, Inverse Context Creation, the compact method,
  IRI compacting, IRI expansion of a top-level key, the LoadDocumentCallback) are PARAMETERS
  (`Processors`): they belong to another specification.  The asynchronous Promise of steps 1
  and 22 is not modelled; `frameApi` returns the internal representation and `frameApiJson`
  adds the JSON serialisation of step 22 (completion pass).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming

/-- JSON-LD 1.1 API §9.4 `RemoteDocument` (the fields frame() reads). -/
structure RemoteDocument where
  documentUrl : String
  document : JValue
  deriving Inhabited

/-- §5.1 "typedef (JsonLdRecord or sequence<JsonLdRecord> or USVString or RemoteDocument)
JsonLdInput": "an input value that that may be a JsonLdRecord, a sequence of JsonLdRecords, a
string representing an IRI, which can be dereferenced to retrieve a valid JSON document, or an
already dereferenced RemoteDocument".  "When the value is a JsonLdRecord or sequence of
JsonLdRecords, the values are taken as their equivalent internal representation values" (the
`json` case holds that internal representation). -/
inductive JsonLdInput where
  | json (v : JValue)
  | iri (s : String)
  | remote (d : RemoteDocument)
  deriving Inhabited

/-- The algorithms of JSON-LD 1.1 Processing Algorithms and API that frame() invokes, as
parameters over an abstract type of active contexts `Ctx` and of inverse contexts `Inv`.

* `loadDocument url extractAllScripts`: the LoadDocumentCallback (§5.1 steps 3, 6);
* `expand doc documentUrl frameExpansion`: "the expand method ... with ordered set to false"
  (steps 4, 7);
* `emptyContext`, `processContext active local base`: Context Processing (step 10);
* `setBase ctx base`: "the base IRI is set to ..." (step 11);
* `inverseContext`: Inverse Context Creation (step 12);
* `expandsToGraph ctx key`: "a top-level property which expands to @graph" (step 13; IRI
  expansion of a key with vocab true);
* `compact ctx inv element compactArrays ordered`: "the compact method using active context,
  inverse context, null for active property, results as element" (step 19);
* `compactIri ctx inv iri`: IRI compacting (step 19.2). -/
structure Processors (Ctx Inv : Type) where
  loadDocument : String → Bool → M RemoteDocument
  expand : JValue → Option String → Bool → M JValue
  emptyContext : Ctx
  processContext : Ctx → JValue → Option String → M Ctx
  setBase : Ctx → Option String → Ctx
  inverseContext : Ctx → Inv
  expandsToGraph : Ctx → String → Bool
  compact : Ctx → Inv → JValue → Bool → Bool → M JValue
  compactIri : Ctx → Inv → String → String

/-! ## Steps 17, 18, 20, 21: post-processing -/

mutual
/-- Occurrences of the string `s` as a property value (or an element of one) within a value
(step 17 "appears only once in any property value within results"). -/
def countOccurrences (s : String) : JValue → Nat
  | .arr xs => countOccList s xs
  | .obj kvs => countOccObj s kvs
  | _ => 0
/-- In array elements. -/
def countOccList (s : String) : List JValue → Nat
  | [] => 0
  | x :: xs => (match x with
      | .str t => if t == s then 1 else 0
      | v => countOccurrences s v) + countOccList s xs
/-- In entry values. -/
def countOccObj (s : String) : List (String × JValue) → Nat
  | [] => 0
  | (_, v) :: rest => (match v with
      | .str t => if t == s then 1 else 0
      | w => countOccurrences s w) + countOccObj s rest
end

mutual
/-- Remove `@id` entries whose value is a blank node identifier for which `once` holds. -/
def pruneIds (once : String → Bool) : JValue → JValue
  | .arr xs => .arr (pruneIdsList once xs)
  | .obj kvs => .obj (pruneIdsObj once kvs)
  | v => v
/-- In array elements. -/
def pruneIdsList (once : String → Bool) : List JValue → List JValue
  | [] => []
  | x :: xs => pruneIds once x :: pruneIdsList once xs
/-- In entries. -/
def pruneIdsObj (once : String → Bool) : List (String × JValue) → List (String × JValue)
  | [] => []
  | (k, v) :: rest =>
    let rest' := pruneIdsObj once rest
    match k, v with
    | "@id", .str s => if isBlankNodeId s && once s then rest' else (k, v) :: rest'
    | _, _ => (k, pruneIds once v) :: rest'
end

/-- §5.1 step 17: "If the processing mode is not json-ld-1.0, remove the @id entry of each node
object in results where the entry value is a blank node identifier which appears only once in
any property value within results." -/
def pruneBlankNodes (results : List JValue) : List JValue :=
  let whole := JValue.arr results
  pruneIdsList (fun s => countOccurrences s whole == 1) results

/-- The first value of an entry ("the first value of that entry"): the first element of an
array (null for the empty array), or the value itself. -/
def firstValue : JValue → JValue
  | .arr (x :: _) => x
  | .arr [] => .null
  | v => v

mutual
/-- §5.1 step 18: "Recursively, replace all entries in results where the key is @preserve with
the first value of that entry."  Note: "this will effectively replace the map containing
@preserve with that value." -/
def replacePreserve : JValue → JValue
  | .arr xs => .arr (replacePreserveList xs)
  | .obj kvs =>
    match JObj.get? kvs "@preserve" with
    | some v => firstValue v
    | none => .obj (replacePreserveObj kvs)
  | v => v
/-- In array elements. -/
def replacePreserveList : List JValue → List JValue
  | [] => []
  | x :: xs => replacePreserve x :: replacePreserveList xs
/-- In entries. -/
def replacePreserveObj : List (String × JValue) → List (String × JValue)
  | [] => []
  | (k, v) :: rest => (k, replacePreserve v) :: replacePreserveObj rest
end

mutual
/-- §5.1 step 20: "Recursively, replace all @null values in compacted results with null.  If,
after replacement, an array contains only the value null remove that value, leaving an empty
array." -/
def replaceNull : JValue → JValue
  | .str "@null" => .null
  | .arr xs =>
    let ys := replaceNullList xs
    if !ys.isEmpty && ys.all JValue.isNull then .arr [] else .arr ys
  | .obj kvs => .obj (replaceNullObj kvs)
  | v => v
/-- In array elements. -/
def replaceNullList : List JValue → List JValue
  | [] => []
  | x :: xs => replaceNull x :: replaceNullList xs
/-- In entries. -/
def replaceNullObj : List (String × JValue) → List (String × JValue)
  | [] => []
  | (k, v) :: rest => (k, replaceNull v) :: replaceNullObj rest
end

/-- §5.1 step 21: "If omitGraph is false and compacted results does not have a top-level @graph
entry, or its value is not an array, modify compacted results to place the non @context entry
of compacted results into a map contained within the array value of @graph.  If omitGraph is
true, a top-level @graph entry is used only to contain multiple node objects." -/
def applyOmitGraph (omitGraph : Bool) (compacted : JValue) : JValue :=
  match compacted with
  | .obj m =>
    let hasGraphArray := match JObj.get? m "@graph" with
      | some (.arr _) => true
      | _ => false
    if !omitGraph && !hasGraphArray then
      let ctx := (JObj.get? m "@context").map (fun c => ("@context", c))
      let rest := JObj.erase m "@context"
      .obj (ctx.toList ++ [("@graph", .arr [.obj rest])])
    else compacted
  | v => v

/-! ## Steps 14–18: framing proper -/

/-- §5.1 steps 14–18 on an expanded input and an expanded frame (`frameDefault` is the value of
the frameDefault option after step 13).

14. "Initialize a new framing state (state) to an empty map.  1. Set object embed flag in state
to embed with the default value @once.  2. Set the embedded flag in state to false  3. Set
explicit inclusion flag ... 4. Set require all flag ... 5. Set omit default flag ...  6. Set the
graph name in state to either @default if frameDefault is true, otherwise to false [read:
@merged, O21].  7. Set the graph map in state to the result of performing the Node Map
Generation algorithm on expanded input.  1. If graph name in state is @merged, add en entry for
@merged in graph map set to the result of the Merge Node Maps algorithm passing graph map.
8. Set subject map in state to the map of flattened subjects which is the value of graph name in
graph map.  9. [empty step, O22]"
15. "Initialize results as an empty array."
16. "Invoke the Framing algorithm, passing state, the keys from subject map in state for
subjects, expanded frame, results for parent, and null as active property."
17. blank node pruning (not in json-ld-1.0 mode).
18. `@preserve` replacement. -/
def frameResults (R : Readings) (isIRI : String → Bool) (options : JsonLdOptions)
    (frameDefault : Bool) (expandedInput expandedFrame : JValue) : M (List JValue) := do
  -- 14.6
  let graphName := if frameDefault then "@default" else "@merged"
  -- 14.7
  let graphMap ← nodeMapGeneration expandedInput
  -- 14.7.1
  let graphMap := if graphName == "@merged" then
      JObj.set graphMap "@merged" (.obj (mergeNodeMaps graphMap)) else graphMap
  -- 14.8
  let subjectMap := ((JObj.get? graphMap graphName).getD (.obj [])).asMap
  let state : FramingState :=
    { embed := options.embed.toEmbed          -- 14.1
      embedded := false                       -- 14.2
      explicit := options.explicit            -- 14.3
      requireAll := options.requireAll        -- 14.4
      omitDefault := options.omitDefault      -- 14.5
      graphName, graphMap, subjectMap }
  -- 15. / 16.
  let (results, _) ← framingF R isIRI (framingFuel graphMap) state (JObj.keys subjectMap)
    expandedFrame (.arr []) none options.ordered true []
  let results := results.asArray
  -- 17.
  let results := if options.processingMode != .jsonLd10 then pruneBlankNodes results else results
  -- 18.
  return replacePreserveList results

/-! ## §5.1 frame() -/

/-- Resolve a `JsonLdInput` (steps 2–3 / 5–6): "If the provided input is a RemoteDocument,
initialize remote document to input.  Otherwise, if the provided input is a string representing
the IRI of a remote document, await and dereference it as remote document using
LoadDocumentCallback, passing input for url, and the extractAllScripts option".  Returns the
document and its remote document, if any. -/
def resolveInput {Ctx Inv : Type} (P : Processors Ctx Inv) (options : JsonLdOptions) :
    JsonLdInput → M (JValue × Option RemoteDocument)
  | .remote d => pure (d.document, some d)
  | .iri s => do
    let d ← P.loadDocument s options.extractAllScripts
    pure (d.document, some d)
  | .json v => pure (v, none)

/-- §5.1 `JsonLdProcessor.frame(input, frame, options)`: "Frames the given input using frame
according to the steps in the Framing Algorithm".  Step 1 (the Promise) is not modelled; the
result is in the internal representation (step 22's serialisation: `frameApiJson`). -/
def frameApi {Ctx Inv : Type} (P : Processors Ctx Inv) (R : Readings) (isIRI : String → Bool)
    (input frame : JsonLdInput) (options : JsonLdOptions := {}) : M JValue := do
  -- 2. / 3.
  let (inputDoc, remoteInput) ← resolveInput P options input
  -- 4. "Set expanded input to the result of using the expand method ... with ordered set to
  -- false."
  let expandedInput ← P.expand inputDoc (remoteInput.map (·.documentUrl)) false
  -- 5. / 6.
  let (frameDoc, remoteFrame) ← resolveInput P options frame
  -- 7. "Set expanded frame to the result of using the expand method ... the frameExpansion
  -- option set to true, and the ordered set to false."
  let expandedFrame ← P.expand frameDoc (remoteFrame.map (·.documentUrl)) true
  -- 8. "Set context to the value of @context from remote frame or frame, if it exists, or to a
  -- new empty context, otherwise."
  let context := (frameDoc.get? "@context").getD (.obj [])
  -- 9. "Set context base to the documentUrl from remote frame, if available, otherwise to the
  -- base option from options."
  let contextBase := match remoteFrame with
    | some d => some d.documentUrl
    | none => options.base
  -- 10. "Initialize active context to the result of the Context Processing algorithm passing a
  -- new empty context as active context context as local context, and context base as base
  -- URL."
  let activeContext ← P.processContext P.emptyContext context contextBase
  -- 11. "the base IRI is set to the base option from options, if set; otherwise, if the
  -- compactToRelative option is true, to the IRI of the currently being processed document, if
  -- available; otherwise to null."
  let baseIri := match options.base with
    | some b => some b
    | none => if options.compactToRelative then remoteInput.map (·.documentUrl) else none
  let activeContext := P.setBase activeContext baseIri
  -- 12. "Initialize inverse context to the result of performing the Inverse Context Creation
  -- algorithm."
  let inverse := P.inverseContext activeContext
  -- 13. "If frame has a top-level property which expands to @graph set the frameDefault option
  -- to options with the value true."
  let frameDefault := options.frameDefault ||
    (frameDoc.asMap.any (fun e => P.expandsToGraph activeContext e.1))
  -- 14.–18.
  let results ← frameResults R isIRI options frameDefault expandedInput expandedFrame
  -- 19. "Set compacted results to the result of using the compact method using active context,
  -- inverse context, null for active property, results as element,, and the compactArrays and
  -- ordered flags from options."
  let compacted ← P.compact activeContext inverse (.arr results) options.compactArrays
    options.ordered
  let compacted := match compacted with
    -- 19.1 "If compacted results is an empty array, replace it with a new map."
    | .arr [] => JValue.obj []
    -- 19.2 "Otherwise, if compacted results is an array, replace it with a new map with a single
    -- entry whose key is the result of IRI compacting @graph and value is compacted results."
    | .arr xs => .obj [(P.compactIri activeContext inverse "@graph", .arr xs)]
    | v => v
  -- 19.3 "Add an @context entry to compacted results and set its value to the provided context."
  let compacted := JValue.obj (JObj.set compacted.asMap "@context" context)
  -- 20.
  let compacted := replaceNull compacted
  -- 21.
  return applyOmitGraph options.omitGraphFlag compacted

/-- §5.1 frame() including step 22: "Resolve the promise with compacted results, transforming
compacted results from the internal representation to a JSON serialization."  The Promise
(steps 1, 22) is not modelled; the serialisation is `JValue.serialize` ([RFC8259]).  Added in
the completion pass. -/
def frameApiJson {Ctx Inv : Type} (P : Processors Ctx Inv) (R : Readings) (isIRI : String → Bool)
    (input frame : JsonLdInput) (options : JsonLdOptions := {}) : M String := do
  let compacted ← frameApi P R isIRI input frame options
  return compacted.serialize

/-! ## Checks of the post-processing steps -/

/-- Step 17: a blank node identifier used once loses its `@id`; one used twice keeps it. -/
theorem prune_once_twice :
    (JValue.arr (pruneBlankNodes [
        .obj [("@id", .str "_:b0"), ("http://ex/p", .arr [.obj [("@id", .str "_:b1")]])],
        .obj [("@id", .str "_:b1")]]) ==
     JValue.arr [.obj [("http://ex/p", .arr [.obj [("@id", .str "_:b1")]])],
                 .obj [("@id", .str "_:b1")]]) = true := by decide

/-- Step 18: the map containing `@preserve` is replaced by the first value. -/
theorem preserve_replaced :
    (replacePreserve (.obj [("http://ex/p", .arr [.obj [("@preserve", .arr [.str "@null"])]])]) ==
      .obj [("http://ex/p", .arr [.str "@null"])]) = true := by decide

/-- Step 20: `"@null"` becomes null; an array of nulls becomes empty. -/
theorem null_replaced :
    (replaceNull (.obj [("p", .str "@null"), ("q", .arr [.str "@null"])]) ==
      .obj [("p", .null), ("q", .arr [])]) = true := by decide

/-- Step 21: with omitGraph false a single node object is wrapped in `@graph`. -/
theorem omitGraph_false_wraps :
    (applyOmitGraph false (.obj [("@context", .obj []), ("@id", .str "http://ex/a")]) ==
      .obj [("@context", .obj []), ("@graph", .arr [.obj [("@id", .str "http://ex/a")]])]) = true := by
  decide

end Owl2Verify.SemWeb.Full.JsonLdFraming
