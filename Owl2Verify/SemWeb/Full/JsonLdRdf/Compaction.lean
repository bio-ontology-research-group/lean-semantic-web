/-
JSON-LD 1.1 API, Part 3: §6.1 Compaction Algorithm and the compact() method of §9.1.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Context

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-- §6.1 steps 12.7.2 / 12.8.2: "If the term definition for item active property in the active
context has a nest value entry (nest term): 1. If nest term is not @nest, or a term in the
active context that expands to @nest, an invalid @nest value error has been detected ... 2. If
result does not have a nest term entry, initialize it to an empty map. 3. Initialize nest
result to the value of nest term in result. Otherwise, initialize nest result to result."
Returns the nest term (if any) and the nest result. -/
def getNestResult (ctx : ActiveContext) (result : JMap) (itemActiveProperty : String) :
    Except JsonLdError (Option String × JMap) :=
  match (ctx.termDef? itemActiveProperty).bind (·.nestValue) with
  | some nestTerm =>
    if nestTerm != "@nest" && iriExpanding ctx nestTerm != some "@nest" then
      .error .invalidNestValue
    else .ok (some nestTerm, ((mget result nestTerm).getD (.obj [])).asMap)
  | none => .ok (none, result)

/-- Write a (possibly nested) nest result back into result (the spec works on a reference). -/
def putNestResult (result : JMap) (nestTerm : Option String) (nestResult : JMap) : JMap :=
  match nestTerm with
  | some t => mset result t (.obj nestResult)
  | none => nestResult

/-- §6.1 steps 12.8.9.6.2–3 and 12.8.9.8.1–3: "Set map key to the first value of container key
in compacted item, if any. If there are remaining values in compacted item for container key,
use add value to add those remaining values to the container key in compacted item. Otherwise,
remove that entry from compacted item." (A non-string first value gives no map key.) -/
def takeFirstValue (compactedItem : JValue) (containerKey : String) :
    Option String × JValue :=
  match compactedItem with
  | .obj m =>
    match mget m containerKey with
    | none => (none, compactedItem)
    | some v =>
      let vs := v.asArray
      let first := (vs.head?).bind JValue.asStr?
      let m := mremove m containerKey
      let m := match vs.tail with
        | [] => m
        | rest => addValue m containerKey (.arr rest)
      (first, .obj m)
  | _ => (none, compactedItem)

/-- "a key expanding to @id" (§6.1 step 12.8.9.8.4): IRI expanding the key (§1.4.1 defaults:
vocab true, document relative false) gives the keyword. -/
def expandsToKeyword (ctx : ActiveContext) (key kw : String) : Bool :=
  iriExpanding ctx key == some kw

/-- §6.1.2 Compaction Algorithm, with fuel (each recursive call decreases it; the depth of the
element plus a small constant suffices, see `compactionFuel`). "The required inputs are an
active context, an active property, and an element to be compacted. The optional inputs are the
compactArrays flag and the ordered flag". -/
def compactionF (P : CompactParams) : Nat → ActiveContext → Option String → JValue → Bool →
    Bool → Except JsonLdError JValue
  | 0, _, _, _, _, _ => .error .outOfFuel
  | fuel + 1, activeContext0, activeProperty, element, compactArrays, ordered =>
    -- 1. type-scoped context
    let typeScopedContext := activeContext0
    match element with
    -- 3. array
    | .arr items => do
      -- 3.1 / 3.2
      let result ← items.foldlM (fun (acc : List JValue) item => do
        let c ← compactionF P fuel activeContext0 activeProperty item compactArrays ordered
        match c with
        | .null => return acc
        | c => return acc ++ [c]) []
      -- 3.3
      let cont := activeContext0.containerOf activeProperty
      if result.length != 1 || !compactArrays || activeProperty == some "@graph" ||
          activeProperty == some "@set" || cont.contains "@list" || cont.contains "@set" then
        return .arr result
      -- 3.4
      else return result.headD .null
    -- 4. map
    | .obj elementMap => do
      let mut activeContext := activeContext0
      -- 5. previous context
      if let some prev := activeContext.previousContext then
        if !element.has "@value" && element.keys != ["@id"] then activeContext := prev
      -- 6. property-scoped context
      if let some ap := activeProperty then
        if let some d := activeContext.termDef? ap then
          if let some lc := d.context then
            activeContext ← P.processContext activeContext lc d.baseUrl true true
      -- 7. value compaction
      if element.has "@value" || element.has "@id" then
        let vc ← valueCompaction P activeContext activeProperty element
        if vc.isScalar || activeContext.typeMappingOf activeProperty == some "@json" then
          return vc
      -- 8. list object in a @list container
      if element.isListObject && (activeContext.containerOf activeProperty).contains "@list" then
        return ← compactionF P fuel activeContext activeProperty
          ((element.get? "@list").getD (.arr [])) compactArrays ordered
      -- 9.
      let insideReverse := activeProperty == some "@reverse"
      -- 11. type-scoped contexts
      if let some tyv := element.get? "@type" then
        let compactedTypes ← tyv.asArray.mapM (fun t => match t with
          | .str s => iriCompacting P activeContext s
          | _ => pure "")
        activeContext ← (sortStrings compactedTypes).foldlM (fun ac term =>
          match typeScopedContext.termDef? term with
          | some d => match d.context with
            | some lc => P.processContext ac lc d.baseUrl false false
            | none => pure ac
          | none => pure ac) activeContext
      let ac := activeContext
      -- 10. / 12.
      let result ← (orderedIf ordered elementMap).foldlM (fun (result : JMap) p => do
        let expandedProperty := p.1
        let expandedValue := p.2
        -- 12.1 @id
        if expandedProperty == "@id" then
          let cv ← match expandedValue with
            | .str s => do pure (JValue.str (← iriCompacting P ac s (vocab := false)))
            | other => pure other
          let alias ← iriCompacting P ac "@id"
          return mset result alias cv
        -- 12.2 @type
        if expandedProperty == "@type" then
          let compactOne : JValue → Except JsonLdError JValue := fun t => match t with
            | .str s => do pure (JValue.str (← iriCompacting P typeScopedContext s))
            | other => pure other
          let cv ← match expandedValue with
            | .arr ts => do pure (JValue.arr (← ts.mapM compactOne))
            | other => compactOne other
          let alias ← iriCompacting P ac "@type"
          let asArray :=
            (P.processingMode == "json-ld-1.1" && (ac.containerOf (some alias)).contains "@set")
              || !compactArrays
          return addValue result alias cv asArray
        -- 12.3 @reverse
        if expandedProperty == "@reverse" then
          let cv ← compactionF P fuel ac (some "@reverse") expandedValue compactArrays ordered
          let (result, remaining) := cv.asMap.foldl (fun (acc : JMap × JMap) q =>
            match ac.termDef? q.1 with
            | some d =>
              if d.reversePropertyFlag then
                let asArray := (ac.containerOf (some q.1)).contains "@set" || !compactArrays
                (addValue acc.1 q.1 q.2 asArray, mremove acc.2 q.1)
              else acc
            | none => acc) (result, cv.asMap)
          if !remaining.isEmpty then
            let alias ← iriCompacting P ac "@reverse"
            return mset result alias (.obj remaining)
          return result
        -- 12.4 @preserve
        if expandedProperty == "@preserve" then
          let cv ← compactionF P fuel ac activeProperty expandedValue compactArrays ordered
          match expandedValue with
          | .arr [] => return result
          | _ => return mset result "@preserve" cv
        -- 12.5 @index inside an @index container
        if expandedProperty == "@index" && (ac.containerOf activeProperty).contains "@index" then
          return result
        -- 12.6
        if ["@direction", "@index", "@language", "@value"].contains expandedProperty then
          let alias ← iriCompacting P ac expandedProperty
          return mset result alias expandedValue
        -- 12.7 empty array
        let result ← (match expandedValue with
          | .arr [] => do
            let iap ← iriCompacting P ac expandedProperty (some expandedValue) true insideReverse
            let (nestTerm, nestResult) ← getNestResult ac result iap
            return putNestResult result nestTerm (addValue nestResult iap (.arr []) true)
          | _ => pure result)
        -- 12.8 each expanded item
        expandedValue.asArray.foldlM (fun (result : JMap) expandedItem => do
          -- 12.8.1
          let iap ← iriCompacting P ac expandedProperty (some expandedItem) true insideReverse
          -- 12.8.2 / 12.8.3
          let (nestTerm, nestResult) ← getNestResult ac result iap
          -- 12.8.4
          let container := ac.containerOf (some iap)
          -- 12.8.5
          let asArray := container.contains "@set" || iap == "@graph" || iap == "@list" ||
            !compactArrays
          -- 12.8.6
          let inner :=
            if expandedItem.isListObject then (expandedItem.get? "@list").getD (.arr [])
            else if expandedItem.isGraphObject then (expandedItem.get? "@graph").getD (.arr [])
            else expandedItem
          let compactedItem ← compactionF P fuel ac (some iap) inner compactArrays ordered
          let nestResult ← (do
            -- 12.8.7 list object
            if expandedItem.isListObject then
              let ci := match compactedItem with
                | .arr _ => compactedItem
                | c => .arr [c]
              if !container.contains "@list" then
                let lk ← iriCompacting P ac "@list"
                let mut cm : JMap := [(lk, ci)]
                -- 12.8.7.2.2 "If expanded item contains the entry @index-value, then add an
                -- entry ... where the key is the result of IRI compacting @index and value is
                -- value": `@index-value` is the key-value pair notation; the unbound
                -- "value" is read as the value of `@index` (Observation 4).
                if let some idx := expandedItem.get? "@index" then
                  cm := mset cm (← iriCompacting P ac "@index") idx
                return addValue nestResult iap (.obj cm) asArray
              else return mset nestResult iap ci
            -- 12.8.8 graph object
            else if expandedItem.isGraphObject then
              if container.contains "@graph" && container.contains "@id" then
                let mapObject := ((mget nestResult iap).getD (.obj [])).asMap
                let mapKey ← match expandedItem.getStr? "@id" with
                  | some id => iriCompacting P ac id (vocab := false)
                  | none => iriCompacting P ac "@none"
                return mset nestResult iap (.obj (addValue mapObject mapKey compactedItem asArray))
              else if container.contains "@graph" && container.contains "@index" &&
                  expandedItem.isSimpleGraphObject then
                let mapObject := ((mget nestResult iap).getD (.obj [])).asMap
                let mapKey := (expandedItem.getStr? "@index").getD "@none"
                return mset nestResult iap (.obj (addValue mapObject mapKey compactedItem asArray))
              else if container.contains "@graph" && expandedItem.isSimpleGraphObject then
                let ci ← match compactedItem with
                  | .arr (_ :: _ :: _) => do
                    pure (JValue.obj [(← iriCompacting P ac "@included", compactedItem)])
                  | c => pure c
                return addValue nestResult iap ci asArray
              else
                let gk ← iriCompacting P ac "@graph"
                let mut cm : JMap := [(gk, compactedItem)]
                if let some id := expandedItem.getStr? "@id" then
                  let idk ← iriCompacting P ac "@id"
                  cm := mset cm idk (.str (← iriCompacting P ac id (vocab := false)))
                if let some idx := expandedItem.get? "@index" then
                  cm := mset cm (← iriCompacting P ac "@index") idx
                return addValue nestResult iap (.obj cm) asArray
            -- 12.8.9 language / index / id / type maps
            else if (container.contains "@language" || container.contains "@index" ||
                container.contains "@id" || container.contains "@type") &&
                !container.contains "@graph" then
              let mapObject := ((mget nestResult iap).getD (.obj [])).asMap
              let ckWord :=
                if container.contains "@language" then "@language"
                else if container.contains "@index" then "@index"
                else if container.contains "@id" then "@id"
                else "@type"
              let mut containerKey ← iriCompacting P ac ckWord
              let indexKey := ((ac.termDef? iap).bind (·.indexMapping)).getD "@index"
              let mut mapKey : Option String := none
              let mut ci := compactedItem
              if container.contains "@language" && expandedItem.has "@value" then
                ci := (expandedItem.get? "@value").getD .null
                mapKey := expandedItem.getStr? "@language"
              else if container.contains "@index" && indexKey == "@index" then
                mapKey := expandedItem.getStr? "@index"
              else if container.contains "@index" && indexKey != "@index" then
                containerKey ← iriCompacting P ac indexKey
                let (mk, ci') := takeFirstValue ci containerKey
                mapKey := mk
                ci := ci'
              else if container.contains "@id" then
                mapKey := ci.getStr? containerKey
                ci := match ci with
                  | .obj m => .obj (mremove m containerKey)
                  | other => other
              else if container.contains "@type" then
                let (mk, ci') := takeFirstValue ci containerKey
                mapKey := mk
                ci := ci'
                match ci with
                | .obj [(k, _)] =>
                  if expandsToKeyword ac k "@id" then
                    ci ← compactionF P fuel ac (some iap)
                      (.obj [("@id", (expandedItem.get? "@id").getD .null)]) compactArrays ordered
                | _ => pure ()
              -- 12.8.9.9
              let mk ← match mapKey with
                | some k => pure k
                | none => iriCompacting P ac "@none"
              -- 12.8.9.10
              return mset nestResult iap (.obj (addValue mapObject mk ci asArray))
            -- 12.8.10
            else return addValue nestResult iap compactedItem asArray)
          return putNestResult result nestTerm nestResult) result) []
      -- 13.
      return .obj result
    -- 2. scalar (and null)
    | _ => return element

/-- Fuel for `compactionF`: one recursive call per nesting level of the element, plus the
constant-depth calls of steps 8, 12.3 and 12.8.9.8.4. -/
def compactionFuel (element : JValue) : Nat := element.depth + 4

/-- §6.1 Compaction Algorithm. -/
def compaction (P : CompactParams) (activeContext : ActiveContext)
    (activeProperty : Option String) (element : JValue) (compactArrays : Bool := false)
    (ordered : Bool := false) : Except JsonLdError JValue :=
  compactionF P (compactionFuel element) activeContext activeProperty element compactArrays
    ordered

/-- §9.1 `compact()`, steps 4–9 (step 1–3 and 10 are about promises, remote documents and
serialisation). The expansion algorithm is a parameter (`expand`; another agent's part), the
remote document is not modelled, so "the IRI of the currently being processed document" is the
optional `documentIri`. -/
def compactApi (P : CompactParams) (expand : JValue → Except JsonLdError JValue)
    (input : JValue) (context : JValue) (options : JsonLdOptions)
    (documentIri : Option String := none) : Except JsonLdError JValue := do
  -- 4. expanded input
  let expandedInput ← expand input
  -- 5. "Set context base to the documentUrl from remote document, if available, otherwise to
  -- the base option from options." (`documentIri` is the documentUrl of the remote document.)
  let contextBase := match documentIri with
    | some u => some u
    | none => options.base
  -- 6.
  let context := match context.get? "@context" with
    | some c => c
    | none => context
  -- 7.
  let activeContext ← P.processContext {} context contextBase false true
  -- 8.
  let activeContext := { activeContext with
    baseIri := if options.base.isSome then options.base
      else if options.compactToRelative then documentIri else none }
  -- 9.
  let compactedOutput ← compaction P activeContext none expandedInput options.compactArrays
    options.ordered
  let compactedOutput ← match compactedOutput with
    -- 9.1
    | .arr [] => pure (JValue.obj [])
    -- 9.2
    | .arr xs => do pure (JValue.obj [(← iriCompacting P activeContext "@graph", .arr xs)])
    | other => pure other
  -- 9.3
  match context with
  | .null => return compactedOutput
  | c => return .obj (("@context", c) :: compactedOutput.asMap)

end Owl2Verify.SemWeb.Full.JsonLdRdf
