import Owl2Verify.SemWeb.Full.JsonLdExpand.Context
import Owl2Verify.SemWeb.Full.JsonLdExpand.JsonText

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Expansion

  Part 3 of the JSON-LD 1.1 translation: JSON-LD 1.1 Processing Algorithms and API,
  §5.3 Value Expansion (steps 1-6), §5.1 Expansion Algorithm (steps 1-20), and the
  `expand()` method of §9.1 (steps 5-8, without remote-document retrieval).

  The Expansion Algorithm is a `mutual` block of two functions: `expand` (steps 1-12 and
  15-20) and `expandEntries` (steps 13 and 14, which API §5.1.2 step 14.2.2 re-enters for
  nested properties: "Recursively repeat steps 13 and 14 using nested value for element").
  Both are structurally recursive on fuel; one unit of fuel per call.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## Helpers on expanded values -/

/-- A JSON-LD value for an IRI-expansion result (`none` is null). -/
def optStr : Option String → JValue
  | some s => .str s
  | none => .null

/-- Entry lookup on a value that may not be a map. -/
def JValue.get? (v : JValue) (k : String) : Option JValue :=
  match v with
  | .obj m => JObj.get? m k
  | _ => none

/-- Entry test on a value that may not be a map. -/
def JValue.has (v : JValue) (k : String) : Bool := (v.get? k).isSome

/-- Entry update on a value that may not be a map (no-op on non-maps). -/
def JValue.set (v : JValue) (k : String) (x : JValue) : JValue :=
  match v with
  | .obj m => .obj (JObj.set m k x)
  | _ => v

/-- API §1.4 "value object": "a map that has an @value entry". -/
def isValueObject (v : JValue) : Bool := v.has "@value"

/-- API §1.4 "list object": "a map that has a @list key". -/
def isListObject (v : JValue) : Bool := v.has "@list"

/-- API §1.4 "graph object": "When expanded, a graph object must have an @graph entry, and may
also have @id, and @index entries." -/
def isGraphObject (v : JValue) : Bool :=
  match v with
  | .obj m => JObj.has m "@graph" && JObj.keysWithin m ["@graph", "@id", "@index"]
  | _ => false

/-- API §1.4 "node object" for expanded values: a map that "does not contain the @value,
@list, or @set keywords".  Modelling note: used for API §5.1.2 step 13.4.6.3 ("If any element
of expanded value is not a node object"); the graph-object exclusion of Syntax §9.2 is not
applied because in expanded form a node object may carry @graph. -/
def isNodeObjectExpanded (v : JValue) : Bool :=
  match v with
  | .obj m => !JObj.has m "@value" && !JObj.has m "@list" && !JObj.has m "@set"
  | _ => false

/-- "ensuring that the result is an array" (null becomes the empty array). -/
def toArr : JValue → List JValue
  | .null => []
  | .arr xs => xs
  | v => [v]

/-- The string elements of a value converted to an array. -/
def stringsOf (v : JValue) : List String := v.asArray.filterMap JValue.getStr?

/-- The framing keywords of API §5.1.2 step 13.4.15. -/
def framingKeywords13415 : List String :=
  ["@default", "@embed", "@explicit", "@omitDefault", "@requireAll"]

/-! ## Value Expansion (API §5.3.2) -/

/-- API §5.3.2 Value Expansion: "The algorithm takes three required inputs: an active context,
an active property, and a value to expand." -/
def valueExpansion (fuel : Nat) (env : Env) (active : ActiveContext)
    (activeProperty : Option String) (value : JValue) : M JValue := do
  let td := activeProperty.bind active.termDef?
  let tm := td.bind (·.typeMapping)
  -- 1. "If the active property has a type mapping in active context that is @id, and the
  --    value is a string, return a new map containing a single entry where the key is @id and
  --    the value is the result IRI expanding value using true for document relative and
  --    false for vocab."
  if tm == some "@id" then
    match value with
    | .str s => return .obj [("@id", optStr (← iriExpand fuel env active s true false))]
    | _ => pure ()
  -- 2. "If active property has a type mapping in active context that is @vocab, and the
  --    value is a string, return a new map containing a single entry where the key is @id and
  --    the value is the result of IRI expanding value using true for document relative."
  if tm == some "@vocab" then
    match value with
    | .str s => return .obj [("@id", optStr (← iriExpand fuel env active s true true))]
    | _ => pure ()
  -- 3. "Otherwise, initialize result to a map with an @value entry whose value is set to
  --    value."
  let mut result : JObj := [("@value", value)]
  -- 4. "If active property has a type mapping in active context, other than @id, @vocab, or
  --    @none, add @type to result and set its value to the value associated with the type
  --    mapping."
  let step4 : Bool := match tm with
    | some t => t != "@id" && t != "@vocab" && t != "@none"
    | none => false
  if step4 then
    result := result ++ [("@type", optStr tm)]
  -- 5. "Otherwise, if value is a string:"
  else
    match value with
    | .str _ =>
      -- 5.1 "Initialize language to the language mapping for active property in active
      --     context, if any, otherwise to the default language of active context."
      let language : Option String := match td.bind (·.language) with
        | some l => l
        | none => active.core.defaultLanguage
      -- 5.2 "Initialize direction to the direction mapping for active property in active
      --     context, if any, otherwise to the default base direction of active context."
      let direction : Option String := match td.bind (·.direction) with
        | some d => d
        | none => active.core.defaultDirection
      -- 5.3 "If language is not null, add @language to result with the value language."
      match language with
      | some l => result := result ++ [("@language", .str l)]
      | none => pure ()
      -- 5.4 "If direction is not null, add @direction to result with the value direction."
      match direction with
      | some d => result := result ++ [("@direction", .str d)]
      | none => pure ()
    | _ => pure ()
  -- 6. "Return result."
  return .obj result

/-! ## Expansion Algorithm (API §5.1.2) -/

/-- API §5.1.2 step 3: "If active property has a term definition in active context with a local
context, initialize property-scoped context to that local context." -/
def propertyScopedContextOf (active : ActiveContext) (activeProperty : Option String) :
    Option JValue :=
  (activeProperty.bind active.termDef?).bind (·.context)

/-- API §5.1.2 steps 7-11 for a map `element`: the active context passed to step 9 (the context
in which an embedded `@context` is processed), the active context in which the entries of the
map are expanded, and the type-scoped context of step 10.  `propertyScopedContext` is the
value computed in step 3 (`propertyScopedContextOf`).  Used by `expand` (step 6 onwards) and
by the grammar of Syntax §9, which needs the same active context to decide which keys are
terms. -/
def mapContext (fuel : Nat) (env : Env) (active : ActiveContext)
    (activeProperty : Option String) (propertyScopedContext : Option JValue) (elem : JObj)
    (baseURL : Option String) (fromMap : Bool) :
    M (ActiveContext × ActiveContext × ActiveContext) := do
  let mut active := active
  -- 7. "If active context has a previous context, the active context is not propagated.  If
  --    from map is undefined or false, and element does not contain an entry expanding to
  --    @value, and element does not consist of a single entry expanding to @id (where entries
  --    are IRI expanded, set active context to previous context from active context, as the
  --    scope of a term-scoped context does not apply when processing new node objects."
  match active.previous with
  | some prev =>
    if !fromMap then
      let mut expandedKeys : List (Option String) := []
      for e in elem do
        expandedKeys := expandedKeys ++ [← iriExpand fuel env active e.1]
      let hasValue := expandedKeys.contains (some "@value")
      let singleId := expandedKeys == [some "@id"]
      if !hasValue && !singleId then active := prev
  | none => pure ()
  -- 8. "If property-scoped context is defined, set active context to the result of the
  --    Context Processing algorithm, passing active context, property-scoped context as local
  --    context, base URL from the term definition for active property, in active context and
  --    true for override protected."  ("in active context": the active context as it is at
  --    this step, i.e. after step 7; see the coverage file, Observations.)
  match propertyScopedContext with
  | some psc =>
    let b := (activeProperty.bind active.termDef?).bind (·.baseUrl)
    active ← processContext fuel env active psc b [] true true true
  | none => pure ()
  let beforeEmbedded := active
  -- 9. "If element contains the entry @context, set active context to the result of the
  --    Context Processing algorithm, passing active context, the value of the @context entry
  --    as local context and base URL."
  match JObj.get? elem "@context" with
  | some c => active ← processContext fuel env active c baseURL [] false true true
  | none => pure ()
  -- 10. "Initialize type-scoped context to active context.  This is used for expanding values
  --     that may be relevant to any previous type-scoped context."
  let typeScopedContext := active
  -- 11. "For each key and value in element ordered lexicographically by key where key IRI
  --     expands to @type:"
  for e in sortEntries elem do
    if (← iriExpand fuel env active e.1) == some "@type" then
      -- 11.1 "Convert value into an array, if necessary."
      let value := e.2.asArray
      -- 11.2 "For each term which is a value of value ordered lexicographically, if term is a
      --      string, and term's term definition in type-scoped context has a local context,
      --      set active context to the result Context Processing algorithm, passing active
      --      context, the value of the term's local context as local context, base URL from
      --      the term definition for value in active context, and false for propagate."
      --      ("for value": read as "for term"; see the coverage file, Observations.)
      for term in sortStrings (value.filterMap JValue.getStr?) do
        match typeScopedContext.termDef? term with
        | some td =>
          match td.context with
          | some lc =>
            let tb := (active.termDef? term).bind (·.baseUrl)
            active ← processContext fuel env active lc tb [] false false true
          | none => pure ()
        | none => pure ()
  return (beforeEmbedded, active, typeScopedContext)

/-- API §5.1.2 steps 13.8.3.1-13.8.3.3: the "map context" for the entry `index` of an index, id
or type map whose term has container mapping `containerMapping`. -/
def indexMapContext (fuel : Nat) (env : Env) (active : ActiveContext)
    (containerMapping : List String) (index : String) : M ActiveContext := do
  let cm : String → Bool := fun k => containerMapping.contains k
  let mut mapContext := active
  -- 13.8.3.1 "If container mapping includes @id or @type, initialize map context to the
  --          previous context from active context if it exists, otherwise, set map context to
  --          active context."
  if cm "@id" || cm "@type" then
    mapContext := active.previous.getD active
    -- 13.8.3.2 "If container mapping includes @type and index's term definition in map
    --          context has a local context, update map context to the result of the Context
    --          Processing algorithm, passing map context as active context the value of the
    --          index's local context as local context and base URL from the term definition
    --          for index in map context."
    if cm "@type" then
      match mapContext.termDef? index with
      | some td =>
        match td.context with
        | some lc => mapContext ← processContext fuel env mapContext lc td.baseUrl [] false true true
        | none => pure ()
      | none => pure ()
  -- 13.8.3.3 "Otherwise, set map context to active context."  (Read as the alternative of
  --          13.8.3.1, i.e. the initial value above when the container mapping includes
  --          neither @id nor @type; see the coverage file, Observations O2.)
  return mapContext

mutual

/-- API §5.1.2 Expansion Algorithm.  "The required inputs are an active context, an active
property, an element to be expanded, and a base URL ...  The optional inputs are the
frameExpansion flag ..., the ordered flag ..., and the from map flag".  `none` as active
property stands for null.  The result null is `JValue.null`. -/
def expand (fuel : Nat) (env : Env) (active : ActiveContext) (activeProperty : Option String)
    (element : JValue) (baseURL : Option String) (frameExpansion ordered fromMap : Bool) :
    M JValue :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => do
    -- 1. "If element is null, return null."
    if element.isNull then return .null
    -- 2. "If active property is @default, initialize the frameExpansion flag to false."
    let frameExpansion := if activeProperty == some "@default" then false else frameExpansion
    -- 3. "If active property has a term definition in active context with a local context,
    --    initialize property-scoped context to that local context."
    let apDef := activeProperty.bind active.termDef?
    let propertyScopedContext := propertyScopedContextOf active activeProperty
    match element with
    -- 5. "If element is an array,"
    | .arr items => do
      -- 5.1 "Initialize an empty array, result."
      let mut result : List JValue := []
      -- 5.2 "For each item in element:"
      for item in items do
        -- 5.2.1 "Initialize expanded item to the result of using this algorithm recursively"
        let mut expandedItem ← expand n env active activeProperty item baseURL frameExpansion
          ordered fromMap
        -- 5.2.2 "If the container mapping of active property includes @list, and expanded
        --       item is an array, set expanded item to a new map containing the entry @list
        --       where the value is the original expanded item."
        if (apDef.map (·.containerHas "@list")).getD false && expandedItem.isArray then
          expandedItem := .obj [("@list", expandedItem)]
        -- 5.2.3 "If expanded item is an array, append each of its items to result.
        --       Otherwise, if expanded item is not null, append it to result."
        match expandedItem with
        | .arr xs => result := result ++ xs
        | .null => pure ()
        | v => result := result ++ [v]
      -- 5.3 "Return result."
      return .arr result
    -- 6. "Otherwise element is a map."
    | .obj elem => do
      -- 7.-11. (see `mapContext`)
      let (_, active, typeScopedContext) ←
        mapContext n env active activeProperty propertyScopedContext elem baseURL fromMap
      -- 12. "Initialize two empty maps, result and nests.  Initialize input type to expansion
      --     of the last value of the first entry in element expanding to @type (if any),
      --     ordering entries lexicographically by key.  Both the key and value of the matched
      --     entry are IRI expanded."
      let mut inputType : Option String := none
      let mut found := false
      for e in sortEntries elem do
        if !found then
          if (← iriExpand n env active e.1) == some "@type" then
            found := true
            match e.2.asArray.getLast? with
            | some (.str t) => inputType ← iriExpand n env active t
            | _ => pure ()
      -- 13./14.
      let result ← expandEntries n env active typeScopedContext activeProperty inputType elem
        [] baseURL frameExpansion ordered
      let mut res : JValue := .obj result
      -- 15. "If result contains the entry @value:"
      if JObj.has result "@value" then
        -- 15.1 "The result must not contain any entries other than @direction, @index,
        --      @language, @type, and @value.  It must not contain an @type entry if it
        --      contains either @language or @direction entries.  Otherwise, an invalid value
        --      object error"
        if !JObj.keysWithin result ["@direction", "@index", "@language", "@type", "@value"] then
          abort .invalidValueObject
        if JObj.has result "@type" && (JObj.has result "@language" || JObj.has result "@direction") then
          abort .invalidValueObject
        let v := (JObj.get? result "@value").getD .null
        -- 15.2 "If the result's @type entry is @json, then the @value entry may contain any
        --      value, and is treated as a JSON literal."
        if JObj.get? result "@type" == some (.str "@json") then pure ()
        -- 15.3 "Otherwise, if the value of result's @value entry is null, or an empty array,
        --      return null."
        else if v.isNull || v == .arr [] then return .null
        -- 15.4 "Otherwise, if the value of result's @value entry is not a string and result
        --      contains the entry @language, an invalid language-tagged value error"
        else if v.getStr?.isNone && JObj.has result "@language" then
          abort .invalidLanguageTaggedValue
        -- 15.5 "Otherwise, if the result has an @type entry and its value is not an IRI, an
        --      invalid typed value error"
        else
          match JObj.get? result "@type" with
          | some (.str t) => if !env.isIRI t then abort .invalidTypedValue
          | some _ => abort .invalidTypedValue
          | none => pure ()
      -- 16. "Otherwise, if result contains the entry @type and its associated value is not an
      --     array, set it to an array containing only the associated value."
      else if JObj.has result "@type" then
        match JObj.get? result "@type" with
        | some (.arr _) => pure ()
        | some t => res := .obj (JObj.set result "@type" (.arr [t]))
        | none => pure ()
      -- 17. "Otherwise, if result contains the entry @set or @list:"
      else if JObj.has result "@set" || JObj.has result "@list" then
        -- 17.1 "The result must contain at most one other entry which must be @index.
        --      Otherwise, an invalid set or list object error"
        if !(result.length ≤ 2 && JObj.keysWithin result ["@set", "@list", "@index"] &&
            !(JObj.has result "@set" && JObj.has result "@list")) then
          abort .invalidSetOrListObject
        -- 17.2 "If result contains the entry @set, then set result to the entry's associated
        --      value."
        match JObj.get? result "@set" with
        | some s => res := s
        | none => pure ()
      -- 18. "If result is a map that contains only the entry @language, return null."
      match res with
      | .obj [("@language", _)] => return .null
      | _ => pure ()
      -- 19. "If active property is null or @graph, drop free-floating values as follows:"
      if activeProperty.isNone || activeProperty == some "@graph" then
        match res with
        | .obj m =>
          -- 19.1 "If result is a map which is empty, or contains only the entries @value or
          --      @list, set result to null."  (Modelling note: read as "contains an @value or
          --      an @list entry"; see Observations.)
          if m.isEmpty || JObj.has m "@value" || JObj.has m "@list" then res := .null
          -- 19.2 "Otherwise, if result is a map whose only entry is @id, set result to null.
          --      When the frameExpansion flag is set, a map containing only the @id entry is
          --      retained."
          else if JObj.keys m == ["@id"] && !frameExpansion then res := .null
        | _ => pure ()
      -- 20. "Return result."
      return res
    -- 4. "If element is a scalar,"
    | _ => do
      -- 4.1 "If active property is null or @graph, drop the free-floating scalar by
      --     returning null."
      if activeProperty.isNone || activeProperty == some "@graph" then return .null
      -- 4.2 "If property-scoped context is defined, set active context to the result of the
      --     Context Processing algorithm, passing active context, property-scoped context as
      --     local context, and base URL from the term definition for active property in
      --     active context."
      let mut active := active
      match propertyScopedContext with
      | some psc =>
        let apBase := (activeProperty.bind active.termDef?).bind (·.baseUrl)
        active ← processContext n env active psc apBase [] false true true
      | none => pure ()
      -- 4.3 "Return the result of the Value Expansion algorithm, passing the active context,
      --     active property, and element as value."
      valueExpansion n env active activeProperty element
termination_by structural fuel

/-- API §5.1.2 steps 13 and 14 for one map `element`, adding to `result`.  Step 14.2.2
("Recursively repeat steps 13 and 14 using nested value for element") calls this function
again with the nested value.  Modelling note: each repetition starts with an empty `nests`
list of its own. -/
def expandEntries (fuel : Nat) (env : Env) (active typeScopedContext : ActiveContext)
    (activeProperty : Option String) (inputType : Option String) (element : JObj)
    (result : JObj) (baseURL : Option String) (frameExpansion ordered : Bool) : M JObj :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => do
    let mut result := result
    let mut nests : List String := []
    -- 13. "For each key and value in element, ordered lexicographically by key if ordered is
    --     true:"
    for e in orderedIf ordered element do
      let key := e.1
      let value := e.2
      -- 13.1 "If key is @context, continue to the next key."
      if key == "@context" then continue
      -- 13.2 "Initialize expanded property to the result of IRI expanding key."
      let expandedPropertyO ← iriExpand n env active key
      -- 13.3 "If expanded property is null or it neither contains a colon (:) nor it is a
      --      keyword, drop key by continuing to the next key."
      let some expandedProperty := expandedPropertyO | continue
      if !(strHasChar expandedProperty ':' || isKeyword expandedProperty) then continue
      -- 13.4 "If expanded property is a keyword:"
      if isKeyword expandedProperty then
        -- 13.4.1 "If active property equals @reverse, an invalid reverse property map error"
        if activeProperty == some "@reverse" then abort .invalidReversePropertyMap
        -- 13.4.2 "If result already has an expanded property entry, other than @included or
        --        @type (unless processing mode is json-ld-1.0), a colliding keywords error"
        if JObj.has result expandedProperty &&
            (env.is10 || !(expandedProperty == "@included" || expandedProperty == "@type")) then
          abort .collidingKeywords
        -- "expanded value" is undefined until one of 13.4.3-13.4.15 sets it (`none`).
        let mut expandedValue : Option JValue := none
        -- 13.4.3 "If expanded property is @id:"
        if expandedProperty == "@id" then
          match value with
          -- 13.4.3.2 "set expanded value to the result of IRI expanding value using true for
          --          document relative and false for vocab.  When the frameExpansion flag is
          --          set, expanded value will be an array of one or more of the values"
          | .str s =>
            let r := optStr (← iriExpand n env active s true false)
            expandedValue := some (if frameExpansion then .arr [r] else r)
          | _ =>
            -- 13.4.3.1 "If value is not a string, an invalid @id value error ...  When the
            --          frameExpansion flag is set, value MAY be an empty map, or an array of
            --          one or more strings."
            if frameExpansion && (value == .obj [] ||
                (value.isArray && !value.asArray.isEmpty && value.asArray.all (·.getStr?.isSome))) then
              if value == .obj [] then expandedValue := some (.arr [value])
              else
                let mut acc : List JValue := []
                for s in stringsOf value do
                  acc := acc ++ [optStr (← iriExpand n env active s true false)]
                expandedValue := some (.arr acc)
            else abort .invalidIdValue
        -- 13.4.4 "If expanded property is @type:"
        else if expandedProperty == "@type" then
          match value with
          -- 13.4.4.4 "set expanded value to the result of IRI expanding each of its values
          --          using type-scoped context for active context, and true for document
          --          relative."  (a single string stays a string: Note after 13.4.4.5)
          | .str s =>
            expandedValue := some (optStr (← iriExpand n env typeScopedContext s true true))
          | .arr xs =>
            -- 13.4.4.1 "If value is neither a string nor an array of strings, an invalid type
            --          value error"
            if !xs.all (·.getStr?.isSome) then abort .invalidTypeValue
            let mut acc : List JValue := []
            for s in xs.filterMap JValue.getStr? do
              acc := acc ++ [optStr (← iriExpand n env typeScopedContext s true true)]
            expandedValue := some (.arr acc)
          | .obj m =>
            -- 13.4.4.1 (frame): "value MAY be an empty map, or a default object where the
            --          value of @default is restricted to be an IRI."
            if !frameExpansion then abort .invalidTypeValue
            -- 13.4.4.2 "If value is an empty map, set expanded value to value."
            if m.isEmpty then expandedValue := some value
            else
              -- 13.4.4.3 "Otherwise, if value is a default object, set expanded value to a new
              --          default object with the value of @default set to the result of IRI
              --          expanding value using type-scoped context"
              match JObj.get? m "@default" with
              | some (.str d) =>
                if m.length != 1 then abort .invalidTypeValue
                expandedValue :=
                  some (.obj [("@default", optStr (← iriExpand n env typeScopedContext d true true))])
              | _ => abort .invalidTypeValue
          | _ => abort .invalidTypeValue
          -- 13.4.4.5 "If result already has an entry for @type, prepend the value of @type in
          --          result to expanded value, transforming it into an array, if necessary."
          match JObj.get? result "@type" with
          | some t => expandedValue := some (.arr (t.asArray ++ (expandedValue.getD .null).asArray))
          | none => pure ()
        -- 13.4.5 "If expanded property is @graph, set expanded value to the result of using
        --        this algorithm recursively passing active context, @graph for active
        --        property, value for element, base URL, and the frameExpansion and ordered
        --        flags, ensuring that expanded value is an array of one or more maps."
        else if expandedProperty == "@graph" then
          let g ← expand n env active (some "@graph") value baseURL frameExpansion ordered false
          expandedValue := some (.arr (toArr g))
        -- 13.4.6 "If expanded property is @included:"
        else if expandedProperty == "@included" then
          -- 13.4.6.1 "If processing mode is json-ld-1.0, continue with the next key"
          if env.is10 then continue
          -- 13.4.6.2 "Set expanded value to the result of using this algorithm recursively
          --          passing active context, null for active property, value for element,
          --          base URL, and the frameExpansion and ordered flags, ensuring that the
          --          result is an array."
          let inc ← expand n env active none value baseURL frameExpansion ordered false
          let incs := toArr inc
          -- 13.4.6.3 "If any element of expanded value is not a node object, an invalid
          --          @included value error"
          if !incs.all isNodeObjectExpanded then abort .invalidIncludedValue
          -- 13.4.6.4 "If result already has an entry for @included, prepend the value of
          --          @included in result to expanded value."
          match JObj.get? result "@included" with
          | some prev => expandedValue := some (.arr (prev.asArray ++ incs))
          | none => expandedValue := some (.arr incs)
        -- 13.4.7 "If expanded property is @value:"
        else if expandedProperty == "@value" then
          -- 13.4.7.1 "If input type is @json, set expanded value to value.  If processing
          --          mode is json-ld-1.0, an invalid value object value error"
          if inputType == some "@json" then
            if env.is10 then abort .invalidValueObjectValue
            expandedValue := some value
          -- 13.4.7.2 "Otherwise, if value is not a scalar or null, an invalid value object
          --          value error ...  When the frameExpansion flag is set, value MAY be an
          --          empty map or an array of scalar values."
          else if !(value.isScalar || value.isNull) then
            if frameExpansion && (value == .obj [] ||
                (value.isArray && value.asArray.all JValue.isScalar)) then
              expandedValue := some (.arr value.asArray)
            else abort .invalidValueObjectValue
          -- 13.4.7.3 "Otherwise, set expanded value to value.  When the frameExpansion flag is
          --          set, expanded value will be an array"
          else
            expandedValue := some (if frameExpansion && !value.isNull then .arr [value] else value)
          -- 13.4.7.4 "If expanded value is null, set the @value entry of result to null and
          --          continue with the next key from element."
          if expandedValue == some .null then
            result := JObj.set result "@value" .null
            continue
        -- 13.4.8 "If expanded property is @language:"
        else if expandedProperty == "@language" then
          match value with
          -- 13.4.8.2 "Otherwise, set expanded value to value."
          | .str _ => expandedValue := some (if frameExpansion then .arr [value] else value)
          | _ =>
            -- 13.4.8.1 "If value is not a string, an invalid language-tagged string error
            --          ...  When the frameExpansion flag is set, value MAY be an empty map or
            --          an array of zero or more strings."
            if frameExpansion && (value == .obj [] ||
                (value.isArray && value.asArray.all (·.getStr?.isSome))) then
              expandedValue := some (.arr value.asArray)
            else abort .invalidLanguageTaggedString
        -- 13.4.9 "If expanded property is @direction:"
        else if expandedProperty == "@direction" then
          -- 13.4.9.1 "If processing mode is json-ld-1.0, continue with the next key"
          if env.is10 then continue
          -- 13.4.9.2 "If value is neither "ltr" nor "rtl", an invalid base direction error"
          if value == .str "ltr" || value == .str "rtl" then
            -- 13.4.9.3 "Otherwise, set expanded value to value."
            expandedValue := some (if frameExpansion then .arr [value] else value)
          else if frameExpansion && (value == .obj [] ||
              (value.isArray && value.asArray.all (·.getStr?.isSome))) then
            expandedValue := some (.arr value.asArray)
          else abort .invalidBaseDirection
        -- 13.4.10 "If expanded property is @index:"
        else if expandedProperty == "@index" then
          match value with
          -- 13.4.10.2 "Otherwise, set expanded value to value."
          | .str _ => expandedValue := some value
          -- 13.4.10.1 "If value is not a string, an invalid @index value error"
          | _ => abort .invalidIndexValue
        -- 13.4.11 "If expanded property is @list:"
        else if expandedProperty == "@list" then
          -- 13.4.11.1 "If active property is null or @graph, continue with the next key from
          --           element to remove the free-floating list."
          if activeProperty.isNone || activeProperty == some "@graph" then continue
          -- 13.4.11.2 "initialize expanded value to the result of using this algorithm
          --           recursively passing active context, active property, value for
          --           element, ..., ensuring that the result is an array."
          let l ← expand n env active activeProperty value baseURL frameExpansion ordered false
          expandedValue := some (.arr (toArr l))
        -- 13.4.12 "If expanded property is @set, set expanded value to the result of using
        --         this algorithm recursively"
        else if expandedProperty == "@set" then
          expandedValue := some (← expand n env active activeProperty value baseURL frameExpansion
            ordered false)
        -- 13.4.13 "If expanded property is @reverse:"
        else if expandedProperty == "@reverse" then
          -- 13.4.13.1 "If value is not a map, an invalid @reverse value error"
          if !value.isMap then abort .invalidReverseValue
          -- 13.4.13.2 "Otherwise initialize expanded value to the result of using this
          --           algorithm recursively, passing active context, @reverse as active
          --           property, value as element"
          let ev ← expand n env active (some "@reverse") value baseURL frameExpansion ordered
            false
          -- 13.4.13.3 "If expanded value contains an @reverse entry, i.e., properties that are
          --           reversed twice, execute for each of its property and item the
          --           following steps:"
          match ev.get? "@reverse" with
          | some (.obj rr) =>
            for pe in rr do
              -- 13.4.13.3.1 "Use add value to add item to the property entry in result using
              --             true for as array."
              result := addValue result pe.1 pe.2 true
          | _ => pure ()
          -- 13.4.13.4 "If expanded value contains an entry other than @reverse:"
          match ev with
          | .obj evm =>
            let others := evm.filter (fun pe => pe.1 != "@reverse")
            if !others.isEmpty then
              -- 13.4.13.4.1 "Set reverse map to the value of the @reverse entry in result,
              --             initializing it to an empty map, if necessary."
              let mut reverseMap : JObj := match JObj.get? result "@reverse" with
                | some (.obj rm) => rm
                | _ => []
              -- 13.4.13.4.2 "For each property and items in expanded value other than
              --             @reverse:"
              for pe in others do
                -- 13.4.13.4.2.1 "For each item in items:"
                for item in pe.2.asArray do
                  -- 13.4.13.4.2.1.1 "If item is a value object or list object, an invalid
                  --                 reverse property value"
                  if isValueObject item || isListObject item then
                    abort .invalidReversePropertyValue
                  -- 13.4.13.4.2.1.2 "Use add value to add item to the property entry in
                  --                 reverse map using true for as array."
                  reverseMap := addValue reverseMap pe.1 item true
              result := JObj.set result "@reverse" (.obj reverseMap)
          | _ => pure ()
          -- 13.4.13.5 "Continue with the next key from element."
          continue
        -- 13.4.14 "If expanded property is @nest, add key to nests, initializing it to an
        --         empty array, if necessary.  Continue with the next key from element."
        else if expandedProperty == "@nest" then
          nests := nests ++ [key]
          continue
        -- 13.4.15 "When the frameExpansion flag is set, if expanded property is any other
        --         framing keyword (@default, @embed, @explicit, @omitDefault, or
        --         @requireAll), set expanded value to the result of performing the Expansion
        --         Algorithm recursively"
        else if frameExpansion && framingKeywords13415.contains expandedProperty then
          expandedValue := some (← expand n env active activeProperty value baseURL frameExpansion
            ordered false)
        -- 13.4.16 "Unless expanded value is null, expanded property is @value, and input type
        --         is not @json, set the expanded property entry of result to expanded value."
        --         (Read as written: the entry is skipped only when all three conditions hold;
        --         when no step of 13.4.3-13.4.15 defined expanded value, nothing is set.)
        match expandedValue with
        | some ev =>
          if !(ev.isNull && expandedProperty == "@value" && inputType != some "@json") then
            result := JObj.set result expandedProperty ev
        | none => pure ()
        -- 13.4.17 "Continue with the next key from element."
        continue
      -- 13.5 "Initialize container mapping to key's container mapping in active context."
      let keyDef := active.termDef? key
      let containerMapping : List String := (keyDef.bind (·.container)).getD []
      let cm : String → Bool := fun k => containerMapping.contains k
      let mut expandedValue : JValue := .null
      -- 13.6 "If key's term definition in active context has a type mapping of @json, set
      --      expanded value to a new map, set the entry @value to value, and set the entry
      --      @type to @json."
      if (keyDef.bind (·.typeMapping)) == some "@json" then
        expandedValue := .obj [("@value", value), ("@type", .str "@json")]
      -- 13.7 "Otherwise, if container mapping includes @language and value is a map then
      --      value is expanded from a language map as follows:"
      else if cm "@language" && value.isMap then
        -- 13.7.1 "Initialize expanded value to an empty array."
        let mut acc : List JValue := []
        -- 13.7.2 "Initialize direction to the default base direction from active context."
        -- 13.7.3 "If key's term definition in active context has a direction mapping, update
        --        direction with that value."
        let direction : Option String := match keyDef.bind (·.direction) with
          | some d => d
          | none => active.core.defaultDirection
        let lm : JObj := match value with
          | .obj m => m
          | _ => []
        -- 13.7.4 "For each key-value pair language-language value in value, ordered
        --        lexicographically by language if ordered is true:"
        for le in orderedIf ordered lm do
          let language := le.1
          -- 13.7.4.1 "If language value is not an array set language value to an array
          --          containing only language value."
          -- 13.7.4.2 "For each item in language value:"
          for item in le.2.asArray do
            match item with
            -- 13.7.4.2.1 "If item is null, continue to the next entry in language value."
            | .null => continue
            | .str s =>
              -- 13.7.4.2.3 "Initialize a new map v consisting of two key-value pairs:
              --            (@value-item) and (@language-language)."
              let mut v : JObj := [("@value", .str s), ("@language", .str language)]
              -- 13.7.4.2.4 "If language is @none, or expands to @none, remove @language
              --            from v."
              let le' ← iriExpand n env active language
              if language == "@none" || le' == some "@none" then v := JObj.erase v "@language"
              -- 13.7.4.2.5 "If direction is not null, add an entry for @direction to v with
              --            direction."
              match direction with
              | some d => v := v ++ [("@direction", .str d)]
              | none => pure ()
              -- 13.7.4.2.6 "Append v to expanded value."
              acc := acc ++ [.obj v]
            -- 13.7.4.2.2 "item must be a string, otherwise an invalid language map value
            --            error"
            | _ => abort .invalidLanguageMapValue
        expandedValue := .arr acc
      -- 13.8 "Otherwise, if container mapping includes @index, @type, or @id and value is a
      --      map then value is expanded from an map as follows:"
      else if (cm "@index" || cm "@type" || cm "@id") && value.isMap then
        -- 13.8.1 "Initialize expanded value to an empty array."
        let mut acc : List JValue := []
        -- 13.8.2 "Initialize index key to the key's index mapping in active context, or
        --        @index, if it does not exist."
        let indexKey : String := (keyDef.bind (·.index)).getD "@index"
        let im : JObj := match value with
          | .obj m => m
          | _ => []
        -- 13.8.3 "For each key-value pair index-index value in value, ordered
        --        lexicographically by index if ordered is true:"
        for ie in orderedIf ordered im do
          let index := ie.1
          -- 13.8.3.1-13.8.3.3 (see `indexMapContext`)
          let mapContext ← indexMapContext n env active containerMapping index
          -- 13.8.3.4 "Initialize expanded index to the result of IRI expanding index."
          let expandedIndex ← iriExpand n env active index
          -- 13.8.3.5 "If index value is not an array set index value to an array containing
          --          only index value."
          -- 13.8.3.6 "Initialize index value to the result of using this algorithm
          --          recursively, passing map context as active context, key as active
          --          property, index value as element, base URL, true for from map, and the
          --          frameExpansion and ordered flags."
          let indexValue ← expand n env mapContext (some key) (.arr ie.2.asArray) baseURL
            frameExpansion ordered true
          -- 13.8.3.7 "For each item in index value:"
          for item0 in indexValue.asArray do
            let mut item := item0
            -- 13.8.3.7.1 "If container mapping includes @graph, and item is not a graph
            --            object, set item to a new map containing the key-value pair
            --            @graph-item, ensuring that the value is represented using an array."
            if cm "@graph" && !isGraphObject item then
              item := .obj [("@graph", .arr item.asArray)]
            -- 13.8.3.7.2 "If container mapping includes @index, index key is not @index, and
            --            expanded index is not @none:"
            if cm "@index" && indexKey != "@index" && expandedIndex != some "@none" then
              -- 13.8.3.7.2.1 "Initialize re-expanded index to the result of calling the Value
              --              Expansion algorithm, passing the active context, index key as
              --              active property, and index as value."
              let reExpandedIndex ← valueExpansion n env active (some indexKey) (.str index)
              -- 13.8.3.7.2.2 "Initialize expanded index key to the result of IRI expanding
              --              index key."
              let expandedIndexKey ← iriExpand n env active indexKey
              match expandedIndexKey with
              | some eik =>
                -- 13.8.3.7.2.3 "Initialize index property values to an array consisting of
                --              re-expanded index followed by the existing values of the
                --              concatenation of expanded index key in item, if any."
                let existing := match item.get? eik with
                  | some x => x.asArray
                  | none => []
                -- 13.8.3.7.2.4 "Add the key-value pair (expanded index key-index property
                --              values) to item."
                item := item.set eik (.arr (reExpandedIndex :: existing))
              | none => pure ()
              -- 13.8.3.7.2.5 "If item is a value object, it MUST NOT contain any extra
              --              properties; an invalid value object error"
              if isValueObject item then abort .invalidValueObject
            -- 13.8.3.7.3 "Otherwise, if container mapping includes @index, item does not have
            --            an entry @index, and expanded index is not @none, add the key-value
            --            pair (@index-index) to item."
            else if cm "@index" && !item.has "@index" && expandedIndex != some "@none" then
              item := item.set "@index" (.str index)
            -- 13.8.3.7.4 "Otherwise, if container mapping includes @id item does not have the
            --            entry @id, and expanded index is not @none, add the key-value pair
            --            (@id-expanded index) to item, where expanded index is set to the
            --            result of IRI expanding index using true for document relative and
            --            false for vocab."
            else if cm "@id" && !item.has "@id" && expandedIndex != some "@none" then
              let ei ← iriExpand n env active index true false
              item := item.set "@id" (optStr ei)
            -- 13.8.3.7.5 "Otherwise, if container mapping includes @type and expanded index is
            --            not @none, initialize types to a new array consisting of expanded
            --            index followed by any existing values of @type in item.  Add the
            --            key-value pair (@type-types) to item."
            else if cm "@type" && expandedIndex != some "@none" then
              let existing := match item.get? "@type" with
                | some x => x.asArray
                | none => []
              item := item.set "@type" (.arr (optStr expandedIndex :: existing))
            -- 13.8.3.7.6 "Append item to expanded value."
            acc := acc ++ [item]
        expandedValue := .arr acc
      -- 13.9 "Otherwise, initialize expanded value to the result of using this algorithm
      --      recursively, passing active context, key for active property, value for
      --      element, base URL, and the frameExpansion and ordered flags."
      else
        expandedValue ← expand n env active (some key) value baseURL frameExpansion ordered false
      -- 13.10 "If expanded value is null, ignore key by continuing to the next key"
      if expandedValue.isNull then continue
      -- 13.11 "If container mapping includes @list and expanded value is not already a list
      --       object, convert expanded value to a list object by first setting it to an
      --       array containing only expanded value if it is not already an array, and then
      --       by setting it to a map containing the key-value pair @list-expanded value."
      if cm "@list" && !isListObject expandedValue then
        expandedValue := .obj [("@list", .arr expandedValue.asArray)]
      -- 13.12 "If container mapping includes @graph, and includes neither @id nor @index,
      --       convert expanded value into an array, if necessary, then convert each value ev
      --       in expanded value into a graph object:"
      -- 13.12.1 "Convert ev into a graph object by creating a map containing the key-value
      --         pair @graph-ev where ev is represented as an array."
      if cm "@graph" && !cm "@id" && !cm "@index" then
        expandedValue := .arr (expandedValue.asArray.map (fun ev => .obj [("@graph", .arr ev.asArray)]))
      -- 13.13 "If the term definition associated to key indicates that it is a reverse
      --       property"
      if (keyDef.map (·.reverse)).getD false then
        -- 13.13.1 "If result has no @reverse entry, create one and initialize its value to an
        --         empty map."
        if !JObj.has result "@reverse" then result := JObj.set result "@reverse" (.obj [])
        -- 13.13.2 "Reference the value of the @reverse entry in result using the variable
        --         reverse map."
        let mut reverseMap : JObj := match JObj.get? result "@reverse" with
          | some (.obj rm) => rm
          | _ => []
        -- 13.13.3 "If expanded value is not an array, set it to an array containing expanded
        --         value."
        -- 13.13.4 "For each item in expanded value"
        for item in expandedValue.asArray do
          -- 13.13.4.1 "If item is a value object or list object, an invalid reverse property
          --           value"
          if isValueObject item || isListObject item then abort .invalidReversePropertyValue
          -- 13.13.4.2 "If reverse map has no expanded property entry, create one and
          --           initialize its value to an empty array."
          if !JObj.has reverseMap expandedProperty then
            reverseMap := JObj.set reverseMap expandedProperty (.arr [])
          -- 13.13.4.3 "Use add value to add item to the expanded property entry in reverse
          --           map using true for as array."
          reverseMap := addValue reverseMap expandedProperty item true
        result := JObj.set result "@reverse" (.obj reverseMap)
      -- 13.14 "Otherwise, key is not a reverse property use add value to add expanded value
      --       to the expanded property entry in result using true for as array."
      else
        result := addValue result expandedProperty expandedValue true
    -- 14. "For each key nesting-key in nests, ordered lexicographically if ordered is true:"
    for nestingKey in (if ordered then sortStrings nests else nests) do
      -- 14.1 "Initialize nested values to the value of nesting-key in element, ensuring that
      --      it is an array."
      let nestedValues := ((JObj.get? element nestingKey).getD .null).asArray
      -- 14.2 "For each nested value in nested values:"
      for nestedValue in nestedValues do
        match nestedValue with
        | .obj nv =>
          -- 14.2.1 "If nested value is not a map, or any key within nested value expands to
          --        @value, an invalid @nest value error"
          for ne in nv do
            if (← iriExpand n env active ne.1) == some "@value" then abort .invalidNestValue
          -- 14.2.2 "Recursively repeat steps 13 and 14 using nested value for element."
          result ← expandEntries n env active typeScopedContext activeProperty inputType nv
            result baseURL frameExpansion ordered
        | _ => abort .invalidNestValue
    return result
termination_by structural fuel

end

/-! ## The expand() method (API §9.1) -/

/-- API §9.3 "The JsonLdOptions Type": every member of the WebIDL dictionary with its
default.  `documentLoader` is the parameter `Env.loadDocument`; a processor-built-in loader is
the same parameter.  `processingMode` is restricted to the two values the specification
defines ("If set to another value, the JSON-LD processor is allowed to extend or modify the
algorithms", which is outside the specification).  Only `base`, `expandContext`,
`frameExpansion`, `ordered` and `processingMode` are read by `expand()`; `extractAllScripts`
is read only by the LoadDocumentCallback (HTML script extraction, §9.5, outside this
module); the others are read by compaction, flattening and RDF conversion. -/
structure ExpandOptions where
  /-- "USVString? base = null" -/
  base : Option String := none
  /-- "boolean compactArrays = true" -/
  compactArrays : Bool := true
  /-- "boolean compactToRelative = true" -/
  compactToRelative : Bool := true
  /-- "(JsonLdRecord? or USVString) expandContext = null" -/
  expandContext : Option JValue := none
  /-- "boolean extractAllScripts = false" -/
  extractAllScripts : Bool := false
  /-- "boolean frameExpansion = false" -/
  frameExpansion : Bool := false
  /-- "boolean ordered = false" -/
  ordered : Bool := false
  /-- "USVString processingMode = "json-ld-1.1"" -/
  processingMode : ProcessingMode := .jsonLd11
  /-- "boolean produceGeneralizedRdf = true" -/
  produceGeneralizedRdf : Bool := true
  /-- "USVString? rdfDirection = null" ("i18n-datatype" or "compound-literal") -/
  rdfDirection : Option String := none
  /-- "boolean useNativeTypes = false" -/
  useNativeTypes : Bool := false
  /-- "boolean useRdfType = false" -/
  useRdfType : Bool := false

/-- API §9.3 under its own name. -/
abbrev JsonLdOptions := ExpandOptions

/-- "set expanded output to an array containing only expanded output" unless it is one. -/
def wrapArray (x : JValue) : JValue := if x.isArray then x else .arr [x]

theorem wrapArray_isArray (x : JValue) : (wrapArray x).isArray = true := by
  unfold wrapArray
  cases h : x.isArray
  · simp [JValue.isArray]
  · simpa using h

/-- API §9.1 `expand()` steps 8.1-8.3 (post-processing of the expanded output). -/
def finalizeOutput (out : JValue) : JValue :=
  -- 8.1 "If expanded output is a map that contains only an @graph entry, set expanded output
  --     that value."
  let out := match out with
    | .obj [("@graph", g)] => g
    | o => o
  -- 8.2 "If expanded output is null, set expanded output to an empty array."
  let out := if out.isNull then .arr [] else out
  -- 8.3 "If expanded output is not an array, set expanded output to an array containing only
  --     expanded output."
  wrapArray out

/-- API §9.1 `expand()` steps 5-7: the initial active context. -/
def expandInitialContext (fuel : Nat) (env : Env) (documentUrl : Option String)
    (contextUrl : Option String) (opts : ExpandOptions) : M ActiveContext := do
  -- 5. "Initialize a new empty active context.  The base IRI and original base URL of the
  --    active context is set to the documentUrl from remote document, if available;
  --    otherwise to the base option from options.  If set, the base option from options
  --    overrides the base IRI."
  let b := match documentUrl with
    | some d => some d
    | none => opts.base
  let mut active := ActiveContext.initial b
  match opts.base with
  | some ob => active := active.setBase (some ob)
  | none => pure ()
  -- 6. "If the expandContext option in options is set, update the active context using the
  --    Context Processing algorithm, passing the expandContext as local context and the
  --    original base URL from active context as base URL.  If expandContext is a map having
  --    an @context entry, pass that entry's value instead for local context."
  match opts.expandContext with
  | some ec =>
    let lc := match ec.get? "@context" with
      | some c => c
      | none => ec
    active ← processContextDefault fuel env active lc active.core.originalBaseURL
  | none => pure ()
  -- 7. "If remote document has a contextUrl, update the active context using the Context
  --    Processing algorithm, passing the contextUrl as local context, and contextUrl as base
  --    URL."
  match contextUrl with
  | some cu => active ← processContextDefault fuel env active (.str cu) (some cu)
  | none => pure ()
  return active

/-- API §9.1 `expand()`, steps 5-8, on a document already in the internal representation;
`documentUrl` and `contextUrl` are the corresponding fields of the RemoteDocument, when there
is one.  API §9.3 processingMode: "Sets the processing mode", so the option overrides the
processing mode of `env` for the whole run. -/
def jsonLdExpand (fuel : Nat) (env : Env) (input : JValue) (documentUrl : Option String)
    (contextUrl : Option String) (opts : ExpandOptions) : M JValue := do
  let env := { env with processingMode := opts.processingMode }
  let active ← expandInitialContext fuel env documentUrl contextUrl opts
  -- 8. "Set expanded output to the result of using the Expansion algorithm, passing the
  --    active context, document from remote document or input if there is no remote document
  --    as element, null as active property, documentUrl as base URL, if available, otherwise
  --    to the base option from options, and the frameExpansion and and ordered flags from
  --    options."
  let b := match documentUrl with
    | some d => some d
    | none => opts.base
  let out ← expand fuel env active none input b opts.frameExpansion opts.ordered false
  -- 8.1-8.3 (see `finalizeOutput`)
  return finalizeOutput out

/-- API §9.1 the `input` argument of `expand()` (WebIDL `JsonLdInput`): "The map, or array of
maps to perform the expansion upon, or an IRI referencing the JSON-LD document to expand", or
a RemoteDocument. -/
inductive JsonLdInput where
  | remote (rd : RemoteDocument)
  | iri (url : String)
  | record (v : JValue)

/-- API §9.1 `expand()` steps 2-8.  Step 1 ("Create a new Promise promise and return it") has
no counterpart in a pure function; a rejected promise is an `Except.error`. -/
def expandApi (fuel : Nat) (env : Env) (input : JsonLdInput) (opts : ExpandOptions) :
    M JValue := do
  -- 2. "If the provided input is a RemoteDocument, initialize remote document to input."
  -- 3. "Otherwise, if the provided input is a string representing the IRI of a remote
  --    document, await and dereference it as remote document using LoadDocumentCallback,
  --    passing input for url, the extractAllScripts option from options for
  --    extractAllScripts."  (A failing callback rejects with loading document failed.)
  let remoteDocument : Option RemoteDocument ← match input with
    | .remote rd => pure (some rd)
    | .iri url =>
      match env.loadDocument url with
      | some rd => pure (some rd)
      | none => abort .loadingDocumentFailed
    | .record _ => pure none
  match remoteDocument with
  | some rd =>
    -- 4. "If document from remote document is a string, transform into the internal
    --    representation.  If document cannot be transformed to the internal representation,
    --    reject promise passing a loading document failed error."
    let doc ← match rd.document with
      | .str text =>
        match parseJsonText text with
        | some v => pure v
        | none => abort .loadingDocumentFailed
      | d => pure d
    -- 5.-8.
    jsonLdExpand fuel env doc (some rd.documentUrl) rd.contextUrl opts
  | none =>
    match input with
    | .record v => jsonLdExpand fuel env v none none opts
    | _ => abort .loadingDocumentFailed

/-- API §9.1 `expand()` step 9: "Resolve the promise with expanded output transforming
expanded output from the internal representation to a JSON serialization." -/
def expandApiJson (fuel : Nat) (env : Env) (input : JsonLdInput) (opts : ExpandOptions) :
    M String := do
  let out ← expandApi fuel env input opts
  return serializeJson out

/-- API §9.1 steps 8.2/8.3: the output of `expand()` is always an array. -/
theorem finalizeOutput_isArray (v : JValue) : (finalizeOutput v).isArray = true := by
  unfold finalizeOutput
  exact wrapArray_isArray _

/-- `expand()` returns an array whenever it succeeds. -/
theorem jsonLdExpand_isArray (fuel : Nat) (env : Env) (i : JValue) (d c : Option String)
    (o : ExpandOptions) (v : JValue) (h : jsonLdExpand fuel env i d c o = .ok v) :
    v.isArray = true := by
  unfold jsonLdExpand at h
  cases h1 : expandInitialContext fuel { env with processingMode := o.processingMode } d c o with
  | error e => simp [h1, bind, Except.bind] at h
  | ok ac =>
    simp only [h1, bind, Except.bind] at h
    split at h
    · simp at h
    · simp [pure, Except.pure] at h
      rw [← h]
      exact finalizeOutput_isArray _

end Owl2Verify.SemWeb.Full.JsonLdExpand
