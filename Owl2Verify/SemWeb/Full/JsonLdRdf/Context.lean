/-
JSON-LD 1.1 API, Part 2: the active context as a data structure (§4.1, described there; built
by the Context Processing algorithm, which is another agent's part and a parameter here),
§4.3 Inverse Context Creation, §4.4 Term Selection, §6.2 IRI Compaction, §6.3 Value
Compaction.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Json

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## §4.1 The active context and term definitions (data only) -/

/-- §4.1 "Each term definition consists of: an IRI mapping (IRI), a prefix flag (boolean),
a protected flag (boolean), a reverse property flag (boolean), an optional base URL (IRI), an
optional context (context), an optional container mapping (array of strings), an optional
direction mapping ("ltr" or "rtl"), an optional index mapping (string), an optional language
mapping (string), an optional nest value (string), and an optional type mapping (IRI)."

The IRI mapping is an `Option` because §6.2 step 7.1 tests "If the IRI mapping of definition
is null". Language and direction mappings are `Option (Option String)`: absent, or present with
value null (`some none`) — §4.3 step 3.14 "if term definition has a language mapping (might be
null)". -/
structure TermDefinition where
  iriMapping : Option String
  prefixFlag : Bool := false
  protectedFlag : Bool := false
  reversePropertyFlag : Bool := false
  baseUrl : Option String := none
  context : Option JValue := none
  containerMapping : Option (List String) := none
  directionMapping : Option (Option String) := none
  indexMapping : Option String := none
  languageMapping : Option (Option String) := none
  nestValue : Option String := none
  typeMapping : Option String := none
deriving Repr, Inhabited

/-- §4.1 "The active context consists of: the active term definitions ..., the current base
IRI (IRI), the original base URL (IRI), an inverse context (inverse context), an optional
vocabulary mapping (IRI), an optional default language (string), an optional default base
direction ("ltr" or "rtl"), and an optional previous context (context)".

A term may be bound to a null term definition (`(term, none)`), which §4.3 step 3.1 skips.
The inverse context is kept as an internal-representation map, as in §4.4.3. -/
structure ActiveContext where
  termDefinitions : List (String × Option TermDefinition) := []
  baseIri : Option String := none
  originalBaseUrl : Option String := none
  inverseContext : Option JValue := none
  vocabularyMapping : Option String := none
  defaultLanguage : Option String := none
  defaultBaseDirection : Option String := none
  previousContext : Option ActiveContext := none
deriving Repr, Inhabited

/-- The (non-null) term definition of `term`, if any. -/
def ActiveContext.termDef? (ctx : ActiveContext) (term : String) : Option TermDefinition :=
  match ctx.termDefinitions.find? (fun p => p.1 == term) with
  | some (_, d) => d
  | none => none

/-- `term` has a term definition in the active context (null definitions count: the key is
bound). -/
def ActiveContext.hasTerm (ctx : ActiveContext) (term : String) : Bool :=
  ctx.termDefinitions.any (fun p => p.1 == term)

/-- Container mapping of `term` ("container mapping for active property in active context"),
empty when absent. -/
def ActiveContext.containerOf (ctx : ActiveContext) (term : Option String) : List String :=
  match term with
  | some t => match ctx.termDef? t with
    | some d => d.containerMapping.getD []
    | none => []
  | none => []

/-- Type mapping of `term`. -/
def ActiveContext.typeMappingOf (ctx : ActiveContext) (term : Option String) : Option String :=
  match term with
  | some t => (ctx.termDef? t).bind (·.typeMapping)
  | none => none

/-! ## §4.3 Inverse Context Creation -/

/-- One iteration of §4.3 step 3 for term `term` with definition `td`, updating `result`.
`defaultLanguage` is the variable of step 2. -/
def inverseContextStep (ctx : ActiveContext) (defaultLanguage : String) (result : JMap)
    (term : String) (td : TermDefinition) : JMap :=
  -- 3.2 container
  let container :=
    match td.containerMapping with
    | none | some [] => "@none"
    | some cs => String.join (sortStrings cs)
  match td.iriMapping with
  | none => result  -- no IRI mapping: nothing can be compacted to this term
  | some var =>
    -- 3.4 / 3.5 container map
    let containerMap := ((mget result var).getD (.obj [])).asMap
    -- 3.6 / 3.7 type/language map
    let tlMap : JMap := ((mget containerMap container).getD
      (.obj [("@language", .obj []), ("@type", .obj []),
             ("@any", .obj [("@none", .str term)])])).asMap
    -- 3.8 / 3.9
    let typeMap := ((mget tlMap "@type").getD (.obj [])).asMap
    let languageMap := ((mget tlMap "@language").getD (.obj [])).asMap
    let t := JValue.str term
    let (typeMap, languageMap) :=
      -- 3.10 reverse property
      if td.reversePropertyFlag then
        (msetIfAbsent typeMap "@reverse" t, languageMap)
      -- 3.11 type mapping @none
      else if td.typeMapping == some "@none" then
        (msetIfAbsent typeMap "@any" t, msetIfAbsent languageMap "@any" t)
      -- 3.12 type mapping
      else if let some tm := td.typeMapping then
        (msetIfAbsent typeMap tm t, languageMap)
      -- 3.13 language mapping and direction mapping
      else if let (some lm, some dm) := (td.languageMapping, td.directionMapping) then
        let langDir :=
          match lm, dm with
          | some l, some d => toLower (l ++ "_" ++ d)
          | some l, none => toLower l
          | none, some d => "_" ++ d
          | none, none => "@null"
        (typeMap, msetIfAbsent languageMap langDir t)
      -- 3.14 language mapping (might be null)
      else if let some lm := td.languageMapping then
        let language := match lm with
          | none => "@null"
          | some l => toLower l
        (typeMap, msetIfAbsent languageMap language t)
      -- 3.15 direction mapping (might be null)
      else if let some dm := td.directionMapping then
        let direction := match dm with
          | none => "@none"
          | some d => "_" ++ d
        (typeMap, msetIfAbsent languageMap direction t)
      -- 3.16 default base direction
      else if let some dbd := ctx.defaultBaseDirection then
        let langDir := toLower (defaultLanguage ++ "_" ++ dbd)
        let languageMap := msetIfAbsent languageMap langDir t
        let languageMap := msetIfAbsent languageMap "@none" t
        (msetIfAbsent typeMap "@none" t, languageMap)
      -- 3.17 otherwise
      else
        let languageMap := msetIfAbsent languageMap defaultLanguage t
        let languageMap := msetIfAbsent languageMap "@none" t
        (msetIfAbsent typeMap "@none" t, languageMap)
    let tlMap := mset (mset tlMap "@type" (.obj typeMap)) "@language" (.obj languageMap)
    let containerMap := mset containerMap container (.obj tlMap)
    mset result var (.obj containerMap)

/-- §4.3.2 Inverse Context Creation. "The algorithm takes one required input: the active
context that the inverse context is being created for."
1. Initialize result to an empty map.
2. Initialize default language to @none (or the lower-cased default language).
3. For each key term and value term definition in the active context, ordered by shortest
   term first (breaking ties by choosing the lexicographically least term): (3.1 skip null
   definitions; 3.2–3.17 in `inverseContextStep`).
4. Return result. -/
def inverseContextCreation (ctx : ActiveContext) : JValue :=
  let defaultLanguage := match ctx.defaultLanguage with
    | some l => toLower l
    | none => "@none"
  let terms := sortShortLex ctx.termDefinitions
  .obj (terms.foldl (fun result p =>
    match p.2 with
    | none => result  -- 3.1 null term definition: cannot be selected
    | some td => inverseContextStep ctx defaultLanguage result p.1 td) [])

/-- §4.4 step 1–2, §6.2 step 2–3, §6.3 step 2–3: "If the active context has a null inverse
context, set inverse context in active context to the result of calling the Inverse Context
Creation algorithm". The cached value is used when present; otherwise it is computed (the
caching itself is an optimisation without observable effect, as the cache is reset whenever
the context changes, §4.1). -/
def ActiveContext.getInverse (ctx : ActiveContext) : JValue :=
  match ctx.inverseContext with
  | some ic => ic
  | none => inverseContextCreation ctx

/-- §4.1: the inverse context is a cache. The Context Processing algorithm (§4.1.2 step 1,
"cloning active context, with inverse context set to null") resets it whenever the context
changes, so a cached inverse context is always the one Inverse Context Creation would give. -/
def ActiveContext.inverseFresh (ctx : ActiveContext) : Prop :=
  ctx.inverseContext = none ∨ ctx.inverseContext = some (inverseContextCreation ctx)

/-- Under the §4.1 reset discipline, reading the inverse context through the cache gives the
result of Inverse Context Creation. -/
theorem ActiveContext.getInverse_eq (ctx : ActiveContext) (h : ctx.inverseFresh) :
    ctx.getInverse = inverseContextCreation ctx := by
  unfold ActiveContext.getInverse
  rcases h with h | h <;> rw [h]

/-! ## §5.2 IRI Expansion, for the calls made by §6–§8 (no local context) -/

/-- ASCII letter. -/
def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- ASCII digit. -/
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- §5.2 step 2 "has the form of a keyword (i.e., it matches the ABNF rule "@"1*ALPHA from
[RFC5234])". -/
def hasKeywordForm (s : String) : Bool :=
  match s.toList with
  | '@' :: rest => !rest.isEmpty && rest.all isAsciiAlpha
  | _ => false

/-- "has the form of an IRI" (§5.2 step 6.5): an absolute IRI begins with a scheme
([RFC3986] §3.1 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`) followed by a colon.
(Full IRI syntax is `isWellFormedIriRfc3987` in `WellFormed.lean`; the algorithm only needs
the form.) -/
def hasIriForm (s : String) : Bool :=
  let cs := s.toList
  let scheme := cs.takeWhile (· ≠ ':')
  cs.contains ':' && (match scheme with
    | c :: rest => isAsciiAlpha c &&
        rest.all (fun d => isAsciiAlpha d || isAsciiDigit d || d == '+' || d == '-' || d == '.')
    | [] => false)

/-- §5.2.2 IRI Expansion, the steps that apply when no local context and no defined map are
passed (every call in §6–§8 and §9): "The required inputs are an active context and a value to
be expanded. The optional inputs are two flags, document relative and vocab ..." Steps 3 and
6.3 invoke Create Term Definition only "If local context is not null", so they never fire
here. Step 8 resolves against the base IRI with the function `resolve` (RFC 3986 §5.2,
delegated); with a null base IRI the value is returned unchanged (expand test t0060).
1. If value is a keyword or null, return value as is.
2. If value has the form of a keyword, ... return null.
4. If active context has a term definition for value, and the associated IRI mapping is a
   keyword, return that keyword.
5. If vocab is true and the active context has a term definition for value, return the
   associated IRI mapping.
6. If value contains a colon (:) anywhere after the first character, ... (6.1 split, 6.2 `_`
   or `//`, 6.4 prefix term, 6.5 form of an IRI).
7. If vocab is true, and active context has a vocabulary mapping, return the concatenation.
8. Otherwise, if document relative is true set value to the result of resolving value against
   the base IRI from active context.
9. Return value as is. -/
def iriExpansion (ctx : ActiveContext) (value : Option String) (documentRelative : Bool := false)
    (vocab : Bool := false) (resolve : String → String → String := fun _ v => v) :
    Option String :=
  match value with
  -- 1.
  | none => none
  | some v =>
    if isKeyword v then some v
    -- 2.
    else if hasKeywordForm v then none
    else
    -- 4.
    let keywordMapping : Option String := match ctx.termDef? v with
      | some d => match d.iriMapping with
        | some m => if isKeyword m then some m else none
        | none => none
      | none => none
    if let some kw := keywordMapping then some kw
    -- 5.
    else if vocab && ctx.hasTerm v then (ctx.termDef? v).bind (·.iriMapping)
    else
    -- 6.
    let cs := v.toList
    let afterFirst := cs.drop 1
    let step6 : Option (Option String) :=
      if afterFirst.contains ':' then
        -- 6.1
        let pfx := String.ofList (cs.takeWhile (· ≠ ':'))
        let suffix := String.ofList ((cs.dropWhile (· ≠ ':')).drop 1)
        -- 6.2
        if pfx == "_" || startsWith suffix "//" then some (some v)
        else
          -- 6.4
          match ctx.termDef? pfx with
          | some d =>
            match d.iriMapping with
            | some m => if d.prefixFlag then some (some (m ++ suffix))
                else if hasIriForm v then some (some v) else none
            | none => if hasIriForm v then some (some v) else none
          -- 6.5
          | none => if hasIriForm v then some (some v) else none
      else none
    match step6 with
    | some r => r
    | none =>
      -- 7.
      match ctx.vocabularyMapping with
      | some vm => if vocab then some (vm ++ v)
          else if documentRelative then some (match ctx.baseIri with
            | some b => resolve b v
            | none => v)
          else some v
      | none =>
        -- 8.
        if documentRelative then some (match ctx.baseIri with
          | some b => resolve b v
          | none => v)
        -- 9.
        else some v

/-- §1.4.1 "IRI expanding": "Unless specified, the document relative flag defaults to false,
and the vocab flag defaults to true." -/
def iriExpanding (ctx : ActiveContext) (value : String) : Option String :=
  iriExpansion ctx (some value) (documentRelative := false) (vocab := true)

/-! ## §4.4 Term Selection -/

/-- §4.4.2 Term Selection. "This algorithm has five required inputs. They are: an active
context, a keyword or IRI var, an array containers that represents an ordered list of
preferred container mapping, a string type/language that indicates whether to look for a term
with a matching type mapping or language mapping, and an array representing an ordered list
of preferred values for the type mapping or language mapping to look for."
3. Initialize container map to the value associated with var in the inverse context.
4. For each item container in containers: ... For each item in preferred values: ... return
   the value associated with the item entry in value map.
5. No matching term has been found. Return null. -/
def termSelection (ctx : ActiveContext) (var : String) (containers : List String)
    (typeLanguage : String) (preferredValues : List String) : Option String :=
  let inverse := ctx.getInverse
  let containerMap := (inverse.get? var).getD (.obj [])
  containers.findSome? (fun container =>
    match containerMap.get? container with
    | none => none  -- 4.1
    | some tlMap =>
      let valueMap := (tlMap.get? typeLanguage).getD (.obj [])  -- 4.3
      preferredValues.findSome? (fun item => valueMap.getStr? item))  -- 4.4

/-! ## §6.2 IRI Compaction -/

/-- Parameters of the compaction side: the Context Processing algorithm (§4.1, another
agent's part) and relative-IRI computation ([RFC3986] §5, used by §6.2 step 10). -/
structure CompactParams where
  /-- §4.1.2 Context Processing algorithm: active context, local context, base URL,
  override protected, propagate. -/
  processContext : ActiveContext → JValue → Option String → Bool → Bool →
    Except JsonLdError ActiveContext
  /-- §6.2 step 10 "transform var to a relative IRI reference using the base IRI": first
  argument the base IRI. -/
  makeRelative : String → String → String
  /-- The processing mode option ("json-ld-1.0" or "json-ld-1.1"). -/
  processingMode : String := "json-ld-1.1"

/-- §6.2 step 4.1 default language "based on the active context's default language,
normalized to lower case and default base direction". -/
def iriCompactionDefaultLanguage (ctx : ActiveContext) : String :=
  match ctx.defaultBaseDirection with
  | some d => toLower ((ctx.defaultLanguage.getD "") ++ "_" ++ d)
  | none => match ctx.defaultLanguage with
    | some l => toLower l
    | none => "@none"

/-- §6.2 step 4.7: the "most specific values that work for all items in the list"; returns
(common type, common language) after steps 4.7.3–4.7.6. -/
def listCommonTypeLanguage (defaultLanguage : String) (list : List JValue) :
    String × String :=
  -- 4.7.3
  let commonLanguage0 : Option String := if list.isEmpty then some defaultLanguage else none
  let rec go : List JValue → Option String → Option String → Option String × Option String
    | [], ct, cl => (ct, cl)
    | item :: rest, ct, cl =>
      -- 4.7.4.1 – 4.7.4.3
      let (itemLanguage, itemType) :=
        if item.has "@value" then
          if let some dir := item.getStr? "@direction" then
            (toLower ((item.getStr? "@language").getD "" ++ "_" ++ dir), "@none")
          else if let some l := item.getStr? "@language" then (toLower l, "@none")
          else if let some ty := item.getStr? "@type" then ("@none", ty)
          else ("@null", "@none")
        else ("@none", "@id")
      -- 4.7.4.4 / 4.7.4.5
      let cl := match cl with
        | none => some itemLanguage
        | some c => if itemLanguage != c && item.has "@value" then some "@none" else some c
      -- 4.7.4.6 / 4.7.4.7
      let ct := match ct with
        | none => some itemType
        | some c => if itemType != c then some "@none" else some c
      -- 4.7.4.8
      if cl == some "@none" && ct == some "@none" then (ct, cl) else go rest ct cl
  let (ct, cl) := go list none commonLanguage0
  -- 4.7.5 / 4.7.6
  (ct.getD "@none", cl.getD "@none")

/-- §6.2.2 IRI Compaction, with fuel for the recursive IRI compaction of step 4.16.1 (fuel 2
suffices: the inner call has no value). "The required inputs are an active context, and the
var to be compacted. The optional inputs are a value associated with the var, a vocab flag
..., and a reverse flag ... If not passed, value is set to null and both vocab and reverse are
both set to false." Returns `none` only for a null var (step 1). -/
def iriCompactionF (P : CompactParams) : Nat → ActiveContext → Option String →
    Option JValue → Bool → Bool → Except JsonLdError (Option String)
  | 0, _, _, _, _, _ => .error .outOfFuel
  | fuel + 1, ctx, var?, value0, vocab, reverse => do
    -- 1. If var is null, return null.
    let some var := var? | return none
    -- 2./3. inverse context
    let inverse := ctx.getInverse
    -- 4. If vocab is true and var is an entry of inverse context
    let fromTerm : Option String ← (do
      if !(vocab && inverse.has var) then return none
      -- 4.1
      let defaultLanguage := iriCompactionDefaultLanguage ctx
      -- 4.2 @preserve
      let value : Option JValue :=
        match value0 with
        | some v => match v.get? "@preserve" with
          | some p => some (p.asArray.headD .null)
          | none => some v
        | none => none
      let vmap : JValue := value.getD .null
      -- 4.3 / 4.4
      let mut containers : List String := []
      let mut typeLanguage := "@language"
      let mut typeLanguageValue : Option String := some "@null"
      -- 4.5
      if vmap.has "@index" && !vmap.isGraphObject then
        containers := containers ++ ["@index", "@index@set"]
      -- 4.6
      if reverse then
        typeLanguage := "@type"
        typeLanguageValue := some "@reverse"
        containers := containers ++ ["@set"]
      -- 4.7 list object
      else if vmap.isListObject then
        if !vmap.has "@index" then containers := containers ++ ["@list"]
        let list := ((vmap.get? "@list").getD (.arr [])).asArray
        let (commonType, commonLanguage) := listCommonTypeLanguage defaultLanguage list
        if commonType != "@none" then
          typeLanguage := "@type"
          typeLanguageValue := some commonType
        else
          typeLanguageValue := some commonLanguage
      -- 4.8 graph object
      else if vmap.isGraphObject then
        if vmap.has "@index" then containers := containers ++ ["@graph@index", "@graph@index@set"]
        if vmap.has "@id" then containers := containers ++ ["@graph@id", "@graph@id@set"]
        containers := containers ++ ["@graph", "@graph@set", "@set"]
        if !vmap.has "@index" then
          containers := containers ++ ["@graph@index", "@graph@index@set"]
        if !vmap.has "@id" then containers := containers ++ ["@graph@id", "@graph@id@set"]
        containers := containers ++ ["@index", "@index@set"]
        typeLanguage := "@type"
        typeLanguageValue := some "@id"
      -- 4.9 otherwise
      else
        if vmap.isValueObject then
          if vmap.has "@direction" && !vmap.has "@index" then
            typeLanguageValue := some (toLower ((vmap.getStr? "@language").getD "" ++ "_" ++
              (vmap.getStr? "@direction").getD ""))
            containers := containers ++ ["@language", "@language@set"]
          else if vmap.has "@language" && !vmap.has "@index" then
            typeLanguageValue := some (toLower ((vmap.getStr? "@language").getD ""))
            containers := containers ++ ["@language", "@language@set"]
          else if let some ty := vmap.getStr? "@type" then
            typeLanguageValue := some ty
            typeLanguage := "@type"
        else
          typeLanguage := "@type"
          typeLanguageValue := some "@id"
          containers := containers ++ ["@id", "@id@set", "@type", "@set@type"]
        containers := containers ++ ["@set"]
      -- 4.10
      containers := containers ++ ["@none"]
      -- 4.11
      if P.processingMode != "json-ld-1.0" && (!vmap.isMap || !vmap.has "@index") then
        containers := containers ++ ["@index", "@index@set"]
      -- 4.12
      if P.processingMode != "json-ld-1.0" && vmap.isMap && vmap.keys == ["@value"] then
        containers := containers ++ ["@language", "@language@set"]
      -- 4.13
      let tlv := typeLanguageValue.getD "@null"
      -- 4.14 / 4.15
      let mut preferredValues : List String := []
      if tlv == "@reverse" then preferredValues := preferredValues ++ ["@reverse"]
      -- 4.16
      if (tlv == "@id" || tlv == "@reverse") && vmap.has "@id" then
        let idv := (vmap.getStr? "@id").getD ""
        let compacted ← iriCompactionF P fuel ctx (some idv) none true false
        let idMatches := match compacted with
          | some c => match ctx.termDef? c with
            | some d => d.iriMapping == some idv
            | none => false
          | none => false
        if idMatches then preferredValues := preferredValues ++ ["@vocab", "@id", "@none"]
        else preferredValues := preferredValues ++ ["@id", "@vocab", "@none"]
      -- 4.17
      else
        preferredValues := preferredValues ++ [tlv, "@none"]
        if vmap.isListObject && (vmap.get? "@list").map (·.asArray.isEmpty) == some true then
          typeLanguage := "@any"
      -- 4.18
      preferredValues := preferredValues ++ ["@any"]
      -- 4.19 underscore suffixes
      let suffixes := preferredValues.filterMap (fun pv => fromChar pv '_')
      preferredValues := preferredValues ++ suffixes
      -- 4.20 / 4.21
      return termSelection ctx var containers typeLanguage preferredValues)
    if let some t := fromTerm then return some t
    -- 5. vocabulary mapping
    if vocab then
      if let some vm := ctx.vocabularyMapping then
        if startsWith var vm && var.length > vm.length then
          let suffix := dropChars var vm.length
          if !ctx.hasTerm suffix then return some suffix
    -- 6. compact IRI
    -- 7. for each term definition
    let compactIri : Option String := ctx.termDefinitions.foldl (fun (acc : Option String) p =>
      match p.2 with
      | none => acc
      | some definition =>
        match definition.iriMapping with
        | none => acc  -- 7.1 IRI mapping null
        | some iri =>
          if iri == var || !startsWith var iri || !definition.prefixFlag then acc  -- 7.1
          else
            -- 7.2
            let candidate := p.1 ++ ":" ++ dropChars var iri.length
            -- 7.3
            let better := match acc with
              | none => true
              | some ci => candidate.length < ci.length ||
                  (candidate.length == ci.length && strLt candidate ci)
            let free := !ctx.hasTerm candidate ||
              ((ctx.termDef? candidate).bind (·.iriMapping) == some var && value0.isNone)
            if better && free then some candidate else acc) none
    -- 8.
    if let some ci := compactIri then return some ci
    -- 9. IRI confused with prefix
    if let some scheme := beforeChar var ':' then
      let schemeIsPrefix := match ctx.termDef? scheme with
        | some d => d.prefixFlag
        | none => false
      let rest := (afterChar var ':').getD ""
      if schemeIsPrefix && !startsWith rest "//" then throw .iriConfusedWithPrefix
    -- 10. relative IRI
    if !vocab then
      if let some b := ctx.baseIri then return some (P.makeRelative b var)
    -- 11.
    return some var

/-- §6.2 IRI Compaction (fuel 2). -/
def iriCompaction (P : CompactParams) (ctx : ActiveContext) (var : Option String)
    (value : Option JValue := none) (vocab : Bool := false) (reverse : Bool := false) :
    Except JsonLdError (Option String) :=
  iriCompactionF P 2 ctx var value vocab reverse

/-- §1.4.1 "IRI compacting": "Unless specified, the vocab flag defaults to true, and the reverse
flag defaults to false." For a non-null var the result is a string. -/
def iriCompacting (P : CompactParams) (ctx : ActiveContext) (var : String)
    (value : Option JValue := none) (vocab : Bool := true) (reverse : Bool := false) :
    Except JsonLdError String := do
  let r ← iriCompaction P ctx (some var) value vocab reverse
  return r.getD var

/-! ## §6.3 Value Compaction -/

/-- §6.3.2 Value Compaction. "This algorithm has three required inputs: an active context, an
active property, and a value to be compacted."

Steps 9 and 10 are applied as written, also to a node object that reaches them (one with `@id`
and other entries, from §6.1 step 7): its missing `@value` entry is null, which "is not a
string", so step 9.1 sets result to null. §6.1 step 7 uses the result only when it is a scalar
(or for an `@json` type mapping, which expansion gives only value objects), so the null is
discarded and compaction continues (Observation 7; JSON-LD review NJLD-31). -/
def valueCompaction (P : CompactParams) (ctx : ActiveContext) (activeProperty : Option String)
    (value : JValue) : Except JsonLdError JValue := do
  -- 1. result
  let mut result := value
  let td := activeProperty.bind ctx.termDef?
  -- 4. language
  let language : Option String := match td.bind (·.languageMapping) with
    | some lm => lm
    | none => ctx.defaultLanguage
  -- 5. direction
  let direction : Option String := match td.bind (·.directionMapping) with
    | some dm => dm
    | none => ctx.defaultBaseDirection
  let typeMapping := td.bind (·.typeMapping)
  let indexOk := !value.has "@index" ||
    (ctx.containerOf activeProperty).contains "@index"
  -- 6.
  if value.has "@id" && value.keysWithin ["@id", "@index"] then
    let idv := (value.getStr? "@id").getD ""
    if typeMapping == some "@id" then
      result := .str (← iriCompacting P ctx idv (vocab := false))
    else if typeMapping == some "@vocab" then
      result := .str (← iriCompacting P ctx idv)
  -- 7.
  else if value.has "@type" && value.getStr? "@type" == typeMapping then
    result := (value.get? "@value").getD .null
  -- 8.
  else if typeMapping == some "@none" ||
      (value.has "@type" && value.getStr? "@type" != typeMapping) then
    match result with
    | .obj m =>
      match mget m "@type" with
      | some (.str ty) => result := .obj (mset m "@type" (.str (← iriCompacting P ctx ty)))
      | some (.arr tys) =>
        let tys' ← tys.mapM (fun t => match t with
          | .str s => do return JValue.str (← iriCompacting P ctx s)
          | other => pure other)
        result := .obj (mset m "@type" (.arr tys'))
      | _ => pure ()
    | _ => pure ()
  -- 9. "the value of the @value entry is not a string" (a missing entry is null)
  else if !((value.get? "@value").map
      (fun v => match v with | .str _ => true | _ => false) == some true) then
    if indexOk then result := (value.get? "@value").getD .null
  -- 10. (here the @value entry is a string)
  else
    let langMatches := match language with
      | some l => (value.getStr? "@language").map toLower == some (toLower l)
      | none => !value.has "@language"
    let dirMatches := match direction with
      | some d => value.getStr? "@direction" == some d
      | none => !value.has "@direction"
    if langMatches && dirMatches && indexOk then
      result := (value.get? "@value").getD .null
  -- 11. compact keys
  match result with
  | .obj m =>
    let m' ← m.mapM (fun p => do return ((← iriCompacting P ctx p.1), p.2))
    result := .obj m'
  | _ => pure ()
  -- 12.
  return result

end Owl2Verify.SemWeb.Full.JsonLdRdf
