import Owl2Verify.SemWeb.Full.JsonLdExtras.CborCodecs
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.CborAlgo

  CBOR-LD 1.0 (W3C Working Draft 1 December 2026), part 3: the algorithms of §7.1-§7.5.2:
  encoding and decoding (§7.1), the conversion algorithms with the compression and
  decompression strategies (§7.2), active context processing (§7.3), context loading (§7.4),
  the context codec (§7.5.1) and the value codec (§7.5.2).

  The algorithms' "maps" (`state`, `termInfo`, term definitions) are Lean structures; the
  values they convert are `IR`.  Loops are `for` loops in the `Except CErr` monad; the mutual
  recursion of 7.2.3 / 7.2.4 is bounded by a fuel argument (nesting depth of the document).
  PARAMETERS (`Env`): the document loader that fetches contexts, WHATWG URL parsing, the local
  time zone, the rounding of floats, the registry, a caller-provided type table, and the
  user-specified codecs of §4.2.4.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor

open Owl2Verify.SemWeb.Full.JsonLdExtras

/-! ## State -/

/-- A term definition: a map with string keys (`@id`, `@type`, `@context`, ..., and the
algorithm's own `protected` and `propagate`). -/
abbrev TermDef := List (String × IR)

/-- Look up a key of a term definition. -/
def tdGet (d : TermDef) (k : String) : Option IR := d.lookup k

/-- Set a key of a term definition. -/
def tdSet (d : TermDef) (k : String) (v : IR) : TermDef :=
  if d.any (fun p => p.1 = k) then d.map (fun p => if p.1 = k then (k, v) else p) else d ++ [(k, v)]

/-- Two term definitions are identical (same keys, equal values; order ignored). -/
def tdIdentical (a b : TermDef) : Bool :=
  a.length = b.length && a.all (fun p => match b.lookup p.1 with
    | some v => IR.beq v p.2
    | none => false)

/-- The `@id` string of a definition. -/
def tdIdStr (d : TermDef) : Option String :=
  match tdGet d "@id" with
  | some (.str s) => some s
  | _ => none

/-- §7.3 an active context: term map, the `@type` aliases (`typeTerms`), and the previous
active context. -/
inductive ACtx where
  | mk (termMap : List (String × TermDef)) (typeTerms : List String) (prev : Option ACtx)
  deriving Inhabited

def ACtx.termMap : ACtx → List (String × TermDef) | .mk t _ _ => t
def ACtx.typeTerms : ACtx → List String | .mk _ t _ => t
def ACtx.prev : ACtx → Option ACtx | .mk _ _ p => p

/-- A context map entry (§7.4.3 "an object containing context and termMap"). -/
structure CtxEntry where
  context : List (String × IR)
  termMap : List (String × TermDef)
  deriving Inhabited

/-- §7.2 strategies. -/
inductive Strategy where
  | compression
  | decompression
  deriving DecidableEq, Repr

/-- The algorithms' `state` map. -/
structure St where
  strategy : Strategy
  typeTable : List (String × List (String × Nat))
  reverseTypeTable : List (String × List (Nat × String))
  registryEntryId : Nat
  contextMap : List (IR × CtxEntry)
  nextTermId : Nat
  keywordsMap : List (String × Nat)
  termToId : List (String × Nat)
  idToTerm : List (Nat × String)
  initialActiveContext : ACtx
  typesEncodedAsBytes : List String
  /-- The processing model's codec map (type → codec identifier), §4.2. -/
  codecs : List (String × String)

/-- PARAMETERS. -/
structure Env where
  /-- Document loader: the JSON document at a context URL (its `@context` entry is used). -/
  fetch : String → Option IR
  /-- WHATWG URL parsing succeeds. -/
  isUrl : String → Bool
  /-- Local time zone of the ECMAScript date parser. -/
  tz : TzOffset
  /-- Rounding of numbers that no binary float represents exactly. -/
  rd : RoundDouble
  /-- The CBOR-LD Registry. -/
  registry : List RegistryEntry
  /-- The type table supplied by the caller when an entry says `callerProvidedTable`. -/
  callerTable : List (String × List (String × Nat))
  /-- §4.2.4 user-specified codecs: encoder and decoder by codec identifier. -/
  userEncode : String → IR → Option IR
  userDecode : String → IR → Option IR

/-- `termInfo` of §7.2. -/
structure TermInfo where
  term : String
  termId : IR
  plural : Bool
  defn : TermDef

/-! ## §7.4 Context loading -/

/-- §7.4.1 step 3: the keywords map. -/
def keywordsMap : List (String × Nat) :=
  [("@context", 0), ("@type", 2), ("@id", 4), ("@value", 6), ("@direction", 8),
   ("@graph", 10), ("@included", 12), ("@index", 14), ("@json", 16), ("@language", 18),
   ("@list", 20), ("@nest", 22), ("@reverse", 24), ("@base", 26), ("@container", 28),
   ("@default", 30), ("@embed", 32), ("@explicit", 34), ("@none", 36), ("@omitDefault", 38),
   ("@prefix", 40), ("@preserve", 42), ("@protected", 44), ("@requireAll", 46), ("@set", 48),
   ("@version", 50), ("@vocab", 52), ("@propagate", 54)]

/-- §7.4.1 Initialize Context Loader: contextMap empty, nextTermId 100, keywordsMap,
termToId ⊇ keywordsMap, idToTerm the reverse map. -/
def initContextLoader (st : St) : St :=
  { st with contextMap := [], nextTermId := 100, keywordsMap := keywordsMap,
            termToId := keywordsMap, idToTerm := keywordsMap.map (fun p => (p.2, p.1)) }

/-- Lexicographic (code point) order on character lists. -/
def strLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then strLt as bs else decide (a < b)

/-- Look up an `IR` key in an association list. -/
def lookupIR {α : Type} (l : List (IR × α)) (k : IR) : Option α :=
  (l.find? (fun p => IR.beq p.1 k)).map (·.2)

/-- Lexicographic sort of strings (code point order; insertion sort). -/
def sortStrings (xs : List String) : List String :=
  let ins (x : String) : List String → List String := fun l =>
    let rec go : List String → List String
      | [] => [x]
      | y :: ys => if strLt y.toList x.toList then y :: go ys else x :: y :: ys
    go l
  xs.foldr ins []

/-- The `@context` map of a fetched document. -/
def fetchContext (E : Env) (url : String) : Except CErr (List (String × IR)) :=
  match E.fetch url with
  | some (.map kvs) => match IR.lookup kvs (.str "@context") with
    | some (.map c) => .ok (c.filterMap (fun p => match p.1 with
        | .str k => some (k, p.2)
        | _ => none))
    | _ => .error .loadContextFailed
  | _ => .error .loadContextFailed

/-- §7.4.3 Add Context.  Fuel bounds `@import` chains. -/
def addContext (E : Env) : Nat → St → List (String × IR) → Option String →
    Except CErr (St × CtxEntry)
  | 0, _, _, _ => .error .tooDeep
  | f + 1, st, context0, contextUrl => do
    -- step 1: @import
    let mut st := st
    let mut context := context0
    match context0.lookup "@import" with
    | some (.str importUrl) =>
      let importEntry ← match lookupIR st.contextMap (.str importUrl) with
        | some e => pure e
        | none => do
          let importContext ← fetchContext E importUrl
          let (st', e) ← addContext E f st importContext (some importUrl)
          st := st'
          pure e
      -- "a map containing all entries from context as well as importEntry.context"
      -- (the importing context's own entries are kept on conflict: choice)
      context := context0 ++ importEntry.context.filter (fun p => (context0.lookup p.1).isNone)
    | _ => pure ()
    -- steps 2-6
    let mut termMap : List (String × TermDef) := []
    let sortedTerms := sortStrings (context.map (·.1))
    let isProtected := (context.lookup "@protected").isSome
    for term in sortedTerms do
      if (st.keywordsMap.lookup term).isSome then continue
      let some definition := context.lookup term | continue
      let defn : Option TermDef := match definition with
        | .null => none
        | .str s => some [("@id", .str s)]
        | .map kvs => some (kvs.filterMap (fun p => match p.1 with
            | .str k => some (k, p.2)
            | _ => none))
        | _ => some []
      let some defn := defn | continue
      let defn := tdSet defn "protected" (.bool isProtected)
      termMap := termMap ++ [(term, defn)]
      if (st.termToId.lookup term).isNone then
        st := { st with termToId := st.termToId ++ [(term, st.nextTermId)],
                        idToTerm := st.idToTerm ++ [(st.nextTermId, term)],
                        nextTermId := st.nextTermId + 2 }
    let entry : CtxEntry := ⟨context, termMap⟩
    -- steps 7-8
    let key : IR := match contextUrl with
      | some u => .str u
      | none => .map (context.map (fun p => (.str p.1, p.2)))
    st := { st with contextMap := st.contextMap ++ [(key, entry)] }
    return (st, entry)

/-- §7.4.2 Load Context (step 2 reads "If context is a string": the identifier is meant). -/
def loadContext (E : Env) (st : St) (ident : IR) : Except CErr (St × CtxEntry) :=
  match lookupIR st.contextMap ident with
  | some e => .ok (st, e)
  | none => match ident with
    | .str url => do
      let c ← fetchContext E url
      addContext E 8 st c (some url)
    | .map kvs => addContext E 8 st (kvs.filterMap (fun p => match p.1 with
        | .str k => some (k, p.2)
        | _ => none)) none
    | _ => .error .loadContextFailed

/-! ## §7.3 Active context processing -/

/-- §7.3.1 Initialize Active Context: "Set activeContext.typeTerms to the array ['@type']. For
[term, def] in termMap: If the value of "@id" in def is "@type", add term". -/
def initActiveContext (prev : Option ACtx) (termMap : List (String × TermDef)) : ACtx :=
  .mk termMap ("@type" :: (termMap.filter (fun p => tdIdStr p.2 = some "@type")).map (·.1)) prev

/-- §7.3.5 Update Term Map.  A `null` context clears the term map (the algorithm is silent on
context nullification: choice). -/
def updateTermMap (E : Env) (st : St) (activeTermMap : List (String × TermDef)) (contexts : IR)
    (typeScope propertyScope : Bool) : Except CErr (St × List (String × TermDef)) := do
  let cs := match contexts with
    | .arr xs => xs
    | c => [c]
  let allowProtectedOverride := propertyScope
  let propagateDefault := !typeScope
  let mut st := st
  let mut active := activeTermMap
  for contextIdentifier in cs do
    if let .null := contextIdentifier then
      active := []
      continue
    let (st', entry) ← loadContext E st contextIdentifier
    st := st'
    let context := entry.context
    let propagate : Bool := match context.lookup "@propagate" with
      | some (.bool b) => b
      | _ => propagateDefault
    let mut newTermMap : List (String × TermDef) :=
      entry.termMap.map (fun p => (p.1, tdSet p.2 "propagate" (.bool propagate)))
    for (term, activeDef) in active do
      match newTermMap.lookup term with
      | some defn =>
        if let some (.bool true) := tdGet activeDef "protected" then
          if !allowProtectedOverride && !tdIdentical defn activeDef then
            throw .ERR_PROTECTED_TERM_REDEFINITION
          else
            let p := (tdGet defn "propagate").getD (.bool propagate)
            newTermMap := newTermMap.map (fun q =>
              if q.1 = term then (term, tdSet activeDef "propagate" p) else q)
      | none =>
        if (context.lookup term).isSome then
          newTermMap := newTermMap ++ [(term, activeDef)]
    active := newTermMap
  return (st, active)

/-- §7.3.6 Revert Term Map.  Step 3 iterates over the active context's term map; in step 4.3.1
the walk must move from `currentContext` to ITS previous context (the text says
`activeContext.previousActiveContext`, which never advances: Observation 13). -/
def revertTermMap (ac : ACtx) : List (String × TermDef) := Id.run do
  let mut newTermMap : List (String × TermDef) := []
  let mut nonPropagating : List String := []
  for (term, defn) in ac.termMap do
    if let some (.bool false) := tdGet defn "propagate" then
      nonPropagating := nonPropagating ++ [term]
    else
      newTermMap := newTermMap ++ [(term, defn)]
  for term in nonPropagating do
    let rec walk : Nat → Option ACtx → Option TermDef
      | 0, _ => none
      | _, none => none
      | f + 1, some c => match c.termMap.lookup term with
        | some d => match tdGet d "propagate" with
          | some (.bool false) => walk f c.prev
          | _ => some d
        | none => none
    match walk 64 ac.prev with
    | some d => newTermMap := newTermMap ++ [(term, d)]
    | none => pure ()
  return newTermMap

/-- §7.3.2 Apply Embedded Contexts (no `@context` entry: the term map is unchanged). -/
def applyEmbedded (E : Env) (st : St) (ac : ACtx) (input : List (IR × IR)) :
    Except CErr (St × ACtx) := do
  match IR.lookup input (.str "@context") with
  | some ctx =>
    let (st, tm) ← updateTermMap E st ac.termMap ctx false false
    return (st, initActiveContext (some ac) tm)
  | none => return (st, initActiveContext (some ac) ac.termMap)

/-- §7.3.3 Apply Property Scoped Contexts (a term without a scoped context only reverts). -/
def applyPropertyScoped (E : Env) (st : St) (ac : ACtx) (term : String) :
    Except CErr (St × ACtx) := do
  let reverted := revertTermMap ac
  match (ac.termMap.lookup term).bind (fun d => tdGet d "@context") with
  | some ctx =>
    let (st, tm) ← updateTermMap E st reverted ctx false true
    return (st, initActiveContext (some ac) tm)
  | none => return (st, initActiveContext (some ac) reverted)

/-- §7.3.4 Apply Type-Scoped Contexts (types without a scoped context are skipped). -/
def applyTypeScoped (E : Env) (st : St) (ac : ACtx) (objectTypes : List String) :
    Except CErr (St × ACtx) := do
  let mut st := st
  let mut newTermMap := ac.termMap
  for type in sortStrings objectTypes.eraseDups do
    match (newTermMap.lookup type).bind (fun d => tdGet d "@context") with
    | some ctx =>
      let (st', tm) ← updateTermMap E st newTermMap ctx true false
      st := st'
      newTermMap := tm
    | none => pure ()
  return (st, initActiveContext (some ac) newTermMap)

/-! ## §7.5.1 Context codec, §7.5.2 Value codec -/

/-- 7.5.1.1 Encode Context. -/
def encodeContext (typeTable : List (String × List (String × Nat))) (v : IR) : Option IR :=
  match v with
  | .str s => match typeTable.lookup "context" with
    | some t => (t.lookup s).map (fun i => IR.int i)
    | none => none
  | _ => none

/-- 7.5.1.2-3 Create Context Decoder / Decode Context. -/
def decodeContext (reverseTypeTable : List (String × List (Nat × String))) (v : IR) :
    Except CErr IR :=
  match v with
  | .num n => match n.toInt? with
    | some i => match (reverseTypeTable.lookup "context").bind (fun t => t.lookup i.toNat) with
      | some s => if i ≥ 0 then .ok (.str s) else .error .ERR_UNDEFINED_COMPRESSED_CONTEXT
      | none => .error .ERR_UNDEFINED_COMPRESSED_CONTEXT
    | none => .error .ERR_UNDEFINED_COMPRESSED_CONTEXT
  | _ => .ok v

/-- Two's complement big-endian bytes of an integer, minimal length (Observation 11: the byte
form of 7.5.2.1 step 8.4.1 is not specified). -/
def intBytes (signed : Bool) (i : Int) : List Nat :=
  if !signed then (let b := natBytes i.toNat; if b = [] then [0] else b)
  else
    let rec len : Nat → Nat → Nat
      | 0, _ => 8
      | f + 1, k => if -(2 : Int) ^ (8 * k - 1) ≤ i ∧ i < (2 : Int) ^ (8 * k - 1) then k else len f (k + 1)
    let k := len 16 1
    let v : Int := if i ≥ 0 then i else i + 2 ^ (8 * k)
    beBytes k v.toNat

/-- Signed reading of big-endian bytes. -/
def bytesSigned (bs : List Nat) : Int :=
  let v := beVal bs
  if bs.length > 0 ∧ v ≥ 2 ^ (8 * bs.length - 1) then (v : Int) - 2 ^ (8 * bs.length) else v

/-- The isUrl test shared by 7.5.2.1 and 7.5.2.2 (steps 1-7), giving `tableType`. -/
def tableTypeOf (ti : TermInfo) (termType : Option String) : String :=
  let isUrl := ti.term = "@id" ∨ ti.term = "@type" ∨
    tdIdStr ti.defn = some "@id" ∨ tdIdStr ti.defn = some "@type" ∨
    termType = some "@id" ∨ termType = some "@vocab"
  if isUrl then "url" else termType.getD "none"

/-- The integer of a number value. -/
def irInt? (v : IR) : Option Int := v.toInt?

/-- Codec encoders by identifier (§4.2.1), user codecs otherwise. -/
def codecEncode (E : Env) (st : St) (codecId : String) (v : IR) : Except CErr (Option IR) :=
  if codecId = "url" then encodeUrl E.isUrl st.termToId v
  else if codecId = "xsd-date" then .ok (encodeXsdDate E.tz v)
  else if codecId = "xsd-date-time" then .ok (encodeXsdDateTime E.tz v)
  else if codecId = "multibase" then .ok (encodeMultibase v)
  else .ok (E.userEncode codecId v)

/-- Codec decoders by identifier. -/
def codecDecode (E : Env) (st : St) (codecId : String) (v : IR) : Except CErr (Option IR) :=
  if codecId = "url" then decodeUrl st.idToTerm v
  else if codecId = "xsd-date" then .ok (decodeXsdDate v)
  else if codecId = "xsd-date-time" then .ok (decodeXsdDateTime v)
  else if codecId = "multibase" then .ok (decodeMultibase v)
  else .ok (E.userDecode codecId v)

/-- 7.5.2.1 Encode Value. -/
def encodeValue (E : Env) (st : St) (ti : TermInfo) (termType : Option String) (v : IR) :
    Except CErr IR := do
  let tableType := tableTypeOf ti termType
  -- step 8
  if let some subTable := st.typeTable.lookup tableType then
    let hit : Option (Int × Bool × Bool) :=   -- intValue, convertToBytes, includeSign
      match v with
      | .str s => match subTable.lookup s with
        | some i => some (i, st.typesEncodedAsBytes.contains tableType, false)
        | none => none
      | _ => none
    let hit := match hit with
      | some h => some h
      | none => if tableType ≠ "none" then (irInt? v).map (fun i => (i, true, true)) else none
    if let some (intValue, convertToBytes, includeSign) := hit then
      return (if convertToBytes then .bytes (intBytes includeSign intValue) else IR.int intValue)
  -- steps 9-11
  match st.codecs.lookup tableType with
  | some codec =>
    match ← codecEncode E st codec v with
    | some r => return r
    | none => return v
  | none => return v

/-- 7.5.2.2 Create Value Decoder with 7.5.2.3 Decode Value: `some decoded`, or `none` when no
decoder data is produced (an array without table or codec match, step 11). -/
def decodeValue (E : Env) (st : St) (ti : TermInfo) (termType : Option String) (v : IR) :
    Except CErr (Option IR) := do
  let tableType := tableTypeOf ti termType
  -- step 8
  if let some subTable := st.reverseTypeTable.lookup tableType then
    let asBytes := st.typesEncodedAsBytes.contains tableType
    let useTable : Option Nat := match v with
      | .bytes bs => if asBytes then some (beVal bs) else none
      | _ => match irInt? v with
        | some i => if !asBytes ∧ i ≥ 0 then some i.toNat else none
        | none => none
    match useTable with
    | some intValue =>
      match subTable.lookup intValue with
      | some s => return some (.str s)
      | none => throw .ERR_UNKNOWN_COMPRESSED_VALUE
    | none =>
      if let .bytes bs := v then
        if tableType ≠ "none" then return some (IR.int (bytesSigned bs))
  -- steps 9-11
  match st.codecs.lookup tableType with
  | some codec =>
    if let some d ← codecDecode E st codec v then return some d
  | none => pure ()
  match v with
  | .arr _ => return none
  | _ => return some v

/-! ## §7.2 Conversion algorithms -/

/-- §7.2.1 Initialize Conversion. -/
def initConversion (st : St) : St :=
  let st := initContextLoader st
  { st with initialActiveContext := initActiveContext none [],
            typesEncodedAsBytes := ["none", "http://www.w3.org/2001/XMLSchema#date",
              "http://www.w3.org/2001/XMLSchema#dateTime", "url"] }

/-- §7.2.5.1 Convert Contexts for Compression (the early return of step 3 keeps `output`). -/
def convertContextsCompression (E : Env) (st : St) (ac : ACtx) (input output : List (IR × IR)) :
    Except CErr (St × ACtx × List (IR × IR)) := do
  let (st, ac) ← applyEmbedded E st ac input
  match IR.lookup input (.str "@context") with
  | none => return (st, ac, output)
  | some context =>
    let (isArray, contexts) := match context with
      | .arr xs => (true, xs)
      | c => (false, [c])
    let encoded := contexts.map (fun c => (encodeContext st.typeTable c).getD c)
    let base := (st.keywordsMap.lookup "@context").getD 0
    if isArray then return (st, ac, IR.setKey output (IR.int (base + 1)) (.arr encoded))
    else return (st, ac, IR.setKey output (IR.int base) (encoded.headD .null))

/-- §7.2.6.1 Convert Contexts for Decompression. -/
def convertContextsDecompression (E : Env) (st : St) (ac : ACtx) (input output : List (IR × IR)) :
    Except CErr (St × ACtx × List (IR × IR)) := do
  let cid := (st.keywordsMap.lookup "@context").getD 0
  let mut output := output
  let single := IR.lookup input (IR.int cid)
  if let some v := single then
    output := IR.setKey output (.str "@context") (← decodeContext st.reverseTypeTable v)
  if let some enc := IR.lookup input (IR.int (cid + 1)) then
    if single.isSome then throw .ERR_INVALID_ENCODED_CONTEXT
    let .arr xs := enc | throw .ERR_INVALID_ENCODED_CONTEXT
    let mut cs : List IR := []
    for x in xs do
      cs := cs ++ [← decodeContext st.reverseTypeTable x]
    output := IR.setKey output (.str "@context") (.arr cs)
  let (st, ac) ← applyEmbedded E st ac output
  return (st, ac, output)

/-- The string values of a type entry. -/
def typeStrings (v : IR) : List String :=
  match v with
  | .str s => [s]
  | .arr xs => xs.filterMap (fun x => match x with | .str s => some s | _ => none)
  | _ => []

/-- §7.2.5.4 Get Object Types for Compression. -/
def objectTypesCompression (ac : ACtx) (input : List (IR × IR)) : List String :=
  ac.typeTerms.flatMap (fun term => match IR.lookup input (.str term) with
    | some v => typeStrings v
    | none => [])

/-- §7.2.6.4 Get Object Types for Decompression. -/
def objectTypesDecompression (E : Env) (st : St) (ac : ACtx) (input : List (IR × IR)) :
    Except CErr (List String) := do
  let mut out : List String := []
  for term in ac.typeTerms do
    let termId : IR := match st.termToId.lookup term with
      | some i => IR.int i
      | none => .str term
    let found : Option (IR × Bool) := match IR.lookup input termId with
      | some v => some (v, false)
      | none => match termId with
        | .num n => match n.toInt? with
          | some i => (IR.lookup input (IR.int (i + 1))).map (fun v => (v, true))
          | none => none
        | _ => none
    let some (value, plural) := found | continue
    let ti : TermInfo := ⟨term, termId, plural, ((ac.termMap.lookup term).getD [])⟩
    let values := match value with
      | .arr xs => xs
      | v => [v]
    for v in values do
      match ← decodeValue E st ti (some "@vocab") v with
      | some (.str s) => out := out ++ [s]
      | some _ => pure ()
      | none => match v with
        | .str s => out := out ++ [s]
        | _ => pure ()
  return out

/-- §7.2.5.3 Get Input Entries for Compression. -/
def inputEntriesCompression (st : St) (ac : ACtx) (input : List (IR × IR)) :
    List (TermInfo × IR) :=
  let keys := sortStrings (input.filterMap (fun p => match p.1 with
    | .str k => some k
    | _ => none))
  keys.filterMap (fun key =>
    if key = "@context" then none else
    match IR.lookup input (.str key) with
    | none => none
    | some value =>
      let plural := match value with | .arr _ => true | _ => false
      let termId : IR := match st.termToId.lookup key with
        | none => .str key
        | some i => IR.int (if plural then i + 1 else i)
      some (⟨key, termId, plural, (ac.termMap.lookup key).getD []⟩, value))

/-- Sort entries by term. -/
def sortEntries (es : List (TermInfo × IR)) : List (TermInfo × IR) :=
  let ins (x : TermInfo × IR) : List (TermInfo × IR) → List (TermInfo × IR) := fun l =>
    let rec go : List (TermInfo × IR) → List (TermInfo × IR)
      | [] => [x]
      | y :: ys => if strLt y.1.term.toList x.1.term.toList then y :: go ys else x :: y :: ys
    go l
  es.foldr ins []

/-- §7.2.6.3 Get Input Entries for Decompression. -/
def inputEntriesDecompression (st : St) (ac : ACtx) (input : List (IR × IR)) :
    Except CErr (List (TermInfo × IR)) := do
  let cid : Int := (st.keywordsMap.lookup "@context").getD 0
  let mut entries : List (TermInfo × IR) := []
  for (key, value) in input do
    let ki := irInt? key
    if ki = some cid ∨ ki = some (cid + 1) then continue
    let (plural, term) ← match key with
      | .str k => pure (false, k)
      | _ => match ki with
        | some i =>
          if i % 2 = 1 then
            match st.idToTerm.lookup (i - 1).toNat with
            | some t => pure (true, t)
            | none => throw .ERR_UNKNOWN_CBORLD_TERM_ID
          else
            match st.idToTerm.lookup i.toNat with
            | some t => pure (false, t)
            | none => throw .ERR_UNKNOWN_CBORLD_TERM_ID
        | none => throw .ERR_UNKNOWN_CBORLD_TERM_ID
    entries := entries ++ [(⟨term, key, plural, (ac.termMap.lookup term).getD []⟩, value)]
  return sortEntries entries

mutual
/-- §7.2.3 General Conversion Algorithm. -/
def generalConversion (E : Env) : Nat → St → ACtx → List (IR × IR) → List (IR × IR) →
    Except CErr (St × List (IR × IR))
  | 0, _, _, _, _ => .error .tooDeep
  | f + 1, st, ac, input, output => do
    -- steps 1-2
    let (st, ac, output) ← match st.strategy with
      | .compression => convertContextsCompression E st ac input output
      | .decompression => convertContextsDecompression E st ac input output
    -- steps 3-4
    let objectTypes ← match st.strategy with
      | .compression => pure (objectTypesCompression ac input)
      | .decompression => objectTypesDecompression E st ac input
    -- step 5
    let (st, ac) ← applyTypeScoped E st ac objectTypes
    -- steps 6-7
    let termEntries ← match st.strategy with
      | .compression => pure (inputEntriesCompression st ac input)
      | .decompression => inputEntriesDecompression st ac input
    -- step 8
    let mut st := st
    let mut output := output
    for (ti, value) in termEntries do
      let (st1, valueAc) ← applyPropertyScoped E st ac ti.term
      st := st1
      let termType : Option String := match tdGet ti.defn "@type" with
        | some (.str t) => some t
        | _ => none
      let values := if ti.plural then (match value with | .arr xs => xs | v => [v]) else [value]
      let mut outputs : List IR := []
      for u in values do
        let (st2, o) ← convertValue E f st valueAc ti termType u
        st := st2
        outputs := outputs ++ [o]
      let outputValues := if ti.plural then IR.arr outputs else outputs.headD .null
      output := match st.strategy with
        | .compression => IR.setKey output ti.termId outputValues
        | .decompression => IR.setKey output (.str ti.term) outputValues
    return (st, output)
/-- §7.2.4 Convert Value Algorithm. -/
def convertValue (E : Env) : Nat → St → ACtx → TermInfo → Option String → IR →
    Except CErr (St × IR)
  | 0, _, _, _, _, _ => .error .tooDeep
  | f + 1, st, ac, ti, termType, value => do
    -- step 1
    if let .null := value then return (st, .null)
    -- steps 2-4
    let out : Option IR ← match st.strategy, value with
      | _, .map _ => pure none
      | .compression, v => (encodeValue E st ti termType v).map some
      | .decompression, v => decodeValue E st ti termType v
    if let some o := out then return (st, o)
    -- step 5
    if let .arr xs := value then
      let mut st := st
      let mut outs : List IR := []
      for x in xs do
        let (st', o) ← convertValue E f st ac ti termType x
        st := st'
        outs := outs ++ [o]
      return (st, .arr outs)
    -- steps 6-8
    match value with
    | .map m =>
      let (st', o) ← generalConversion E f st ac m []
      return (st', .map o)
    | v => return (st, v)
end

/-- Fuel for the conversion: enough for documents nested up to this depth. -/
def convFuel : Nat := 64

/-- §7.2.2 Convert Document: a map or an array of maps. -/
def convertDocument (E : Env) (st : St) (input : IR) : Except CErr (St × IR) := do
  let (isArray, inputs) := match input with
    | .arr xs => (true, xs)
    | v => (false, [v])
  let mut st := st
  let mut outs : List IR := []
  for i in inputs do
    let .map m := i | throw .ERR_INVALID_PAYLOAD_STRUCTURE
    let (st', o) ← generalConversion E convFuel st st.initialActiveContext m []
    st := st'
    outs := outs ++ [.map o]
  return (st, if isArray then .arr outs else outs.headD .null)

/-- The initial (empty) state. -/
def emptyState (strategy : Strategy) (registryEntryId : Nat) : St :=
  ⟨strategy, [], [], registryEntryId, [], 100, [], [], [], initActiveContext none [], [], []⟩

/-- §7.1.1 JSON-LD to CBOR-LD Encoding Algorithm ("takes a map typeTable, an integer
registryEntryId, and a JSON-LD document"). -/
def encodeCborLd (E : Env) (typeTable : List (String × List (String × Nat)))
    (registryEntryId : Nat) (doc : Json) : Except CErr (List Nat) := do
  let pre := tagPrefix registryEntryId
  let some entry := findEntry E.registry registryEntryId | throw .unknownRegistryEntry
  let (semantic, codecs) := effectiveModel entry.processingModel
  if semantic then
    let st0 := { emptyState .compression registryEntryId with typeTable := typeTable, codecs := codecs }
    let st := initConversion st0
    let (_, output) ← convertDocument E st (IR.ofJson doc)
    return pre ++ (serializeIR E.rd output).encode
  else
    return pre ++ (serializeIR E.rd (IR.ofJson doc)).encode

/-- §7.1.2 CBOR-LD to JSON-LD Decoding Algorithm.  The result is converted back to JSON (§6:
it "will never contain any of these extensions"; a byte sequence or non-string key left in it
is reported as `notRepresentable`). -/
def decodeCborLd (E : Env) (bytes : List Nat) : Except CErr Json := do
  let (registryEntryId, payload) ← getRegistryEntryId bytes
  let some entry := findEntry E.registry registryEntryId | throw .unknownRegistryEntry
  let (semantic, codecs) := effectiveModel entry.processingModel
  let input ← parseItem payload
  let out ← if semantic then do
      let tables := match entry.typeTables with
        | .tables ts => ts
        | .callerProvidedTable => E.callerTable
      let st0 := { emptyState .decompression registryEntryId with
        typeTable := tables,
        reverseTypeTable := tables.map (fun p => (p.1, p.2.map (fun q => (q.2, q.1)))),
        codecs := codecs }
      let st := initConversion st0
      match input with
      | .map _ => pure ()
      | .arr _ => pure ()
      | _ => throw .ERR_INVALID_PAYLOAD_STRUCTURE
      let (_, o) ← convertDocument E st input
      pure o
    else pure input
  match out.toJson with
  | some j => return j
  | none => throw .notRepresentable

end Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor
