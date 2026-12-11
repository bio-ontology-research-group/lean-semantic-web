import Owl2Verify.SemWeb.Full.JsonLdExpand.Json
import Owl2Verify.SemWeb.Full.JsonLdExpand.JsonText

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Context

  Part 2 of the JSON-LD 1.1 translation: JSON-LD 1.1 Processing Algorithms and API,
  §4.1 Context Processing Algorithm (active context, term definition, steps 1-6),
  §4.2 Create Term Definition (steps 1-28), and §5.2 IRI Expansion (steps 1-9).

  The three algorithms call each other (Context Processing calls Create Term Definition;
  Create Term Definition calls IRI Expansion and, for scoped contexts, Context Processing;
  IRI Expansion calls Create Term Definition during context processing).  They are one
  `mutual` block, structurally recursive on a fuel argument.  Modelling note: every call of
  one of these functions, and every iteration of the loop in step 5, consumes one unit of
  fuel; running out gives `Err.outOfFuel`, which is not a JSON-LD error.  Fuel bounds the
  nesting depth (plus loop length), not the total amount of work.

  State: the algorithms are stated with in-place mutation of the active context and of the
  `defined` map.  Here every function returns the updated active context and `defined` map.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## Term definitions and active contexts (API §4.1) -/

/-- API §4.1 "Each term definition consists of: an IRI mapping (IRI), a prefix flag (boolean),
a protected flag (boolean), a reverse property flag (boolean), an optional base URL (IRI), an
optional context (context), an optional container mapping (array of strings), an optional
direction mapping ("ltr" or "rtl"), an optional index mapping (string), an optional language
mapping (string), an optional nest value (string), and an optional type mapping (IRI)."

Modelling notes: the IRI mapping may be null (API §4.2.2 step 14.1: "the term is not used for
IRI expansion, but is retained"), hence `Option String`.  The language and direction mappings
may be explicitly null (step 22.1 "MUST be either null or a string"), which differs from
absent (API §5.3.2 step 5.1 "the language mapping ... if any, otherwise ... the default
language"); hence `Option (Option String)`. -/
structure TermDef where
  iri : Option String := none
  prefixFlag : Bool := false
  isProtected : Bool := false
  reverse : Bool := false
  baseUrl : Option String := none
  context : Option JValue := none
  container : Option (List String) := none
  direction : Option (Option String) := none
  index : Option String := none
  language : Option (Option String) := none
  nest : Option String := none
  typeMapping : Option String := none
  deriving Inhabited

/-- "the container mapping ... includes k". -/
def TermDef.containerHas (d : TermDef) (k : String) : Bool :=
  match d.container with
  | some cs => cs.contains k
  | none => false

/-- API §4.2.2 step 27.1: "definition is not the same as previous definition (other than the
value of protected)".  Field-by-field equality ignoring `isProtected`. -/
def TermDef.sameExceptProtected (a b : TermDef) : Bool :=
  a.iri == b.iri && a.prefixFlag == b.prefixFlag && a.reverse == b.reverse &&
  a.baseUrl == b.baseUrl && a.context == b.context && a.container == b.container &&
  a.direction == b.direction && a.index == b.index && a.language == b.language &&
  a.nest == b.nest && a.typeMapping == b.typeMapping

/-- The non-recursive fields of an active context (API §4.1): "the active term definitions
..., the current base IRI (IRI), the original base URL (IRI), ..., an optional vocabulary
mapping (IRI), an optional default language (string), an optional default base direction
("ltr" or "rtl")".

The "inverse context" field is omitted: it is only read by the compaction algorithms (API
§4.3, §6), and every step translated here only sets it to null. -/
structure ContextCore where
  terms : List (String × TermDef) := []
  baseIRI : Option String := none
  originalBaseURL : Option String := none
  vocab : Option String := none
  defaultLanguage : Option String := none
  defaultDirection : Option String := none
  deriving Inhabited

/-- API §4.1 active context, including "an optional previous context (context), used when a
non-propagated context is defined". -/
inductive ActiveContext where
  | mk (core : ContextCore) (previous : Option ActiveContext)
  deriving Inhabited

namespace ActiveContext

/-- The non-recursive fields. -/
def core : ActiveContext → ContextCore
  | mk c _ => c

/-- The previous context, if any. -/
def previous : ActiveContext → Option ActiveContext
  | mk _ p => p

/-- Replace the non-recursive fields. -/
def setCore (a : ActiveContext) (c : ContextCore) : ActiveContext := mk c a.previous

/-- Replace the previous context. -/
def withPrevious (a : ActiveContext) (p : Option ActiveContext) : ActiveContext := mk a.core p

/-- API §4.1: "active context is initialized ... without any term definitions, vocabulary
mapping, default base direction, or default language". -/
def initial (base : Option String) : ActiveContext :=
  mk { baseIRI := base, originalBaseURL := base } none

/-- The term definition for `t`, if any. -/
def termDef? (a : ActiveContext) (t : String) : Option TermDef :=
  match a.core.terms.find? (fun e => e.1 == t) with
  | some e => some e.2
  | none => none

/-- Remove the term definition for `t`. -/
def removeTerm (a : ActiveContext) (t : String) : ActiveContext :=
  a.setCore { a.core with terms := a.core.terms.filter (fun e => e.1 != t) }

/-- Set the term definition for `t` (replacing any existing one). -/
def setTerm (a : ActiveContext) (t : String) (d : TermDef) : ActiveContext :=
  a.setCore { a.core with terms := a.core.terms.filter (fun e => e.1 != t) ++ [(t, d)] }

/-- "contains any protected term definitions" (API §4.1.2 step 5.1.1). -/
def hasProtected (a : ActiveContext) : Bool := a.core.terms.any (fun e => e.2.isProtected)

/-- Set the base IRI. -/
def setBase (a : ActiveContext) (b : Option String) : ActiveContext :=
  a.setCore { a.core with baseIRI := b }

/-- Set the vocabulary mapping. -/
def setVocab (a : ActiveContext) (v : Option String) : ActiveContext :=
  a.setCore { a.core with vocab := v }

/-- Set the default language. -/
def setLanguage (a : ActiveContext) (l : Option String) : ActiveContext :=
  a.setCore { a.core with defaultLanguage := l }

/-- Set the default base direction. -/
def setDirection (a : ActiveContext) (d : Option String) : ActiveContext :=
  a.setCore { a.core with defaultDirection := d }

end ActiveContext

/-- API §4.2.1: "a map, defined, that keeps track of whether or not a term has been defined
or is currently in the process of being defined". -/
abbrev Defined := List (String × Bool)

/-- Read `defined`. -/
def definedGet (d : Defined) (t : String) : Option Bool :=
  match d.find? (fun e => e.1 == t) with
  | some e => some e.2
  | none => none

/-- Write `defined`. -/
def definedSet (d : Defined) (t : String) (b : Bool) : Defined :=
  d.filter (fun e => e.1 != t) ++ [(t, b)]

/-- API §4.1.2 step 5.6.8: "merging context into import context, replacing common entries
with those from context".  Modelling note: entry order is the import context's, with
replaced values, followed by the entries of context not present in import context. -/
def mergeContext (importContext context : JObj) : JObj :=
  importContext.map (fun e => match JObj.get? context e.1 with
    | some v => (e.1, v)
    | none => e) ++
  context.filter (fun e => !JObj.has importContext e.1)

/-- The container keywords of API §4.2.2 step 19.1. -/
def containerKeywords : List String :=
  ["@graph", "@id", "@index", "@language", "@list", "@set", "@type"]

/-- `xs` has no repeated element. -/
def noDup (xs : List String) : Bool :=
  let rec go : List String → List String → Bool
    | _, [] => true
    | seen, k :: ks => !(seen.contains k) && go (k :: seen) ks
  go [] xs

/-- API §4.2.2 step 19.1: the value of `@container` "MUST be either @graph, @id, @index,
@language, @list, @set, @type, or an array containing exactly any one of those keywords, an
array containing @graph and either @id or @index optionally including @set, or an array
containing a combination of @set and any of @index, @graph, @id, @type, @language in any
order".  Returns the container coerced to an array (step 19.3), or `none` if invalid.

Modelling note: "a combination of @set and any of ..." is read as @set together with exactly
one of the listed keywords (with @set alone covered by the one-keyword case). -/
def validContainer (v : JValue) : Option (List String) :=
  let isStr : JValue → Option String := fun x => match x with
    | .str s => some s
    | _ => none
  match v with
  | .str c => if containerKeywords.contains c then some [c] else none
  | .arr xs =>
    let ss := xs.filterMap isStr
    if ss.length != xs.length || !noDup ss then none
    else if ss.length == 1 && containerKeywords.contains (ss.headD "") then some ss
    else if ss.contains "@graph" && (ss.contains "@id" != ss.contains "@index") &&
        ss.all (fun s => s == "@graph" || s == "@id" || s == "@index" || s == "@set") then some ss
    else if ss.length == 2 && ss.contains "@set" &&
        ss.all (fun s => s == "@set" || s == "@index" || s == "@graph" || s == "@id" ||
          s == "@type" || s == "@language") then some ss
    else none
  | _ => none

/-- Keys excluded in API §4.1.2 step 5.13. -/
def contextKeywordKeys : List String :=
  ["@base", "@direction", "@import", "@language", "@propagate", "@protected", "@version", "@vocab"]

/-- Keys allowed in an expanded term definition, API §4.2.2 step 26. -/
def termDefinitionKeys : List String :=
  ["@id", "@reverse", "@container", "@context", "@direction", "@index", "@language", "@nest",
   "@prefix", "@protected", "@type"]

/-- "resolving s against base URL", where base URL may be null.  Modelling note: with a null
base URL, `s` is returned unchanged. -/
def resolveOpt (env : Env) (s : String) (base : Option String) : String :=
  match base with
  | some b => env.resolve s b
  | none => s

/-- "transformed into the internal representation" (API §4.1.2 steps 5.2.5.1, 5.6.5; §9.1
`expand()` step 4): API §9.4.3 RemoteDocument "document: The retrieved document.  This can
either be the raw payload or the already parsed document."  A raw payload is represented as a
string holding the JSON text and is parsed with RFC 8259 (`parseJsonText`); `none` if it is
not valid JSON text. -/
def toInternal (d : JValue) : Option JValue :=
  match d with
  | .str text => parseJsonText text
  | v => some v

mutual

/-- API §4.1.2 Context Processing Algorithm.  "The required inputs are an active context, a
local context, and a base URL ...  The optional inputs are an array remote contexts,
defaulting to a new empty array, ..., override protected, defaulting to false, ...,
propagate, defaulting to true ..., and validate scoped context defaulting to true".

Steps 1-4 are here; the loop of step 5 is `processContextItems`. -/
def processContext (fuel : Nat) (env : Env) (active : ActiveContext) (localContext : JValue)
    (baseURL : Option String) (remoteContexts : List String) (overrideProtected : Bool)
    (propagate : Bool) (validateScopedContext : Bool) : M ActiveContext :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => do
    -- 1. "Initialize result to the result of cloning active context, with inverse context
    --    set to null."
    let mut result := active
    -- 2. "If local context is an object containing the member @propagate, its value MUST be
    --    boolean true or false, set propagate to that value."  (errors: step 5.11)
    let mut propagate := propagate
    match localContext with
    | .obj m =>
      match JObj.get? m "@propagate" with
      | some (.bool b) => propagate := b
      | _ => pure ()
    | _ => pure ()
    -- 3. "If propagate is false, and result does not have a previous context, set previous
    --    context in result to active context."
    if !propagate && result.previous.isNone then
      result := result.withPrevious (some active)
    -- 4. "If local context is not an array, set local context to an array containing only
    --    local context."
    let items := localContext.asArray
    -- 5. "For each item context in local context"; 6. "Return result."
    processContextItems n env active result items baseURL remoteContexts overrideProtected
      propagate validateScopedContext
termination_by structural fuel

/-- API §4.1.2 step 5 (the loop over the items of local context) and step 6. -/
def processContextItems (fuel : Nat) (env : Env) (active result : ActiveContext)
    (items : List JValue) (baseURL : Option String) (remoteContexts : List String)
    (overrideProtected propagate validateScopedContext : Bool) : M ActiveContext :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 =>
    match items with
    -- 6. "Return result."
    | [] => pure result
    | context :: rest =>
      match context with
      -- 5.1 "If context is null:"
      | .null => do
        -- 5.1.1 "If override protected is false and active context contains any protected
        --       term definitions, an invalid context nullification has been detected"
        if !overrideProtected && active.hasProtected then
          abort .invalidContextNullification
        -- 5.1.2 "Initialize result as a newly-initialized active context, setting both base
        --       IRI and original base URL to the value of original base URL in active
        --       context, and, if propagate is false, previous context in result to the
        --       previous value of result."
        let fresh := ActiveContext.mk
          { baseIRI := active.core.originalBaseURL,
            originalBaseURL := active.core.originalBaseURL }
          (if !propagate then some result else none)
        -- 5.1.3 "Continue with the next context."
        processContextItems n env active fresh rest baseURL remoteContexts overrideProtected
          propagate validateScopedContext
      -- 5.2 "If context is a string,"
      | .str s => do
        -- 5.2.1 "Initialize context to the result of resolving context against base URL.
        --       If base URL is not a valid IRI, then context MUST be a valid IRI, otherwise
        --       a loading document failed error has been detected"
        let ctxUrl ← match baseURL with
          | some b =>
            if env.isIRI b then pure (env.resolve s b)
            else if env.isIRI s then pure s else abort .loadingDocumentFailed
          | none => if env.isIRI s then pure s else abort .loadingDocumentFailed
        -- 5.2.2 "If validate scoped context is false, and remote contexts already includes
        --       context do not process context further and continue to any next context"
        if !validateScopedContext && remoteContexts.contains ctxUrl then
          processContextItems n env active result rest baseURL remoteContexts
            overrideProtected propagate validateScopedContext
        else do
          -- 5.2.3 "If the number of entries in the remote contexts array exceeds a processor
          --       defined limit, a context overflow error ...; otherwise, add context to
          --       remote contexts."
          if remoteContexts.length > env.maxRemoteContexts then abort .contextOverflow
          let remote' := remoteContexts ++ [ctxUrl]
          -- 5.2.4 "If context was previously dereferenced, then the processor MUST NOT do a
          --       further dereference, and context is set to the previously established
          --       internal representation".  (`Env.loadDocument` is a pure function: a second
          --       dereference returns the same document, so 5.2.4 and 5.2.5 coincide.)
          -- 5.2.5 "Otherwise, set context document to the RemoteDocument obtained by
          --       dereferencing context using the LoadDocumentCallback, passing context for
          --       url, and http://www.w3.org/ns/json-ld#context for profile and for
          --       requestProfile."  (profile and requestProfile only shape the request made by
          --       the callback, which is a parameter.)
          -- 5.2.5.1 "If context cannot be dereferenced, or the document from context document
          --         cannot be transformed into the internal representation , a loading remote
          --         context failed error has been detected"
          let doc ← match env.loadDocument ctxUrl with
            | some d => pure d
            | none => abort .loadingRemoteContextFailed
          let document ← match toInternal doc.document with
            | some d => pure d
            | none => abort .loadingRemoteContextFailed
          -- 5.2.5.2 "If the document has no top-level map with an @context entry, an invalid
          --         remote context has been detected"
          -- 5.2.5.3 "Set loaded context to the value of that entry."
          let loaded ← match document with
            | .obj m =>
              match JObj.get? m "@context" with
              | some c => pure c
              | none => abort .invalidRemoteContext
            | _ => abort .invalidRemoteContext
          -- 5.2.6 "Set result to the result of recursively calling this algorithm, passing
          --       result for active context, loaded context for local context, the
          --       documentUrl of context document for base URL, a copy of remote contexts,
          --       and validate scoped context."  (override protected, propagate: defaults)
          let result' ← processContext n env result loaded (some doc.documentUrl) remote'
            false true validateScopedContext
          -- 5.2.7 "Continue with the next context."
          processContextItems n env active result' rest baseURL
            (if env.remoteContextsPerItem then remoteContexts else remote') overrideProtected
            propagate validateScopedContext
      -- 5.4 "Otherwise, context is a context definition."
      | .obj ctx0 => do
        let mut result := result
        let mut ctx := ctx0
        -- 5.5 "If context has an @version entry:"
        match JObj.get? ctx "@version" with
        | some v =>
          -- 5.5.1 "If the associated value is not 1.1, an invalid @version value"
          match v with
          | .num x => if !x.isOnePointOne then abort .invalidVersionValue
          | _ => abort .invalidVersionValue
          -- 5.5.2 "If processing mode is set to json-ld-1.0, a processing mode conflict"
          if env.is10 then abort .processingModeConflict
        | none => pure ()
        -- 5.6 "If context has an @import entry:"
        match JObj.get? ctx "@import" with
        | some imp =>
          -- 5.6.1
          if env.is10 then abort .invalidContextEntry
          -- 5.6.2 "if the value of @import is not a string, an invalid @import value"
          let impStr ← match imp with
            | .str i => pure i
            | _ => abort .invalidImportValue
          -- 5.6.3 "Initialize import to the result of resolving the value of @import against
          --       base URL."
          let importUrl := resolveOpt env impStr baseURL
          -- 5.6.4 "Dereference import using the LoadDocumentCallback, passing import for url,
          --       and http://www.w3.org/ns/json-ld#context for profile and for requestProfile."
          -- 5.6.5 "If import cannot be dereferenced, or cannot be transformed into the internal
          --       representation, a loading remote context failed error"
          let doc ← match env.loadDocument importUrl with
            | some d => pure d
            | none => abort .loadingRemoteContextFailed
          let document ← match toInternal doc.document with
            | some d => pure d
            | none => abort .loadingRemoteContextFailed
          -- 5.6.6 "If the dereferenced document has no top-level map with an @context entry,
          --       or if the value of @context is not a context definition (i.e., it is not
          --       an map), an invalid remote context ...; otherwise, set import context to
          --       the value of that entry."
          let importContext ← match document with
            | .obj m =>
              match JObj.get? m "@context" with
              | some (.obj ic) => pure ic
              | _ => abort .invalidRemoteContext
            | _ => abort .invalidRemoteContext
          -- 5.6.7 "If import context has a @import entry, an invalid context entry error"
          if JObj.has importContext "@import" then abort .invalidContextEntry
          -- 5.6.8 "Set context to the result of merging context into import context"
          ctx := mergeContext importContext ctx
        | none => pure ()
        -- 5.7 "If context has an @base entry and remote contexts is empty"
        if remoteContexts.isEmpty then
          -- 5.7.1 "Initialize value to the value associated with the @base entry."
          match JObj.get? ctx "@base" with
          -- 5.7.2 "If value is null, remove the base IRI of result."
          | some .null => result := result.setBase none
          | some (.str v) =>
            -- 5.7.3 "Otherwise, if value is an IRI, the base IRI of result is set to value."
            if env.isIRI v then result := result.setBase (some v)
            else
              -- 5.7.4 "Otherwise, if value is a relative IRI reference and the base IRI of
              --       result is not null, set the base IRI of result to the result of
              --       resolving value against the current base IRI of result."
              match result.core.baseIRI with
              | some b =>
                if env.isIRIReference v then result := result.setBase (some (env.resolve v b))
                else abort .invalidBaseIRI
              -- 5.7.5 "Otherwise, an invalid base IRI error"
              | none => abort .invalidBaseIRI
          | some _ => abort .invalidBaseIRI
          | none => pure ()
        -- 5.8 "If context has an @vocab entry:"
        -- 5.8.1 "Initialize value to the value associated with the @vocab entry."
        match JObj.get? ctx "@vocab" with
        -- 5.8.2 "If value is null, remove any vocabulary mapping from result."
        | some .null => result := result.setVocab none
        | some (.str v) =>
          -- 5.8.3 "the vocabulary mapping of result is set to the result of IRI expanding
          --       value using true for document relative.  If it is not an IRI, or a blank
          --       node identifier, an invalid vocab mapping error"
          let (r, _, _) ← expandIRI n env result (some v) true true none []
          match r with
          | some e =>
            if env.isIRI e || isBlankNodeId e then result := result.setVocab (some e)
            else abort .invalidVocabMapping
          | none => abort .invalidVocabMapping
        | some _ => abort .invalidVocabMapping
        | none => pure ()
        -- 5.9 "If context has an @language entry:"
        -- 5.9.1 "Initialize value to the value associated with the @language entry."
        match JObj.get? ctx "@language" with
        -- 5.9.2 "If value is null, remove any default language from result."
        | some .null => result := result.setLanguage none
        -- 5.9.3 "Otherwise, if value is a string, the default language of result is set to
        --       value.  If it is not a string, an invalid default language error ...  If
        --       value is not well-formed according to section 2.2.9 of [BCP47], processors
        --       SHOULD issue a warning."  (Warnings are not modelled.)
        | some (.str l) => result := result.setLanguage (some l)
        | some _ => abort .invalidDefaultLanguage
        | none => pure ()
        -- 5.10 "If context has an @direction entry:"
        match JObj.get? ctx "@direction" with
        | some d =>
          -- 5.10.1 "If processing mode is json-ld-1.0, an invalid context entry error"
          if env.is10 then abort .invalidContextEntry
          -- 5.10.2 "Initialize value to the value associated with the @direction entry."
          match d with
          -- 5.10.3 "If value is null, remove any base direction from result."
          | .null => result := result.setDirection none
          -- 5.10.4 "Otherwise, if value is a string, the base direction of result is set to
          --        value.  If it is not null, "ltr", or "rtl", an invalid base direction
          --        error"
          | .str s =>
            if s == "ltr" || s == "rtl" then result := result.setDirection (some s)
            else abort .invalidBaseDirection
          | _ => abort .invalidBaseDirection
        | none => pure ()
        -- 5.11 "If context has an @propagate entry:"
        match JObj.get? ctx "@propagate" with
        | some p =>
          -- 5.11.1 "If processing mode is json-ld-1.0, an invalid context entry error"
          if env.is10 then abort .invalidContextEntry
          -- 5.11.2 "Otherwise, if the value of @propagate is not boolean true or false, an
          --        invalid @propagate value error"
          match p with
          | .bool _ => pure ()
          | _ => abort .invalidPropagateValue
        | none => pure ()
        -- 5.12 "Create a map defined"
        let mut defined : Defined := []
        -- "the value of the @protected entry from context, if any, for protected".
        -- Modelling note: a non-boolean context-level @protected is rejected with
        -- invalid @protected value (the algorithm states no check).
        let prot ← match JObj.get? ctx "@protected" with
          | some (.bool b) => pure b
          | none => pure false
          | some _ => abort .invalidProtectedValue
        -- 5.13 "For each key-value pair in context where key is not @base, @direction,
        --      @import, @language, @propagate, @protected, @version, or @vocab, invoke the
        --      Create Term Definition algorithm"
        for e in ctx do
          if !contextKeywordKeys.contains e.1 then
            let (a, d) ← createTermDefinition n env result ctx e.1 defined baseURL prot
              overrideProtected remoteContexts true
            result := a
            defined := d
        processContextItems n env active result rest baseURL remoteContexts overrideProtected
          propagate validateScopedContext
      -- 5.3 "If context is not a map, an invalid local context error"
      | _ => abort .invalidLocalContext
termination_by structural fuel

/-- API §4.2.2 Create Term Definition.  "The required inputs are an active context, a local
context, a term, and a map defined.  The optional inputs are base URL defaulting to null,
protected which defaults to false, and override protected, defaulting to false, ..., an array
remote contexts, defaulting to a new empty array, ..., and validate scoped context defaulting
to true".  Returns the updated active context and `defined`. -/
def createTermDefinition (fuel : Nat) (env : Env) (active : ActiveContext)
    (localContext : JObj) (term : String) (defined : Defined) (baseURL : Option String)
    (isProt : Bool) (overrideProtected : Bool) (remoteContexts : List String)
    (_validateScopedContext : Bool) : M (ActiveContext × Defined) :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => do
    -- 1. "If defined contains the entry term and the associated value is true ..., return.
    --    Otherwise, if the value is false, a cyclic IRI mapping error"
    match definedGet defined term with
    | some true => return (active, defined)
    | some false => abort .cyclicIRIMapping
    | none => pure ()
    -- 2. "If term is the empty string (""), an invalid term definition error ...
    --    Otherwise, set the value associated with defined's term entry to false."
    if term == "" then abort .invalidTermDefinition
    let mut defined := definedSet defined term false
    -- 3. "Initialize value to a copy of the value associated with the entry term in local
    --    context."
    let value0 := (JObj.get? localContext term).getD .null
    -- 4. "If term is @type, and processing mode is json-ld-1.0, a keyword redefinition
    --    error ...  At this point, value MUST be a map with only either or both of the
    --    following entries: An entry for @container with value @set.  An entry for
    --    @protected.  Any other value means that a keyword redefinition error"
    if term == "@type" then
      if env.is10 then abort .keywordRedefinition
      match value0 with
      | .obj m =>
        if m.isEmpty || !JObj.keysWithin m ["@container", "@protected"] then
          abort .keywordRedefinition
        match JObj.get? m "@container" with
        | some (.str c) => if c != "@set" then abort .keywordRedefinition
        | some _ => abort .keywordRedefinition
        | none => pure ()
      | _ => abort .keywordRedefinition
    -- 5. "Otherwise, since keywords cannot be overridden, term MUST NOT be a keyword and a
    --    keyword redefinition error ...  If term has the form of a keyword ..., return"
    else
      if isKeyword term then abort .keywordRedefinition
      if hasKeywordForm term then return (active, defined)
    -- 6. "Initialize previous definition to any existing term definition for term in active
    --    context, removing that term definition from active context."
    let previousDefinition := active.termDef? term
    let mut active := active.removeTerm term
    let (value, simpleTerm) ← match value0 with
      -- 7. "If value is null, convert it to a map consisting of a single entry whose key is
      --    @id and whose value is null."
      | .null => pure ([("@id", JValue.null)], false)
      -- 8. "Otherwise, if value is a string, convert it to a map consisting of a single entry
      --    whose key is @id and whose value is value.  Set simple term to true."
      | .str s => pure ([("@id", JValue.str s)], true)
      -- 9. "Otherwise, value MUST be a map, if not, an invalid term definition error has
      --    been detected and processing is aborted.  Set simple term to false."
      | .obj m => pure (m, false)
      | _ => abort .invalidTermDefinition
    -- 10. "Create a new term definition, definition, initializing prefix flag to false,
    --     protected to protected, and reverse property to false."
    let mut definition : TermDef := { isProtected := isProt }
    -- 11. "If value has an @protected entry, set the protected flag ...  If the value of
    --     @protected is not a boolean, an invalid @protected value error ...  If processing
    --     mode is json-ld-1.0, an invalid term definition"
    match JObj.get? value "@protected" with
    | some (.bool b) =>
      if env.is10 then abort .invalidTermDefinition
      definition := { definition with isProtected := b }
    | some _ => abort .invalidProtectedValue
    | none => pure ()
    -- 12. "If value contains the entry @type:"
    match JObj.get? value "@type" with
    | some t =>
      -- 12.1 "which MUST be a string. Otherwise, an invalid type mapping error"
      let ty ← match t with
        | .str s => pure s
        | _ => abort .invalidTypeMapping
      -- 12.2 "Set type to the result of IRI expanding type, using local context, and defined."
      let (r, a, d) ← expandIRI n env active (some ty) false true (some localContext) defined
      active := a
      defined := d
      match r with
      | some e =>
        -- 12.3 "If the expanded type is @json or @none, and processing mode is json-ld-1.0"
        if (e == "@json" || e == "@none") && env.is10 then abort .invalidTypeMapping
        -- 12.4 "Otherwise, if the expanded type is neither @id, nor @json, nor @none, nor
        --      @vocab, nor an IRI, an invalid type mapping error"
        if !(e == "@id" || e == "@json" || e == "@none" || e == "@vocab" || env.isIRI e) then
          abort .invalidTypeMapping
        -- 12.5 "Set the type mapping for definition to type."
        definition := { definition with typeMapping := some e }
      | none => abort .invalidTypeMapping
    | none => pure ()
    -- 13. "If value contains the entry @reverse:"
    match JObj.get? value "@reverse" with
    | some rv =>
      -- 13.1 "If value contains @id or @nest, entries, an invalid reverse property error"
      if JObj.has value "@id" || JObj.has value "@nest" then abort .invalidReverseProperty
      -- 13.2 "If the value associated with the @reverse entry is not a string, an invalid
      --      IRI mapping error"
      let rs ← match rv with
        | .str s => pure s
        | _ => abort .invalidIRIMapping
      -- 13.3 "If ... a string having the form of a keyword ..., return"
      if hasKeywordForm rs then return (active, defined)
      -- 13.4 "set the IRI mapping of definition to the result of IRI expanding the value
      --      ...  If the result does not have the form of an IRI or a blank node
      --      identifier, an invalid IRI mapping error"
      let (r, a, d) ← expandIRI n env active (some rs) false true (some localContext) defined
      active := a
      defined := d
      match r with
      | some e =>
        if env.isIRI e || isBlankNodeId e then definition := { definition with iri := some e }
        else abort .invalidIRIMapping
      | none => abort .invalidIRIMapping
      -- 13.5 "If value contains an @container entry, set the container mapping of
      --      definition to an array containing its value; if its value is neither @set, nor
      --      @index, nor null, an invalid reverse property error"
      --      Modelling note: a null value leaves the container mapping absent.
      match JObj.get? value "@container" with
      | some .null => pure ()
      | some (.str c) =>
        if c == "@set" || c == "@index" then definition := { definition with container := some [c] }
        else abort .invalidReverseProperty
      | some _ => abort .invalidReverseProperty
      | none => pure ()
      -- 13.6 "Set the reverse property flag of definition to true."
      definition := { definition with reverse := true }
      -- 13.7 "Set the term definition of term in active context to definition and the value
      --      associated with defined's entry term to true and return."
      return (active.setTerm term definition, definedSet defined term true)
    | none => pure ()
    -- 14. "If value contains the entry @id and its value does not equal term:"
    let idCase : Bool := match JObj.get? value "@id" with
      | some (.str s) => s != term
      | some _ => true
      | none => false
    if idCase then
      match JObj.get? value "@id" with
      -- 14.1 "If the @id entry of value is null, the term is not used for IRI expansion"
      | some .null => pure ()
      -- 14.2 "Otherwise:" (a string; other values are 14.2.1 below)
      | some (.str ids) =>
        -- 14.2.2 "If the value ... is not a keyword, but has the form of a keyword ...,
        --        return"
        if !isKeyword ids && hasKeywordForm ids then return (active, defined)
        -- 14.2.3 "set the IRI mapping of definition to the result of IRI expanding the value
        --        ...  If the resulting IRI mapping is neither a keyword, nor an IRI, nor a
        --        blank node identifier, an invalid IRI mapping error ...; if it equals
        --        @context, an invalid keyword alias error"
        let (r, a, d) ← expandIRI n env active (some ids) false true (some localContext) defined
        active := a
        defined := d
        match r with
        | some e =>
          if !(isKeyword e || env.isIRI e || isBlankNodeId e) then abort .invalidIRIMapping
          if e == "@context" then abort .invalidKeywordAlias
          definition := { definition with iri := some e }
        | none => abort .invalidIRIMapping
        -- 14.2.4 "If the term contains a colon (:) anywhere but as the first or last
        --        character of term, or if it contains a slash (/) anywhere:"
        if hasInnerColon term || strHasChar term '/' then
          -- 14.2.4.1 "Set the value associated with defined's term entry to true."
          defined := definedSet defined term true
          -- 14.2.4.2 "If the result of IRI expanding term using local context, and defined,
          --          is not the same as the IRI mapping of definition, an invalid IRI
          --          mapping error"
          let (r2, a2, d2) ← expandIRI n env active (some term) false true (some localContext)
            defined
          active := a2
          defined := d2
          if r2 != definition.iri then abort .invalidIRIMapping
        -- 14.2.5 "If term contains neither a colon (:) nor a slash (/), simple term is true,
        --        and if the IRI mapping of definition is either an IRI ending with a
        --        gen-delim character, or a blank node identifier, set the prefix flag"
        if !strHasChar term ':' && !strHasChar term '/' && simpleTerm then
          match definition.iri with
          | some e =>
            if (env.isIRI e && endsWithGenDelim e) || isBlankNodeId e then
              definition := { definition with prefixFlag := true }
          | none => pure ()
      -- 14.2.1 "If the value associated with the @id entry is not a string, an invalid IRI
      --        mapping error"
      | _ => abort .invalidIRIMapping
    -- 15. "Otherwise if the term contains a colon (:) anywhere after the first character:"
    else if hasColonAfterFirst term then
      match splitPrefix? term with
      | some (pfx, sfx) =>
        -- 15.1 "If term is a compact IRI with a prefix that is an entry in local context a
        --      dependency has been found. Use this algorithm recursively passing active
        --      context, local context, the prefix as term, and defined."
        if JObj.has localContext pfx then
          let (a, d) ← createTermDefinition n env active localContext pfx defined none false
            false [] true
          active := a
          defined := d
        -- 15.2 "If term's prefix has a term definition in active context, set the IRI
        --      mapping of definition to the result of concatenating the value associated
        --      with the prefix's IRI mapping and the term's suffix."
        -- 15.3 "Otherwise, term is an IRI or blank node identifier. Set the IRI mapping of
        --      definition to term."
        --      Modelling note: a prefix definition with a null IRI mapping falls to 15.3.
        match active.termDef? pfx with
        | some pd =>
          match pd.iri with
          | some pi => definition := { definition with iri := some (pi ++ sfx) }
          | none => definition := { definition with iri := some term }
        | none => definition := { definition with iri := some term }
      | none => definition := { definition with iri := some term }
    -- 16. "Otherwise if the term contains a slash (/):"
    else if strHasChar term '/' then
      -- 16.1 "Term is a relative IRI reference."  (A statement; no action.)
      -- 16.2 "Set the IRI mapping of definition to the result of IRI expanding term.  If the
      --      resulting IRI mapping is not an IRI, an invalid IRI mapping error"
      let (r, _, _) ← expandIRI n env active (some term) false true none []
      match r with
      | some e =>
        if env.isIRI e then definition := { definition with iri := some e }
        else abort .invalidIRIMapping
      | none => abort .invalidIRIMapping
    -- 17. "Otherwise, if term is @type, set the IRI mapping of definition to @type."
    else if term == "@type" then
      definition := { definition with iri := some "@type" }
    -- 18. "Otherwise, if active context has a vocabulary mapping, the IRI mapping of
    --     definition is set to the result of concatenating the value associated with the
    --     vocabulary mapping and term.  If it does not have a vocabulary mapping, an invalid
    --     IRI mapping error"
    else
      match active.core.vocab with
      | some v => definition := { definition with iri := some (v ++ term) }
      | none => abort .invalidIRIMapping
    -- 19. "If value contains the entry @container:"
    match JObj.get? value "@container" with
    | some cv =>
      -- 19.1 validity (see `validContainer`); "invalid container mapping"
      let container ← match validContainer cv with
        | some c => pure c
        | none => abort .invalidContainerMapping
      -- 19.2 "If the container value is @graph, @id, or @type, or is otherwise not a string,
      --      generate an invalid container mapping error and abort processing if processing
      --      mode is json-ld-1.0."
      if env.is10 then
        match cv with
        | .str c =>
          if c == "@graph" || c == "@id" || c == "@type" then abort .invalidContainerMapping
        | _ => abort .invalidContainerMapping
      -- 19.3 "Set the container mapping of definition to container coercing to an array"
      definition := { definition with container := some container }
      -- 19.4 "If the container mapping of definition includes @type:"
      if container.contains "@type" then
        -- 19.4.1 "If type mapping in definition is undefined, set it to @id."
        if definition.typeMapping.isNone then
          definition := { definition with typeMapping := some "@id" }
        -- 19.4.2 "If type mapping in definition is neither @id nor @vocab, an invalid type
        --        mapping error"
        match definition.typeMapping with
        | some tm => if !(tm == "@id" || tm == "@vocab") then abort .invalidTypeMapping
        | none => pure ()
    | none => pure ()
    -- 20. "If value contains the entry @index:"
    match JObj.get? value "@index" with
    | some iv =>
      -- 20.1 "If processing mode is json-ld-1.0 or container mapping does not include
      --      @index, an invalid term definition"
      if env.is10 || !definition.containerHas "@index" then abort .invalidTermDefinition
      -- 20.2 "If the result of IRI expanding that value is not an IRI, an invalid term
      --      definition"
      let idx ← match iv with
        | .str s => pure s
        | _ => abort .invalidTermDefinition
      let (r, _, _) ← expandIRI n env active (some idx) false true none []
      match r with
      | some e => if !env.isIRI e then abort .invalidTermDefinition
      | none => abort .invalidTermDefinition
      -- 20.3 "Set the index mapping of definition to index"
      definition := { definition with index := some idx }
    | none => pure ()
    -- 21. "If value contains the entry @context:"
    match JObj.get? value "@context" with
    | some c =>
      -- 21.1 "If processing mode is json-ld-1.0, an invalid term definition"
      if env.is10 then abort .invalidTermDefinition
      -- 21.2 "Initialize context to the value associated with the @context entry, which is
      --      treated as a local context."  (`c`)
      -- 21.3 "Invoke the Context Processing algorithm using the active context, context as
      --      local context, base URL, true for override protected, a copy of remote
      --      contexts, and false for validate scoped context.  If any error is detected, an
      --      invalid scoped context error"  (the result is discarded)
      match processContext n env active c baseURL remoteContexts true true false with
      | .error .outOfFuel => .error .outOfFuel
      | .error _ => abort .invalidScopedContext
      | .ok _ => pure ()
      -- 21.4 "Set the local context of definition to context, and base URL to base URL."
      definition := { definition with context := some c, baseUrl := baseURL }
    | none => pure ()
    -- 22. "If value contains the entry @language and does not contain the entry @type:"
    if JObj.has value "@language" && !JObj.has value "@type" then
      -- 22.1 "Initialize language to the value associated with the @language entry, which
      --      MUST be either null or a string.  If language is not well-formed according to
      --      section 2.2.9 of [BCP47], processors SHOULD issue a warning.  Otherwise, an
      --      invalid language mapping error"  (Warnings are not modelled.)
      -- 22.2 "Set the language mapping of definition to language."
      match JObj.get? value "@language" with
      | some .null => definition := { definition with language := some none }
      | some (.str l) => definition := { definition with language := some (some l) }
      | _ => abort .invalidLanguageMapping
    -- 23. "If value contains the entry @direction and does not contain the entry @type:"
    if JObj.has value "@direction" && !JObj.has value "@type" then
      -- 23.1 "Initialize direction to the value associated with the @direction entry, which
      --      MUST be either null, "ltr", or "rtl".  Otherwise, an invalid base direction
      --      error"
      -- 23.2 "Set the direction mapping of definition to direction."
      match JObj.get? value "@direction" with
      | some .null => definition := { definition with direction := some none }
      | some (.str d) =>
        if d == "ltr" || d == "rtl" then definition := { definition with direction := some (some d) }
        else abort .invalidBaseDirection
      | _ => abort .invalidBaseDirection
    -- 24. "If value contains the entry @nest:"
    match JObj.get? value "@nest" with
    | some nv =>
      -- 24.1 "If processing mode is json-ld-1.0, an invalid term definition"
      if env.is10 then abort .invalidTermDefinition
      -- 24.2 "which MUST be a string and MUST NOT be a keyword other than @nest"
      match nv with
      | .str s =>
        if isKeyword s && s != "@nest" then abort .invalidNestValue
        definition := { definition with nest := some s }
      | _ => abort .invalidNestValue
    | none => pure ()
    -- 25. "If value contains the entry @prefix:"
    match JObj.get? value "@prefix" with
    | some pv =>
      -- 25.1
      if env.is10 || strHasChar term ':' || strHasChar term '/' then abort .invalidTermDefinition
      -- 25.2 "which MUST be a boolean. Otherwise, an invalid @prefix value error"
      match pv with
      | .bool b => definition := { definition with prefixFlag := b }
      | _ => abort .invalidPrefixValue
      -- 25.3 "If the prefix flag of definition is set to true, and its IRI mapping is a
      --      keyword, an invalid term definition"
      if definition.prefixFlag then
        match definition.iri with
        | some e => if isKeyword e then abort .invalidTermDefinition
        | none => pure ()
    | none => pure ()
    -- 26. "If value contains any entry other than @id, @reverse, @container, @context,
    --     @direction, @index, @language, @nest, @prefix, @protected, or @type, an invalid
    --     term definition error"
    if !JObj.keysWithin value termDefinitionKeys then abort .invalidTermDefinition
    -- 27. "If override protected is false and previous definition exists and is protected;"
    if !overrideProtected then
      match previousDefinition with
      | some prev =>
        if prev.isProtected then
          -- 27.1 "If definition is not the same as previous definition (other than the value
          --      of protected), a protected term redefinition error"
          if !definition.sameExceptProtected prev then abort .protectedTermRedefinition
          -- 27.2 "Set definition to previous definition to retain the value of protected."
          definition := prev
      | none => pure ()
    -- 28. "Set the term definition of term in active context to definition and set the value
    --     associated with defined's entry term to true."
    return (active.setTerm term definition, definedSet defined term true)
termination_by structural fuel

/-- API §5.2.2 IRI Expansion.  "The required inputs are an active context and a value to be
expanded.  The optional inputs are two flags, document relative and vocab, ..., and a local
context and a map defined".  `none` stands for null.  Returns the expanded value and the
(possibly extended, step 3/6.3) active context and `defined`. -/
def expandIRI (fuel : Nat) (env : Env) (active : ActiveContext) (value : Option String)
    (documentRelative vocab : Bool) (localContext : Option JObj) (defined : Defined) :
    M (Option String × ActiveContext × Defined) :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => do
    match value with
    -- 1. "If value is a keyword or null, return value as is."
    | none => return (none, active, defined)
    | some v =>
      if isKeyword v then return (some v, active, defined)
      -- 2. "If value has the form of a keyword ..., a processor SHOULD generate a warning and
      --    return null."
      if hasKeywordForm v then return (none, active, defined)
      let mut active := active
      let mut defined := defined
      -- 3. "If local context is not null, it contains an entry with a key that equals value,
      --    and the value of the entry for value in defined is not true, invoke the Create
      --    Term Definition algorithm, passing active context, local context, value as term,
      --    and defined."
      match localContext with
      | some lc =>
        if JObj.has lc v && definedGet defined v != some true then
          let (a, d) ← createTermDefinition n env active lc v defined none false false [] true
          active := a
          defined := d
      | none => pure ()
      -- 4. "If active context has a term definition for value, and the associated IRI
      --    mapping is a keyword, return that keyword."
      match active.termDef? v with
      | some td =>
        match td.iri with
        | some i => if isKeyword i then return (some i, active, defined)
        | none => pure ()
      | none => pure ()
      -- 5. "If vocab is true and the active context has a term definition for value, return
      --    the associated IRI mapping."
      if vocab then
        match active.termDef? v with
        | some td => return (td.iri, active, defined)
        | none => pure ()
      -- 6. "If value contains a colon (:) anywhere after the first character, it is either
      --    an IRI, a compact IRI, or a blank node identifier:"
      if hasColonAfterFirst v then
        -- 6.1 "Split value into a prefix and suffix at the first occurrence of a colon (:)."
        match splitPrefix? v with
        | some (pfx, sfx) =>
          -- 6.2 "If prefix is underscore (_) or suffix begins with double-forward-slash (//),
          --     return value as it is already an IRI or a blank node identifier."
          if pfx == "_" || strStartsWith sfx "//" then return (some v, active, defined)
          -- 6.3 "If local context is not null, it contains a prefix entry, and the value of
          --     the prefix entry in defined is not true, invoke the Create Term Definition
          --     algorithm"
          match localContext with
          | some lc =>
            if JObj.has lc pfx && definedGet defined pfx != some true then
              let (a, d) ← createTermDefinition n env active lc pfx defined none false false [] true
              active := a
              defined := d
          | none => pure ()
          -- 6.4 "If active context contains a term definition for prefix having a non-null
          --     IRI mapping and the prefix flag of the term definition is true, return the
          --     result of concatenating the IRI mapping associated with prefix and suffix."
          match active.termDef? pfx with
          | some td =>
            match td.iri with
            | some i => if td.prefixFlag then return (some (i ++ sfx), active, defined)
            | none => pure ()
          | none => pure ()
          -- 6.5 "If value has the form of an IRI, return value."
          if env.isIRI v then return (some v, active, defined)
        | none => pure ()
      -- 7. "If vocab is true, and active context has a vocabulary mapping, return the result
      --    of concatenating the vocabulary mapping with value."
      if vocab then
        match active.core.vocab with
        | some vm => return (some (vm ++ v), active, defined)
        | none => pure ()
      -- 8. "Otherwise, if document relative is true set value to the result of resolving
      --    value against the base IRI from active context."
      --    Modelling note: with a null base IRI the value is left unchanged.
      if documentRelative then
        match active.core.baseIRI with
        | some b => return (some (env.resolve v b), active, defined)
        | none => pure ()
      -- 9. "Return value as is."
      return (some v, active, defined)
termination_by structural fuel

end

/-! ## Entry points with the documents' default arguments -/

/-- API §4.1.2 with the optional inputs at their defaults ("remote contexts, defaulting to a
new empty array", "override protected, defaulting to false", "propagate, defaulting to true",
"validate scoped context defaulting to true"). -/
def processContextDefault (fuel : Nat) (env : Env) (active : ActiveContext) (localContext : JValue)
    (baseURL : Option String) : M ActiveContext :=
  processContext fuel env active localContext baseURL [] false true true

/-- API §1.4.1 "IRI expanding" outside context processing (no local context, no `defined`):
"Unless specified, the document relative flag defaults to false, and the vocab flag defaults
to true." -/
def iriExpand (fuel : Nat) (env : Env) (active : ActiveContext) (value : String)
    (documentRelative : Bool := false) (vocab : Bool := true) : M (Option String) := do
  let (r, _, _) ← expandIRI fuel env active (some value) documentRelative vocab none []
  return r

end Owl2Verify.SemWeb.Full.JsonLdExpand
