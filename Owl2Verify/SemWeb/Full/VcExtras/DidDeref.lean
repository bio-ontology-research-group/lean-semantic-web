import Owl2Verify.SemWeb.Full.VcExtras.DidResolution
/-!
  Owl2Verify.SemWeb.Full.VcExtras.DidDeref

  DID Resolution, section 5: DID URL dereferencing (5.1.1-5.1.5), service selection (5.2), the
  default service handler (5.3), path matching (5.4), return DID document (5.5), and the
  dereferencing errors (5.6).  The document marks the whole section as a feature at risk.

  What a handling strategy is, which DID document properties, DID methods, query parameters and
  metadata properties define strategies, the handlers themselves, the "random" choice of a
  starting service endpoint, strategy-independent parameters, and dereferencing a resource URL
  "according to its scheme" are parameters (fields of `DerefEnv`).  The URL path operations of
  5.3 (taking the path part of a service endpoint, replacing it, and removing dot segments as in
  RFC 3986 section 5.2.4) are implemented here on character lists.
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.DidRes

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## 5.6 Dereferencing errors -/

/-- 5.6: the dereferencing errors, plus INVALID_DID_URL used by 5.1.1 step 1. -/
inductive DerefError where
  | FAILED | HANDLER_NOT_FOUND | MULTIPLE_DOCUMENT_PROPERTIES | MULTIPLE_MATCHING_PATH_HANDLERS
  | MULTIPLE_METADATA_PROPERTIES | MULTIPLE_QUERY_PARAMETERS | MULTIPLE_SERVICE_PARAMETERS
  | MULTIPLE_MATCHING_SERVICES | NO_SERVICE_ENDPOINTS_SUCCEED | PATH_NORMALIZATION_ERROR
  | PATH_HANDLER_HANDLER_NOT_DEFINED | RESOLUTION_ERROR | SERVICE_NOT_FOUND
  | SERVICE_PATH_MISMATCH | INVALID_DID_URL
  deriving DecidableEq, Repr

/-- The step each error is raised in, as 5.6 states it in parentheses. -/
def DerefError.step : DerefError → String
  | .FAILED => "Use the Handler Result"
  | .HANDLER_NOT_FOUND => "Invoke the Handler"
  | .MULTIPLE_DOCUMENT_PROPERTIES => "Document Properties Step"
  | .MULTIPLE_MATCHING_PATH_HANDLERS => "PathHandlers Step"
  | .MULTIPLE_METADATA_PROPERTIES => "Metadata Step"
  | .MULTIPLE_QUERY_PARAMETERS => "Query Parameters Step"
  | .MULTIPLE_SERVICE_PARAMETERS => "Services Step"
  | .MULTIPLE_MATCHING_SERVICES => "Services Step, Service Selection Algorithm"
  | .NO_SERVICE_ENDPOINTS_SUCCEED => "Default Service Handler"
  | .PATH_NORMALIZATION_ERROR => "Default Service Handling Algorithm"
  | .PATH_HANDLER_HANDLER_NOT_DEFINED => "PathHandlers Step"
  | .RESOLUTION_ERROR => "Resolve the DID"
  | .SERVICE_NOT_FOUND => "Services Step, Service Selection Algorithm"
  | .SERVICE_PATH_MISMATCH => "Default Service Handler"
  | .INVALID_DID_URL => "Prepare for Resolution"

/-- 5.6: "An error raised in 5.1.3 Determine Handling Strategy does not end dereferencing ...
Any other error ends dereferencing." -/
def DerefError.raisedIn513 : DerefError → Bool
  | .MULTIPLE_DOCUMENT_PROPERTIES | .MULTIPLE_MATCHING_PATH_HANDLERS
  | .MULTIPLE_METADATA_PROPERTIES | .MULTIPLE_QUERY_PARAMETERS | .MULTIPLE_SERVICE_PARAMETERS
  | .MULTIPLE_MATCHING_SERVICES | .PATH_HANDLER_HANDLER_NOT_DEFINED | .SERVICE_NOT_FOUND => true
  | _ => false

/-- The error name ("DEREFERENCING_ERROR_..."; INVALID_DID_URL keeps its section-8 name). -/
def DerefError.name : DerefError → String
  | .INVALID_DID_URL => "INVALID_DID_URL"
  | e => "DEREFERENCING_ERROR_" ++ (match e with
    | .FAILED => "FAILED" | .HANDLER_NOT_FOUND => "HANDLER_NOT_FOUND"
    | .MULTIPLE_DOCUMENT_PROPERTIES => "MULTIPLE_DOCUMENT_PROPERTIES"
    | .MULTIPLE_MATCHING_PATH_HANDLERS => "MULTIPLE_MATCHING_PATH_HANDLERS"
    | .MULTIPLE_METADATA_PROPERTIES => "MULTIPLE_METADATA_PROPERTIES"
    | .MULTIPLE_QUERY_PARAMETERS => "MULTIPLE_QUERY_PARAMETERS"
    | .MULTIPLE_SERVICE_PARAMETERS => "MULTIPLE_SERVICE_PARAMETERS"
    | .MULTIPLE_MATCHING_SERVICES => "MULTIPLE_MATCHING_SERVICES"
    | .NO_SERVICE_ENDPOINTS_SUCCEED => "NO_SERVICE_ENDPOINTS_SUCCEED"
    | .PATH_NORMALIZATION_ERROR => "PATH_NORMALIZATION_ERROR"
    | .PATH_HANDLER_HANDLER_NOT_DEFINED => "PATH_HANDLER_HANDLER_NOT_DEFINED"
    | .RESOLUTION_ERROR => "RESOLUTION_ERROR" | .SERVICE_NOT_FOUND => "SERVICE_NOT_FOUND"
    | .SERVICE_PATH_MISMATCH => "SERVICE_PATH_MISMATCH" | .INVALID_DID_URL => "INVALID_DID_URL")

/-! ## Handling strategies and the environment -/

/-- A handling strategy: return the DID document (5.5), the default service handler (5.3), or
one defined elsewhere (by a service type, a DID document property, a DID method, a query
parameter or a metadata property), named by a string. -/
inductive Strategy where
  | returnDocument
  | defaultService
  | named (n : String)
  deriving DecidableEq, Repr

/-- 5.1.4: "The handler is provided with the input DID URL (including its path, query, and
fragment components), the DID resolution result, and, where applicable, the object from which
the handling strategy was determined." -/
structure HandlerInput where
  didUrl : DidUrl
  resolution : ResolutionResult
  object : Option Json

/-- The parameters of dereferencing. -/
structure DerefEnv where
  /-- 5.1.1 step 1: the `did-url` rule of DID Core. -/
  isDidUrl : String → Bool
  /-- 5 / 5.1.1 step 2: "the resolvers that the DID URL User has set for that method". -/
  resolverFor : String → Option Resolver
  /-- 5.1.1 step 4: resolution options "promoted from DID URL query parameters or determined by
  the business rules of the context". -/
  prepareOptions : DidUrl → Json
  /-- 5.1.2 step 3: how many times to "adjust the resolution parameters and try again". -/
  retries : Nat
  /-- 5.1.2 step 3: the adjusted options, if the application tries again. -/
  adjust : Json → ResolutionResult → Option Json
  /-- A type (of a service, or a secondary type of a PathHandler object) that "defines a
  handling strategy". -/
  typeStrategy : String → Option Strategy
  /-- 5.1.3 step 2: the strategy a DID document property defines for the objects it contains
  (the document fixes `service` ↦ Default Service Handler, see `propertyStrategy`). -/
  otherPropertyStrategy : String → Option Strategy
  /-- 5.1.3 step 3: the strategies of the DID document properties "known to define a handler
  strategy" that apply to the DID URL. -/
  documentPropertyStrategies : Json → DidUrl → List Strategy
  /-- 5.1.3 step 4: the method-specific strategy that applies, if any. -/
  methodStrategy : String → DidUrl → Option Strategy
  /-- 5.1.3 step 5: the strategy a query parameter requires, if any. -/
  queryParamStrategy : String → Option Strategy
  /-- 5.1.3 step 6: the strategies of applicable metadata properties. -/
  metadataStrategies : Json → Json → DidUrl → List Strategy
  /-- 5.1.4: does the application have a handler for the strategy? -/
  hasHandler : Strategy → Bool
  /-- 5.1.4: the handlers for named strategies. -/
  namedHandler : String → HandlerInput → Except DerefError Json
  /-- 5.3 step 1: the order in which the endpoints are tried ("randomly pick one ... as a
  starting point"); must be a permutation (`DerefEnv.WF`). -/
  endpointOrder : List String → List String
  /-- 5.3 step 5: apply the supported strategy-independent parameters to a resource URL. -/
  applyStrategyIndependent : DidUrl → String → String
  /-- 5.3 step 6: "Dereference the resulting resource URL according to its scheme". -/
  fetch : String → Option Json

/-- 5.1.3 step 2: "For an object in the service property, that is the Default Service Handler
strategy"; other properties as configured. -/
def propertyStrategy (env : DerefEnv) (prop : String) : Option Strategy :=
  if prop = "service" then some .defaultService else env.otherPropertyStrategy prop

/-- The properties the document assumes of the environment. -/
structure DerefEnv.WF (env : DerefEnv) : Prop where
  endpointOrder_perm : ∀ l, (env.endpointOrder l).Perm l

/-! ## URL helpers for 5.3 -/

/-- Split an absolute URL `scheme://authority/path?query#fragment` into the part before the
path, the path, and the rest (query and fragment). -/
def urlParts (u : String) : List Char × List Char × List Char :=
  let l := u.toList
  let r := breakAt (· = ':') l
  match r.2 with
  | ':' :: '/' :: '/' :: rest =>
      let a := breakAt (fun c => c = '/' || c = '?' || c = '#') rest
      let p := breakAt (fun c => c = '?' || c = '#') a.2
      (r.1 ++ ':' :: '/' :: '/' :: a.1, p.1, p.2)
  | ':' :: rest =>
      let p := breakAt (fun c => c = '?' || c = '#') rest
      (r.1 ++ [':'], p.1, p.2)
  | _ => ([], l, [])

/-- The path part of a URL. -/
def urlPath (u : String) : String := String.ofList (urlParts u).2.1

/-- Replace the path part of a URL, "leaving all other parts ... unchanged". -/
def urlWithPath (u : String) (p : String) : String :=
  let x := urlParts u
  String.ofList (x.1 ++ p.toList ++ x.2.2)

/-- Remove the last segment and its preceding "/" (if any) from the output buffer
(RFC 3986 5.2.4 step 2C). -/
def dropLastSegment (out : List Char) : List Char :=
  let r := out.reverse
  let afterSeg := r.dropWhile (· ≠ '/')
  (afterSeg.drop 1).reverse

/-- Move the first path segment of the input to the output (step 2E). -/
def firstSegment : List Char → List Char × List Char
  | '/' :: rest => let b := breakAt (· = '/') rest; ('/' :: b.1, b.2)
  | l => breakAt (· = '/') l

/-- RFC 3986 section 5.2.4 remove_dot_segments, with fuel (each step shortens the input, so the
length of the input plus one is enough). -/
def removeDotSegmentsAux : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, inp, out =>
      match inp with
      | '.' :: '.' :: '/' :: rest => removeDotSegmentsAux n rest out
      | '.' :: '/' :: rest => removeDotSegmentsAux n rest out
      | '/' :: '.' :: '/' :: rest => removeDotSegmentsAux n ('/' :: rest) out
      | ['/', '.'] => removeDotSegmentsAux n ['/'] out
      | '/' :: '.' :: '.' :: '/' :: rest => removeDotSegmentsAux n ('/' :: rest) (dropLastSegment out)
      | ['/', '.', '.'] => removeDotSegmentsAux n ['/'] (dropLastSegment out)
      | ['.'] => removeDotSegmentsAux n [] out
      | ['.', '.'] => removeDotSegmentsAux n [] out
      | _ => let s := firstSegment inp; removeDotSegmentsAux n s.2 (out ++ s.1)

/-- remove_dot_segments on a path string. -/
def removeDotSegments (p : String) : String :=
  String.ofList (removeDotSegmentsAux (p.length + 1) p.toList [])

/-! ## 5.2 Service selection -/

/-- The fragment of an `id` (after the first `#`): "The id property can be an absolute DID URL
or a relative reference containing only a fragment". -/
def fragmentOf (id : String) : Option String :=
  match breakAt (· = '#') id.toList with
  | (_, '#' :: f) => some (String.ofList f)
  | _ => none

/-- The objects of a DID document property (an object or an array of objects). -/
def propObjects (v : Json) : List Json :=
  match v with
  | .arr xs => xs.filter Json.isObj
  | o@(.obj _) => [o]
  | _ => []

/-- The services of a DID document. -/
def services (doc : Json) : List Json := ((doc.get? "service").map propObjects).getD []

/-- 5.2 Service Selection Algorithm, steps 1-5. -/
def selectService (doc : Json) (value : String) : Except DerefError Json :=
  -- 1
  match (services doc).filter (fun s => (s.getStr? "id").bind fragmentOf == some value) with
  | [] => .error .SERVICE_NOT_FOUND          -- 2
  | [s] => .ok s                             -- 4
  | _ => .error .MULTIPLE_MATCHING_SERVICES  -- 3

/-! ## 5.4 PathHandler path matching -/

/-- All objects of a DID document whose type includes PathHandler, with the property holding
them. -/
def pathHandlers (doc : Json) : List (String × Json) :=
  match doc with
  | .obj kvs => kvs.flatMap fun kv =>
      ((propObjects kv.2).filter (fun o => o.types.contains "PathHandler")).map (kv.1, ·)
  | _ => []

/-- 5.4 step 1 candidates: objects whose `path` "has ... complete match from the beginning of
the path part of the DID URL. The entire value of the path property must be present", with the
length of the match. -/
def pathCandidates (doc : Json) (path : String) : List (Nat × String × Json) :=
  (pathHandlers doc).filterMap fun (prop, o) =>
    match o.getStr? "path" with
    | some p => if startsWithS path p then some (p.length, prop, o) else none
    | none => none

/-- 5.4 PathHandler Path Matching Algorithm: none, one selected object (with its property), or
MULTIPLE_MATCHING_PATH_HANDLERS when "two or more objects have the same length match" at the
longest length. -/
def matchPath (doc : Json) (path : String) : Except DerefError (Option (String × Json)) :=
  let cs := pathCandidates doc path
  let best := cs.foldl (fun m c => max m c.1) 0
  match cs.filter (fun c => c.1 == best) with
  | [] => .ok none
  | [(_, prop, o)] => .ok (some (prop, o))
  | _ => .error .MULTIPLE_MATCHING_PATH_HANDLERS

/-! ## 5.1.3 Determine handling strategy -/

/-- The outcome of 5.1.3: the strategy, the object it was determined from (if any), and the
errors raised on the way (which do not end dereferencing). -/
structure StrategyChoice where
  strategy : Strategy
  object : Option Json
  errors : List DerefError

/-- Step 7, Default DID Document Step, reached after an error. -/
def toDefault (errs : List DerefError) : StrategyChoice := ⟨.returnDocument, none, errs⟩

/-- The first strategy defined by one of the types of an object other than PathHandler. -/
def secondaryTypeStrategy (env : DerefEnv) (o : Json) : Option Strategy :=
  ((o.types.filter (· ≠ "PathHandler")).filterMap env.typeStrategy).head?

/-- Steps 6 and 7. -/
def metadataStep (env : DerefEnv) (u : DidUrl) (res : ResolutionResult) : StrategyChoice :=
  match env.metadataStrategies res.didResolutionMetadata res.didDocumentMetadata u with
  | [s] => ⟨s, none, []⟩
  | [] => toDefault []
  | _ => toDefault [.MULTIPLE_METADATA_PROPERTIES]

/-- Step 5, Query Parameters Step. -/
def queryStep (env : DerefEnv) (u : DidUrl) (res : ResolutionResult) : StrategyChoice :=
  match u.query.filterMap (fun q => env.queryParamStrategy q.1) with
  | [] => metadataStep env u res
  | [s] => ⟨s, none, []⟩
  | _ => toDefault [.MULTIPLE_QUERY_PARAMETERS]

/-- Step 4, Method-Specific Step. -/
def methodStep (env : DerefEnv) (u : DidUrl) (res : ResolutionResult) : StrategyChoice :=
  match env.methodStrategy (methodOf u.did) u with
  | some s => ⟨s, none, []⟩
  | none => queryStep env u res

/-- Step 3, Document Properties Step. -/
def documentPropertiesStep (env : DerefEnv) (u : DidUrl) (doc : Json) (res : ResolutionResult) :
    StrategyChoice :=
  match env.documentPropertyStrategies doc u with
  | [] => methodStep env u res
  | [s] => ⟨s, none, []⟩
  | _ => toDefault [.MULTIPLE_DOCUMENT_PROPERTIES]

/-- Step 2, PathHandlers Step. -/
def pathHandlersStep (env : DerefEnv) (u : DidUrl) (doc : Json) (res : ResolutionResult) :
    StrategyChoice :=
  if u.path = "" then documentPropertiesStep env u doc res
  else match matchPath doc u.path with
    | .ok none => documentPropertiesStep env u doc res
    | .error e => toDefault [e]
    | .ok (some (prop, o)) =>
        match secondaryTypeStrategy env o with
        | some s => ⟨s, some o, []⟩
        | none => match propertyStrategy env prop with
          | some s => ⟨s, some o, []⟩
          | none => toDefault [.PATH_HANDLER_HANDLER_NOT_DEFINED]

/-- 5.1.3 Determine Handling Strategy, starting with step 1, the Services Step. -/
def determineStrategy (env : DerefEnv) (u : DidUrl) (doc : Json) (res : ResolutionResult) :
    StrategyChoice :=
  match u.params "service" with
  | [] => pathHandlersStep env u doc res
  | [v] => match selectService doc v with
    | .error e => toDefault [e]
    | .ok svc => match secondaryTypeStrategy env svc with
      | some s => ⟨s, some svc, []⟩
      | none => ⟨.defaultService, some svc, []⟩
  | _ => toDefault [.MULTIPLE_SERVICE_PARAMETERS]

/-! ## 5.3 Default service handler -/

/-- The service endpoints of a service: "If serviceEndpoint is a single value, use it. If
serviceEndpoint is instead an array ..." (string values only; maps are not URLs). -/
def endpointsOf (svc : Json) : List String :=
  match svc.get? "serviceEndpoint" with
  | some (.str s) => [s]
  | some (.arr xs) => xs.filterMap Json.asStr?
  | _ => []

/-- 5.3 step 2, "Determine Resource Path": the pathExtension ("If the service has no path
property, treat its value as "/". If the DID URL has an empty path, the pathExtension is empty.
If the DID URL has a non-empty path that does not begin with the service's path value, stop
processing and raise an error DEREFERENCING_ERROR_SERVICE_PATH_MISMATCH"). -/
def pathExtension (u : DidUrl) (svc : Json) : Except DerefError String :=
  let sp := (svc.getStr? "path").getD "/"
  if u.path = "" then .ok ""
  else if startsWithS u.path sp then .ok (String.ofList (u.path.toList.drop sp.length))
  else .error .SERVICE_PATH_MISMATCH

/-- 5.3 step 3 check: "test whether the leftmost characters of the normalizedResourcePath match
the path part of the serviceEndpoint". -/
def normalizedInside (endpoint url : String) : Bool :=
  startsWithS (removeDotSegments (urlPath url)) (urlPath endpoint)

/-- 5.3 steps 2-5 for one endpoint: the resource URL, or PATH_NORMALIZATION_ERROR. -/
def resourceUrl (env : DerefEnv) (u : DidUrl) (endpoint ext : String) :
    Except DerefError String :=
  -- 2: "Append the pathExtension to the path part of the serviceEndpoint"
  let resourcePath := urlPath endpoint ++ ext
  -- 3
  let normalized := removeDotSegments resourcePath
  if !startsWithS normalized (urlPath endpoint) then .error .PATH_NORMALIZATION_ERROR
  else
    -- 4
    let url := urlWithPath endpoint normalized
    -- 5: "Any resulting resource URL MUST again satisfy the check in the Normalize Path step."
    let url' := env.applyStrategyIndependent u url
    if !normalizedInside endpoint url' then .error .PATH_NORMALIZATION_ERROR else .ok url'

/-- 5.3 step 1 and 6: try the endpoints in order until one succeeds. -/
def tryEndpoints (env : DerefEnv) (u : DidUrl) (ext : String) :
    List String → Except DerefError Json
  | [] => .error .NO_SERVICE_ENDPOINTS_SUCCEED
  | e :: es => match resourceUrl env u e ext with
    | .error err => .error err
    | .ok url => match env.fetch url with
      | some r => .ok r
      | none => tryEndpoints env u ext es

/-- 5.3 Default Service Handler. -/
def defaultServiceHandler (env : DerefEnv) (u : DidUrl) (svc : Json) : Except DerefError Json :=
  match pathExtension u svc with
  | .error e => .error e
  | .ok ext => tryEndpoints env u ext (env.endpointOrder (endpointsOf svc))

/-! ## 5.1 The dereferencing algorithm -/

/-- The result of dereferencing. -/
inductive DerefOutcome where
  /-- 5.5: the DID document, with the errors raised in 5.1.3 made available. -/
  | document (doc : Json) (errors : List DerefError)
  /-- A resource from a handler; the fragment is applied by the application (5.1.5). -/
  | resource (r : Json) (fragment : Option String)
  /-- An error that ends dereferencing (with the resolution result for RESOLUTION_ERROR). -/
  | failure (e : DerefError) (cause : Option ResolutionResult)

/-- 5.1.2 steps 1-3: resolve, and "Repeat as necessary until the final resolution result is
returned" (bounded by `env.retries`). -/
def resolveWithRetry (env : DerefEnv) (r : Resolver) (did : String) :
    Nat → Json → ResolutionResult
  | 0, o => resolve r did o
  | n + 1, o =>
      let res := resolve r did o
      if res.didDocument.isSome then res
      else match env.adjust o res with
        | some o' => resolveWithRetry env r did n o'
        | none => res

/-- 5.1.4 Invoke the Handler. -/
def invokeHandler (env : DerefEnv) (u : DidUrl) (doc : Json) (res : ResolutionResult)
    (c : StrategyChoice) : DerefOutcome :=
  if !env.hasHandler c.strategy then .failure .HANDLER_NOT_FOUND none
  else match c.strategy with
    | .returnDocument => .document doc c.errors
    | .defaultService => match c.object with
      | some svc => match defaultServiceHandler env u svc with
        | .ok r => .resource r u.fragment
        | .error e => .failure e none
      | none => .failure .FAILED none
    | .named n => match env.namedHandler n ⟨u, res, c.object⟩ with
      | .ok r => .resource r u.fragment
      | .error e => .failure e none

/-- 5.1 DID URL Dereferencing Algorithm (5.1.1-5.1.4; 5.1.5 is the caller's use of the
outcome). -/
def dereference (env : DerefEnv) (didUrl : String) : DerefOutcome :=
  -- 5.1.1 step 1
  if !env.isDidUrl didUrl then .failure .INVALID_DID_URL none
  else
    let u := splitDidUrl didUrl
    -- 5.1.1 steps 2-4
    match env.resolverFor (methodOf u.did) with
    | none => .failure .RESOLUTION_ERROR (some (errorResult .METHOD_NOT_SUPPORTED))
    | some r =>
        let opts := env.prepareOptions u
        -- 5.1.2
        let res := resolveWithRetry env r u.did env.retries opts
        match res.didDocument with
        | none => .failure .RESOLUTION_ERROR (some res)
        | some doc =>
            -- 5.1.3, 5.1.4
            invokeHandler env u doc res (determineStrategy env u doc res)

/-! ## Normative statements as properties -/

/-- 5.1.4: "A handler MUST ignore query parameters it does not support": the result of a named
handler does not change when query parameters it does not support are added. -/
def HandlerIgnoresUnsupported (env : DerefEnv) (n : String) (supported : String → Bool) : Prop :=
  ∀ (i : HandlerInput) (extra : List (String × String)), (∀ q ∈ extra, supported q.1 = false) →
    env.namedHandler n { i with didUrl := { i.didUrl with query := i.didUrl.query ++ extra } } =
      env.namedHandler n i

/-- 5.5: "If this strategy was set by the Default DID Document Step after an earlier step of
5.1.3 Determine Handling Strategy raised an error, the DID-enabled application MUST make those
errors available, along with the DID document": in the model every error raised by 5.1.3
reaches the outcome. -/
theorem strategy_errors_reported (env : DerefEnv) (u : DidUrl) (doc : Json)
    (res : ResolutionResult) (hh : env.hasHandler .returnDocument = true)
    (hs : (determineStrategy env u doc res).strategy = .returnDocument) :
    invokeHandler env u doc res (determineStrategy env u doc res)
      = .document doc (determineStrategy env u doc res).errors := by
  unfold invokeHandler
  rw [hs, hh]
  rfl

/-- Every error 5.1.3 raises is one of those 5.6 says do not end dereferencing. -/
theorem determineStrategy_errors (env : DerefEnv) (u : DidUrl) (doc : Json)
    (res : ResolutionResult) :
    ∀ e ∈ (determineStrategy env u doc res).errors, e.raisedIn513 = true := by
  have hm : ∀ e ∈ (metadataStep env u res).errors, e.raisedIn513 = true := by
    unfold metadataStep; split <;> simp [toDefault, DerefError.raisedIn513]
  have hq : ∀ e ∈ (queryStep env u res).errors, e.raisedIn513 = true := by
    unfold queryStep; split
    · exact hm
    all_goals simp [toDefault, DerefError.raisedIn513]
  have hme : ∀ e ∈ (methodStep env u res).errors, e.raisedIn513 = true := by
    unfold methodStep; split
    · simp
    · exact hq
  have hd : ∀ e ∈ (documentPropertiesStep env u doc res).errors, e.raisedIn513 = true := by
    unfold documentPropertiesStep; split
    · exact hme
    all_goals simp [toDefault, DerefError.raisedIn513]
  have hmp : ∀ e, matchPath doc u.path = .error e → e = .MULTIPLE_MATCHING_PATH_HANDLERS := by
    intro e h; simp only [matchPath] at h; split at h <;> cases h <;> rfl
  have hp : ∀ e ∈ (pathHandlersStep env u doc res).errors, e.raisedIn513 = true := by
    unfold pathHandlersStep; split
    · exact hd
    · split
      · exact hd
      · rename_i e he; rw [hmp e he]; simp [toDefault, DerefError.raisedIn513]
      · split
        · simp
        · split
          · simp
          · simp [toDefault, DerefError.raisedIn513]
  have hss : ∀ v e, selectService doc v = .error e → e.raisedIn513 = true := by
    intro v e h; unfold selectService at h; split at h <;> cases h <;> rfl
  unfold determineStrategy; split
  · exact hp
  · split
    · rename_i e he; simp [toDefault, hss _ e he]
    · split <;> simp
  · simp [toDefault, DerefError.raisedIn513]

end Owl2Verify.SemWeb.Full.VcExtras.DidRes
