import Owl2Verify.SemWeb.Full.VcExtras.Common
/-!
  Owl2Verify.SemWeb.Full.VcExtras.DidResolution

  Decentralized Identifier Resolution (DID Resolution) v1, W3C Candidate Recommendation Draft
  30 November 2026 (the version served at https://www.w3.org/TR/did-resolution/ when fetched;
  the task named an earlier draft "v0.3"): sections 2 (terms with formal content), 3 (DID
  parameters, datetime, query normalisation), 4 (resolve, options, metadata, algorithm),
  6 (metadata structure), 7 (DID resolution result), 8 (errors), 10.2 and 10.4 (normative
  statements in the security considerations).

  Parameters (the document delegates them to DID Core, RFC 3986, RFC 3987, XML Schema, HTTP or
  to the DID method): the `did` and `did-url` rules of DID Core, the XML Schema dateTime
  lexical space, the Accept-header grammar, the method's Resolve operation, and the resolver's
  support decisions.  DID URLs are split into DID, path, query and fragment by the generic
  URI delimiters (`/`, `?`, `#`); whether the DID part matches the `did` rule is a parameter.
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.DidRes

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## 8 Errors -/

/-- 8: the error types defined by the document. -/
inductive ErrorType where
  | INVALID_DID | INVALID_DID_DOCUMENT | NOT_FOUND | REPRESENTATION_NOT_SUPPORTED
  | INVALID_DID_URL | METHOD_NOT_SUPPORTED | INVALID_OPTIONS | INTERNAL_ERROR
  | FEATURE_NOT_SUPPORTED
  deriving DecidableEq, Repr

/-- The name of an error type. -/
def ErrorType.name : ErrorType → String
  | .INVALID_DID => "INVALID_DID" | .INVALID_DID_DOCUMENT => "INVALID_DID_DOCUMENT"
  | .NOT_FOUND => "NOT_FOUND" | .REPRESENTATION_NOT_SUPPORTED => "REPRESENTATION_NOT_SUPPORTED"
  | .INVALID_DID_URL => "INVALID_DID_URL" | .METHOD_NOT_SUPPORTED => "METHOD_NOT_SUPPORTED"
  | .INVALID_OPTIONS => "INVALID_OPTIONS" | .INTERNAL_ERROR => "INTERNAL_ERROR"
  | .FEATURE_NOT_SUPPORTED => "FEATURE_NOT_SUPPORTED"

/-- All error types of section 8. -/
def ErrorType.all : List ErrorType :=
  [.INVALID_DID, .INVALID_DID_DOCUMENT, .NOT_FOUND, .REPRESENTATION_NOT_SUPPORTED,
   .INVALID_DID_URL, .METHOD_NOT_SUPPORTED, .INVALID_OPTIONS, .INTERNAL_ERROR,
   .FEATURE_NOT_SUPPORTED]

/-- 8: the URL of each error type, "https://www.w3.org/ns/did#" followed by the name. -/
def ErrorType.url (e : ErrorType) : String := "https://www.w3.org/ns/did#" ++ e.name

/-- 8: the section of the document an error type points to ("See Section ..."); none where
the entry gives no section. -/
def ErrorType.seeSection : ErrorType → Option String
  | .INVALID_DID | .INVALID_DID_DOCUMENT | .NOT_FOUND | .METHOD_NOT_SUPPORTED => some "4.4"
  | .REPRESENTATION_NOT_SUPPORTED | .INVALID_DID_URL => some "5.1"
  | _ => none

/-- 8: "Implementers SHOULD use [RFC9457] to encode the error data structure. If [RFC9457] is
used: The type value of the error object MUST be a URL." -/
def ErrorObjectOk (isUrl : String → Bool) (p : ProblemDetails) : Prop := isUrl p.type = true

/-- 8: "A specification that defines an error type not defined in this section MUST define the
URL to use as its type value, and MAY declare that it refines one of the error types defined in
this section."  An extension error type: its URL and an optional refined type. -/
structure ExtensionError where
  name : String
  url : String
  refines : Option ErrorType

/-- The error object for an error type (title and detail are SHOULDs, left empty). -/
def ErrorType.problem (e : ErrorType) : ProblemDetails := { type := e.url }

/-! ## 3 DID parameters and 3.1 datetime -/

/-- A DID URL split at the generic delimiters: DID, path (possibly empty), query parameters in
order (name, value; no percent-decoding), and fragment. -/
structure DidUrl where
  did : String
  path : String
  query : List (String × String)
  fragment : Option String
  deriving DecidableEq, Repr

/-- Parse a query string `a=b&c=d` (a parameter without `=` has the empty value). -/
def parseQuery (q : List Char) : List (String × String) :=
  ((splitL '&' q).filter (fun w => !w.isEmpty)).map fun w =>
    let r := breakAt (· = '=') w
    (String.ofList r.1, String.ofList (r.2.drop 1))

/-- Split a DID URL (`did path-abempty [ "?" query ] [ "#" fragment ]`, DID Core 3.2). -/
def splitDidUrl (s : String) : DidUrl :=
  let l := s.toList
  let r1 := breakAt (fun c => c = '/' || c = '?' || c = '#') l
  let r2 := breakAt (fun c => c = '?' || c = '#') r1.2
  let r3 := breakAt (fun c => c = '#') r2.2
  { did := String.ofList r1.1, path := String.ofList r2.1,
    query := match r3.1 with
      | '?' :: q => parseQuery q
      | _ => [],
    fragment := match r3.2 with
      | '#' :: f => some (String.ofList f)
      | _ => none }

/-- The values of a query parameter, in order. -/
def DidUrl.params (u : DidUrl) (name : String) : List String :=
  (u.query.filter (fun p => p.1 == name)).map (·.2)

/-- 3: the DID parameters of the table. -/
inductive DidParam where
  | service | serviceType | relativeRef | versionId | versionTime
  deriving DecidableEq, Repr

/-- The name of a DID parameter ("The parameter names defined in this specification are
case-sensitive ASCII strings", 3.2.3). -/
def DidParam.name : DidParam → String
  | .service => "service" | .serviceType => "serviceType" | .relativeRef => "relativeRef"
  | .versionId => "versionId" | .versionTime => "versionTime"

/-- All DID parameters of the table. -/
def DidParam.all : List DidParam := [.service, .serviceType, .relativeRef, .versionId, .versionTime]

/-- 3.1 Datetime: "All datetime values in this specification MUST be an ASCII string which is a
valid XML datetime value ... Additionally, timestamps used in DID Resolution MUST be adjusted to
UTC without sub-second decimal precision."  `xsdDateTime` (the XML Schema lexical space) is a
parameter; UTC is read as the `Z` time zone, and "without sub-second decimal precision" as no
`.` in the value. -/
def isDidDatetime (xsdDateTime : String → Bool) (s : String) : Bool :=
  isAsciiS s && xsdDateTime s && s.toList.getLast? == some 'Z' && !s.toList.contains '.'

/-- 3: "For each DID parameter that is present, its associated value MUST be a scalar value
string serialized into ASCII according to section 3.1 of RFC3987", and for `versionTime` "the
associated value MUST be represented in the datetime format as defined in 3.1 Datetime".  The
RFC 3987 mapping is reduced to: the value is ASCII. -/
def DidParamsWF (xsdDateTime : String → Bool) (u : DidUrl) : Prop :=
  (∀ p ∈ DidParam.all, ∀ v ∈ u.params p.name, isAsciiS v = true) ∧
  (∀ v ∈ u.params "versionTime", isDidDatetime xsdDateTime v = true)

/-- 3.2.2 (non-normative suggestion): "One reasonable approach is to treat such a DID URL as
invalid": a DID URL with a duplicated DID parameter of the table. -/
def hasDuplicateDidParam (u : DidUrl) : Bool :=
  DidParam.all.any (fun p => (u.params p.name).length > 1)

/-- 3.2.3 / 10.8.1 (non-normative): order-independent comparison of DID URLs after
normalisation (`normalize` is the percent-encoding normalisation of 3.2.1, a parameter). -/
def logicallyEquivalent (normalize : String → String) (a b : DidUrl) : Prop :=
  a.did = b.did ∧ a.path = b.path ∧ a.fragment = b.fragment ∧
  (∀ p, p ∈ a.query.map (fun q => (q.1, normalize q.2)) ↔
    p ∈ b.query.map (fun q => (q.1, normalize q.2)))

/-! ## 6 Metadata structure -/

mutual
/-- 6: "The structure used to communicate this metadata MUST be a map of properties. Each
property name MUST be a string. Each property value ... MUST be a string, number, map, list,
set, boolean, or null."  The value kinds hold by construction of `Json`; what remains is that
a map has no repeated property names, at every level. -/
def metaValueOk : Json → Bool
  | .obj kvs => metaMapOk kvs
  | .arr xs => metaListOk xs
  | _ => true
/-- Lists: every element well formed. -/
def metaListOk : List Json → Bool
  | [] => true
  | x :: xs => metaValueOk x && metaListOk xs
/-- Maps: names distinct and values well formed. -/
def metaMapOk : List (String × Json) → Bool
  | [] => true
  | (k, v) :: kvs => !(kvs.any (fun p => p.1 == k)) && metaValueOk v && metaMapOk kvs
end

/-- 6: a metadata structure is a map. -/
def isMetadata (j : Json) : Bool := j.isObj && metaValueOk j

/-- The empty metadata structure «[ ]». -/
def emptyMeta : Json := .obj []

/-- Is a metadata structure empty? -/
def isEmptyMeta : Json → Bool
  | .obj [] => true
  | _ => false

/-! ## 4.1 DID resolution options -/

/-- 4.1 / 10.2: the common resolution options. -/
def knownOptions : List String := ["accept", "versionId", "versionTime", "noCache"]

/-- 4.1, 3.1, 10.4: the checks on options that the document states.
* `accept`: "The value MUST be expressed according to the Accept header value as defined in
  HTTP Semantics, Section 12.5.1" (`isAccept` is a parameter);
* `versionTime`: "MUST be represented in the datetime format as defined in 3.1";
* 10.4: "The DID parameters versionId and versionTime are mutually exclusive";
* 10.2 `noCache`: "Possible values of this property are: "false" ... "true"" (read as the
  strings; Observation). -/
def optionsWF (isAccept : String → Bool) (xsdDateTime : String → Bool) (o : Json) : Bool :=
  isMetadata o &&
  (match o.get? "accept" with
    | none => true | some (.str a) => isAccept a | some _ => false) &&
  (match o.get? "versionTime" with
    | none => true | some (.str t) => isDidDatetime xsdDateTime t | some _ => false) &&
  !(o.has "versionId" && o.has "versionTime") &&
  (match o.get? "noCache" with
    | none => true | some (.str v) => v == "true" || v == "false" | some _ => false)

/-! ## 4.2 / 4.3 metadata properties -/

/-- 4.2 DID resolution metadata: "contentType ... If present, the value of this property MUST be
an ASCII string that is the Media Type of the conformant representations"; "error" is an error
object whose type is a URL (8); "proof ... If present, the value MUST be a set where each item
is a map that represents a proof". -/
def ResolutionMetadataWF (isUrl : String → Bool) (isRepresentation : String → Bool)
    (m : Json) : Prop :=
  isMetadata m = true ∧
  (∀ ct, m.get? "contentType" = some ct →
    ∃ s, ct = .str s ∧ isAsciiS s = true ∧ isRepresentation s = true) ∧
  (∀ e, m.get? "error" = some e → ∃ t, e.getStr? "type" = some t ∧ isUrl t = true) ∧
  (∀ p, m.get? "proof" = some p → ∃ xs, p = .arr xs ∧ ∀ x ∈ xs, x.isObj = true)

/-- The method name of a DID (`did:<method>:...`). -/
def methodOf (did : String) : String :=
  match did.toList with
  | 'd' :: 'i' :: 'd' :: ':' :: rest => String.ofList (breakAt (· = ':') rest).1
  | _ => ""

/-- 4.3 DID document metadata, the MUSTs on values:
* `created`, `updated`, `nextUpdate`: datetime format of 3.1;
* `deactivated`: "If a DID has been deactivated, DID document metadata MUST include this
  property with the boolean value true. If a DID has not been deactivated, this property is
  OPTIONAL, but if included, MUST have the boolean value false";
* `versionId`, `nextVersionId`: "MUST be an ASCII string";
* `equivalentId`: "MUST be a set where each item is a string that conforms to the rules in
  Section Decentralized Identifiers" and "MUST be produced by, and a form of, the same DID
  method as the id property value";
* `canonicalId`: the same for a single string;
* `proof`: "a set where each item is a map".
`isDid` (the DID Core `did` rule) and `xsdDateTime` are parameters; `id` is the DID document's
`id`, `deactivated` whether the DID has been deactivated. -/
def DocumentMetadataWF (isDid xsdDateTime : String → Bool) (id : String) (deactivated : Bool)
    (m : Json) : Prop :=
  isMetadata m = true ∧
  (∀ k ∈ ["created", "updated", "nextUpdate"], ∀ v, m.get? k = some v →
    ∃ s, v = .str s ∧ isDidDatetime xsdDateTime s = true) ∧
  (if deactivated then m.get? "deactivated" = some (.bool true)
   else ∀ v, m.get? "deactivated" = some v → v = .bool false) ∧
  (∀ k ∈ ["versionId", "nextVersionId"], ∀ v, m.get? k = some v →
    ∃ s, v = .str s ∧ isAsciiS s = true) ∧
  (∀ v, m.get? "equivalentId" = some v → ∃ xs : List String,
    v.strOrStrs? = some xs ∧ v.asArr?.isSome ∧ xs.Nodup ∧
    ∀ x ∈ xs, isDid x = true ∧ methodOf x = methodOf id) ∧
  (∀ v, m.get? "canonicalId" = some v → ∃ s, v = .str s ∧ isDid s = true ∧
    methodOf s = methodOf id) ∧
  (∀ p, m.get? "proof" = some p → ∃ xs, p = .arr xs ∧ ∀ x ∈ xs, x.isObj = true)

/-- 4.3 `updated`: "The updated property is omitted if an Update operation has never been
performed on the DID document." -/
def UpdatedOmittedIfNeverUpdated (everUpdated : Bool) (m : Json) : Prop :=
  everUpdated = false → m.has "updated" = false

/-- 4.3 `nextUpdate`, `nextVersionId`: "MAY include ... if the resolved document version is not
the latest version" — read as: only then. -/
def NextOnlyIfNotLatest (isLatest : Bool) (m : Json) : Prop :=
  isLatest = true → m.has "nextUpdate" = false ∧ m.has "nextVersionId" = false

/-! ## 4 The resolve function and 4.4 the algorithm -/

/-- The outcome of the DID method's Resolve operation (4.4 step 5). -/
inductive MethodResult where
  /-- 5.1 "If the input DID does not exist". -/
  | notFound
  /-- 5.2 "If the input DID has been deactivated": method-provided resolution and document
  metadata ("«[ ... ]»"). -/
  | deactivated (resMeta docMeta : Json)
  /-- 5.3 the output DID document, its media type, and method-provided metadata. -/
  | found (doc : Json) (mediaType : String) (resMeta docMeta : Json)
  /-- An unexpected error during execution. -/
  | unexpected

/-- 4: "resolve(did, resolutionOptions) → « didResolutionMetadata, didDocument,
didDocumentMetadata »"; `didDocument = none` is null. -/
structure ResolutionResult where
  didResolutionMetadata : Json
  didDocument : Option Json
  didDocumentMetadata : Json

/-- A DID resolver as the algorithm of 4.4 sees it. -/
structure Resolver where
  /-- 4.4 step 1: the `did` rule of the DID Syntax (DID Core). -/
  isDid : String → Bool
  /-- 4.4 step 2: supported DID methods. -/
  supportsMethod : String → Bool
  /-- 4.4 step 3: are the input options supported? -/
  supportsOptions : Json → Bool
  /-- 4.4 step 4: method- or resolver-specific validity beyond `optionsWF`. -/
  optionsValid : Json → Bool
  /-- The Accept-header grammar (4.1 `accept`). -/
  isAccept : String → Bool
  /-- The XML Schema dateTime lexical space (3.1). -/
  xsdDateTime : String → Bool
  /-- 4.4 step 5: the DID method's Resolve operation. -/
  resolveOp : String → Json → MethodResult

/-- The result of an error step: "didResolutionMetadata: error object with type set to ...;
didDocument: null; didDocumentMetadata: «[ ]»". -/
def errorResult (e : ErrorType) : ResolutionResult :=
  { didResolutionMetadata := .obj [("error", e.problem.toJson)], didDocument := none,
    didDocumentMetadata := emptyMeta }

/-- 4.4 step 5.2: the result for a deactivated DID. -/
def deactivatedResult (rm dm : Json) : ResolutionResult :=
  { didResolutionMetadata := rm, didDocument := none,
    didDocumentMetadata := dm.set "deactivated" (.bool true) }

/-- 4.4 DID Resolution Algorithm, steps 1-6, and the closing rule for unexpected errors. -/
def resolve (r : Resolver) (did : String) (resolutionOptions : Json) : ResolutionResult :=
  -- 1
  if !r.isDid did then errorResult .INVALID_DID
  -- 2
  else if !r.supportsMethod (methodOf did) then errorResult .METHOD_NOT_SUPPORTED
  -- 3
  else if !r.supportsOptions resolutionOptions then errorResult .FEATURE_NOT_SUPPORTED
  -- 4
  else if !(optionsWF r.isAccept r.xsdDateTime resolutionOptions &&
            r.optionsValid resolutionOptions) then errorResult .INVALID_OPTIONS
  -- 5, 6
  else match r.resolveOp did resolutionOptions with
    | .notFound => errorResult .NOT_FOUND
    | .deactivated rm dm => deactivatedResult rm dm
    | .found doc mt rm dm =>
        { didResolutionMetadata := rm.set "contentType" (.str mt), didDocument := some doc,
          didDocumentMetadata := dm }
    | .unexpected => errorResult .INTERNAL_ERROR

/-- Does the resolution metadata carry an error? -/
def ResolutionResult.hasError (res : ResolutionResult) : Bool := res.didResolutionMetadata.has "error"

/-- The error type URL of a result, if any. -/
def ResolutionResult.errorUrl (res : ResolutionResult) : Option String :=
  (res.didResolutionMetadata.get? "error").bind (·.getStr? "type")

/-- 4: the output requirements of `resolve`, for a given reading of "successful":
* didResolutionMetadata "in the case of an error ... MUST NOT be empty", and "If the resolution
  is unsuccessful, this structure MUST contain an error property";
* didDocument: "If the resolution is successful, this MUST be a DID document ... The value of
  id in the resolved DID document MUST be string equal to the DID that was resolved. If the
  resolution is unsuccessful, this value MUST be empty";
* didDocumentMetadata: "If the resolution is successful, this MUST be a metadata structure ...
  If the resolution is unsuccessful, this output MUST be an empty metadata structure." -/
def OutputContract (successful : ResolutionResult → Bool) (did : String)
    (res : ResolutionResult) : Prop :=
  (successful res = false →
    res.hasError = true ∧ isEmptyMeta res.didResolutionMetadata = false ∧
    res.didDocument = none ∧ isEmptyMeta res.didDocumentMetadata = true) ∧
  (successful res = true →
    (∃ doc, res.didDocument = some doc ∧ doc.getStr? "id" = some did) ∧
    res.didDocumentMetadata.isObj = true)

/-- Reading A of "successful": a DID document was returned. -/
def successA (res : ResolutionResult) : Bool := res.didDocument.isSome

/-- Reading B of "successful": no error was reported. -/
def successB (res : ResolutionResult) : Bool := !res.hasError

/-- The DID method returns documents whose `id` is the DID and object metadata. -/
def Resolver.MethodWF (r : Resolver) : Prop :=
  ∀ did o, match r.resolveOp did o with
    | .found doc _ rm dm => doc.getStr? "id" = some did ∧ rm.isObj = true ∧ dm.isObj = true ∧
        rm.has "error" = false
    | .deactivated rm dm => rm.isObj = true ∧ dm.isObj = true
    | _ => True

theorem errorResult_contract (e : ErrorType) (did : String) (succ : ResolutionResult → Bool)
    (hs : succ (errorResult e) = false) : OutputContract succ did (errorResult e) := by
  refine ⟨fun _ => ?_, fun h => absurd h (by simp [hs])⟩
  cases e <;> decide

/-- Every result of the 4.4 algorithm other than the deactivated case meets the output
requirements of section 4 (with "successful" read either way). -/
theorem resolve_contract (r : Resolver) (hw : r.MethodWF) (did : String) (o : Json)
    (hnd : ∀ rm dm, r.resolveOp did o ≠ .deactivated rm dm) :
    OutputContract successA did (resolve r did o) ∧ OutputContract successB did (resolve r did o) := by
  have hm := hw did o
  unfold resolve
  split
  · exact ⟨errorResult_contract _ _ _ rfl, errorResult_contract _ _ _ rfl⟩
  split
  · exact ⟨errorResult_contract _ _ _ rfl, errorResult_contract _ _ _ rfl⟩
  split
  · exact ⟨errorResult_contract _ _ _ rfl, errorResult_contract _ _ _ rfl⟩
  split
  · exact ⟨errorResult_contract _ _ _ rfl, errorResult_contract _ _ _ rfl⟩
  split
  · exact ⟨errorResult_contract _ _ _ rfl, errorResult_contract _ _ _ rfl⟩
  · rename_i rm dm h; exact absurd h (hnd rm dm)
  · rename_i doc mt rm dm h
    rw [h] at hm
    obtain ⟨hid, _, hdm, herr⟩ := hm
    constructor
    · refine ⟨fun h' => by simp [successA] at h', fun _ => ⟨⟨doc, rfl, hid⟩, hdm⟩⟩
    · refine ⟨fun h' => ?_, fun _ => ⟨⟨doc, rfl, hid⟩, hdm⟩⟩
      exfalso
      simp only [successB, ResolutionResult.hasError] at h'
      rw [Json.has_set_ne _ _ _ _ (by decide), herr] at h'
      simp at h'
  · exact ⟨errorResult_contract _ _ _ rfl, errorResult_contract _ _ _ rfl⟩

/-- Observation 3: the result 4.4 step 5.2 prescribes for a deactivated DID (didDocument null,
didDocumentMetadata «[ "deactivated" → true, ... ]», no error required) meets the output
requirements of section 4 under neither reading of "successful". -/
theorem deactivated_breaks_contract (r : Resolver) (did : String) (o : Json)
    (rm dm : Json) (h : resolve r did o = deactivatedResult rm dm)
    (hrm : rm.has "error" = false) (hdm : dm.isObj = true) :
    ¬ OutputContract successA did (resolve r did o) ∧
    ¬ OutputContract successB did (resolve r did o) := by
  rw [h]
  unfold deactivatedResult
  have hne : isEmptyMeta (dm.set "deactivated" (.bool true)) = false := by
    cases dm with
    | obj kvs =>
        simp only [Json.set]
        split <;> (rename_i _; cases kvs <;> simp_all [isEmptyMeta]) <;> rfl
    | _ => simp [Json.isObj] at hdm
  constructor
  · intro hc
    have := (hc.1 (by rfl)).1
    simp [ResolutionResult.hasError, hrm] at this
  · intro hc
    have := (hc.2 (by simp [successB, ResolutionResult.hasError, hrm])).1
    simp at this

/-! ## 4: conformance -/

/-- 4: "All conforming DID resolvers MUST implement the DID resolution function for at least
one DID method and MUST be able to return a DID document." -/
def ResolverConforms (r : Resolver) : Prop :=
  (∃ m, r.supportsMethod m = true) ∧ ∃ did o, (resolve r did o).didDocument.isSome = true

/-- 4 input `did`: "This input is REQUIRED and the value MUST be a conformant DID". -/
def InputOk (r : Resolver) (did : String) (resolutionOptions : Json) : Prop :=
  r.isDid did = true ∧ isMetadata resolutionOptions = true

/-- 4.2 `contentType`: "the caller of the resolve function MUST use this value when determining
how to parse and process the didDocument": the caller's parser choice. -/
def CallerUsesContentType (parserFor : String → Option (Json → Prop)) (chosen : Json → Prop)
    (res : ResolutionResult) : Prop :=
  ∀ ct, (res.didResolutionMetadata.getStr? "contentType") = some ct → parserFor ct = some chosen

/-- 10.2: "Resolvers that deny resolution without caching MUST respond with a
FEATURE_NOT_SUPPORTED error". -/
def NoCacheRule (r : Resolver) (deniesNoCache : Bool) : Prop :=
  deniesNoCache = true → ∀ did o, o.getStr? "noCache" = some "true" →
    r.isDid did = true → r.supportsMethod (methodOf did) = true →
    (resolve r did o).errorUrl = some ErrorType.FEATURE_NOT_SUPPORTED.url

/-- A resolver that denies `noCache` by declaring the option unsupported meets 10.2. -/
theorem noCache_by_support (r : Resolver)
    (h : ∀ o, o.getStr? "noCache" = some "true" → r.supportsOptions o = false) :
    NoCacheRule r true := by
  intro _ did o ho hd hm
  simp [resolve, hd, hm, h o ho, errorResult, ResolutionResult.errorUrl, ErrorType.problem,
    ProblemDetails.toJson, Json.get?, Json.getStr?, Json.asStr?, List.find?]

/-! ## 7 DID resolution result -/

/-- 7: "The media type of this data structure is defined to be application/did-resolution." -/
def didResolutionMediaType : String := "application/did-resolution"

/-- 7: the JSON form of a DID resolution result. -/
def ResolutionResult.toJson (res : ResolutionResult) : Json :=
  .obj [("didDocument", res.didDocument.getD .null),
        ("didResolutionMetadata", res.didResolutionMetadata),
        ("didDocumentMetadata", res.didDocumentMetadata)]

end Owl2Verify.SemWeb.Full.VcExtras.DidRes
