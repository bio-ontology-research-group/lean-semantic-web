import Owl2Verify.SemWeb.Full.DidCore.Representations
/-!
# DID Core v1.0, Section 7: resolution and dereferencing

* 7.3 metadata structures (`Metadata`, `metadataOk`); the properties 7.1.1, 7.1.2, 7.1.3,
  7.2.1, 7.2.2 define are typed records (`ResolutionMeta`, `DocMeta`, `DerefMeta`) with an
  `extra` map for registered properties, converted to metadata structures by `toMetadata`.
* 7.1 the abstract functions `resolve` and `resolveRepresentation` (types `ResolveFn`,
  `ResolveReprFn`) and their contracts (`ResolveContract`, `ResolveReprContract`);
  7.2 `dereference` (`DerefFn`) and `DerefContract`.
* A reference resolver over an abstract verifiable data registry (`Vdr`: per DID, its
  version history and deactivation flag; the "Read" operation of the DID method), proved to
  meet `ResolveContract` (`refResolve_contract`), and a reference dereferencer for the DID
  parameters of 3.2.1, proved to meet `DerefContract` for any resolver that meets
  `ResolveContract` (`refDeref_contract`).
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## 7.3 Metadata structure -/

/-- 7.3 "The structure used to communicate this metadata MUST be a map of properties. Each
property name MUST be a string." -/
abbrev Metadata := List (String × Value)

mutual
/-- 7.3 "Each property value MUST be a string, map, list, set, boolean, or null.  The values
within any complex data structures such as maps and lists MUST be one of these data types as
well." -/
def metaValueOk : Value → Bool
  | .string _ => true
  | .boolean _ => true
  | .null => true
  | .map kvs => metaMapOk kvs
  | .list vs => metaListOk vs
  | .set vs => metaListOk vs
  | _ => false
def metaMapOk : List (String × Value) → Bool
  | [] => true
  | (_, v) :: r => metaValueOk v && metaMapOk r
def metaListOk : List Value → Bool
  | [] => true
  | v :: r => metaValueOk v && metaListOk r
end

/-- 7.3 metadata structure: a map (distinct property names, INFRA) with values of the
allowed types.  ("The entire metadata structure MUST be serializable according to the JSON
serialization rules in the [INFRA] specification" holds for every such value: `printJ ∘
produceJ` is total.) -/
def metadataOk (m : Metadata) : Bool := (Value.map m).wf && metaMapOk m

def metaGet (m : Metadata) (k : String) : Option Value :=
  (m.find? (fun p => p.1 == k)).map (·.2)

/-- 7.1.2 / 7.2.2 "a single keyword ASCII string": non-empty, ASCII, no white space. -/
def isKeyword (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => isAsciiChar c && c != ' ' && c.toNat > 32)

/-- Build a metadata structure from optional properties (in a fixed order). -/
def optEntries (l : List (String × Option Value)) : Metadata :=
  l.filterMap (fun p => p.2.map (fun v => (p.1, v)))

/-! ## 7.1.2 DID resolution metadata, 7.1.3 DID document metadata, 7.2.2 -/

/-- 7.1.2 DID resolution metadata. -/
structure ResolutionMeta where
  /-- "The Media Type of the returned didDocumentStream" -/
  contentType : Option String := none
  /-- "The error code from the resolution process" -/
  error : Option String := none
  /-- other registered properties -/
  extra : Metadata := []
  deriving Repr

def ResolutionMeta.toMetadata (m : ResolutionMeta) : Metadata :=
  optEntries [("contentType", m.contentType.map .string), ("error", m.error.map .string)] ++ m.extra

/-- 7.1.3 DID document metadata. -/
structure DocMeta where
  created : Option String := none
  updated : Option String := none
  deactivated : Option Bool := none
  nextUpdate : Option String := none
  versionId : Option String := none
  nextVersionId : Option String := none
  equivalentId : Option (List String) := none
  canonicalId : Option String := none
  extra : Metadata := []
  deriving Repr

def DocMeta.toMetadata (m : DocMeta) : Metadata :=
  optEntries [("created", m.created.map .string), ("updated", m.updated.map .string),
    ("deactivated", m.deactivated.map .boolean), ("nextUpdate", m.nextUpdate.map .string),
    ("versionId", m.versionId.map .string), ("nextVersionId", m.nextVersionId.map .string),
    ("equivalentId", m.equivalentId.map (fun l => .set (l.map .string))),
    ("canonicalId", m.canonicalId.map .string)] ++ m.extra

/-- The empty metadata structure. -/
def DocMeta.empty : DocMeta := {}

/-- "the same DID method as the id property value" (7.1.3 `equivalentId`, `canonicalId`). -/
def sameMethod (a b : String) : Bool := didMethod a == didMethod b && (didMethod a).isSome

/-- 7.1.3: the value rules of the properties of DID document metadata, for the resolved DID
`did`.  `created`, `updated`, `nextUpdate`: "a string formatted as an XML Datetime normalized
to UTC 00:00:00 and without sub-second decimal precision"; `versionId`, `nextVersionId`: "an
ASCII string"; `equivalentId`: "a set where each item is a string that conforms to the rules
in Section 3.1" and "produced by, and a form of, the same DID method"; `canonicalId`: "a
string that conforms to the rules in Section 3.1", same method. -/
def docMetaOk (did : String) (m : DocMeta) : Bool :=
  m.created.all isNormalizedDateTime && m.updated.all isNormalizedDateTime &&
  m.nextUpdate.all isNormalizedDateTime && m.versionId.all isAscii &&
  m.nextVersionId.all isAscii &&
  m.equivalentId.all (fun l => noDupBy (· == ·) l && l.all (fun e => isDid e && sameMethod e did)) &&
  m.canonicalId.all (fun e => isDid e && sameMethod e did) &&
  metadataOk m.extra

/-- 7.2.2 DID URL dereferencing metadata. -/
structure DerefMeta where
  contentType : Option String := none
  error : Option String := none
  extra : Metadata := []
  deriving Repr

def DerefMeta.toMetadata (m : DerefMeta) : Metadata :=
  optEntries [("contentType", m.contentType.map .string), ("error", m.error.map .string)] ++ m.extra

/-! ## 7.1 DID resolution: the abstract functions -/

/-- The return values of `resolve` (7.1): `didDocument` is `none` when "empty". -/
structure ResolveResult where
  didResolutionMetadata : ResolutionMeta
  didDocument : Option Value
  didDocumentMetadata : DocMeta

/-- The return values of `resolveRepresentation` (7.1): the byte stream is a character
string (simplified), `""` is the "empty stream". -/
structure ResolveReprResult where
  didResolutionMetadata : ResolutionMeta
  didDocumentStream : String
  didDocumentMetadata : DocMeta

/-- `resolve(did, resolutionOptions) → « didResolutionMetadata, didDocument,
didDocumentMetadata »` -/
abbrev ResolveFn := String → Metadata → ResolveResult

/-- `resolveRepresentation(did, resolutionOptions) → « didResolutionMetadata,
didDocumentStream, didDocumentMetadata »` -/
abbrev ResolveReprFn := String → Metadata → ResolveReprResult

/-- 7.1.1 `accept`: "The Media Type MUST be expressed as an ASCII string ... MUST NOT be used
with the resolve function" (a caller obligation); "resolutionOptions ... This input is
REQUIRED, but the structure MAY be empty". -/
def resolveOptionsOk (opts : Metadata) : Bool := metadataOk opts && (metaGet opts "accept").isNone

def reprOptionsOk (opts : Metadata) : Bool :=
  metadataOk opts &&
    (match metaGet opts "accept" with
     | none => true
     | some (.string s) => isAscii s
     | some _ => false)

/-- The empty document metadata (7.1 "If the resolution is unsuccessful, this output MUST be
an empty metadata structure"). -/
def DocMeta.isEmpty (m : DocMeta) : Bool := m.toMetadata.isEmpty

/-- The obligations of 7.1 and 7.1.2 on a `resolve` function, relative to the core-property
parameters `P`.  Modelling choice: "the resolution is successful" is read as "the resolution
metadata has no `error` property". -/
structure ResolveContract (P : Params) (resolve : ResolveFn) : Prop where
  /-- 7.1.2 `invalidDid`: "The DID supplied to the DID resolution function does not conform
  to valid syntax" -/
  invalidDid : ∀ did opts, isDid did = false →
    (resolve did opts).didResolutionMetadata.error = some "invalidDid"
  /-- 7.1.2 `error`: "The value of this property MUST be a single keyword ASCII string" -/
  errorKeyword : ∀ did opts e, (resolve did opts).didResolutionMetadata.error = some e →
    isKeyword e = true
  /-- 7.1 `didDocument`: "If the resolution is unsuccessful, this value MUST be empty";
  `didDocumentMetadata`: "If the resolution is unsuccessful, this output MUST be an empty
  metadata structure" -/
  errorEmpty : ∀ did opts e, (resolve did opts).didResolutionMetadata.error = some e →
    (resolve did opts).didDocument = none ∧ (resolve did opts).didDocumentMetadata.isEmpty = true
  /-- 7.1 `didDocument`: on success "this MUST be a DID document abstract data model (a map)
  ... capable of being transformed into a conforming DID Document"; "The value of id in the
  resolved DID document MUST match the DID that was resolved"; `didDocumentMetadata`: "this
  MUST be a metadata structure" (7.1.3 value rules) -/
  success : ∀ did opts, (resolve did opts).didResolutionMetadata.error = none →
    ∃ doc, (resolve did opts).didDocument = some doc ∧ conformingDocument P doc = true ∧
      docId doc = did ∧ docMetaOk did (resolve did opts).didDocumentMetadata = true
  /-- 7.1.2 `contentType`: "This property MUST NOT be present if the resolve function was
  called" -/
  noContentType : ∀ did opts, (resolve did opts).didResolutionMetadata.contentType = none
  /-- 7.1 / 7.3: the resolution metadata is a metadata structure -/
  metaOk : ∀ did opts, metadataOk (resolve did opts).didResolutionMetadata.extra = true

/-- The producers available to `resolveRepresentation` by media type (6.2, 6.3). -/
def produceFor (P : Params) (mt : String) (doc : Value) (rse : Rse) : Except ConsumeError (Json × String) :=
  if mt == mtJsonLd then produceJsonLd P doc rse else produceJson P doc rse

/-- The obligations of 7.1, 7.1.1 and 7.1.2 on `resolveRepresentation`. -/
structure ResolveReprContract (P : Params) (resolveRepr : ResolveReprFn) : Prop where
  invalidDid : ∀ did opts, isDid did = false →
    (resolveRepr did opts).didResolutionMetadata.error = some "invalidDid"
  errorKeyword : ∀ did opts e, (resolveRepr did opts).didResolutionMetadata.error = some e →
    isKeyword e = true
  /-- 7.1 `didDocumentStream`: "If the resolution is unsuccessful, this value MUST be an empty
  stream"; `didDocumentMetadata` empty -/
  errorEmpty : ∀ did opts e, (resolveRepr did opts).didResolutionMetadata.error = some e →
    (resolveRepr did opts).didDocumentStream = "" ∧
      (resolveRepr did opts).didDocumentMetadata.isEmpty = true
  /-- 7.1 `didResolutionMetadata`: "If resolveRepresentation was called, this structure MUST
  contain a contentType property containing the Media Type of the representation found in
  the didDocumentStream"; `didDocumentStream`: "a byte stream of the resolved DID document in
  one of the conformant representations"; 7.1.2 `contentType` "MUST be an ASCII string" -/
  success : ∀ did opts, (resolveRepr did opts).didResolutionMetadata.error = none →
    ∃ ct doc rse j, (resolveRepr did opts).didResolutionMetadata.contentType = some ct ∧
      isAscii ct = true ∧ produceFor P ct doc rse = .ok (j, ct) ∧
      (resolveRepr did opts).didDocumentStream = j.print ∧ docId doc = did ∧
      docMetaOk did (resolveRepr did opts).didDocumentMetadata = true

/-! ## 7.2 DID URL dereferencing: the abstract function -/

/-- What a `contentStream` carries: a DID document, a resource from inside it (a
verification method or service map), or a resource outside it, given by its URL. -/
inductive Content where
  | document (doc : Value)
  | resource (v : Value)
  | url (u : String)
  deriving Repr

/-- The return values of `dereference` (7.2); `contentStream = none` is "empty". -/
structure DerefResult where
  dereferencingMetadata : DerefMeta
  contentStream : Option Content
  contentMetadata : Metadata

/-- `dereference(didUrl, dereferenceOptions) → « dereferencingMetadata, contentStream,
contentMetadata »` -/
abbrev DerefFn := String → Metadata → DerefResult

/-- The obligations of 7.2, 7.2.1 and 7.2.2 on `dereference`. -/
structure DerefContract (deref : DerefFn) : Prop where
  /-- 7.2.2 `invalidDidUrl` -/
  invalidDidUrl : ∀ u opts, isDidUrl u = false →
    (deref u opts).dereferencingMetadata.error = some "invalidDidUrl"
  /-- 7.2.2 `error`: "a single keyword expressed as an ASCII string" -/
  errorKeyword : ∀ u opts e, (deref u opts).dereferencingMetadata.error = some e →
    isKeyword e = true
  /-- 7.2 `contentStream`: "If the dereferencing is unsuccessful, this value MUST be empty";
  `contentMetadata`: "If the dereferencing is unsuccessful, this output MUST be an empty
  metadata structure" -/
  errorEmpty : ∀ u opts e, (deref u opts).dereferencingMetadata.error = some e →
    (deref u opts).contentStream = none ∧ (deref u opts).contentMetadata = []
  /-- 7.2 `contentStream`: "If the dereferencing function was called and successful, this
  MUST contain a resource corresponding to the DID URL" -/
  successContent : ∀ u opts, (deref u opts).dereferencingMetadata.error = none →
    (deref u opts).contentStream.isSome = true
  /-- 7.2 `contentMetadata`: "If the contentStream is a DID document, this MUST be a
  didDocumentMetadata structure as described in DID Resolution" -/
  documentMeta : ∀ u opts doc, (deref u opts).contentStream = some (.document doc) →
    ∃ dm : DocMeta, (deref u opts).contentMetadata = dm.toMetadata ∧ docMetaOk (docId doc) dm = true
  /-- 7.2.2 `contentType`: "The Media Type value MUST be expressed as an ASCII string" -/
  contentTypeAscii : ∀ u opts ct, (deref u opts).dereferencingMetadata.contentType = some ct →
    isAscii ct = true

/-! ## A verifiable data registry and a reference resolver -/

/-- One version of a DID document in the registry, written by a Create or Update operation
(8.2); `rse` is the representation-specific entries map stored with it. -/
structure Version where
  versionId : String
  time : String
  doc : Value
  rse : Rse := []

/-- The registry state of one DID. -/
structure DidState where
  /-- oldest first: the first version is the Create operation, the others Updates -/
  versions : List Version
  deactivated : Bool := false
  /-- method-defined equivalent forms (7.1.3 `equivalentId`) -/
  equivalentId : Option (List String) := none
  /-- method-defined canonical form (7.1.3 `canonicalId`) -/
  canonicalId : Option String := none

/-- A verifiable data registry as the Read operation sees it (a parameter of the reference
resolver: "The details of how this process is accomplished are outside the scope of this
specification"). -/
structure Vdr where
  lookup : String → Option DidState

/-- What the reference resolver needs from the registry: every stored DID is a DID, has at
least one version, each version is a conforming document whose `id` is the DID (Appendix
B.11 "This property value is immutable for the lifetime of the DID document"), with a
normalised timestamp and an ASCII version id, and the equivalence data is well formed. -/
def VdrWf (P : Params) (vdr : Vdr) : Prop :=
  ∀ did st, vdr.lookup did = some st →
    st.versions ≠ [] ∧
    (∀ v ∈ st.versions, conformingDocument P v.doc = true ∧ docId v.doc = did ∧
      isNormalizedDateTime v.time = true ∧ isAscii v.versionId = true) ∧
    st.equivalentId.all (fun l => noDupBy (· == ·) l && l.all (fun e => isDid e && sameMethod e did)) = true ∧
    st.canonicalId.all (fun e => isDid e && sameMethod e did) = true

/-- Pair each element with its position. -/
def indexed {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | x :: r, n => (x, n) :: indexed r (n + 1)

/-- The last element. -/
def lastOpt {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: y :: r => lastOpt (y :: r)

/-- The `n`-th element. -/
def nthOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: r, n + 1 => nthOpt r n

/-- Version selection by the `versionId` and `versionTime` options (3.2.1 DID parameters
passed on as resolution options: an extension the DID Specification Registries allow;
without them, the latest version).  Returns the index and the version. -/
def selectVersion (vs : List Version) (opts : Metadata) : Option (Nat × Version) :=
  let ix := indexed vs 0
  match metaGet opts "versionId", metaGet opts "versionTime" with
  | some (.string vid), _ => (ix.find? (fun p => p.1.versionId == vid)).map (fun p => (p.2, p.1))
  | _, some (.string t) =>
    match parseDateTime t.toList with
    | none => none
    | some tt =>
      (lastOpt (ix.filter (fun p => match parseDateTime p.1.time.toList with
          | some vt => decide (vt.epochSeconds ≤ tt.epochSeconds)
          | none => false))).map (fun p => (p.2, p.1))
  | _, _ => (lastOpt ix).map (fun p => (p.2, p.1))

/-- 7.1.3 metadata of the selected version: `created` (the Create operation), `updated` (the
last Update for the resolved version; omitted if there was none), `versionId`,
`nextUpdate` / `nextVersionId` (only when the resolved version is not the latest),
`deactivated` (present and `true` iff the DID has been deactivated). -/
def docMetaFor (st : DidState) (i : Nat) (v : Version) : DocMeta :=
  { created := st.versions.head?.map (·.time)
    updated := if i = 0 then none else some v.time
    deactivated := if st.deactivated then some true else none
    nextUpdate := (nthOpt st.versions (i + 1)).map (·.time)
    versionId := some v.versionId
    nextVersionId := (nthOpt st.versions (i + 1)).map (·.versionId)
    equivalentId := st.equivalentId
    canonicalId := st.canonicalId }

def resolveError (e : String) : ResolveResult :=
  { didResolutionMetadata := { error := some e }, didDocument := none, didDocumentMetadata := {} }

/-- A reference `resolve` (7.1) over a registry. -/
def refResolve (vdr : Vdr) : ResolveFn := fun did opts =>
  if !isDid did then resolveError "invalidDid" else
  match vdr.lookup did with
  | none => resolveError "notFound"
  | some st =>
    match selectVersion st.versions opts with
    | none => resolveError "notFound"
    | some (i, v) =>
      { didResolutionMetadata := {}, didDocument := some v.doc,
        didDocumentMetadata := docMetaFor st i v }

/-- The supported representations of the reference `resolveRepresentation`. -/
def supportedMediaTypes : List String := [mtJson, mtJsonLd]

def resolveReprError (e : String) : ResolveReprResult :=
  { didResolutionMetadata := { error := some e }, didDocumentStream := "", didDocumentMetadata := {} }

/-- 7.1.1 `accept`, defaulting to JSON-LD. -/
def acceptOf (opts : Metadata) : String :=
  match metaGet opts "accept" with
  | some (.string a) => a
  | _ => mtJsonLd

/-- The representation-specific entries stored with the selected version. -/
def rseOf (vdr : Vdr) (did : String) (opts : Metadata) : Rse :=
  match vdr.lookup did with
  | some st => match selectVersion st.versions opts with
    | some (_, v) => v.rse
    | none => []
  | none => []

/-- Produce the representation `mt` of a resolved document. -/
def reprStep (P : Params) (doc : Value) (mt : String) (rse : Rse) (dm : DocMeta) : ResolveReprResult :=
  if !supportedMediaTypes.contains mt then resolveReprError "representationNotSupported" else
  match produceFor P mt doc rse with
  | .ok (j, ct) =>
    if ct = mt then
      { didResolutionMetadata := { contentType := some ct }, didDocumentStream := j.print,
        didDocumentMetadata := dm }
    else resolveReprError "representationNotSupported"
  | .error _ => resolveReprError "representationNotSupported"

/-- A reference `resolveRepresentation` (7.1): resolve, then produce the representation
named by `accept` (7.1.1 "The DID resolver implementation SHOULD use this value to determine
the representation ... if such a representation is supported and available"; otherwise the
error `representationNotSupported` of 7.1.2).  Without `accept`, JSON-LD. -/
def refResolveRepr (P : Params) (vdr : Vdr) : ResolveReprFn := fun did opts =>
  let r := refResolve vdr did opts
  match r.didResolutionMetadata.error, r.didDocument with
  | some e, _ => resolveReprError e
  | none, none => resolveReprError "notFound"
  | none, some doc => reprStep P doc (acceptOf opts) (rseOf vdr did opts) r.didDocumentMetadata

/-! ## 3.2.1 DID parameters and a reference dereferencer -/

/-- Split a query into `name=value` pairs (on `&`, then on the first `=`).  Modelling
choice: values are taken as they appear (not percent-decoded; Observation 6). -/
def splitOn (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | d :: r => if d = c then [] :: splitOn c r else
    match splitOn c r with
    | x :: xs => (d :: x) :: xs
    | [] => [[d]]

def parseParams : Option (List Char) → List (String × String)
  | none => []
  | some q => (splitOn '&' q).map (fun kv =>
      (String.ofList (kv.takeWhile (· != '=')), String.ofList ((kv.dropWhile (· != '=')).drop 1)))

def paramGet (ps : List (String × String)) (k : String) : Option String :=
  (ps.find? (fun p => p.1 == k)).map (·.2)

/-- 3.2.1 value rules of the common DID parameters: `service`, `versionId`, `hl`: "MUST be an
ASCII string"; `relativeRef`: "MUST be an ASCII string and MUST use percent-encoding for
certain characters as specified in RFC3986 Section 2.1"; `versionTime`: "MUST be an ASCII
string which is a valid XML datetime value ... normalized to UTC 00:00:00 and without
sub-second decimal precision".  Other parameters are unconstrained ("Implementers as well as
DID method specification authors might use additional DID parameters"). -/
def paramOk (p : String × String) : Bool :=
  if p.1 == "service" || p.1 == "versionId" || p.1 == "hl" then isAscii p.2
  else if p.1 == "relativeRef" then isAscii p.2 && pctOk (fun c => uriPlain c && c != '%') p.2.toList
  else if p.1 == "versionTime" then isAscii p.2 && isNormalizedDateTime p.2
  else true

/-- The resolution options derived from the DID parameters `versionId` / `versionTime`. -/
def versionOpts (ps : List (String × String)) : Metadata :=
  ((paramGet ps "versionId").map (fun v => ("versionId", Value.string v))).toList ++
  ((paramGet ps "versionTime").map (fun v => ("versionTime", Value.string v))).toList

/-- The first string of a `serviceEndpoint` value. -/
def endpointUrl : Value → Option String
  | .string s => some s
  | .set vs => vs.findSome? Value.asString?
  | _ => none

/-- Choose the content other than the whole DID document.  Path: method-specific
(`pathDeref`, a parameter, 3.2 "path semantics can be specified by DID Methods").  `service`
(with `relativeRef`): the service whose `id` is the parameter value or `did#value`, its
endpoint URL, the `relativeRef` resolved against it (RFC 3986 5), and the DID URL's
fragment.  A fragment alone: the verification method or service whose `id` is the DID plus
the fragment (Section 3.2 Fragment, 5.2.2). -/
def selectOther (P : Params) (pathDeref : DidUrlParts → Value → Option Content)
    (u : DidUrlParts) (ps : List (String × String)) (doc : Value) : Except String Content :=
  if !u.path.isEmpty then
    match pathDeref u doc with
    | some c => .ok c
    | none => .error "notFound"
  else match paramGet ps "service" with
  | some sv =>
    match (serviceById doc sv).orElse (fun _ => serviceById doc (u.did ++ "#" ++ sv)) with
    | none => .error "notFound"
    | some s =>
      match (s.get? "serviceEndpoint").bind endpointUrl with
      | none => .error "notFound"
      | some ep =>
        let base := match paramGet ps "relativeRef" with
          | some rr => resolveRef ep rr
          | none => ep
        let full := match u.fragment with
          | some f => String.ofList (recompose { parseRef base.toList with fragment := some f })
          | none => base
        .ok (.url full)
  | none =>
    match u.fragment with
    | some f =>
      let target := u.did ++ "#" ++ String.ofList f
      match (findVMIn P doc target).orElse (fun _ => serviceById doc target) with
      | some m => .ok (.resource m)
      | none => .error "notFound"
    | none => .error "notFound"

/-- Choose the content once the DID document is resolved: the DID document itself (with
its document metadata as content metadata) when the DID URL has no path, no `service`
parameter and no fragment; otherwise `selectOther` (content metadata empty). -/
def selectContent (P : Params) (pathDeref : DidUrlParts → Value → Option Content)
    (u : DidUrlParts) (ps : List (String × String)) (doc : Value) (cm : Metadata) :
    Except String (Content × Metadata) :=
  if u.path.isEmpty && (paramGet ps "service").isNone && u.fragment.isNone then
    .ok (.document doc, cm)
  else match selectOther P pathDeref u ps doc with
    | .ok c => .ok (c, [])
    | .error e => .error e

/-- After resolution of the DID of the DID URL. -/
def derefResolved (P : Params) (pathDeref : DidUrlParts → Value → Option Content)
    (u : DidUrlParts) (ps : List (String × String)) (r : ResolveResult) :
    Except String (Content × Metadata) :=
  match r.didResolutionMetadata.error, r.didDocument with
  | some e, _ => .error e
  | none, none => .error "notFound"
  | none, some doc => selectContent P pathDeref u ps doc r.didDocumentMetadata.toMetadata

/-- The core of the reference dereferencer: an error code or the content and its metadata.
The DID parameters `versionId` / `versionTime` are passed to `resolve`; DID parameter values
that break 3.2.1 give `invalidDidUrl` (modelling choice). -/
def derefCore (P : Params) (R : ResolveFn) (pathDeref : DidUrlParts → Value → Option Content)
    (url : String) : Except String (Content × Metadata) :=
  match didUrlParts? url with
  | none => .error "invalidDidUrl"
  | some u =>
    if (parseParams u.query).all paramOk then
      derefResolved P pathDeref u (parseParams u.query) (R u.did (versionOpts (parseParams u.query)))
    else .error "invalidDidUrl"

/-- A reference `dereference` (7.2) built on any `resolve`.  `contentType`: the JSON-LD
media type for DID documents (7.2.2 SHOULD). -/
def refDeref (P : Params) (R : ResolveFn) (pathDeref : DidUrlParts → Value → Option Content) :
    DerefFn := fun url _ =>
  match derefCore P R pathDeref url with
  | .error e =>
    let e' := if isKeyword e then e else "notFound"
    { dereferencingMetadata := { error := some e' }, contentStream := none, contentMetadata := [] }
  | .ok (c, cm) =>
    { dereferencingMetadata :=
        { contentType := match c with | .document _ => some mtJsonLd | _ => none },
      contentStream := some c, contentMetadata := cm }

end Owl2Verify.SemWeb.Full.DidCore
