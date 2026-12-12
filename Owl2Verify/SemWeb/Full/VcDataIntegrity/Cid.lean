import Owl2Verify.SemWeb.Full.VcDataIntegrity.Multibase

/-!
# Controlled Identifiers v1.0: the parts Data Integrity refers to

Data Integrity 1.0 refers to Controlled Identifiers v1.0 [CID] for controlled identifier
documents (DI 1.4 "controlled identifier document"), verification methods and their
retrieval (DI 2.1 `verificationMethod`, 5.9, 5.10), Multibase and Multikey (see
`Multibase.lean`).  This file transcribes CID sections 2.1 to 2.3 (the document data model,
as a list of violated requirements), 3.3 Retrieve Verification Method, 3.4 Fragment
Resolution, 3.5 Processing Errors and 4.1 to 4.2.1 (vocabulary, context, context injection).

Delegated syntax and network access are fields of `CidEnv`.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity

/-- Parameters of the controlled identifier algorithms (all delegated to other documents). -/
structure CidEnv where
  /-- "conforms to the rules in the URL Standard" (approximation by default). -/
  isUrl : String → Bool := approxIsUrl
  /-- "a URI conforming to [RFC3986]" (for `alsoKnownAs`). -/
  isUri : String → Bool := approxIsUrl
  /-- Parsing a URL "according to the rules of the URL scheme": `none` if it is not a valid
  URL, otherwise the primary resource identifier and the fragment identifier (with its
  leading `#`, empty if there is none). -/
  parseUrl : String → Option (String × String) :=
    fun s => if approxIsUrl s then some (splitFragment s) else none
  /-- "the absolute URL value" of a reference relative to a base URL. -/
  absolutize : String → String → String :=
    fun base ref => if startsWith ref "#" then base ++ ref else ref
  /-- "a JSON Web Key that conforms to [RFC7517]" (approximation: an object with `kty`). -/
  isJwk : Json → Bool := fun j => j.isObj && ((j.get? "kty").bind Json.asStr?).isSome
  /-- Members of the JWK private information class and "Private" or "Secret" registry
  entries ("including d"). -/
  privateJwkMembers : List String := ["d", "p", "q", "dp", "dq", "qi", "oth", "k"]
  /-- Verification method types known to the implementation besides `Multikey` and
  `JsonWebKey` (extension point). -/
  extraVmTypes : List String := []
  /-- Dereferencing a primary resource with dereferencing options (CID 3.3 step 4). -/
  dereference : String → Json → Option Json := fun _ _ => none

/-! ## CID 2.1 to 2.3: requirements on a controlled identifier document -/

/-- One normative requirement of CID 2.1 to 2.3 that a document can violate. -/
inductive CidReq where
  /-- 2.1.1 "A controlled identifier document MUST contain an id value in the topmost map." -/
  | idMissing
  /-- 2.1.1 "The value of id property MUST be a string that conforms to the rules in the URL
  Standard." -/
  | idNotUrl
  /-- 2.1.2 controller: "its value MUST be a string or a set of strings, each of which conforms
  to the rules in the URL Standard." -/
  | controllerInvalid
  /-- 2.1.3 alsoKnownAs: "its value MUST be a set where each item in the set is a URI". -/
  | alsoKnownAsInvalid
  /-- 2.1.4 service: "the associated value MUST be a set of services, where each service is
  described by a map." -/
  | serviceNotSetOfMaps
  /-- 2.1.4 service `id`: "If present, its value MUST be a URL". -/
  | serviceIdNotUrl
  /-- 2.1.4 "A conforming document MUST NOT include multiple service entries with the same id." -/
  | serviceIdDuplicate
  /-- 2.1.4 type "is REQUIRED. Its value MUST be a string or a set of strings." -/
  | serviceTypeInvalid
  /-- 2.1.4 serviceEndpoint "is REQUIRED ... a single string, a single map, or a set composed of
  one or more strings and/or maps. Each string value MUST be a valid URL". -/
  | serviceEndpointInvalid
  /-- 2.2 verificationMethod: "the value MUST be a set of verification methods, where each
  verification method is expressed using a map." -/
  | vmNotSetOfMaps
  /-- 2.2 id, type, controller requirements of a verification method map (see `vmReqs`). -/
  | vmInvalid
  /-- 2.3 a verification relationship value: "MUST be a set of one or more verification
  methods. Each verification method MAY be embedded or referenced." -/
  | relationshipInvalid
  deriving DecidableEq, Repr

/-- Requirements on one verification method map (CID 2.2, 2.2.1 to 2.2.3). -/
inductive VmReq where
  /-- "The value of the id property for a verification method MUST be a string that conforms
  to the [URL] syntax." -/
  | idNotUrl
  /-- "The value of the type property MUST be a string that references exactly one
  verification method type." -/
  | typeInvalid
  /-- "The value of the controller property MUST be a string that conforms to the [URL]
  syntax." -/
  | controllerNotUrl
  /-- expires "If provided, it MUST be an [XMLSCHEMA11-2] dateTimeStamp string". -/
  | expiresInvalid
  /-- revoked "If present, it MUST be an [XMLSCHEMA11-2] dateTimeStamp string". -/
  | revokedInvalid
  /-- 2.2.1 "A verification method MUST NOT contain multiple verification material properties
  for the same material." -/
  | multipleMaterial
  /-- 2.2.2 publicKeyMultibase / secretKeyMultibase: "its value MUST be a Multibase encoded
  value". -/
  | multibaseInvalid
  /-- 2.2.3 publicKeyJwk: "MUST be a map representing a JSON Web Key that conforms to
  [RFC7517]. The map MUST NOT include any members of the private information class". -/
  | publicJwkInvalid
  /-- 2.2.3 secretKeyJwk: "MUST be a map representing a JSON Web Key". -/
  | secretJwkInvalid
  deriving DecidableEq, Repr

/-- A value that is "a set of strings" (an array of strings). -/
def isSetOfStrings (p : String → Bool) : Json → Bool
  | .arr xs => xs.all (fun x => match x with | .str s => p s | _ => false)
  | _ => false

/-- A value that is "a string or a set of strings". -/
def isStringOrSet (p : String → Bool) : Json → Bool
  | .str s => p s
  | j => isSetOfStrings p j

/-- The verification method types defined by CID ("This specification defines the types
JsonWebKey ... and Multikey"). -/
def cidVmTypes : List String := ["Multikey", "JsonWebKey"]

/-- Violations of the requirements on a verification method map. -/
def vmReqs (env : CidEnv) (vm : Json) : List VmReq :=
  let str? (k : String) : Option String := (vm.get? k).bind Json.asStr?
  let opt (k : String) (p : Json → Bool) (r : VmReq) : List VmReq :=
    match vm.get? k with | some v => if p v then [] else [r] | none => []
  let isDts : Json → Bool := fun v => match v with | .str s => isDateTimeStamp s | _ => false
  let isMb : Json → Bool := fun v => match v with | .str s => isMultibase s | _ => false
  (match str? "id" with | some s => if env.isUrl s then [] else [.idNotUrl] | none => [.idNotUrl])
  ++ (match str? "type" with
      | some t => if (cidVmTypes ++ env.extraVmTypes).contains t then [] else [.typeInvalid]
      | none => [.typeInvalid])
  ++ (match str? "controller" with
      | some s => if env.isUrl s then [] else [.controllerNotUrl] | none => [.controllerNotUrl])
  ++ opt "expires" isDts .expiresInvalid
  ++ opt "revoked" isDts .revokedInvalid
  ++ (if vm.has "publicKeyJwk" && vm.has "publicKeyMultibase" then [.multipleMaterial] else [])
  ++ (if vm.has "secretKeyJwk" && vm.has "secretKeyMultibase" then [.multipleMaterial] else [])
  ++ opt "publicKeyMultibase" isMb .multibaseInvalid
  ++ opt "secretKeyMultibase" isMb .multibaseInvalid
  ++ opt "publicKeyJwk"
      (fun v => env.isJwk v && !(v.keys.any (fun k => env.privateJwkMembers.contains k)))
      .publicJwkInvalid
  ++ opt "secretKeyJwk" env.isJwk .secretJwkInvalid

/-- "a conforming verification method" (CID 3.3 step 8). -/
def isConformingVm (env : CidEnv) (vm : Json) : Bool := vm.isObj && (vmReqs env vm).isEmpty

/-- The verification relationship properties of CID 2.3.1 to 2.3.5. -/
def relationshipNames : List String :=
  ["authentication", "assertionMethod", "keyAgreement", "capabilityInvocation",
   "capabilityDelegation"]

/-- Requirements on a service map (CID 2.1.4). -/
def serviceOk (env : CidEnv) (s : Json) : List CidReq :=
  let endpointOk : Json → Bool := fun v =>
    match v with
    | .str u => env.isUrl u
    | .obj _ => true
    | .arr xs => !xs.isEmpty && xs.all (fun x => match x with
        | .str u => env.isUrl u | .obj _ => true | _ => false)
    | _ => false
  (match s.get? "id" with
   | some (.str u) => if env.isUrl u then [] else [.serviceIdNotUrl]
   | some _ => [.serviceIdNotUrl]
   | none => [])
  ++ (match s.get? "type" with
      | some t => if isStringOrSet (fun _ => true) t then [] else [.serviceTypeInvalid]
      | none => [.serviceTypeInvalid])
  ++ (match s.get? "serviceEndpoint" with
      | some e => if endpointOk e then [] else [.serviceEndpointInvalid]
      | none => [.serviceEndpointInvalid])

/-- All violated requirements of CID 2.1 to 2.3 for a document.  Modelling note on 2.1.4: the
`service` text says both "Each service map MUST contain id, type, and serviceEndpoint" and,
for `id`, "The id property is OPTIONAL"; the second (and Example 6, a service without `id`)
is followed (Observation 13). -/
def cidReqs (env : CidEnv) (doc : Json) : List CidReq :=
  (match doc.get? "id" with
   | some (.str s) => if env.isUrl s then [] else [.idNotUrl]
   | some _ => [.idNotUrl]
   | none => [.idMissing])
  ++ (match doc.get? "controller" with
      | some c => if isStringOrSet env.isUrl c then [] else [.controllerInvalid]
      | none => [])
  ++ (match doc.get? "alsoKnownAs" with
      | some a => if isSetOfStrings env.isUri a then [] else [.alsoKnownAsInvalid]
      | none => [])
  ++ (match doc.get? "service" with
      | some (.arr ss) =>
        if ss.all Json.isObj then
          let ids := ss.filterMap (fun s => (s.get? "id").bind Json.asStr?)
          ss.flatMap (serviceOk env) ++ (if ids.eraseDups.length == ids.length then [] else [.serviceIdDuplicate])
        else [.serviceNotSetOfMaps]
      | some _ => [.serviceNotSetOfMaps]
      | none => [])
  ++ (match doc.get? "verificationMethod" with
      | some (.arr vs) =>
        if vs.all Json.isObj then (if vs.all (isConformingVm env) then [] else [.vmInvalid])
        else [.vmNotSetOfMaps]
      | some _ => [.vmNotSetOfMaps]
      | none => [])
  ++ relationshipNames.flatMap (fun r =>
      match doc.get? r with
      | some (.arr xs) =>
        if !xs.isEmpty && xs.all (fun x => match x with
              | .str u => env.isUrl u || startsWith u "#"
              | .obj _ => isConformingVm env x
              | _ => false) then [] else [.relationshipInvalid]
      | some _ => [.relationshipInvalid]
      | none => [])

/-- "a conforming controlled identifier document" (CID 3.3 step 5). -/
def isConformingCid (env : CidEnv) (doc : Json) : Bool := doc.isObj && (cidReqs env doc).isEmpty

/-! ## CID 2.1.1 canonical URL -/

/-- 2.1.1: "The returned document's base identifier MUST be the same as the canonical URL; if
it is anything else, then the returned document is not an authoritative controlled identifier
document". -/
def isAuthoritative (canonicalUrl : String) (doc : Json) : Bool :=
  (doc.get? "id").bind Json.asStr? == some canonicalUrl

/-! ## CID 3.5 Processing Errors -/

/-- The error types of CID 3.5. -/
inductive CidError where
  | INVALID_VERIFICATION_METHOD_URL
  | INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID
  | INVALID_CONTROLLED_IDENTIFIER_DOCUMENT
  | INVALID_VERIFICATION_METHOD
  | INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD
  deriving DecidableEq, Repr

/-- "The type value of the error object MUST be a URL that starts with the value
https://w3id.org/security# and ends with the value in the section listed below." -/
def CidError.typeUrl : CidError → String
  | .INVALID_VERIFICATION_METHOD_URL => "https://w3id.org/security#INVALID_VERIFICATION_METHOD_URL"
  | .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID =>
    "https://w3id.org/security#INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID"
  | .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT =>
    "https://w3id.org/security#INVALID_CONTROLLED_IDENTIFIER_DOCUMENT"
  | .INVALID_VERIFICATION_METHOD => "https://w3id.org/security#INVALID_VERIFICATION_METHOD"
  | .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD =>
    "https://w3id.org/security#INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD"

/-! ## CID 3.4 Fragment Resolution -/

/-- Pre-order search of every map in a list of JSON values (a work list) for an `id` in
`targets`; `fuel` bounds the number of steps. -/
def findIdMap (targets : List String) : Nat → List Json → Option Json
  | 0, _ => none
  | _, [] => none
  | n + 1, j :: rest =>
    match j with
    | .obj kvs =>
      match j.get? "id" with
      | some (.str s) => if targets.contains s then some j else findIdMap targets n (kvs.map (·.2) ++ rest)
      | _ => findIdMap targets n (kvs.map (·.2) ++ rest)
    | .arr xs => findIdMap targets n (xs ++ rest)
    | _ => findIdMap targets n rest

/-- CID 3.4 Fragment Resolution: "Let canonicalDocumentUrl be the value of document.id. Let
fullyQualifiedFragment be the value of canonicalDocumentUrl with fragmentIdentifier appended
to it. Recursively process every map in document checking to see if it has an id value that
is equal to fullyQualifiedFragment or fragmentIdentifier. If a match is found, set
documentFragment to the matched map and stop recursively processing."
Modelling notes: the fragment identifier is taken with its leading `#` (otherwise appending it
to the canonical URL does not give a URL with a fragment; Observation 14); the search is
pre-order, first match wins (the order is not specified); at most 100000 steps. -/
def fragmentResolution (document : Json) (fragmentIdentifier : String) : Option Json :=
  let canonicalDocumentUrl := ((document.get? "id").bind Json.asStr?).getD ""
  let fullyQualifiedFragment := canonicalDocumentUrl ++ fragmentIdentifier
  findIdMap [fullyQualifiedFragment, fragmentIdentifier] 100000 [document]

/-! ## CID 3.3 Retrieve Verification Method -/

/-- Does a verification relationship array refer to the method, by reference or by value? -/
def associatedWith (env : CidEnv) (base vmIdentifier : String) (rel : Json) : Bool :=
  rel.items.any (fun x => match x with
    | .str u => env.absolutize base u == vmIdentifier
    | .obj _ => match (x.get? "id").bind Json.asStr? with
      | some i => env.absolutize base i == vmIdentifier
      | none => false
    | _ => false)

/-- CID 3.3 Retrieve Verification Method.  Inputs: `vmIdentifier`, `verificationRelationship`,
dereferencing `options`; output a verification method or an error.  Step 7 ("dereferencing the
vmFragment from the controllerDocument according to the rules of the media type") uses
`resolveFragment`, by default 3.4 Fragment Resolution. -/
def retrieveVerificationMethod (env : CidEnv)
    (resolveFragment : Json → String → Option Json := fragmentResolution)
    (vmIdentifier verificationRelationship : String) (options : Json) : Except CidError Json := do
  -- 1. "If vmIdentifier is not a valid URL, an error MUST be raised"
  let some (controllerDocumentUrl, vmFragment) := env.parseUrl vmIdentifier
    | .error .INVALID_VERIFICATION_METHOD_URL
  -- 4. "Let controllerDocument be the result of dereferencing controllerDocumentUrl"
  let some controllerDocument := env.dereference controllerDocumentUrl options
    | .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT
  -- 5. "If controllerDocument is not a conforming controlled identifier document"
  if !isConformingCid env controllerDocument then .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT
  -- 6. "If controllerDocument.id does not match the controllerDocumentUrl"
  if !isAuthoritative controllerDocumentUrl controllerDocument then
    .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID
  -- 7. dereference the fragment
  let some verificationMethod := resolveFragment controllerDocument vmFragment
    | .error .INVALID_VERIFICATION_METHOD
  -- 8. "If verificationMethod is not a conforming verification method"
  if !isConformingVm env verificationMethod then .error .INVALID_VERIFICATION_METHOD
  let vmId := ((verificationMethod.get? "id").bind Json.asStr?).getD ""
  let vmController := ((verificationMethod.get? "controller").bind Json.asStr?).getD ""
  -- 9. "If the absolute URL value of verificationMethod.id does not equal vmIdentifier"
  if env.absolutize controllerDocumentUrl vmId != vmIdentifier then .error .INVALID_VERIFICATION_METHOD
  -- 10. "If the absolute URL value of verificationMethod.controller does not equal
  --     controllerDocumentUrl"
  if env.absolutize controllerDocumentUrl vmController != controllerDocumentUrl then
    .error .INVALID_VERIFICATION_METHOD
  -- 11. association with the verification relationship array
  let rel := (controllerDocument.get? verificationRelationship).getD (.arr [])
  if !associatedWith env controllerDocumentUrl vmIdentifier rel then
    .error .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD
  -- 12.
  pure verificationMethod

/-! ## CID 4.1, 4.2, 4.2.1 -/

/-- 4.1: "For any TERM, the relevant URL is of the form https://w3id.org/security#TERM". -/
def securityTermUrl (term : String) : String := "https://w3id.org/security#" ++ term

/-- 4.2: the CID context URL and its SHA2-256 digest. -/
def cidContextUrl : String := "https://www.w3.org/ns/cid/v1"
def cidContextDigest : String := "ea216ecc1cb02cd39b693dba2250141e270ba0bf95890be107dd9a9e8e43de85"

/-- 4.2.1 Context Injection: "if an @context property is not provided in the document or the
terms used in the document are not mapped by existing values in the @context property,
implementations MUST inject or append an @context property with a value of
https://www.w3.org/ns/cid/v1".  `termsMapped` (whether the existing contexts map the terms)
is a parameter (JSON-LD processing). -/
def cidInjectContext (termsMapped : Json → Bool) (doc : Json) : Json :=
  match doc.get? "@context" with
  | none => doc.set "@context" (.str cidContextUrl)
  | some c =>
    if termsMapped doc then doc
    else doc.set "@context" (.arr (c.items ++ [.str cidContextUrl]))

end Owl2Verify.SemWeb.Full.VcDataIntegrity
