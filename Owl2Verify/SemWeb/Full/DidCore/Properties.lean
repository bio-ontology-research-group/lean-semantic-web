import Owl2Verify.SemWeb.Full.DidCore.Rfc3986
import Owl2Verify.SemWeb.Full.DidCore.DataModel
/-!
# DID Core v1.0, Section 5: core properties

Every MUST of Section 5 about the shape of a DID document is a check in `checkDocument`,
which returns the list of violated rules (`Violation`); a document conforms (1.4 "conforming
DID document") iff the list is empty.  The specifications Section 5 delegates (RFC 3986 URIs
and their normalisation, RFC 7517 JSON Web Keys and the JWK "Private" parameter class,
MULTIBASE, the verification method types and verification material of the DID
Specification Registries) are fields of `Params`, with approximate defaults.

The semantic part of Section 5 (5.1.2 controllers, 5.1.3 `alsoKnownAs`, 5.2.2 embedding and
referencing, 5.3 verification relationships and revocation) is given as functions on
documents, with cryptographic verification a parameter (`Crypto`).
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## Parameters -/

/-- Base58 alphabet (used by the default multibase check). -/
def isBase58 (c : Char) : Bool :=
  (isDIGIT c && c != '0') || ('A' ≤ c && c ≤ 'Z' && c != 'I' && c != 'O') ||
  ('a' ≤ c && c ≤ 'z' && c != 'l')

/-- What Section 5 delegates to other documents. -/
structure Params where
  /-- "a URI conforming to [RFC3986]" (5.1.3, 5.4) -/
  isUri : String → Bool := uriApprox
  /-- "normalized according to the Normalization and Comparison rules in RFC3986 and to any
  normalization rules in its applicable URI scheme specification" (5.4 `serviceEndpoint`) -/
  uriNormalized : String → Bool := syntaxNormalized
  /-- "a map representing a JSON Web Key that conforms to [RFC7517]" (5.2.1) -/
  jwkValid : List (String × Value) → Bool := fun kvs => kvs.any (·.1 == "kty")
  /-- "\"d\", or any other members of the private information class as described in
  Registration Template" (5.2.1): the JWK parameters of class Private in the IANA JSON Web Key
  Parameters registry -/
  jwkPrivate : List String := ["d", "p", "q", "dp", "dq", "qi", "oth", "k"]
  /-- "a string representation of a [MULTIBASE] encoded public key" (5.2.1); default: the
  base58btc prefix `z` followed by base58 characters -/
  multibaseKey : String → Bool := fun s =>
    match s.toList with
    | 'z' :: r => !r.isEmpty && r.all isBase58
    | _ => false
  /-- "a string that references exactly one verification method type" (5.2) -/
  vmTypeOk : String → Bool := fun s => !s.isEmpty
  /-- the verification material properties: "Examples of verification material properties
  are publicKeyJwk or publicKeyMultibase" (5.2.1); `publicKeyBase58` is in the registry and
  used by Examples 21 and 32 -/
  materialProps : List String := ["publicKeyJwk", "publicKeyMultibase", "publicKeyBase58"]
  /-- "multiple verification material properties for the same material" (5.2.1): whether two
  distinct material properties express the same material (registry knowledge; by default any two
  do, as `publicKeyJwk` and `publicKeyMultibase` both express the public key) -/
  sameMaterial : String → String → Bool := fun _ _ => true
  /-- "specific verification material properties that are determined by the value of type"
  (5.2): which material properties a type admits -/
  materialFor : String → List String := fun _ =>
    ["publicKeyJwk", "publicKeyMultibase", "publicKeyBase58"]
  /-- verification relationship properties: the five of 5.3 "or other properties" (5.3) -/
  relationships : List String :=
    ["authentication", "assertionMethod", "keyAgreement", "capabilityInvocation",
     "capabilityDelegation"]

/-- The five verification relationships defined in 5.3.1 to 5.3.5. -/
def coreRelationships : List String :=
  ["authentication", "assertionMethod", "keyAgreement", "capabilityInvocation",
   "capabilityDelegation"]

/-- The DID document properties of the first table of Section 5. -/
def coreDocumentProperties : List String :=
  ["id", "alsoKnownAs", "controller", "verificationMethod"] ++ coreRelationships ++ ["service"]

/-! ## Violations -/

/-- The rules of Sections 4 and 5 a document can violate. -/
inductive Violation where
  /-- Section 4: the document is "a map of entries" -/
  | notAMap
  /-- Section 4: INFRA map / set constraints (no duplicate keys, no duplicate set items) -/
  | notWellFormed
  /-- 5.1.1 `id` "MUST exist in the root map" -/
  | idMissing
  /-- 5.1.1 `id` "MUST be a string that conforms to the rules in 3.1" -/
  | idNotDid
  /-- 5.1.3 "the value MUST be a set" -/
  | alsoKnownAsNotSet
  /-- 5.1.3 "each item in the set is a URI conforming to [RFC3986]" -/
  | alsoKnownAsItemNotUri
  /-- 5.1.2 "a string or a set of strings that conform to the rules in 3.1" -/
  | controllerInvalid
  /-- 5.2 "MUST be a set of verification methods" -/
  | vmNotSet
  /-- 5.2 "each verification method is expressed using a map" -/
  | vmNotMap
  /-- 5.2 "The verification method map MUST include the id" -/
  | vmIdMissing
  /-- 5.2 `id` "MUST be a string that conforms to the rules in Section 3.2" -/
  | vmIdNotDidUrl
  /-- 5.2 the map MUST include `type` -/
  | vmTypeMissing
  /-- 5.2 `type` "MUST be a string that references exactly one verification method type" -/
  | vmTypeInvalid
  /-- 5.2 the map MUST include `controller` -/
  | vmControllerMissing
  /-- 5.2 `controller` "MUST be a string that conforms to the rules in 3.1" -/
  | vmControllerNotDid
  /-- 5.2 the map MUST include "specific verification material properties that are
  determined by the value of type" -/
  | vmMaterialMissing
  /-- 5.2.1 "MUST NOT contain multiple verification material properties for the same
  material" -/
  | vmMultipleMaterial
  /-- 5.2.1 `publicKeyJwk` "MUST be a map" -/
  | jwkNotMap
  /-- 5.2.1 the map "representing a JSON Web Key that conforms to [RFC7517]" -/
  | jwkInvalid
  /-- 5.2.1 "The map MUST NOT contain \"d\", or any other members of the private information
  class" -/
  | jwkPrivateMember
  /-- 5.2.1 `publicKeyMultibase` "MUST be a string representation of a [MULTIBASE] encoded
  public key" -/
  | multibaseInvalid
  /-- 5.3.x "MUST be a set" -/
  | relNotSet (rel : String)
  /-- 5.3.x "a set of one or more verification methods" -/
  | relEmpty (rel : String)
  /-- 5.3.x each item is an embedded verification method map or a DID URL string -/
  | relItemInvalid (rel : String)
  /-- 5.4 "MUST be a set of services" -/
  | serviceNotSet
  /-- 5.4 "each service is described by a map" -/
  | serviceNotMap
  /-- 5.4 "Each service map MUST contain id" -/
  | serviceIdMissing
  /-- 5.4 `id` "MUST be a URI conforming to [RFC3986]" -/
  | serviceIdNotUri
  /-- 5.4 `type` present and "a string or a set of strings" -/
  | serviceTypeInvalid
  /-- 5.4 `serviceEndpoint` present and "a string, a map, or a set composed of one or more
  strings and/or maps", strings "valid URIs ... and normalized" -/
  | serviceEndpointInvalid
  /-- 5.4 "A conforming consumer MUST produce an error if it detects multiple service
  entries with the same id" -/
  | serviceDuplicateId
  deriving DecidableEq, Repr

/-! ## Checks -/

section Checks

variable (P : Params)

/-- The DID of the document (5.1.1: "The id property only denotes the DID of the DID subject
when it is present in the topmost map"). -/
def docId (doc : Value) : String :=
  match doc.get? "id" with
  | some (.string s) => s
  | _ => ""

/-- 3.2.2: URL values in a DID document are read after relative DID URL resolution against
the document's DID (modelling choice: Observation 5). -/
def absUrl (did : String) (v : String) : String := absolutize did v

/-- 5.1.2 `controller`: "a string or a set of strings that conform to the rules in 3.1". -/
def controllerOk : Value → Bool
  | .string s => isDid s
  | .set vs => vs.all (fun v => match v with | .string s => isDid s | _ => false)
  | _ => false

/-- 5.2.1 `publicKeyJwk`. -/
def checkJwk : Value → List Violation
  | .map kvs =>
    (if P.jwkValid kvs then [] else [.jwkInvalid]) ++
    (if kvs.any (fun p => P.jwkPrivate.contains p.1) then [.jwkPrivateMember] else [])
  | _ => [.jwkNotMap]

/-- 5.2, 5.2.1: one verification method map. -/
def checkVM (did : String) (v : Value) : List Violation :=
  match v with
  | .map _ =>
    (match v.get? "id" with
      | none => [.vmIdMissing]
      | some (.string s) => if isDidUrl (absUrl did s) then [] else [.vmIdNotDidUrl]
      | some _ => [.vmIdNotDidUrl]) ++
    (match v.get? "type" with
      | none => [.vmTypeMissing]
      | some (.string t) =>
        (if P.vmTypeOk t then [] else [.vmTypeInvalid]) ++
        (if (P.materialFor t).any v.has then [] else [.vmMaterialMissing])
      | some _ => [.vmTypeInvalid]) ++
    (match v.get? "controller" with
      | none => [.vmControllerMissing]
      | some (.string s) => if isDid s then [] else [.vmControllerNotDid]
      | some _ => [.vmControllerNotDid]) ++
    (let ps := P.materialProps.filter v.has
     if ps.any (fun a => ps.any (fun b => a != b && P.sameMaterial a b)) then [.vmMultipleMaterial]
     else []) ++
    (match v.get? "publicKeyJwk" with
      | none => []
      | some j => checkJwk P j) ++
    (match v.get? "publicKeyMultibase" with
      | none => []
      | some (.string s) => if P.multibaseKey s then [] else [.multibaseInvalid]
      | some _ => [.multibaseInvalid])
  | _ => [.vmNotMap]

/-- 5.2 `verificationMethod`. -/
def checkVerificationMethod (did : String) : Value → List Violation
  | .set vs => vs.flatMap (checkVM P did)
  | _ => [.vmNotSet]

/-- 5.3.1 to 5.3.5: "If present, the associated value MUST be a set of one or more
verification methods.  Each verification method MAY be embedded or referenced."  A reference
is a DID URL string (the first table of Section 5). -/
def checkRelationship (did rel : String) : Value → List Violation
  | .set vs =>
    (if vs.isEmpty then [.relEmpty rel] else []) ++
    vs.flatMap (fun v => match v with
      | .string s => if isDidUrl (absUrl did s) then [] else [.relItemInvalid rel]
      | .map _ => checkVM P did v
      | _ => [.relItemInvalid rel])
  | _ => [.relNotSet rel]

/-- 5.4 `serviceEndpoint`: "a string, a map, or a set composed of one or more strings and/or
maps.  All string values MUST be valid URIs conforming to [RFC3986] and normalized". -/
def endpointOk : Value → Bool
  | .string s => P.isUri s && P.uriNormalized s
  | .map _ => true
  | .set vs => !vs.isEmpty && vs.all (fun v => match v with
      | .string s => P.isUri s && P.uriNormalized s
      | .map _ => true
      | _ => false)
  | _ => false

/-- 5.4 `type`: "a string or a set of strings". -/
def serviceTypeOk : Value → Bool
  | .string _ => true
  | .set vs => vs.all Value.isString
  | _ => false

/-- 5.4: one service map. -/
def checkService (did : String) (v : Value) : List Violation :=
  match v with
  | .map _ =>
    (match v.get? "id" with
      | none => [.serviceIdMissing]
      | some (.string s) => if P.isUri (absUrl did s) then [] else [.serviceIdNotUri]
      | some _ => [.serviceIdNotUri]) ++
    (match v.get? "type" with
      | some t => if serviceTypeOk t then [] else [.serviceTypeInvalid]
      | none => [.serviceTypeInvalid]) ++
    (match v.get? "serviceEndpoint" with
      | some e => if endpointOk P e then [] else [.serviceEndpointInvalid]
      | none => [.serviceEndpointInvalid])
  | _ => [.serviceNotMap]

/-- The absolutised `id`s of the services. -/
def serviceIds (did : String) (vs : List Value) : List String :=
  vs.filterMap (fun v => match v.get? "id" with
    | some (.string s) => some (absUrl did s)
    | _ => none)

/-- 5.4 `service`, including the uniqueness of service `id`s. -/
def checkServices (did : String) : Value → List Violation
  | .set vs =>
    vs.flatMap (checkService P did) ++
    (if noDupBy (· == ·) (serviceIds did vs) then [] else [.serviceDuplicateId])
  | _ => [.serviceNotSet]

/-- An optional property: check only if present. -/
def ifPresent (doc : Value) (k : String) (f : Value → List Violation) : List Violation :=
  match doc.get? k with
  | none => []
  | some v => f v

/-- Sections 4 and 5: all violations of a DID document (data model). -/
def checkDocument (doc : Value) : List Violation :=
  if !doc.isMap then [.notAMap] else
  let did := docId doc
  (if doc.wf then [] else [.notWellFormed]) ++
  (match doc.get? "id" with
    | none => [.idMissing]
    | some (.string s) => if isDid s then [] else [.idNotDid]
    | some _ => [.idNotDid]) ++
  ifPresent doc "alsoKnownAs" (fun v => match v with
    | .set vs => if vs.all (fun x => match x with | .string s => P.isUri s | _ => false) then []
                 else [.alsoKnownAsItemNotUri]
    | _ => [.alsoKnownAsNotSet]) ++
  ifPresent doc "controller" (fun v => if controllerOk v then [] else [.controllerInvalid]) ++
  ifPresent doc "verificationMethod" (checkVerificationMethod P did) ++
  P.relationships.flatMap (fun rel => ifPresent doc rel (checkRelationship P did rel)) ++
  ifPresent doc "service" (checkServices P did)

/-- 1.4 "A conforming DID document is any concrete expression of the data model described in
this specification which complies with the relevant normative statements in 4. Data Model
and 5. Core Properties." -/
def conformingDocument (doc : Value) : Bool := (checkDocument P doc).isEmpty

end Checks

/-! ## Semantics of the core properties -/

section Semantics

variable (P : Params)

/-- 5.1.2: the DIDs expressed by `controller` ("its value expresses one or more DIDs"). -/
def controllers (doc : Value) : List String :=
  match doc.get? "controller" with
  | some (.string s) => [s]
  | some (.set vs) => vs.filterMap Value.asString?
  | _ => []

/-- 5.1.3: the identifiers asserted by `alsoKnownAs`. -/
def alsoKnownAs (doc : Value) : List String :=
  match doc.get? "alsoKnownAs" with
  | some (.set vs) => vs.filterMap Value.asString?
  | _ => []

/-- 5.1.3 Note: "Applications might choose to consider two identifiers related by
alsoKnownAs to be equivalent if the alsoKnownAs relationship is reciprocated in the reverse
direction" (`docs` gives the DID document of a DID, when there is one). -/
def akaReciprocated (docs : String → Option Value) (doc : Value) (u : String) : Bool :=
  (alsoKnownAs doc).contains u &&
    (match docs u with
     | some d => (alsoKnownAs d).contains (docId doc)
     | none => false)

/-- 5.2.2: an item of a verification relationship is embedded (a map) or included by
reference (a URL string). -/
inductive RelItem where
  | embedded (vm : Value)
  | reference (url : String)
  deriving Repr

def relItems (doc : Value) (rel : String) : List RelItem :=
  match doc.get? rel with
  | some (.set vs) => vs.filterMap (fun v => match v with
      | .map _ => some (.embedded v)
      | .string s => some (.reference s)
      | _ => none)
  | _ => []

/-- The absolutised `id` of a verification method map. -/
def vmIdOf (did : String) (vm : Value) : Option String :=
  match vm.get? "id" with
  | some (.string s) => some (absUrl did s)
  | _ => none

/-- All verification method maps of a document: the `verificationMethod` set and the maps
embedded in verification relationships. -/
def allVMs (doc : Value) : List Value :=
  (match doc.get? "verificationMethod" with
    | some v => v.items.filter Value.isMap
    | none => []) ++
  P.relationships.flatMap (fun rel =>
    (relItems doc rel).filterMap (fun i => match i with | .embedded v => some v | _ => none))

/-- 5.2.2 "This is done by dereferencing the URL and searching the resulting resource for a
verification method map with an id property whose value matches the URL", inside one
document. -/
def findVMIn (doc : Value) (url : String) : Option Value :=
  (allVMs P doc).find? (fun vm => vmIdOf (docId doc) vm == some url)

/-- 5.2.2 with the dereferencing step: the URL's DID is resolved (`docs`, a parameter: DID
resolution, Section 7) unless it is the DID of the current document ("from elsewhere in the
DID document or from another DID document"). -/
def findVM (docs : String → Option Value) (doc : Value) (url : String) : Option Value :=
  match didUrlParts? url with
  | none => none
  | some u =>
    if u.did == docId doc then findVMIn P doc url
    else match docs u.did with
      | some d => findVMIn P d url
      | none => none

/-- 5.3: the absolutised identifiers of the verification methods associated with
relationship `rel`. -/
def relIds (doc : Value) (rel : String) : List String :=
  (relItems doc rel).filterMap (fun i => match i with
    | .embedded v => vmIdOf (docId doc) v
    | .reference s => some (absUrl (docId doc) s))

/-- Cryptographic verification, a parameter ("cryptography as parameters"). -/
structure Crypto where
  verify : (vm : Value) → (message : String) → (proof : String) → Bool

/-- 5.3 "It is up to a verifier to ascertain the validity of a verification attempt by
checking that the verification method used is contained in the appropriate verification
relationship property of the DID Document": a proof made for purpose `rel` with the
verification method `url` is accepted iff the method is associated with `rel` in the
subject's document, can be found (5.2.2), and the proof verifies with it. -/
def verifyFor (C : Crypto) (docs : String → Option Value) (doc : Value) (rel url msg proof : String) : Bool :=
  (relIds doc rel).contains url &&
    (match findVM P docs doc url with
     | some vm => C.verify vm msg proof
     | none => false)

/-- 5.3 "Verification methods that are not associated with a particular verification
relationship cannot be used for that verification relationship." -/
theorem verifyFor_requires_relationship (C : Crypto) (docs : String → Option Value) (doc : Value)
    (rel url msg proof : String) (h : verifyFor P C docs doc rel url msg proof = true) :
    (relIds doc rel).contains url = true := by
  unfold verifyFor at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- 5.3 "If a referenced verification method is not in the latest DID Document used to
dereference it, then that verification method is considered invalid or revoked." -/
def revoked (docs : String → Option Value) (latest : Value) (url : String) : Bool :=
  (findVM P docs latest url).isNone

theorem revoked_not_verified (C : Crypto) (docs : String → Option Value) (latest : Value)
    (rel url msg proof : String) (h : revoked P docs latest url = true) :
    verifyFor P C docs latest rel url msg proof = false := by
  unfold revoked at h
  unfold verifyFor
  cases hf : findVM P docs latest url with
  | none => simp
  | some _ => rw [hf] at h; cases h

/-- 5.1.2 "Any verification methods contained in the DID documents for those DIDs SHOULD be
accepted as authoritative, such that proofs that satisfy those verification methods are to be
considered equivalent to proofs provided by the DID subject." -/
def controllerVMs (docs : String → Option Value) (doc : Value) : List Value :=
  (controllers doc).flatMap (fun c => match docs c with
    | some d => allVMs P d
    | none => [])

/-- A proof accepted on behalf of the subject through a controller (5.1.2, SHOULD). -/
def controllerProofAccepted (C : Crypto) (docs : String → Option Value) (doc : Value)
    (msg proof : String) : Bool :=
  (controllerVMs P docs doc).any (fun vm => C.verify vm msg proof)

/-- 5.4: the service with a given (absolutised) id. -/
def serviceById (doc : Value) (sid : String) : Option Value :=
  match doc.get? "service" with
  | some v => v.items.find? (fun s => match s.get? "id" with
      | some (.string x) => absUrl (docId doc) x == sid
      | _ => false)
  | none => none

end Semantics

end Owl2Verify.SemWeb.Full.DidCore
