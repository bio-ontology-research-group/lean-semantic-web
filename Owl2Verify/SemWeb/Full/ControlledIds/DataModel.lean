import Owl2Verify.SemWeb.Full.ControlledIds.Multibase
import Owl2Verify.SemWeb.Full.ControlledIds.Json
/-!
# Controlled Identifiers v1.0, Section 2: the data model, and 1.3 conformance

* 2.1 controlled identifier documents: `id` (2.1.1), `controller` (2.1.2), `alsoKnownAs`
  (2.1.3), `service` (2.1.4);
* 2.2 verification methods, 2.2.1 verification material, 2.2.2 Multikey, 2.2.3 JsonWebKey,
  2.2.4 embedded and referenced methods;
* 2.3 verification relationships (2.3.1 to 2.3.5);
* the checks return lists of `Violation`s; a document conforms when the list is empty;
* 1.3 conformance classes and conforming processors (`ConformingProcessor`,
  `refProcessor_conforming`);
* the SHOULD-level advice that can be checked, as warnings (`Warning`).
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds

/-! ## 2.3 verification relationship names -/

/-- 2.3 "The following sections define several useful verification relationships": 2.3.1
`authentication`, 2.3.2 `assertionMethod`, 2.3.3 `keyAgreement`, 2.3.4
`capabilityInvocation`, 2.3.5 `capabilityDelegation`.  "A controlled identifier document MAY
include any of these, or other properties, to express a specific verification relationship"
(`other`). -/
inductive VerificationRelationship where
  | authentication
  | assertionMethod
  | keyAgreement
  | capabilityInvocation
  | capabilityDelegation
  | other (name : String)
  deriving DecidableEq, Repr

namespace VerificationRelationship

/-- The property name of the relationship. -/
def name : VerificationRelationship → String
  | .authentication => "authentication"
  | .assertionMethod => "assertionMethod"
  | .keyAgreement => "keyAgreement"
  | .capabilityInvocation => "capabilityInvocation"
  | .capabilityDelegation => "capabilityDelegation"
  | .other n => n

/-- The five relationships this document defines. -/
def defined : List VerificationRelationship :=
  [.authentication, .assertionMethod, .keyAgreement, .capabilityInvocation,
   .capabilityDelegation]

end VerificationRelationship

/-! ## Violations -/

/-- The MUST-level requirements of Section 2 that a value can break.  The constructor
comments give the section and the requirement. -/
inductive Violation where
  /-- The document (or a method, or a service) is not a map. -/
  | notAMap (where_ : String)
  /-- A map with a key twice (INFRA maps; JSON objects of a conforming document). -/
  | duplicateKey (where_ : String)
  /-- 2.1.1 "A controlled identifier document MUST contain an id value in the topmost map." -/
  | missingId
  /-- 2.1.1 "The value of id property MUST be a string that conforms to the rules in the URL
  Standard." -/
  | idNotUrl
  /-- 2.1.2 "If present, its value MUST be a string or a set of strings, each of which
  conforms to the rules in the URL Standard." -/
  | controllerBad
  /-- 2.1.3 "If present, its value MUST be a set where each item in the set is a URI
  conforming to [RFC3986]." -/
  | alsoKnownAsBad
  /-- 2.1.4 "If present, the associated value MUST be a set of services, where each service
  is described by a map." -/
  | serviceNotSet
  /-- 2.1.4 "Each service map MUST contain id ..." (strict reading only, see Observations). -/
  | serviceMissingId (index : Nat)
  /-- 2.1.4 id: "If present, its value MUST be a URL conforming to URL Standard." -/
  | serviceIdNotUrl (index : Nat)
  /-- 2.1.4 "A conforming document MUST NOT include multiple service entries with the same
  id." -/
  | duplicateServiceId (id : String)
  /-- 2.1.4 "The type property is REQUIRED." -/
  | serviceMissingType (index : Nat)
  /-- 2.1.4 type: "Its value MUST be a string or a set of strings." -/
  | serviceTypeBad (index : Nat)
  /-- 2.1.4 "The serviceEndpoint property is REQUIRED." -/
  | serviceMissingEndpoint (index : Nat)
  /-- 2.1.4 "MUST be a single string, a single map, or a set composed of one or more strings
  and/or maps. Each string value MUST be a valid URL". -/
  | serviceEndpointBad (index : Nat)
  /-- 2.2 "If present, the value MUST be a set of verification methods, where each
  verification method is expressed using a map." -/
  | verificationMethodNotSet
  /-- 2.2 "The verification method map MUST include the id ..."; id "MUST be a string that
  conforms to the [URL] syntax". -/
  | vmIdBad (vm : String)
  /-- 2.2 type "MUST be a string that references exactly one verification method type". -/
  | vmTypeBad (vm : String)
  /-- 2.2 controller "MUST be a string that conforms to the [URL] syntax" (and is required). -/
  | vmControllerBad (vm : String)
  /-- 2.2 expires "If provided, it MUST be an [XMLSCHEMA11-2] dateTimeStamp string". -/
  | vmExpiresBad (vm : String)
  /-- 2.2 revoked "If present, it MUST be an [XMLSCHEMA11-2] dateTimeStamp string". -/
  | vmRevokedBad (vm : String)
  /-- 2.2 "MUST include ... specific verification material properties that are determined by
  the value of type". -/
  | vmNoMaterial (vm : String)
  /-- 2.2.1 "A verification method MUST NOT contain multiple verification material
  properties for the same material." -/
  | vmMultipleMaterial (vm : String)
  /-- 2.2.2 publicKeyMultibase / secretKeyMultibase "MUST be a Multibase encoded value", and
  the Multikey table rows (header, base-58-btc, length). -/
  | multikeyBad (vm : String) (prop : String)
  /-- 2.2.3 publicKeyJwk / secretKeyJwk "MUST be a map representing a JSON Web Key that
  conforms to [RFC7517]". -/
  | jwkBad (vm : String) (prop : String)
  /-- 2.2.3 "The map MUST NOT include any members of the private information class, such as
  d"; "MUST NOT contain any property marked as "Private" or "Secret" in any registry". -/
  | jwkPrivateMember (vm : String) (member : String)
  /-- 2.2.3 secretKeyJwk "MUST NOT be used if the data structure containing it is public". -/
  | secretKeyJwkPublic (vm : String)
  /-- 2.3.x "If present, its value MUST be a set of one or more verification methods. Each
  verification method MAY be embedded or referenced." -/
  | relationshipNotSet (rel : String)
  /-- 2.3.x / 2.2.4: a referenced method is "a URL string"; an embedded one a verification
  method map. -/
  | relationshipEntryBad (rel : String)
  deriving DecidableEq, Repr

/-! ## 2.2 verification methods -/

/-- The verification method types (with material properties) of the parameters. -/
def vmMaterialProps (p : Params) (ty : String) : Option (List String) :=
  (p.vmTypes.find? (fun e => e.1 == ty)).map (·.2)

/-- Every material property known for any type. -/
def allMaterialProps (p : Params) : List String := p.vmTypes.flatMap (·.2)

/-- 2.2.1 "for the same material": a material property carries public or secret material.
Properties named `secretKey...` carry secret material, all others public material. -/
def isSecretMaterialProp (prop : String) : Bool := "secretKey".toList.isPrefixOf prop.toList

/-- 2.2.2 checks on the Multikey material properties. -/
def checkMultikeyMaterial (p : Params) (vmId : String) (vm : Value) : List Violation :=
  let pub := match vm.get? "publicKeyMultibase" with
    | none => []
    | some (.str s) =>
      if inMultibaseLexicalSpaceWith p.otherBases s && checkMultikeyPublic [] s then []
      else [.multikeyBad vmId "publicKeyMultibase"]
    | some _ => [.multikeyBad vmId "publicKeyMultibase"]
  let sec := match vm.get? "secretKeyMultibase" with
    | none => []
    | some (.str s) =>
      if inMultibaseLexicalSpaceWith p.otherBases s && checkMultikeySecret [] s then []
      else [.multikeyBad vmId "secretKeyMultibase"]
    | some _ => [.multikeyBad vmId "secretKeyMultibase"]
  pub ++ sec

/-- 2.2.3 checks on the JsonWebKey material properties. -/
def checkJwkMaterial (p : Params) (vmId : String) (vm : Value) : List Violation :=
  let pub := match vm.get? "publicKeyJwk" with
    | none => []
    | some jwk =>
      (if jwk.isObj && p.isJwk jwk then [] else [.jwkBad vmId "publicKeyJwk"]) ++
      ((p.privateJwkMembers.filter jwk.has).map (fun m => .jwkPrivateMember vmId m))
  let sec := match vm.get? "secretKeyJwk" with
    | none => []
    | some jwk =>
      (if jwk.isObj && p.isJwk jwk then [] else [.jwkBad vmId "secretKeyJwk"]) ++
      (if p.isPublic then [.secretKeyJwkPublic vmId] else [])
  pub ++ sec

/-- 2.2 the verification method map: `id`, `type`, `controller` (required), `expires` and
`revoked` (optional), the material properties determined by `type` (2.2.1), with the
type-specific rules of 2.2.2 and 2.2.3.  A method "MAY include additional properties".
Material properties of a different type than the method's are read as "verification
material properties" too, so they count for the "same material" rule; they are not
otherwise checked (the document does not forbid them; see Observations). -/
def checkVm (p : Params) (vm : Value) : List Violation :=
  if !vm.isObj then [.notAMap "verification method"] else
  let vmId := (vm.getStr? "id").getD ""
  let dup := if vm.keysUnique then [] else [.duplicateKey ("verification method " ++ vmId)]
  let idV := match vm.get? "id" with
    | some (.str s) => if p.isUrl s then [] else [.vmIdBad vmId]
    | _ => [.vmIdBad vmId]
  let (tyV, mats) := match vm.get? "type" with
    | some (.str t) =>
      match vmMaterialProps p t with
      | some ms => (([] : List Violation), ms)
      | none => ([.vmTypeBad vmId], [])
    | _ => ([.vmTypeBad vmId], [])
  let ctlV := match vm.get? "controller" with
    | some (.str s) => if p.isUrl s then [] else [.vmControllerBad vmId]
    | _ => [.vmControllerBad vmId]
  let expV := match vm.get? "expires" with
    | none => []
    | some (.str s) => if isDateTimeStamp s then [] else [.vmExpiresBad vmId]
    | some _ => [.vmExpiresBad vmId]
  let revV := match vm.get? "revoked" with
    | none => []
    | some (.str s) => if isDateTimeStamp s then [] else [.vmRevokedBad vmId]
    | some _ => [.vmRevokedBad vmId]
  let present := (allMaterialProps p).filter vm.has
  let matV :=
    if tyV.isEmpty && !(mats.any vm.has) then [.vmNoMaterial vmId] else []
  let multV :=
    if (present.filter isSecretMaterialProp).length > 1 ||
       (present.filter (fun m => !isSecretMaterialProp m)).length > 1
    then [.vmMultipleMaterial vmId] else []
  let typeV := match vm.getStr? "type" with
    | some "Multikey" => checkMultikeyMaterial p vmId vm
    | some "JsonWebKey" => checkJwkMaterial p vmId vm
    | _ => []
  dup ++ idV ++ tyV ++ ctlV ++ expV ++ revV ++ matV ++ multV ++ typeV

/-- 1.3 "A conforming verification method is any concrete expression of the data model that
follows the relevant normative requirements in Sections 2.2 Verification Methods and 4." -/
def conformingVm (p : Params) (vm : Value) : Bool := (checkVm p vm).isEmpty

/-! ## 2.1.4 services -/

/-- 2.1.4 serviceEndpoint: "a single string, a single map, or a set composed of one or more
strings and/or maps. Each string value MUST be a valid URL". -/
def serviceEndpointOk (p : Params) : Value → Bool
  | .str s => p.isUrl s
  | .obj _ => true
  | v@(.arr _) => isNonEmptySetOf (fun x => match x with
      | .str s => p.isUrl s
      | .obj _ => true
      | _ => false) v
  | _ => false

/-- 2.1.4 type of a service: "a string or a set of strings". -/
def stringOrSetOfStrings (ok : String → Bool) : Value → Bool
  | .str s => ok s
  | v => isSetOf (fun x => match x with | .str s => ok s | _ => false) v

/-- 2.1.4 one service map.  `strictId`: read "Each service map MUST contain id, type, and
serviceEndpoint properties" literally; otherwise follow "The id property is OPTIONAL"
(see Observations). -/
def checkService (p : Params) (strictId : Bool) (i : Nat) (s : Value) : List Violation :=
  if !s.isObj then [.notAMap "service"] else
  (if s.keysUnique then [] else [.duplicateKey "service"]) ++
  (match s.get? "id" with
   | none => if strictId then [.serviceMissingId i] else []
   | some (.str u) => if p.isUrl u then [] else [.serviceIdNotUrl i]
   | some _ => [.serviceIdNotUrl i]) ++
  (match s.get? "type" with
   | none => [.serviceMissingType i]
   | some t => if stringOrSetOfStrings (fun _ => true) t then [] else [.serviceTypeBad i]) ++
  (match s.get? "serviceEndpoint" with
   | none => [.serviceMissingEndpoint i]
   | some e => if serviceEndpointOk p e then [] else [.serviceEndpointBad i])

/-- Indexed list. -/
def enumFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | n, x :: r => (n, x) :: enumFrom (n + 1) r

/-- First repeated string of a list. -/
def firstDup : List String → Option String
  | [] => none
  | x :: r => if r.contains x then some x else firstDup r

/-- 2.1.4 the `service` property. -/
def checkServices (p : Params) (strictId : Bool) : Option Value → List Violation
  | none => []
  | some v@(.arr xs) =>
    (if isSetOf (fun _ => true) v && xs.all Value.isObj then [] else [.serviceNotSet]) ++
    ((enumFrom 0 xs).flatMap (fun (i, s) => checkService p strictId i s)) ++
    (match firstDup (xs.filterMap (fun s => s.getStr? "id")) with
     | some d => [.duplicateServiceId d]
     | none => [])
  | some _ => [.serviceNotSet]

/-! ## 2.3 verification relationships and 2.2.4 references -/

/-- 2.2.4 / 2.3.x: an entry of a relationship is either a reference ("a URL string") or an
embedded verification method map. -/
def relationshipEntryOk (p : Params) : Value → Bool
  | .str s => p.isUrl s
  | vm@(.obj _) => conformingVm p vm
  | _ => false

/-- 2.3.x "If present, its value MUST be a set of one or more verification methods. Each
verification method MAY be embedded or referenced." -/
def checkRelationship (p : Params) (rel : String) : Option Value → List Violation
  | none => []
  | some v =>
    match v with
    | .arr xs =>
      (if isNonEmptySetOf (fun _ => true) v then [] else [.relationshipNotSet rel]) ++
      (if xs.all (relationshipEntryOk p) then [] else [.relationshipEntryBad rel]) ++
      (xs.filter Value.isObj).flatMap (checkVm p)
    | _ => [.relationshipNotSet rel]

/-! ## 2.1 the controlled identifier document -/

/-- 2.1.2 controller: "a string or a set of strings, each of which conforms to the rules in
the URL Standard". -/
def checkController (p : Params) : Option Value → List Violation
  | none => []
  | some v => if stringOrSetOfStrings p.isUrl v then [] else [.controllerBad]

/-- 2.1.3 alsoKnownAs: "a set where each item in the set is a URI conforming to
[RFC3986]". -/
def checkAlsoKnownAs (p : Params) : Option Value → List Violation
  | none => []
  | some v =>
    if isSetOf (fun x => match x with | .str s => p.isUri s | _ => false) v then []
    else [.alsoKnownAsBad]

/-- 2.2 the `verificationMethod` property. -/
def checkVerificationMethods (p : Params) : Option Value → List Violation
  | none => []
  | some v@(.arr xs) =>
    (if isSetOf Value.isObj v then [] else [.verificationMethodNotSet]) ++ xs.flatMap (checkVm p)
  | some _ => [.verificationMethodNotSet]

/-- Section 2 checks on a controlled identifier document.  `rels` are the relationship
property names in use (the five defined ones by default; "or other properties"). -/
def checkDocumentWith (p : Params) (strictServiceId : Bool) (rels : List String)
    (doc : Value) : List Violation :=
  if !doc.isObj then [.notAMap "document"] else
  (if doc.keysUnique then [] else [.duplicateKey "document"]) ++
  (match doc.get? "id" with
   | none => [.missingId]
   | some (.str s) => if p.isUrl s then [] else [.idNotUrl]
   | some _ => [.idNotUrl]) ++
  checkController p (doc.get? "controller") ++
  checkAlsoKnownAs p (doc.get? "alsoKnownAs") ++
  checkServices p strictServiceId (doc.get? "service") ++
  checkVerificationMethods p (doc.get? "verificationMethod") ++
  rels.flatMap (fun r => checkRelationship p r (doc.get? r))

/-- The default reading: optional service ids, the five defined relationships. -/
def checkDocument (p : Params) (doc : Value) : List Violation :=
  checkDocumentWith p false (VerificationRelationship.defined.map (·.name)) doc

/-- 1.3 "A conforming controlled identifier document is any concrete expression of the data
model that follows the relevant normative requirements in Sections 2. Data Model and 4.
Contexts and Vocabularies."  (Section 4 states no requirement on documents; its
requirements are on processors, see `Vocab`.) -/
def conformingCid (p : Params) (doc : Value) : Bool := (checkDocument p doc).isEmpty

/-- 1.3 "A conforming document is either a conforming controlled identifier document, or a
conforming verification method." -/
def conformingDocument (p : Params) (v : Value) : Bool := conformingCid p v || conformingVm p v

/-! ## 1.3 conforming processors -/

/-- 1.3 "A conforming processor is any algorithm realized as software and/or hardware that
generates and/or consumes a conforming document according to the relevant normative
statements in Section 3. Algorithms. Conforming processors MUST produce errors when
non-conforming documents are consumed."  A consumer is a function to `Except`; the
Section 3 part is the algorithms of `Algorithms`. -/
structure Processor (α : Type) where
  consume : Value → Except (List Violation) α

/-- The error duty of a conforming processor. -/
def ConformingProcessor {α : Type} (p : Params) (P : Processor α) : Prop :=
  ∀ v, conformingDocument p v = false → ∃ e, P.consume v = .error e

/-- A reference processor: accept exactly the conforming documents. -/
def refProcessor (p : Params) : Processor Value where
  consume v :=
    if conformingDocument p v then .ok v
    else .error (checkDocument p v ++ checkVm p v)

theorem refProcessor_conforming (p : Params) : ConformingProcessor p (refProcessor p) := by
  intro v h
  exact ⟨checkDocument p v ++ checkVm p v, by simp [refProcessor, h]⟩

/-- The reference processor accepts every conforming document unchanged. -/
theorem refProcessor_accepts (p : Params) (v : Value) (h : conformingDocument p v = true) :
    (refProcessor p).consume v = .ok v := by
  simp [refProcessor, h]

/-! ## SHOULD-level advice that can be checked -/

/-- Warnings for SHOULD / RECOMMENDED statements. -/
inductive Warning where
  /-- 2 "The controlled identifier document SHOULD contain verification relationships". -/
  | noVerificationRelationship
  /-- 2.2.3 "the OPTIONAL alg property ... SHOULD be included". -/
  | jwkNoAlg (vm : String)
  /-- 2.2.3 "if present, the kid value SHOULD match, or be included in, the id property of
  the encapsulating JsonWebKey object, as part of the path, query, or fragment of the
  URL" (the `kid` occurs in the id after its scheme and authority). -/
  | jwkKidNotInId (vm : String)
  deriving DecidableEq, Repr

/-- Does `needle` occur in `hay`? -/
def isInfixL (needle hay : List Char) : Bool :=
  match hay with
  | [] => needle.isEmpty
  | _ :: r => needle.isPrefixOf hay || isInfixL needle r

/-- The part of a URL after its scheme and authority, that is its path, query and fragment:
drop `scheme://`, then everything up to the first `/`, `?` or `#`.  A string without `://`
is taken as having no authority (all of it is path, query and fragment). -/
def urlPathQueryFragment (u : List Char) : List Char :=
  let rec afterScheme : List Char → Option (List Char)
    | ':' :: '/' :: '/' :: r => some r
    | _ :: r => afterScheme r
    | [] => none
  match afterScheme u with
  | none => u
  | some r => r.dropWhile (fun c => c != '/' && c != '?' && c != '#')

/-- Warnings of one verification method. -/
def vmWarnings (vm : Value) : List Warning :=
  let vmId := (vm.getStr? "id").getD ""
  match vm.getStr? "type", vm.get? "publicKeyJwk" with
  | some "JsonWebKey", some jwk =>
    (if jwk.has "alg" then [] else [.jwkNoAlg vmId]) ++
    (match jwk.getStr? "kid" with
     | some k => if isInfixL k.toList (urlPathQueryFragment vmId.toList) then [] else [.jwkKidNotInId vmId]
     | none => [])
  | _, _ => []

/-- All verification method maps of a document (in `verificationMethod` and embedded in the
defined relationships). -/
def allVmMaps (doc : Value) : List Value :=
  let items (k : String) : List Value := match doc.get? k with
    | some (.arr xs) => xs.filter Value.isObj
    | _ => []
  items "verificationMethod" ++ VerificationRelationship.defined.flatMap (fun r => items r.name)

/-- The SHOULD-level warnings of a document. -/
def documentWarnings (doc : Value) : List Warning :=
  (if VerificationRelationship.defined.any (fun r => doc.has r.name) then []
   else [.noVerificationRelationship]) ++
  (allVmMaps doc).flatMap vmWarnings

/-! ## SHOULD-level advice with delegated registries and RFC 7638 -/

/-- Further SHOULD / RECOMMENDED statements, whose checks need another document. -/
inductive AdviceWarning where
  /-- 2.1.4 "the service type and its associated properties SHOULD be registered in the
  Verifiable Credential Extensions". -/
  | serviceTypeUnregistered (ty : String)
  /-- 2.3 "any such properties used SHOULD be registered in the list of DID Document Property
  Extensions". -/
  | relationshipUnregistered (name : String)
  /-- 2.2.3 "RECOMMENDED that verification methods that use JWKs ... use the value of kid as
  their fragment identifier". -/
  | jwkKidNotFragment (vm : String)
  /-- 2.2.3 "RECOMMENDED that JWK kid values are set to the JWK Thumbprint [RFC7638] using
  the SHA-256 hash function of the public key". -/
  | jwkKidNotThumbprint (vm : String)
  deriving DecidableEq, Repr

/-- 2.1.4: the service types (strings) of a document's `service` set. -/
def serviceTypes (doc : Value) : List String :=
  match doc.get? "service" with
  | some (.arr xs) => xs.flatMap (fun s => match s.get? "type" with
      | some (.str t) => [t]
      | some (.arr ts) => ts.filterMap (fun t => match t with | .str x => some x | _ => none)
      | _ => [])
  | _ => []

/-- 2.1.4 and 2.3: the unregistered service types of a document, and the unregistered
verification relationship properties among `rels`.  `serviceTypeRegistered` stands for the
Verifiable Credential Extensions [VC-EXTENSIONS], `propertyRegistered` for the DID Document
Property Extensions [DID-EXTENSIONS-PROPERTIES]. -/
def registryWarnings (serviceTypeRegistered propertyRegistered : String → Bool)
    (rels : List String) (doc : Value) : List AdviceWarning :=
  ((serviceTypes doc).filter (fun t => !serviceTypeRegistered t)).map .serviceTypeUnregistered ++
  ((rels.filter (fun r => doc.has r)).filter (fun r =>
      !(VerificationRelationship.defined.map (·.name)).contains r && !propertyRegistered r)).map
    .relationshipUnregistered

/-- The text after the first `#` of an id (the fragment); none without `#`. -/
def idFragment (id : String) : Option String :=
  match id.toList.dropWhile (fun c => c != '#') with
  | [] => none
  | _ :: r => some (String.ofList r)

/-- RFC 4648 section 5, base64url without padding (the encoding RFC 7638 uses; not the
big-number conversion of 3.1, see Observation 4). -/
def b64urlAlphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

def b64urlNoPad : List Nat → List Char
  | a :: b :: c :: r =>
    let n := a * 65536 + b * 256 + c
    [b64urlAlphabet[n / 262144 % 64]!, b64urlAlphabet[n / 4096 % 64]!,
     b64urlAlphabet[n / 64 % 64]!, b64urlAlphabet[n % 64]!] ++ b64urlNoPad r
  | [a, b] =>
    let n := a * 65536 + b * 256
    [b64urlAlphabet[n / 262144 % 64]!, b64urlAlphabet[n / 4096 % 64]!,
     b64urlAlphabet[n / 64 % 64]!]
  | [a] =>
    let n := a * 65536
    [b64urlAlphabet[n / 262144 % 64]!, b64urlAlphabet[n / 4096 % 64]!]
  | [] => []

theorem b64url_rfc4648_vectors :
    String.ofList (b64urlNoPad ("f".toList.map Char.toNat)) = "Zg" ∧
    String.ofList (b64urlNoPad ("fo".toList.map Char.toNat)) = "Zm8" ∧
    String.ofList (b64urlNoPad ("foo".toList.map Char.toNat)) = "Zm9v" ∧
    String.ofList (b64urlNoPad ("foobar".toList.map Char.toNat)) = "Zm9vYmFy" := by decide

/-- JSON string with the escapes of RFC 8259 section 7 for `"` and `\`. -/
def jsonQuote (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap (fun c =>
    if c == '"' then ['\\', '"'] else if c == '\\' then ['\\', '\\'] else [c])) ++ "\""

/-- RFC 7638 section 3.2: the required members of a public JWK by `kty`, in lexicographic
order (`EC`: crv, kty, x, y; `RSA`: e, kty, n; `OKP`: crv, kty, x). -/
def thumbprintMembers : String → Option (List String)
  | "EC" => some ["crv", "kty", "x", "y"]
  | "RSA" => some ["e", "kty", "n"]
  | "OKP" => some ["crv", "kty", "x"]
  | _ => none

/-- RFC 7638 section 3: the UTF-8 octets of the JSON object holding only the required
members, in lexicographic order, with no whitespace. -/
def thumbprintInput (jwk : Value) : Option (List Nat) := do
  let kty ← jwk.getStr? "kty"
  let ms ← thumbprintMembers kty
  let parts ← ms.mapM (fun m => (jwk.getStr? m).map (fun v => jsonQuote m ++ ":" ++ jsonQuote v))
  pure (("{" ++ ",".intercalate parts ++ "}").toUTF8.data.toList.map (·.toNat))

/-- The JWK Thumbprint with SHA-256 (`sha256` is the delegated hash function of [RFC6234]),
as the base64url string. -/
def jwkThumbprint (sha256 : List Nat → List Nat) (jwk : Value) : Option String :=
  (thumbprintInput jwk).map (fun b => String.ofList (b64urlNoPad (sha256 b)))

/-- The two RECOMMENDED statements of 2.2.3 about `kid`, for one verification method. -/
def kidAdvice (sha256 : List Nat → List Nat) (vm : Value) : List AdviceWarning :=
  let vmId := (vm.getStr? "id").getD ""
  match vm.getStr? "type", vm.get? "publicKeyJwk" with
  | some "JsonWebKey", some jwk =>
    match jwk.getStr? "kid" with
    | none => []
    | some k =>
      (if idFragment vmId == some k then [] else [.jwkKidNotFragment vmId]) ++
      (if jwkThumbprint sha256 jwk == some k then [] else [.jwkKidNotThumbprint vmId])
  | _, _ => []

theorem thumbprintInput_shape :
    ((thumbprintInput (.obj [("kty", .str "OKP"), ("kid", .str "k"), ("x", .str "AB"),
        ("crv", .str "Ed25519")])).map (fun b => String.ofList (b.map (fun n => Char.ofNat n))))
      = some "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"AB\"}" := by decide +kernel

end Owl2Verify.SemWeb.Full.ControlledIds
