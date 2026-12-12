import Owl2Verify.SemWeb.Full.Vcalm.Issuing
/-!
# VCALM v1.0: requesting a presentation (3.4), presenting (3.5), unknown proof types (D.1)

* 3.4.1 the verifiable presentation request (VPR): `query`, `domain`, `challenge`,
  `acceptedEncryption` (with the encrypted-response format).
* 3.4.2 Query By Example: `credentialQuery` members, the three forms of `acceptedIssuers`
  items, `acceptedCryptosuites`, `acceptedEnvelopes`, and a matching relation between a
  credential and a query (from the note "Any field included in a Query By Example is a
  required field").
* 3.4.3 DID Authentication: query format and response format.
* 3.4.4 Authorization Capability Request (example-level structure only).
* 3.4.5 logical operations: same `group` = AND, different groups = OR, missing group = one
  shared undefined group.
* 3.5.1, 3.5.2: derive credential and create presentation (proof option defaults).
* D.1: proofs not understood are removed before presentation.
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

/-! ## 3.4.1 Verifiable presentation request -/

/-- The queries of a VPR as a list: "The value MUST be one or more maps" (one map or an array
of maps). -/
def vprQueries (vpr : Json) : List Json :=
  match vpr.get? "query" with
  | some q => q.items
  | none => []

/-- 3.4.1 `query`: "A REQUIRED property ... The value MUST be one or more maps where each map
MUST define a type property with an associated string value." -/
def vprQueryOk (vpr : Json) : Bool :=
  match vpr.get? "query" with
  | some (.obj kvs) => (Json.obj kvs).str? "type" |>.isSome
  | some (.arr qs) => !qs.isEmpty && qs.all (fun q => q.isObj && (q.str? "type").isSome)
  | _ => false

/-- 3.4.1 `domain` and `challenge`: "An OPTIONAL string". -/
def vprOptionalStringsOk (vpr : Json) : Bool :=
  (match vpr.get? "domain" with | some d => d.isStr | none => true) &&
  (match vpr.get? "challenge" with | some c => c.isStr | none => true)

/-- The JWK members that carry private key material (RFC 7518 6.2.2, 6.3.2 and 6.4.1; copied
from that RFC, which the document delegates to). -/
def jwkPrivateMembers : List String := ["d", "p", "q", "dp", "dq", "qi", "oth", "k"]

/-- 3.4.1 `acceptedEncryption`: "required: A REQUIRED boolean ... jwks: A REQUIRED array of one
or more public JSON Web Keys ... Private key material MUST NOT be included." -/
def acceptedEncryptionOk (ae : Json) : Bool :=
  (ae.bool? "required").isSome &&
  (match ae.get? "jwks" with
   | some (.arr ks) => !ks.isEmpty && ks.all (fun k => k.isObj &&
       jwkPrivateMembers.all (fun m => !k.has m))
   | _ => false)

/-- A well-formed VPR (3.4.1). -/
def vprOk (vpr : Json) : Bool :=
  vpr.isObj && vprQueryOk vpr && vprOptionalStringsOk vpr &&
  (match vpr.get? "acceptedEncryption" with | some ae => acceptedEncryptionOk ae | none => true)

/-- 3.4.1: "the holder expresses the result as an EnvelopedVerifiablePresentation (or an
EnvelopedVerifiableCredential inside a presentation) whose id is a data: URL [RFC2397] with
media type application/jwt carrying a JSON Web Encryption [RFC7516] compact serialization.  An
encrypted JWT compact serialization consists of five dot-delimited segments." -/
def jweCompactShape (s : String) : Bool := (splitS '.' s).length == 5

def encryptedEnvelopeOk (env : Json) : Bool :=
  (env.str? "type" == some "EnvelopedVerifiablePresentation" ||
   env.str? "type" == some "EnvelopedVerifiableCredential") &&
  match env.str? "id" with
  | some i => startsWith i "data:application/jwt," &&
      jweCompactShape (String.ofList (i.toList.drop "data:application/jwt,".length))
  | none => false

/-- 3.4.1: "If true, the holder MUST encrypt the response using one of the provided keys for the
response to be acceptable.  If false, the holder MAY send an unencrypted verifiable
presentation."  Which key was used is decided by the parameter `encryptedWithOneOf` (JWE,
delegated). -/
def EncryptionObligation (encryptedWithOneOf : Json → List Json → Bool) (vpr response : Json) : Prop :=
  match vpr.get? "acceptedEncryption" with
  | some ae =>
    ae.bool? "required" = some true →
      encryptedEnvelopeOk response = true ∧
        encryptedWithOneOf response (((ae.get? "jwks").map Json.items).getD []) = true
  | none => True

/-! ## 3.4.2 Query By Example -/

/-- 3.4.2: "The credentialQuery property in a QueryByExample query is a single object." -/
def qbeShapeOk (q : Json) : Bool :=
  q.str? "type" == some "QueryByExample" &&
  (match q.get? "credentialQuery" with | some cq => cq.isObj | none => true)

/-- 3.4.2 `acceptedIssuers` items: "Each item MUST be either 1) a [URL] that identifies an
issuer ..., or 2) an object that contains an id property whose value is a [URL] ..., or 3) an
object that contains a recognizedIn property that is associated with an object with a type
property that is set to RecognizedEntityCredential and an id property with a [URL] value".
URL validity is the parameter `isUrl`. -/
def acceptedIssuerItemOk (isUrl : String → Bool) (j : Json) : Bool :=
  match j with
  | .str u => isUrl u
  | .obj _ =>
    (match j.str? "id" with | some u => isUrl u | none => false) ||
    (match j.get? "recognizedIn" with
     | some ri => ri.str? "type" == some "RecognizedEntityCredential" &&
         (match ri.str? "id" with | some u => isUrl u | none => false)
     | none => false)
  | _ => false

/-- "An OPTIONAL array of items, or lists that contain items": nested lists are flattened one
level (Observation: the text does not say what a nested list means). -/
def acceptedIssuerItems (cq : Json) : List Json :=
  match cq.get? "acceptedIssuers" with
  | some (.arr xs) => (xs.map (fun x => match x with | .arr ys => ys | y => [y])).flatten
  | _ => []

/-- 3.4.2 `acceptedCryptosuites`: "Each element SHOULD be an object with a cryptosuite property
... string values MAY also be used and are to be interpreted as the cryptosuite name". -/
def cryptosuiteName : Json → Option String
  | .str s => some s
  | j@(.obj _) => j.str? "cryptosuite"
  | _ => none

/-- 3.4.2 `acceptedEnvelopes`: object with `mediaType`, or a string "interpreted as the media
type". -/
def envelopeMediaType : Json → Option String
  | .str s => some s
  | j@(.obj _) => j.str? "mediaType"
  | _ => none

/-- The SHOULD of both lists: elements are objects. -/
def AcceptedListsShould (cq : Json) : Prop :=
  (((cq.get? "acceptedCryptosuites").map Json.items).getD []).all Json.isObj = true ∧
  (((cq.get? "acceptedEnvelopes").map Json.items).getD []).all Json.isObj = true

/-- A well-formed credential query (3.4.2 table). -/
def credentialQueryOk (isUrl : String → Bool) (cq : Json) : Bool :=
  cq.isObj &&
  (match cq.get? "reason" with | some r => r.isStr | none => true) &&
  (match cq.get? "example" with | some e => e.isObj | none => true) &&
  (match cq.get? "acceptedIssuers" with
   | some (.arr _) => (acceptedIssuerItems cq).all (acceptedIssuerItemOk isUrl)
   | some _ => false | none => true) &&
  (match cq.get? "acceptedCryptosuites" with
   | some (.arr xs) => xs.all (fun x => (cryptosuiteName x).isSome)
   | some _ => false | none => true) &&
  (match cq.get? "acceptedEnvelopes" with
   | some (.arr xs) => xs.all (fun x => (envelopeMediaType x).isSome)
   | some _ => false | none => true)

/-- Note of 3.4.2: "Any field included in a Query By Example is a required field ... To request
a field without any statement about an expected value, a requester can include the field in
the request and leave the value as an empty string."  Matching of an example against a
credential, bounded by `fuel`: every member of the example must be present; `""` matches any
value; a string matches an equal string or an array containing it (for `type` and
`@context`); an object matches recursively; an array matches if each of its items is matched
by some item of the credential's value.  (Modelling choice; the document gives no matching
algorithm.) -/
def exampleMatches : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .str "", _ => true
  | _ + 1, .str s, v => v.items.any (fun x => x.asStr? == some s)
  | n + 1, .obj kvs, v@(.obj _) =>
    kvs.all (fun p => match v.get? p.1 with
      | some w => exampleMatches n p.2 w
      | none => false)
  | n + 1, .arr xs, v => xs.all (fun x => v.items.any (fun w => exampleMatches n x w))
  | _ + 1, .bool b, .bool c => b == c
  | _ + 1, .num a, .num b => a == b
  | _ + 1, .null, .null => true
  | _, _, _ => false

/-- The environment of the matching relation: Recognized Entities v1.0 (whether `issuer` is
recognized in the credential at URL `list`) is a parameter. -/
structure QbeEnv where
  recognizedIn : String → String → Bool

/-- Whether the credential's issuer is accepted by the `acceptedIssuers` list (absent = any). -/
def issuerAccepted (env : QbeEnv) (cq cred : Json) : Bool :=
  match cq.get? "acceptedIssuers", issuerOf cred with
  | none, _ => true
  | some _, none => false
  | some _, some iss =>
    (acceptedIssuerItems cq).any (fun it => match it with
      | .str u => u == iss
      | .obj _ =>
        it.str? "id" == some iss ||
        (match it.get? "recognizedIn" with
         | some ri => match ri.str? "id" with
           | some l => env.recognizedIn iss l
           | none => false
         | none => false)
      | _ => false)

/-- Whether some proof of the credential uses an accepted cryptosuite (absent list = any). -/
def cryptosuiteAccepted (cq cred : Json) : Bool :=
  match cq.get? "acceptedCryptosuites" with
  | none => true
  | some l =>
    let names := l.items.filterMap cryptosuiteName
    (existingProofs cred).any (fun p => match p.str? "cryptosuite" with
      | some c => names.contains c
      | none => false)

/-- A (non-enveloped) credential satisfies a Query By Example credential query. -/
def qbeMatches (env : QbeEnv) (cq cred : Json) : Bool :=
  (match cq.get? "example" with | some e => exampleMatches 32 e cred | none => true) &&
  issuerAccepted env cq cred && cryptosuiteAccepted cq cred

/-- An enveloped credential satisfies the `acceptedEnvelopes` list by its media type (the media
type of the `data:` URL; decoding the envelope is delegated). -/
def dataUrlMediaType (s : String) : String :=
  String.ofList ((splitFirst ',' (s.toList.drop 5)).1.takeWhile (fun c => c != ';'))

def envelopeAccepted (cq env : Json) : Bool :=
  match cq.get? "acceptedEnvelopes", env.str? "id" with
  | none, _ => true
  | some l, some i => (l.items.filterMap envelopeMediaType).contains (dataUrlMediaType i)
  | some _, none => false

/-- Note of 3.4.2: "To signal that selective disclosure cryptosuites are acceptable, verifiers
SHOULD include cryptosuites such as bbs-2023 or ecdsa-sd-2023 in the acceptedCryptosuites
array."  The set of selective-disclosure suites is a parameter. -/
def SelectiveDisclosureShould (isSdSuite : String → Bool) (wantsSd : Bool) (cq : Json) : Prop :=
  wantsSd = true →
    ((((cq.get? "acceptedCryptosuites").map Json.items).getD []).filterMap cryptosuiteName).any isSdSuite = true

/-! ## 3.4.3 DID Authentication -/

/-- DID Core 3.1: `did = "did:" method-name ":" method-specific-id`, `method-char = %x61-7A /
DIGIT`.  The method name of a DID (the method-specific identifier grammar is not checked). -/
def didMethod (s : String) : Option String :=
  if !startsWith s "did:" then none else
  match splitFirst ':' (s.toList.drop 4) with
  | (m, some rest) =>
    if !m.isEmpty && m.all (fun c => isDig c || (Nat.ble 97 c.toNat && Nat.ble c.toNat 122)) && !rest.isEmpty
    then some (String.ofList m) else none
  | _ => none

/-- 3.4.3.1: "type: A REQUIRED string value that MUST be set to DIDAuthentication.
acceptedMethods: ... Each object in the array MUST contain a property called method with a value
that is a DID Method name ... acceptedCryptosuites: ... Each object in the array MUST contain a
property called cryptosuite". -/
def didAuthQueryOk (q : Json) : Bool :=
  q.str? "type" == some "DIDAuthentication" &&
  (match q.get? "acceptedMethods" with
   | some (.arr ms) => ms.all (fun m => m.isObj && (m.str? "method").isSome)
   | some _ => false | none => true) &&
  (match q.get? "acceptedCryptosuites" with
   | some (.arr cs) => cs.all (fun c => c.isObj && (c.str? "cryptosuite").isSome)
   | some _ => false | none => true)

/-- 3.4.3.2: the DID Authentication response for query `q` of a VPR with `domain` / `challenge`:
"type: ... MUST be set to VerifiablePresentation.  holder: ... MUST be set to a specific DID
that is of the type that was requested ...  proof: ... MUST be one or more specific digital
proof types that were requested ... Each proof object MUST include the domain and challenge
values that were provided".  An absent list in the query accepts any method / suite. -/
def didAuthResponseOk (vpr q vp : Json) : Bool :=
  let typeOk := match vp.get? "type" with
    | some t => t.items.any (fun x => x.asStr? == some "VerifiablePresentation")
    | none => false
  let holderOk := match vp.str? "holder" with
    | some h => match didMethod h with
      | some m => match q.get? "acceptedMethods" with
        | some ms => ms.items.any (fun x => x.str? "method" == some m)
        | none => true
      | none => false
    | none => false
  let proofs := existingProofs vp
  let suitesOk := match q.get? "acceptedCryptosuites" with
    | some cs => proofs.all (fun p => match p.str? "cryptosuite" with
        | some c => cs.items.any (fun x => x.str? "cryptosuite" == some c)
        | none => false)
    | none => true
  let bindOk := proofs.all (fun p =>
    (match vpr.str? "domain" with | some d => p.str? "domain" == some d | none => true) &&
    (match vpr.str? "challenge" with | some c => p.str? "challenge" == some c | none => true))
  typeOk && holderOk && !proofs.isEmpty && suitesOk && bindOk

/-- 3.4.3.2: "Holder implementations MUST ensure that the domain specified by the verifier
matches the domain used for the current channel of communication."  A holder is a function
from (channel domain, VPR) to an optional response; it must not answer when the domains
differ. -/
def HolderChecksDomain (holder : String → Json → Option Json) : Prop :=
  ∀ channel vpr d, vpr.str? "domain" = some d → d ≠ channel → holder channel vpr = none

/-- A reference holder wrapper that enforces the domain check before calling `answer`. -/
def checkedHolder (answer : Json → Option Json) (channel : String) (vpr : Json) : Option Json :=
  match vpr.str? "domain" with
  | some d => if d == channel then answer vpr else none
  | none => answer vpr

theorem checkedHolder_ok (answer : Json → Option Json) : HolderChecksDomain (checkedHolder answer) := by
  intro channel vpr d hd hne
  simp only [checkedHolder, hd]
  have : (d == channel) = false := by simp [hne]
  simp [this]

/-! ## 3.4.4 Authorization Capability Request (example structure; "might not be standardized") -/

/-- The shape Example 12 shows: `type = AuthorizationCapabilityQuery`, `capabilityQuery` items
with `referenceId`, `allowedAction` (string or array), `controller`, `invocationTarget`
(object). -/
def zcapQueryShape (q : Json) : Bool :=
  q.str? "type" == some "AuthorizationCapabilityQuery" &&
  (match q.get? "capabilityQuery" with
   | some cq => cq.items.all (fun c => (c.str? "controller").isSome &&
       (match c.get? "invocationTarget" with | some t => t.isObj | none => false) &&
       (match c.get? "allowedAction" with | some a => a.items.all Json.isStr | none => false))
   | none => false)

/-! ## 3.4.5 Logical operations in queries -/

/-- The group of a query (`none` = "the shared undefined group"). -/
def groupOf (q : Json) : Option String := q.str? "group"

/-- The distinct groups of a list of queries, in order of first occurrence. -/
def groupsOf (qs : List Json) : List (Option String) :=
  qs.foldl (fun acc q => if acc.contains (groupOf q) then acc else acc ++ [groupOf q]) []

/-- 3.4.5 (reading A, the literal one): "Multiple queries with the same group value are
processed as "AND" operations, while queries with different group values are processed as
"OR" operations"; the undefined group is one more group.  The VPR is satisfied when every
query of some group is satisfied. -/
def vprSatisfied (sat : Json → Bool) (qs : List Json) : Bool :=
  (groupsOf qs).any (fun g => (qs.filter (fun q => groupOf q == g)).all sat)

/-- Reading B: queries without a group are always required ("each query would need to be
satisfied to fulfill the requirements of the VPR"), and one of the named groups must be
satisfied when there are any. -/
def vprSatisfiedB (sat : Json → Bool) (qs : List Json) : Bool :=
  (qs.filter (fun q => groupOf q == none)).all sat &&
  (let named := (groupsOf qs).filter (·.isSome)
   named.isEmpty || named.any (fun g => (qs.filter (fun q => groupOf q == g)).all sat))

/-- With no `group` anywhere both readings are "AND" over all queries (3.4.5.1). -/
theorem vpr_all_ungrouped (sat : Json → Bool) (q : Json) (hq : groupOf q = none) :
    vprSatisfied sat [q] = sat q := by
  simp [vprSatisfied, groupsOf, hq]

/-! ## 3.5.1 Derive credential, 3.5.2 Create presentation -/

/-- 3.5.1 reference handler: selective disclosure ("An array of JSON pointers specifying the
selectively disclosed information") is the parameter `derive`. -/
def deriveCredentialHttp (derive : Json → List String → Option Json) (req : Json) : Nat × Json :=
  if !deriveCredentialRequestS.ok req then (400, Json.empty) else
  let vc := (req.get? "verifiableCredential").getD Json.empty
  let ptrs := ((((req.get? "options").getD Json.empty).get? "selectivePointers").map
    (fun j => j.items.filterMap Json.asStr?)).getD []
  if !ptrs.all isJsonPointer then (400, Json.empty) else
  match derive vc ptrs with
  | some d => (201, d)
  | none => (400, Json.empty)

/-- 3.5.2 proof options with the stated defaults: "type ... Default 'DataIntegrityProof'",
"proofPurpose ... Default 'assertionMethod'", "verificationMethod ... If omitted, a default
verification method will be used" (the instance default is a parameter). -/
structure ProofOptions where
  type_ : String
  cryptosuite : Option String
  verificationMethod : String
  proofPurpose : String
  created : Option String
  challenge : Option String
  domain : Option String

def proofOptionsOf (defaultVm : String) (opts : Json) : ProofOptions :=
  { type_ := (opts.str? "type").getD "DataIntegrityProof"
    cryptosuite := opts.str? "cryptosuite"
    verificationMethod := (opts.str? "verificationMethod").getD defaultVm
    proofPurpose := (opts.str? "proofPurpose").getD "assertionMethod"
    created := opts.str? "created"
    challenge := opts.str? "challenge"
    domain := opts.str? "domain" }

/-- 3.5.2 reference handler; signing is the parameter `prove`. -/
def createPresentationHttp (defaultVm : String) (prove : Json → ProofOptions → Option Json)
    (req : Json) : Nat × Json :=
  if !createPresentationRequestS.ok req then (400, Json.empty) else
  let p := (req.get? "presentation").getD Json.empty
  match prove p (proofOptionsOf defaultVm ((req.get? "options").getD Json.empty)) with
  | some vp => (201, .obj [("verifiablePresentation", vp)])
  | none => (400, Json.empty)

theorem proofOptions_defaults (vm : String) :
    (proofOptionsOf vm Json.empty).type_ = "DataIntegrityProof" ∧
    (proofOptionsOf vm Json.empty).proofPurpose = "assertionMethod" ∧
    (proofOptionsOf vm Json.empty).verificationMethod = vm := by
  simp [proofOptionsOf, Json.str?, Json.empty, Json.get?, lookupKV]

/-! ## D.1 Unknown proof types -/

/-- D.1: "holder software needs to remove any proofs that it does not explicitly know it can
safely present.  Any proofs that software does explicitly know it can safely present can
remain."  `safe` is the implementation's allow list; base proofs of selective-disclosure
suites (which "require transformation") are never safe to present as they are. -/
structure ProofPolicy where
  safe : Json → Bool
  isBaseProof : Json → Bool

def presentableProofs (pol : ProofPolicy) (vc : Json) : List Json :=
  (existingProofs vc).filter (fun p => pol.safe p && !pol.isBaseProof p)

/-- The credential as it is put into a presentation. -/
def stripForPresentation (pol : ProofPolicy) (vc : Json) : Json :=
  match presentableProofs pol vc with
  | [] => vc.del "proof"
  | ps => vc.set "proof" (proofValue ps)

/-- D.1: every proof that remains is on the allow list and is not a base proof ("It is vital
that a wallet not present a base proof by accident"). -/
theorem presentable_safe (pol : ProofPolicy) (vc p : Json) (h : p ∈ presentableProofs pol vc) :
    pol.safe p = true ∧ pol.isBaseProof p = false := by
  simp [presentableProofs, List.mem_filter] at h
  exact ⟨h.2.1, h.2.2⟩

end Owl2Verify.SemWeb.Full.Vcalm
