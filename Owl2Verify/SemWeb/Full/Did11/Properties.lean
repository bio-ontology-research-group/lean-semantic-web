import Owl2Verify.SemWeb.Full.Did11.DataModel
/-!
# DID v1.1, Section 5: Core Properties

"A DID is associated with a DID document, which is an extension of a controlled identifier
document as defined in Controlled Identifiers v1.0."  DID 1.1 states only the DID-specific
restrictions and points to CID 1.0 for the rest.  So:

* the three property tables of Section 5 (DID document, verification method, service) and
  the restrictions of 5.1.1, 5.1.2, 5.1.3, 5.2, 5.4 are written out (`checkDocument`,
  `checkVerificationMethod`, `checkService`);
* everything CID 1.0 adds, the URL Standard, Multibase public keys and JSON Web Keys are
  parameters (`Params`).

Reading of the verification relationship rows: the table says each string element "conforms
to rules defined in Section 3.1 DID Syntax", but every example uses a DID URL with a fragment
or a relative DID URL there.  `checkRelRef` accepts DID URLs and relative DID URLs (5.2 (a));
`relRefTable` is the literal table reading (Observation in the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-- What Section 5 delegates to other documents. -/
structure Params (DT DB : Type) where
  /-- "conforms to the rules of ... the URL Standard" (WHATWG URL Standard). -/
  isUrl : String → Bool
  /-- "A string that conforms to a Multibase-encoded public key" (CID 1.0 2.2.2 Multikey). -/
  isMultibaseKey : String → Bool
  /-- "A map representing a JSON Web Key" (CID 1.0 2.2.3, RFC 7517). -/
  isJwk : List (String × Value DT DB) → Bool
  /-- The requirements of Controlled Identifiers v1.0 that DID 1.1 does not restate (the DID
  document "is an extension of a controlled identifier document"). -/
  cidConforming : Value DT DB → Bool

/-- Default parameters for examples: a URL is anything with a scheme (letters followed by
`:`) and no space (simplified stand-in for the URL Standard); a Multibase key starts with `z`
or `u`; a JWK has a `kty` member; CID checks pass.  These are approximations, not the cited
standards. -/
def defaultParams : Params String String where
  isUrl s :=
    let l := s.toList
    let (sch, r) := splitFirst (· == ':') l
    !sch.isEmpty && sch.all isALPHA && r.head? == some ':' && !l.contains ' '
  isMultibaseKey s := s.toList.head? == some 'z' || s.toList.head? == some 'u'
  isJwk kvs := kvs.any (·.1 == "kty")
  cidConforming _ := true

variable {DT DB : Type}

/-- The core verification relationships (Section 5 table; CID 1.0 2.3.1-2.3.5). -/
def relationshipNames : List String :=
  ["authentication", "assertionMethod", "keyAgreement", "capabilityInvocation",
   "capabilityDelegation"]

/-- Section 5 table "DID document properties": the core property names. -/
def corePropertyNames : List String :=
  ["id", "controller", "alsoKnownAs", "service", "verificationMethod"] ++ relationshipNames

/-- An optional entry: absent, or present and satisfying `p`. -/
def optEntry (kvs : List (String × Value DT DB)) (k : String) (p : Value DT DB → Bool) : Bool :=
  match kvs.find? (·.1 == k) with
  | some (_, v) => p v
  | none => true

/-- A required entry. -/
def reqEntry (kvs : List (String × Value DT DB)) (k : String) (p : Value DT DB → Bool) : Bool :=
  match kvs.find? (·.1 == k) with
  | some (_, v) => p v
  | none => false

/-- A string value satisfying `p`. -/
def strSat (p : String → Bool) : Value DT DB → Bool
  | .string s => p s
  | _ => false

/-- A set whose items satisfy `p` (INFRA "set": items distinct is checked by `Value.wf`). -/
def setOf (p : Value DT DB → Bool) : Value DT DB → Bool
  | .set vs => vs.all p
  | _ => false

/-- Verification method table, `id`: "A string that conforms to the rules in 3.2 DID URL
Syntax"; 5.2 (a): "the id value MUST conform to Section 3.2 DID URL Syntax or Section 3.2.1
Relative DID URLs". -/
def vmIdOk (s : String) : Bool := isDidUrl s || isRelativeDidUrl s

/-- Verification method table and 5.2: required `id`, `type` (a string), `controller` (5.2 (b)
"MUST conform to Section 3.1 DID Syntax"), optional `publicKeyMultibase` and `publicKeyJwk`. -/
def checkVerificationMethod (P : Params DT DB) : Value DT DB → Bool
  | .map kvs =>
    reqEntry kvs "id" (strSat vmIdOk) &&
    reqEntry kvs "type" (strSat (fun _ => true)) &&
    reqEntry kvs "controller" (strSat isDid) &&
    optEntry kvs "publicKeyMultibase" (strSat P.isMultibaseKey) &&
    optEntry kvs "publicKeyJwk" (fun v => match v with | .map m => P.isJwk m | _ => false)
  | _ => false

/-- Service table `serviceEndpoint`: "A single string, a single map, or a set composed of one
or more strings and/or maps.  Each string value MUST be a valid URL conforming to URL
Standard." -/
def serviceEndpointOk (P : Params DT DB) : Value DT DB → Bool
  | .string s => P.isUrl s
  | .map _ => true
  | .set vs => !vs.isEmpty && vs.all (fun v => match v with
      | .string s => P.isUrl s
      | .map _ => true
      | _ => false)
  | _ => false

/-- Service table and 5.4: `id` "conforms to the rules of either the URL Standard standard, or
Section 3.1 DID Syntax" (5.4: "can be expressed according to Section 3.1 DID Syntax or Section
3.2 DID URL Syntax"), `type` "A string or a set of strings", `serviceEndpoint`. -/
def checkService (P : Params DT DB) : Value DT DB → Bool
  | .map kvs =>
    reqEntry kvs "id" (strSat (fun s => P.isUrl s || isDid s || isDidUrl s)) &&
    reqEntry kvs "type" (fun v => strSat (fun _ => true) v || setOf (strSat (fun _ => true)) v) &&
    reqEntry kvs "serviceEndpoint" (serviceEndpointOk P)
  | _ => false

/-- A string element of a verification relationship: a DID URL or a relative DID URL (the
reading this translation uses; see the module comment). -/
def checkRelRef (s : String) : Bool := isDidUrl s || isRelativeDidUrl s

/-- The literal table reading: "a string which conforms to rules defined in Section 3.1 DID
Syntax". -/
def relRefTable (s : String) : Bool := isDid s

/-- Section 5 table, verification relationship rows: "A set of data where each element is
either a string ... or a map that conforms to the rules for verification methods". -/
def relationshipOk (P : Params DT DB) (refOk : String → Bool) : Value DT DB → Bool :=
  setOf (fun v => strSat refOk v || checkVerificationMethod P v)

/-- Section 5 table "DID document properties" with 5.1.1 (`id` is a DID), 5.1.2 (`controller`
is a DID or a set of DIDs), `alsoKnownAs` (URL or DID strings), `service`,
`verificationMethod` and the five verification relationships; the value must be a
well-formed INFRA map (Section 4) and satisfy the CID 1.0 parameter. -/
def checkDocumentWith (P : Params DT DB) (refOk : String → Bool) [BEq DT] [BEq DB]
    (doc : Value DT DB) : Bool :=
  match doc with
  | .map kvs =>
    doc.wf &&
    reqEntry kvs "id" (strSat isDid) &&
    optEntry kvs "controller" (fun v => strSat isDid v || setOf (strSat isDid) v) &&
    optEntry kvs "alsoKnownAs" (setOf (strSat (fun s => P.isUrl s || isDid s))) &&
    optEntry kvs "service" (setOf (checkService P)) &&
    optEntry kvs "verificationMethod" (setOf (checkVerificationMethod P)) &&
    relationshipNames.all (fun r => optEntry kvs r (relationshipOk P refOk)) &&
    P.cidConforming doc
  | _ => false

/-- 1.4 "A conforming DID document is any concrete expression of the data model described in
this specification which complies with the relevant normative statements in 4. Data Model and
5. Core Properties." -/
def checkDocument (P : Params DT DB) [BEq DT] [BEq DB] (doc : Value DT DB) : Bool :=
  checkDocumentWith P checkRelRef doc

def conformingDocument (P : Params DT DB) [BEq DT] [BEq DB] (doc : Value DT DB) : Prop :=
  checkDocument P doc = true

/-- 1.4 "A conforming DID is any concrete expression of the rules specified in 3. Identifier
which complies with relevant normative statements in that section." -/
def conformingDid (s : String) : Prop := Did s.toList

instance (s : String) : Decidable (conformingDid s) :=
  decidable_of_iff (isDidL s.toList = true) isDidL_iff

/-- 5.1.3: "Identifiers used in a DID document to identify a DID subject or a DID Controller
cannot use query parameters or fragment identifiers." -/
theorem subject_id_no_query_fragment (s : String) (h : isDid s = true) :
    '?' ∉ s.toList ∧ '#' ∉ s.toList := did_no_query_fragment h

/-- 5.1.3 fragment uniqueness: "Fragment identifiers are also expected to be unique within a
particular DID document" (not a MUST; a check on the verification method and service ids). -/
def fragmentsUnique [BEq DT] [BEq DB] (doc : Value DT DB) : Bool :=
  let vms := ((doc.get? "verificationMethod").map Value.items).getD []
  let svs := ((doc.get? "service").map Value.items).getD []
  let ids := (vms ++ svs).filterMap (fun v => (v.get? "id").bind Value.str?)
  noDupBy (· == ·) ids

/-- Verification methods embedded in or referenced by a relationship, resolved against the
document (relative DID URLs via 3.2.1). -/
def relationshipTargets [BEq DT] [BEq DB] (doc : Value DT DB) (rel : String) : List String :=
  let did := ((doc.get? "id").bind Value.str?).getD ""
  (((doc.get? rel).map Value.items).getD []).filterMap fun v =>
    match v with
    | .string s => some (if isRelativeDidUrl s then resolveRelativeDidUrl did s else s)
    | .map _ => ((v.get? "id").bind Value.str?).map
        (fun s => if isRelativeDidUrl s then resolveRelativeDidUrl did s else s)
    | _ => none

end Owl2Verify.SemWeb.Full.Did11
