import Owl2Verify.SemWeb.Full.Vcalm.Schemas
/-!
# VCALM v1.0: issuing (3.2), verifying (3.3), error handling (3.8)

* 3.8 `ProblemDetails`, the problem type `UNKNOWN_OPTION_PROVIDED`, and 3.8.1 errors versus
  warnings ("If an error is included, the verified property ... MUST be set to false; if no
  errors are included, it MUST be set to true").
* 3.2.1 issuing: the `credentialId` rules, "MUST attach all of these proofs in response to a
  single call", and the three ways of handling existing proofs (proof sets, proof chains,
  error); a reference issuer instance.
* 3.2.2, 3.2.3, 3.5.3 to 3.5.5: a credential / presentation store with GET and DELETE and the
  documented status codes.
* 3.3.1, 3.3.2: reference verifiers built from delegated checks (proof, status, validity
  period, schema; DID resolution), with the `return*` options.
* 3.3.3: challenges and the count of their uses.

Cryptography, status-list decoding, date-time comparison and DID resolution are parameters
(fields of `VcEnv` / `VpEnv`).
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

/-! ## 3.8 Error handling -/

/-- 3.8: "A ProblemDetails map consists of the following properties: type ... title ...
detail" (RFC 9457).  Extra members (`status`, `instance`) are kept in `extra`. -/
structure ProblemDetails where
  type_ : String
  title : Option String := none
  detail : Option String := none
  extra : List (String × Json) := []

def ProblemDetails.toJson (p : ProblemDetails) : Json :=
  .obj ([("type", .str p.type_)] ++
    (match p.title with | some t => [("title", .str t)] | none => []) ++
    (match p.detail with | some d => [("detail", .str d)] | none => []) ++ p.extra)

/-- 3.8: "The type key MUST be present and its value MUST be a URL identifying the type of
problem."  URL validity (URL Standard) is the parameter `isUrl`. -/
def ProblemTypeOk (isUrl : String → Bool) (j : Json) : Prop :=
  ∃ t, j.str? "type" = some t ∧ isUrl t = true

/-- 3.8: "The title key SHOULD provide ... The detail key SHOULD provide ...". -/
def ProblemShould (j : Json) : Prop := (j.str? "title").isSome ∧ (j.str? "detail").isSome

/-- 3.8: the one problem type the specification defines. -/
def unknownOptionProvided : String := "https://www.w3.org/TR/vcalm#UNKNOWN_OPTION_PROVIDED"

def unknownOptionProblem (k : String) : ProblemDetails :=
  { type_ := unknownOptionProvided, title := some "UNKNOWN_OPTION_PROVIDED"
    detail := some ("An option that is unknown to the implementation was provided: " ++ k) }

/-- 3.8.1: what a problem relates to.  "Errors are ProblemDetails relating to cryptography,
data model, and malformed context ... Warnings are ProblemDetails relating to status and
validity periods".  Problems outside these five carry their classification (`other`; the
text does not classify them). -/
inductive ProblemCategory
  | cryptography | dataModel | malformedContext | status | validityPeriod
  | other (isError : Bool)
  deriving DecidableEq, Repr

def ProblemCategory.isError : ProblemCategory → Bool
  | .cryptography | .dataModel | .malformedContext => true
  | .status | .validityPeriod => false
  | .other b => b

/-- A problem found during verification. -/
structure Problem where
  details : ProblemDetails
  category : ProblemCategory

def hasError (ps : List Problem) : Bool := ps.any (fun p => p.category.isError)

/-- 3.8.1 as a property of a verification response: `verified` is false exactly when an
error is included. -/
def VerifiedRule (verified : Bool) (included : List Problem) : Prop :=
  verified = !hasError included

/-! ## 3.2.1 Issue credential -/

/-- `credential.issuer`: a URL, or an object whose `id` is the URL (VC Data Model 2.0). -/
def issuerOf (cred : Json) : Option String :=
  match cred.get? "issuer" with
  | some (.str s) => some s
  | some o@(.obj _) => o.str? "id"
  | _ => none

/-- 3.2.1 `credentialId`: "If credentialId is not provided by the issuer coordinator, the issuer
service will auto-populate its value from credential.id.  If neither ... is provided, it will
not be possible to refer to this credential once issued". -/
def effectiveCredentialId (cred opts : Json) : Option String :=
  match opts.str? "credentialId" with
  | some c => some c
  | none => cred.str? "id"

/-- 3.2.1: "credentialId SHOULD NOT be set by the issuer coordinator if the credential.id
property is set". -/
def CoordinatorIdShould (cred opts : Json) : Prop :=
  ¬ ((opts.str? "credentialId").isSome ∧ (cred.str? "id").isSome)

/-- 3.2.1: how an issuer instance handles a credential that "already contains one or more
proofs" ("An issuing instance SHOULD be configured to handle existing proofs in one of the
following ways"). -/
inductive ProofMode
  /-- "Append new proofs to the list of existing proofs ..., first converting any existing
  single proof to a list if necessary" -/
  | proofSets
  /-- "Append new proofs to create or extend an existing proof chain ... potentially using the
  previousProof property" -/
  | proofChains
  /-- "Return an error if credential values that contain existing proof values are provided" -/
  | rejectExisting
  deriving DecidableEq, Repr

/-- Existing proofs of a document (`proof` is one proof or an array). -/
def existingProofs (doc : Json) : List Json :=
  match doc.get? "proof" with
  | some p => p.items
  | none => []

/-- Chain new proofs: each new proof gets `previousProof` = the `id` of the proof before it,
when that proof has an `id` (Data Integrity 2.1.2; "potentially", so proofs without `id`
are appended unlinked). -/
def chainProofs : Option String → List Json → List Json
  | _, [] => []
  | prev, p :: ps =>
    let p' := match prev with
      | some i => p.set "previousProof" (.str i)
      | none => p
    p' :: chainProofs (p.str? "id") ps

/-- Proof list as a JSON value: a single proof stays an object, otherwise an array. -/
def proofValue : List Json → Json
  | [p] => p
  | ps => .arr ps

/-- Attach the new proofs according to the configured mode. -/
def attachProofs (mode : ProofMode) (cred : Json) (newProofs : List Json) : Option Json :=
  let old := existingProofs cred
  match mode with
  | .proofSets => some (cred.set "proof" (proofValue (old ++ newProofs)))
  | .proofChains =>
    let lastId := (old.getLast?).bind (fun p => p.str? "id")
    some (cred.set "proof" (proofValue (old ++ chainProofs lastId newProofs)))
  | .rejectExisting =>
    if old.isEmpty then some (cred.set "proof" (proofValue newProofs)) else none

/-- The configuration of an issuer instance (2.3: "it is the instance that is configured to
know which cryptographic key to use ..."). -/
structure IssuerConfig where
  /-- the configured issuer (3.2.1 400: "The provided value of 'issuer' does not match the
  expected configuration") -/
  issuer : String
  mode : ProofMode
  /-- the proofs the instance creates for a credential (all configured securing mechanisms;
  delegated to Data Integrity / the cryptosuites) -/
  sign : Json → Json → List Json
  options : OptionsConfig

/-- A stored record (3.2.2: credentials are referred to by `credential.id` or `credentialId`). -/
structure Record where
  key : String
  doc : Json
  deleted : Bool := false

/-- The reference issuer: status code, body, and the record it stores (if the credential can
be referred to). -/
def issueCredential (cfg : IssuerConfig) (req : Json) : Nat × Json × Option Record :=
  if !issueCredentialRequestS.ok req then (400, Json.empty, none) else
  let cred := (req.get? "credential").getD Json.empty
  let opts := (req.get? "options").getD Json.empty
  match checkOptions cfg.options opts with
  | .unknownOption k => (400, (unknownOptionProblem k).toJson, none)
  | .prohibitedOption _ | .missingOption _ => (400, Json.empty, none)
  | .ok =>
    if issuerOf cred != some cfg.issuer then (400, Json.empty, none) else
    match attachProofs cfg.mode cred (cfg.sign cred opts) with
    | none => (400, Json.empty, none)
    | some vc =>
      (201, .obj [("verifiableCredential", vc)],
        (effectiveCredentialId cred opts).map (fun k => ⟨k, vc, false⟩))

/-- 3.2.1: "If a use case requires an issuer instance to attach multiple proofs to the provided
credential, the instance MUST attach all of these proofs in response to a single call".
Proved for the proof-set mode (in chain mode the proofs are attached with `previousProof`
added, see `issue_chain_count`). -/
theorem issue_all_proofs_sets (newP : List Json) (c : Json) : attachProofs .proofSets c newP = some (c.set "proof" (proofValue (existingProofs c ++ newP))) := rfl

theorem chainProofs_length : ∀ (prev : Option String) (ps : List Json),
    (chainProofs prev ps).length = ps.length
  | _, [] => rfl
  | prev, _ :: ps => by simp [chainProofs, chainProofs_length _ ps]

/-- In chain mode the number of attached proofs is the number of created proofs. -/
theorem issue_chain_count (c : Json) (newP : List Json) (lastId : Option String) :
    (existingProofs c ++ chainProofs lastId newP).length = (existingProofs c).length + newP.length := by
  simp [chainProofs_length]

/-- 3.2.1: "The issuer service SHOULD NOT auto-generate a credentialId if one is not supplied by
the issuer coordinator": the reference issuer stores a record only under the supplied
`credentialId` or `credential.id`. -/
theorem issue_no_autogen (cfg : IssuerConfig) (req : Json) (rec : Record)
    (h : (issueCredential cfg req).2.2 = some rec) :
    some rec.key = effectiveCredentialId ((req.get? "credential").getD Json.empty)
      ((req.get? "options").getD Json.empty) := by
  unfold issueCredential at h
  by_cases hs : issueCredentialRequestS.ok req = true
  · simp only [hs, Bool.not_true] at h
    cases hc : checkOptions cfg.options ((req.get? "options").getD Json.empty) <;>
      simp [hc] at h
    split at h
    · cases ha : attachProofs cfg.mode ((req.get? "credential").getD Json.empty)
          (cfg.sign ((req.get? "credential").getD Json.empty) ((req.get? "options").getD Json.empty)) <;>
        simp only [ha] at h
      · simp at h
      · cases he : effectiveCredentialId ((req.get? "credential").getD Json.empty)
            ((req.get? "options").getD Json.empty) <;> simp [he] at h
        rw [← h]
    · simp at h
  · simp [hs] at h

/-- 2.4 Options + 3.8: the reference issuer rejects an unknown option. -/
theorem issue_unknown_option (cfg : IssuerConfig) (req : Json) (k : String)
    (hs : issueCredentialRequestS.ok req = true)
    (hk : checkOptions cfg.options ((req.get? "options").getD Json.empty) = .unknownOption k) :
    (issueCredential cfg req).1 = 400 := by
  unfold issueCredential; simp [hs, hk]

/-! ## 3.2.2, 3.2.3, 3.5.3 to 3.5.5: stored credentials and presentations -/

/-- A store of records (credentials of an issuer or holder service, or presentations). -/
abbrev Store := List Record

def findRecord (st : Store) (k : String) : Option Record := st.find? (fun r => r.key == k)

/-- GET by id: 401 when the caller is not authorized, 404 when unknown, 410 when deleted ("Gone!
There is no data here"), otherwise 200 with the document.  (The tables also allow 400, for a
malformed request, which the reference store never produces.)  `wrap` builds the 200 body. -/
def getRecord (wrap : Json → Json) (authorized : Bool) (st : Store) (k : String) : Nat × Option Json :=
  if !authorized then (401, none) else
  match findRecord st k with
  | none => (404, none)
  | some r => if r.deleted then (410, none) else (200, some (wrap r.doc))

/-- DELETE by id: "202 by default as soft deletes and processing time are assumed". -/
def deleteRecord (authorized : Bool) (st : Store) (k : String) : Nat × Store :=
  if !authorized then (401, st) else
  match findRecord st k with
  | none => (404, st)
  | some r => if r.deleted then (410, st)
    else (202, st.map (fun x => if x.key == k then { x with deleted := true } else x))

/-- The status codes of the reference store are among those documented for 3.2.2. -/
theorem getRecord_codes (wrap : Json → Json) (a : Bool) (st : Store) (k : String) :
    (getRecord wrap a st k).1 ∈ [200, 400, 401, 404, 410, 418] := by
  unfold getRecord
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem deleteRecord_codes (a : Bool) (st : Store) (k : String) :
    (deleteRecord a st k).1 ∈ [202, 400, 401, 404, 410] := by
  unfold deleteRecord
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- The reference store never answers 418 (3.2.2 teapot rule, with no pre-arranged scenario). -/
theorem getRecord_no_teapot (wrap : Json → Json) (a : Bool) (st : Store) (k : String) :
    TeapotRule false (getRecord wrap a st k).1 := by
  intro h
  have := getRecord_codes wrap a st k
  unfold getRecord at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h <;> simp at h

/-! ## 3.3.1 Verify credential -/

/-- The result of one delegated check ("Results ... verified [boolean] ... input"). -/
structure CheckResult where
  verified : Bool
  input : Json
  problems : List Problem := []

def CheckResult.toJson (c : CheckResult) : Json :=
  .obj [("verified", .bool c.verified), ("input", c.input)]

/-- The delegated verification steps of 3.3.1 ("such as verifying individual proofs, statuses
and schemas"; validity period), all parameters. -/
structure VcEnv where
  /-- one result per proof (Data Integrity / securing mechanism) -/
  proofs : Json → List CheckResult
  /-- one result per `credentialStatus` entry, with the status `value` -/
  statuses : Json → List (CheckResult × Int)
  /-- one result per `credentialSchema` -/
  schemas : Json → List CheckResult
  /-- `validFrom` / `validUntil` against the current time, when present -/
  validFrom : Json → Option CheckResult
  validUntil : Json → Option CheckResult
  /-- data model and context problems of the document itself -/
  wellFormed : Json → List Problem

/-- All problems found for one credential. -/
def vcProblems (env : VcEnv) (vc : Json) : List Problem :=
  env.wellFormed vc ++ ((env.proofs vc).map (·.problems)).flatten ++
    ((env.statuses vc).map (·.1.problems)).flatten ++ ((env.schemas vc).map (·.problems)).flatten ++
    ((env.validFrom vc).map (·.problems)).getD [] ++ ((env.validUntil vc).map (·.problems)).getD []

/-- The verification result of 3.3.1 as a structure, before serialisation. -/
structure VcResult where
  verified : Bool
  credential : Option Json
  problems : List Problem
  results : Option Json

/-- The 3.3.1 `results` member. -/
def vcResultsJson (env : VcEnv) (vc : Json) : Json :=
  .obj ((match env.validFrom vc with | some c => [("validFrom", c.toJson)] | none => []) ++
    (match env.validUntil vc with | some c => [("validUntil", c.toJson)] | none => []) ++
    [ ("credentialSchema", .arr ((env.schemas vc).map CheckResult.toJson))
    , ("credentialStatus", .arr ((env.statuses vc).map (fun p =>
        .obj [("value", .num p.2), ("verified", .bool p.1.verified), ("input", p.1.input)])))
    , ("proof", .arr ((env.proofs vc).map CheckResult.toJson)) ])

/-- Reference verifier for one credential.  `verified` follows 3.8.1 ("set to true if no errors
were detected"); the options `returnResults`, `returnProblemDetails`, `returnCredential` select
the members ("If false or not provided, then the verified credential should not be
returned"). -/
def verifyCredential (env : VcEnv) (opts : Json) (vc : Json) : VcResult :=
  let ps := vcProblems env vc
  { verified := !hasError ps
    credential := if opts.bool? "returnCredential" == some true then some vc else none
    problems := ps
    results := if opts.bool? "returnResults" == some true then some (vcResultsJson env vc) else none }

def VcResult.toJson (r : VcResult) (withProblems : Bool) : Json :=
  .obj ([("verified", .bool r.verified)] ++
    (match r.credential with | some c => [("credential", c)] | none => []) ++
    (if withProblems then [("problemDetails", .arr (r.problems.map (·.details.toJson)))] else []) ++
    (match r.results with | some x => [("results", x)] | none => []))

/-- 3.8.1 for the reference verifier, whatever the delegated checks return. -/
theorem verifyCredential_rule (env : VcEnv) (opts vc : Json) :
    VerifiedRule (verifyCredential env opts vc).verified (verifyCredential env opts vc).problems := rfl

/-- Warnings alone (status, validity period) leave `verified` true. -/
theorem warnings_keep_verified (env : VcEnv) (opts vc : Json)
    (h : ∀ p ∈ vcProblems env vc, p.category = .status ∨ p.category = .validityPeriod) :
    (verifyCredential env opts vc).verified = true := by
  simp only [verifyCredential, hasError]
  have : (vcProblems env vc).any (fun p => p.category.isError) = false := by
    rw [List.any_eq_false]
    intro p hp
    rcases h p hp with h1 | h1 <;> simp [h1, ProblemCategory.isError]
  simp [this]

/-- 3.3.1 option `returnCredential`: the credential is returned exactly when it is `true`. -/
theorem verifyCredential_return (env : VcEnv) (opts vc : Json) :
    ((verifyCredential env opts vc).credential).isSome = (opts.bool? "returnCredential" == some true) := by
  simp only [verifyCredential]; split <;> simp_all

/-- The 3.3.1 reference HTTP handler: 400 for an invalid request, otherwise 200 with the
result (`problemDetails` when `returnProblemDetails` is true). -/
def verifyCredentialHttp (env : VcEnv) (req : Json) : Nat × Json :=
  if !verifyCredentialRequestS.ok req then (400, Json.empty) else
  let opts := (req.get? "options").getD Json.empty
  let vc := (req.get? "verifiableCredential").getD Json.empty
  (200, (verifyCredential env opts vc).toJson (opts.bool? "returnProblemDetails" == some true))

/-! ## 3.3.2 Verify presentation -/

/-- The delegated steps of 3.3.2: "Verifying the presentation's own proof (including domain and
challenge validation)", the credential checks, and "Checking that the holder in the
presentation matches the verification method used in the presentation's proof". -/
structure VpEnv extends VcEnv where
  /-- one result per proof of the presentation -/
  vpProofs : Json → List CheckResult
  /-- the `challenge`, `domain` and `verificationMethod` of a proof -/
  proofChallenge : Json → Option String
  proofDomain : Json → Option String
  proofVm : Json → Option String
  /-- the controller of a verification method (DID resolution, delegated) -/
  vmController : String → Option String

def mismatch (what : String) (cat : ProblemCategory) : Problem :=
  ⟨{ type_ := "https://www.w3.org/TR/vcalm#" ++ what, title := some what }, cat⟩

/-- The challenge check: "If provided in the verification options, the result of verifying the
security challenge across all proofs provided". -/
def challengeCheck (env : VpEnv) (proofs : List Json) (c : String) : CheckResult :=
  let ok := proofs.all (fun p => env.proofChallenge p == some c)
  { verified := ok, input := .str c,
    problems := if ok then [] else [mismatch "CHALLENGE_MISMATCH" .cryptography] }

def domainCheck (env : VpEnv) (proofs : List Json) (d : String) : CheckResult :=
  let ok := proofs.all (fun p => env.proofDomain p == some d)
  { verified := ok, input := .str d,
    problems := if ok then [] else [mismatch "DOMAIN_MISMATCH" .cryptography] }

/-- The holder check: every proof's verification method is controlled by the holder. -/
def holderCheck (env : VpEnv) (proofs : List Json) (h : String) : CheckResult :=
  let ok := proofs.all (fun p => ((env.proofVm p).bind env.vmController) == some h)
  { verified := ok, input := .str h,
    problems := if ok then [] else [mismatch "HOLDER_MISMATCH" .dataModel] }

/-- The verification result of 3.3.2 as a structure. -/
structure VpResult where
  verified : Bool
  presentation : Option Json
  problems : List Problem
  presentationChecks : List CheckResult
  credentials : List VcResult

/-- Reference verifier for a presentation and, by default, every credential it contains. -/
def verifyPresentation (env : VpEnv) (opts : Json) (vp : Json) : VpResult :=
  let proofs := existingProofs vp
  let checks :=
    env.vpProofs vp ++
    ((opts.str? "challenge").map (challengeCheck env proofs)).toList ++
    ((opts.str? "domain").map (domainCheck env proofs)).toList ++
    ((vp.str? "holder").map (holderCheck env proofs)).toList
  let vps := (checks.map (·.problems)).flatten ++ env.wellFormed vp
  let creds := ((vp.get? "verifiableCredential").map Json.items).getD []
  let vcrs := creds.map (verifyCredential env.toVcEnv Json.empty)
  { verified := !hasError vps && vcrs.all (·.verified)
    presentation := if opts.bool? "returnPresentation" == some true then some vp else none
    problems := vps
    presentationChecks := checks
    credentials := vcrs }

/-- 3.3.2 `returnPresentation`: "If true, then the verified presentation MUST be returned.  If
false or not provided, then the verified presentation MUST NOT be returned." -/
theorem verifyPresentation_return (env : VpEnv) (opts vp : Json) :
    ((verifyPresentation env opts vp).presentation).isSome = (opts.bool? "returnPresentation" == some true) := by
  simp only [verifyPresentation]; split <;> simp_all

/-- 3.3.2: "This is set to true if the VerifiablePresentation and all checked
VerifiableCredentials passed verification" (with 3.8.1 for each part). -/
theorem verifyPresentation_verified (env : VpEnv) (opts vp : Json) :
    (verifyPresentation env opts vp).verified = true ↔
      hasError (verifyPresentation env opts vp).problems = false ∧
      ∀ r ∈ (verifyPresentation env opts vp).credentials, r.verified = true := by
  simp [verifyPresentation, List.all_eq_true]

/-- A challenge given in the options and missing from a proof makes the presentation fail. -/
theorem challenge_mismatch_fails (env : VpEnv) (opts vp : Json) (c : String)
    (hc : opts.str? "challenge" = some c)
    (hbad : (existingProofs vp).all (fun p => env.proofChallenge p == some c) = false) :
    (verifyPresentation env opts vp).verified = false := by
  cases hv : (verifyPresentation env opts vp).verified with
  | false => rfl
  | true =>
    have h1 := ((verifyPresentation_verified env opts vp).mp hv).1
    simp only [verifyPresentation, hc] at h1
    simp [hasError, challengeCheck, hbad, mismatch, ProblemCategory.isError] at h1

/-- The 3.3.2 reference HTTP handler. -/
def verifyPresentationHttp (env : VpEnv) (req : Json) : Nat × VpResult :=
  let opts := (req.get? "options").getD Json.empty
  let vp := match req.get? "verifiablePresentation" with
    | some v => v
    | none => (req.get? "presentation").getD Json.empty
  if !verifyPresentationRequestS.ok req then (400, verifyPresentation env opts vp)
  else (200, verifyPresentation env opts vp)

/-! ## 3.3.3 Create challenge -/

/-- Challenges an instance has created, with the number of times each "has been passed to
verification endpoints as options.challenge". -/
abbrev ChallengeStore := List (String × Nat)

/-- 3.3.3: "Passing an empty body to this endpoint creates and returns a challenge string".
Fresh values come from the parameter `fresh` (a nonce source). -/
def createChallenge (fresh : Nat → String) (st : ChallengeStore) : Json × ChallengeStore :=
  let c := fresh st.length
  (.obj [("challenge", .str c)], st ++ [(c, 0)])

/-- 3.3.3: "track the number of times the challenge has been passed to verification endpoints
as options.challenge". -/
def recordChallengeUse (st : ChallengeStore) (c : String) : ChallengeStore :=
  st.map (fun p => if p.1 == c then (p.1, p.2 + 1) else p)

def challengeUses (st : ChallengeStore) (c : String) : Nat := (lookupKV st c).getD 0

theorem createChallenge_valid (fresh : Nat → String) (st : ChallengeStore) :
    challengeResponseS.ok (createChallenge fresh st).1 = true := by
  simp [createChallenge, challengeResponseS, Schema.ok, Schema.valid, lookupKV, Json.isStr]

/-- 3.6.2: "if a challenge is bound to an exchange, that challenge ceases to be valid at the date
referenced by the expires property of the exchange" (times as numbers of seconds). -/
def challengeValidAt (boundExpires : Option Nat) (now : Nat) : Bool :=
  match boundExpires with
  | some e => Nat.blt now e
  | none => true

end Owl2Verify.SemWeb.Full.Vcalm
