import Owl2Verify.SemWeb.Full.VerifiableCredentials.Processing

/-!
# Verifiable Credentials Data Model v2.0: Appendix A, Validation (non-normative)

The appendix describes what a verifier is expected to check after verification (7.1), section
by section: A.1 requested credential types and their mandatory claims, A.3 the issuer and the
controller of the verification method, A.4 (note) the binding of holder and subject, A.5 the
start of the validity period not in the future, A.6 the cryptographic proof, A.7 the end of the
validity period not in the past, A.8 status, A.9 schemas, A.10 fitness for purpose.  Business
rules are parameters of a `ValidationPolicy`; nothing here is a conformance requirement.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- The verifier's business rules (all parameters). -/
structure ValidationPolicy where
  /-- the time of validation -/
  now : Instant
  /-- A.1: the credential types the verifier requested -/
  requestedTypes : List String
  /-- A.1: "a set of mandatory and optional claims that are associated with that type";
  `mandatoryClaims t j` = the mandatory claims of type `t` are in `j` -/
  mandatoryClaims : String → Json → Bool
  /-- A.3 / A.10: "the issuer is trusted by the verifier to make the claims at hand" -/
  trustedIssuer : String → Bool
  /-- A.3: require the verified controller of the verification method to be the issuer -/
  controllerMustBeIssuer : Bool
  /-- A.8: "evaluated by the verifier according to the credentialStatus type definition ... and
  the verifier's own status evaluation criteria"; `none` = cannot evaluate -/
  statusOk : Json → Option Bool
  /-- A.9: processing of `credentialSchema` by type -/
  schemas : SchemaProcessors
  /-- A.10: "whether the custom properties in the verifiable credential are appropriate for the
  verifier's purpose" -/
  fitForPurpose : Json → Bool

/-- What validation can report. -/
inductive ValidationFailure where
  | notVerified            -- A.6
  | typeNotRequested       -- A.1
  | mandatoryClaimsMissing -- A.1
  | issuerUnknown          -- A.3
  | issuerNotTrusted       -- A.3, A.10
  | controllerNotIssuer    -- A.3
  | notYetValid            -- A.5
  | expired                -- A.7
  | statusFailed           -- A.8
  | statusUnknown          -- A.8
  | schemaInvalid          -- A.9
  | schemaUnknown          -- A.9
  | notFitForPurpose       -- A.10
  | holderNotSubject       -- A.4 (note)
  deriving Repr, BEq

/-- 4.7: the issuer's identifier (a URL, or the `id` of the issuer object). -/
def issuerId (j : Json) : Option String :=
  match j.get? "issuer" with
  | some (.str s) => some s
  | some o@(.obj _) => (o.get? "id").bind Json.asStr?
  | _ => none

/-- 4.13: the holder's identifier. -/
def holderId (vp : Json) : Option String :=
  match vp.get? "holder" with
  | some (.str s) => some s
  | some o@(.obj _) => (o.get? "id").bind Json.asStr?
  | _ => none

/-- 4.8: the `id`s of the subjects of a credential. -/
def subjectIds (j : Json) : List String :=
  match j.get? "credentialSubject" with
  | some v => v.items.filterMap (fun x => (x.get? "id").bind Json.asStr?)
  | none => []

/-- A.5 and A.7: "a verifier can check that the start of the validity period ... is not in the
future" and "that the end of the validity period ... is not in the past" (the same comparison as
`validAt`, reported separately). -/
def validityFailures (j : Json) (now : Instant) : List ValidationFailure :=
  (match j.get? "validFrom" with
   | some (.str s) => match parseDateTime s with
     | some d => if d.toInstant.le now then [] else [.notYetValid]
     | none => [.notYetValid]
   | _ => [])
  ++ (match j.get? "validUntil" with
      | some (.str s) => match parseDateTime s with
        | some d => if now.le d.toInstant then [] else [.expired]
        | none => [.expired]
      | _ => [])

/-- A.8: every status entry is evaluated. -/
def statusFailures (pol : ValidationPolicy) (j : Json) : List ValidationFailure :=
  match j.get? "credentialStatus" with
  | some v => v.items.flatMap (fun e =>
      match pol.statusOk e with
      | some true => []
      | some false => [.statusFailed]
      | none => [.statusUnknown])
  | none => []

/-- Validation of one credential, given the output of the verification algorithm (7.1). -/
def validateCredential (pol : ValidationPolicy) (out : VerificationOutput) (j : Json) :
    List ValidationFailure :=
  -- A.6
  (if out.status then [] else [.notVerified])
  -- A.1
  ++ (if pol.requestedTypes.all (fun t => (typesOf j).contains t) then [] else [.typeNotRequested])
  ++ (if pol.requestedTypes.all (fun t => pol.mandatoryClaims t j) then [] else [.mandatoryClaimsMissing])
  -- A.3, A.10
  ++ (match issuerId j with
      | none => [.issuerUnknown]
      | some i =>
        (if pol.trustedIssuer i then [] else [.issuerNotTrusted])
        ++ (if pol.controllerMustBeIssuer && out.controller != some i then [.controllerNotIssuer] else []))
  -- A.5, A.7
  ++ validityFailures j pol.now
  -- A.8
  ++ statusFailures pol j
  -- A.9
  ++ (match schemasValid pol.schemas j with
      | some true => []
      | some false => [.schemaInvalid]
      | none => [.schemaUnknown])
  -- A.10
  ++ (if pol.fitForPurpose j then [] else [.notFitForPurpose])

/-- A.4, note "Validation is the process of applying business rules": "The identifier in the
holder property of the verifiable presentation and at least one identifier property of at least
one object in the credentialSubject array are the same." -/
def holderIsSubject (vp : Json) : Bool :=
  match holderId vp, vp.get? "verifiableCredential" with
  | some h, some v => v.items.any (fun c => (subjectIds c).contains h)
  | _, _ => false

def validatePresentation (_pol : ValidationPolicy) (out : VerificationOutput) (vp : Json) :
    List ValidationFailure :=
  (if out.status then [] else [.notVerified])
  ++ (if holderIsSubject vp then [] else [.holderNotSubject])

/-- A.5 and A.7 agree with the validity period of 4.9 (`validAt`). -/
theorem validityFailures_eq_validAt (j : Json) (t : Instant) :
    (validityFailures j t).isEmpty = validAt j t := by
  have hb : ∀ (a b : List ValidationFailure), (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
    intro a b; cases a <;> simp
  unfold validityFailures validAt
  simp only [hb]
  congr 1
  · cases j.get? "validFrom" with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i s
      cases hp : parseDateTime s with
      | none => simp [hp]
      | some d => cases hl : d.toInstant.le t <;> simp [hp, hl]
  · cases j.get? "validUntil" with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i s
      cases hp : parseDateTime s with
      | none => simp [hp]
      | some d => cases hl : t.le d.toInstant <;> simp [hp, hl]

end Owl2Verify.SemWeb.Full.VerifiableCredentials
