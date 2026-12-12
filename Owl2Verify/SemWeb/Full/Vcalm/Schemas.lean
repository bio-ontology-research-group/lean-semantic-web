import Owl2Verify.SemWeb.Full.Vcalm.Architecture
/-!
# VCALM v1.0: the request and response schemas of every endpoint (3.2 to 3.7, E)

Each endpoint table of the specification ("uses the following schema when receiving a POST",
"can result in any of these responses") is transcribed as a `Schema` value, and every
response table as a list of status codes with optional body schemas.  The names follow the
schema names the document uses (2.4 "Credential and Presentation Objects in API
Descriptions"): `Credential`, `VerifiableCredential`, `EnvelopedVerifiableCredential`,
`Presentation`, `VerifiablePresentation`, `EnvelopedVerifiablePresentation`, ...
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

open Schema

/-! ## Shared document shapes (2.4) -/

/-- "an array; each item ... MUST be a string". -/
def strArr : Schema := arr str

/-- `Credential` / `VerifiableCredential`: "@context [array] ... Each item in the @context array
MUST be a string. type [array] ... Each item in the type array MUST be a string." -/
def credentialS : Schema := obj [("@context", strArr), ("type", strArr)] []

/-- `Presentation` / `VerifiablePresentation`: the same sparse property table. -/
def presentationS : Schema := obj [("@context", strArr), ("type", strArr)] []

/-- `EnvelopedVerifiableCredential`: "@context [array] ... id [string] This MUST be a "data:"
scheme URL [RFC2397] ... type [string] This MUST be EnvelopedVerifiableCredential." -/
def envelopedVcS : Schema :=
  obj [("@context", strArr), ("id", dataUrl), ("type", constStr "EnvelopedVerifiableCredential")] []

/-- `EnvelopedVerifiablePresentation`. -/
def envelopedVpS : Schema :=
  obj [("@context", strArr), ("id", dataUrl), ("type", constStr "EnvelopedVerifiablePresentation")] []

/-- "Either an object of the following form [VerifiableCredential] or [EnvelopedVerifiableCredential]". -/
def vcOrEnvelopedS : Schema := oneOf [credentialS, envelopedVcS]

/-- "Either ... [VerifiablePresentation] or [EnvelopedVerifiablePresentation]". -/
def vpOrEnvelopedS : Schema := oneOf [presentationS, envelopedVpS]

/-- 3.8 `ProblemDetails`: "type [string] URL identifying the type of problem. title [string]
... detail [string]". -/
def problemDetailsS : Schema := obj [("type", str), ("title", str), ("detail", str)] []

/-! ## 3.2 Issuing -/

/-- 3.2.1 request: `credential`, `options` (`mandatoryPointers` string array, `credentialId`). -/
def issueCredentialRequestS : Schema :=
  obj [ ("credential", credentialS)
      , ("options", obj [("mandatoryPointers", strArr), ("credentialId", str)] []) ] []

/-- 3.2.1 201 body `IssueCredentialResponse`: `verifiableCredential` (VC or enveloped VC). -/
def issueCredentialResponseS : Schema := obj [("verifiableCredential", vcOrEnvelopedS)] []

/-- 3.2.2 200 body: the same "format returned from a successful request for a verifiable
credential". -/
def getCredentialResponseS : Schema := issueCredentialResponseS

/-! ## 3.3 Verifying -/

/-- 3.3.1 `options`: `returnResults`, `returnProblemDetails`, `returnCredential` (booleans). -/
def verifyCredentialOptionsS : Schema :=
  obj [("returnResults", bool), ("returnProblemDetails", bool), ("returnCredential", bool)] []

/-- 3.3.1: "uses one of the following schemas": a VC, or "Alternatively" an enveloped VC. -/
def verifyCredentialRequestS : Schema :=
  oneOf [ obj [("verifiableCredential", credentialS), ("options", verifyCredentialOptionsS)] []
        , obj [("verifiableCredential", envelopedVcS), ("options", verifyCredentialOptionsS)] [] ]

/-- "Results ... It MUST be an object of the following form: verified [boolean] ... input". -/
def checkResultS (input : Schema) : Schema := obj [("verified", bool), ("input", input)] []

/-- 3.3.1 `results`: `validFrom`, `validUntil`, `credentialSchema`, `credentialStatus` (with
`value [integer]`), `proof`. -/
def credentialResultsS : Schema :=
  obj [ ("validFrom", checkResultS str)
      , ("validUntil", checkResultS str)
      , ("credentialSchema", arr (checkResultS anyObj))
      , ("credentialStatus", arr (obj [("value", int), ("verified", bool), ("input", anyObj)] []))
      , ("proof", arr (checkResultS anyObj)) ] []

/-- 3.3.1 200 body: "Object to report the result of a verification process on a
VerifiableCredential": `verified`, `credential`, `problemDetails`, `results`. -/
def credentialVerificationResultS : Schema :=
  obj [ ("verified", bool), ("credential", anyObj)
      , ("problemDetails", arr problemDetailsS), ("results", credentialResultsS) ] []

/-- 3.3.2 `options`: `challenge`, `domain`, `returnPresentation`. -/
def verifyPresentationOptionsS : Schema :=
  obj [("challenge", str), ("domain", str), ("returnPresentation", bool)] []

/-- 3.3.2 request: "one of the following schemas": `verifiablePresentation` +
`options`; "Alternatively" `presentation` (unsecured); or an enveloped VP + `options`. -/
def verifyPresentationRequestS : Schema :=
  anyOf [ obj [("verifiablePresentation", presentationS), ("options", verifyPresentationOptionsS)] []
        , obj [("presentation", presentationS)] []
        , obj [("verifiablePresentation", envelopedVpS), ("options", verifyPresentationOptionsS)] [] ]

/-- 3.3.2 `results.presentation`: `challenge`, `domain`, `holder`, `proof` (each proof result
with its own `problemDetails`). -/
def presentationResultsS : Schema :=
  obj [ ("challenge", checkResultS str), ("domain", checkResultS str)
      , ("holder", checkResultS str)
      , ("proof", arr (obj [("verified", bool), ("input", anyObj),
          ("problemDetails", arr problemDetailsS)] [])) ] []

/-- 3.3.2 200 body: `verified`, `verifiablePresentation`, `problemDetails`, `results`
(`presentation`, `credentials`: one credential verification result per VC). -/
def presentationVerificationResultS : Schema :=
  obj [ ("verified", bool), ("verifiablePresentation", anyObj)
      , ("problemDetails", arr problemDetailsS)
      , ("results", obj [("presentation", presentationResultsS),
          ("credentials", arr credentialVerificationResultS)] []) ] []

/-- 3.3.3 200 body: "Object containg a challenge": `challenge [string]`. -/
def challengeResponseS : Schema := obj [("challenge", str)] []

/-! ## 3.4 Requesting a presentation (the VPR as the OpenAPI tables give it) -/

/-- A public JWK as the tables list it: `kty`, `kid`, `use`, `crv`, `x`, `y` (strings). -/
def jwkS : Schema :=
  obj [("kty", str), ("kid", str), ("use", str), ("crv", str), ("x", str), ("y", str)] []

/-- `acceptedCryptosuites` / `acceptedEnvelopes` items: "Each element SHOULD be an object with a
cryptosuite property ... string values MAY also be used".  (The tables print "MUST be a
undefined"; the prose of 3.4.2 is followed.) -/
def acceptedCryptosuiteS : Schema := oneOf [str, obj [("cryptosuite", str)] ["cryptosuite"]]
def acceptedEnvelopeS : Schema := oneOf [str, obj [("mediaType", str)] ["mediaType"]]

/-- The `credentialQuery` table of the OpenAPI description (`acceptedIssuers` items as
objects with `issuer [string]`, as printed; Observation: 3.4.2 prose allows other forms). -/
def credentialQueryApiS : Schema :=
  obj [ ("reason", str), ("example", anyObj)
      , ("acceptedIssuers", arr (obj [("issuer", str)] []))
      , ("acceptedCryptosuites", arr acceptedCryptosuiteS)
      , ("acceptedEnvelopes", arr acceptedEnvelopeS) ] []

/-- `credentialOffer` items: `mediaType`, `group`, `credential` (with `proof` items `type`,
`cryptosuite`). -/
def credentialOfferS : Schema :=
  obj [ ("mediaType", str), ("group", str)
      , ("credential", obj [("@context", strArr), ("type", strArr),
          ("proof", arr (obj [("type", str), ("cryptosuite", str)] []))] []) ] []

/-- The VPR as printed in the OpenAPI tables of 3.6.1, 3.6.2, 3.6.5, 3.6.6: "query [array] ...
Each item in the query array MUST be an object of the following form: type [array] ... Each
item in the type array MUST be a string" (Observation: 3.4.1 says a `type` "string value"). -/
def vprApiS : Schema :=
  obj [ ("query", arr (obj [("type", strArr), ("credentialQuery", credentialQueryApiS)] []))
      , ("challenge", str), ("domain", str)
      , ("acceptedEncryption", obj [("required", bool), ("jwks", arr jwkS)] [])
      , ("interact", arr (obj [("service", obj [("type", strArr), ("serviceEndpoint", str)] [])] []))
      , ("credentialOffer", arr credentialOfferS) ] []

/-! ## 3.5 Presenting -/

/-- 3.5.1 request: `verifiableCredential`, `options.selectivePointers` (string array). -/
def deriveCredentialRequestS : Schema :=
  obj [("verifiableCredential", credentialS), ("options", obj [("selectivePointers", strArr)] [])] []

/-- 3.5.1 201 body: a credential. -/
def deriveCredentialResponseS : Schema := credentialS

/-- 3.5.2 `options`: `type`, `cryptosuite`, `verificationMethod`, `proofPurpose`, `created`,
`challenge`, `domain` (strings). -/
def createPresentationOptionsS : Schema :=
  obj [ ("type", str), ("cryptosuite", str), ("verificationMethod", str), ("proofPurpose", str)
      , ("created", str), ("challenge", str), ("domain", str) ] []

def createPresentationRequestS : Schema :=
  obj [("presentation", presentationS), ("options", createPresentationOptionsS)] []

/-- 3.5.2 201 body: `verifiablePresentation` (VP or enveloped VP). -/
def createPresentationResponseS : Schema := obj [("verifiablePresentation", vpOrEnvelopedS)] []

/-- 3.5.3 200 body: "Each item in the array MUST be" a presentation. -/
def getPresentationsResponseS : Schema := arr presentationS

/-- 3.5.4 200 body: a presentation. -/
def getPresentationResponseS : Schema := presentationS

/-! ## 3.6 Workflows and exchanges -/

/-- `presentationSchema` / `verifyPresentationResponseSchema`: "Either A JSON Schema ...
type ... The value MUST be JsonSchema. jsonSchema [object] or An alternate ... type [string]".
The second alternative also matches the first (any `type` string), so the alternatives are
read inclusively (Observation). -/
def presentationSchemaS : Schema :=
  anyOf [obj [("type", constStr "JsonSchema"), ("jsonSchema", anyObj)] [], obj [("type", str)] []]

/-- `openId`: "Either `createAuthorizationRequest [string]` or `authorizationRequest [object]`
or `clientProfiles [object]`". -/
def openIdS : Schema :=
  oneOf [ obj [("createAuthorizationRequest", str)] ["createAuthorizationRequest"]
        , obj [("authorizationRequest", anyObj)] ["authorizationRequest"]
        , obj [("clientProfiles", anyObj)] ["clientProfiles"] ]

/-- Issue request objects: "credentialTemplateId [string] or ... credentialTemplateIndex
[string]" (Observation: Example 31 uses the integer 0, so both are accepted here). -/
def issueRequestS : Schema :=
  oneOf [ obj [("credentialTemplateId", str), ("result", str)] ["credentialTemplateId"]
        , obj [("credentialTemplateIndex", anyOf [str, int]), ("result", str)] ["credentialTemplateIndex"] ]

/-- Step data "to be included if a template is not used". -/
def stepDataS : Schema :=
  obj [ ("createChallenge", bool)
      , ("verifiablePresentationRequest", vprApiS)
      , ("verifiablePresentation", presentationS)
      , ("redirectUrl", str)
      , ("callback", obj [("url", str)] [])
      , ("issueRequests", arr issueRequestS)
      , ("presentationSchema", presentationSchemaS)
      , ("verifyPresentationResponseSchema", presentationSchemaS)
      , ("nextStep", str)
      , ("openId", openIdS) ] []

/-- `stepTemplate`: "type [string] ... template [string]". -/
def stepTemplateS : Schema :=
  obj [("stepTemplate", obj [("type", str), ("template", str)] [])] ["stepTemplate"]

/-- A step: "Either Step data ... or an object of the following form: stepTemplate".  The
exclusivity "Either this must be present or the other step data must be present, but not both
sets" is the separate check `stepExclusive` (Workflow). -/
def stepS : Schema := anyOf [stepDataS, stepTemplateS]

/-- `steps`: an object whose every member (a STEP_NAME) is a step.  Checked member-wise by
`stepsOk` below, since `Schema` has no `additionalProperties` schema. -/
def stepsOk (j : Json) : Bool :=
  match j with
  | .obj kvs => !kvs.isEmpty && kvs.all (fun p => stepS.ok p.2)
  | _ => false

/-- 3.6.1 request: `id`, `initialStep` ("REQUIRED"), `controller`, `authorization.oauth2.
issuerConfigUrl`, `credentialTemplates` (`id`, `type`, `template`), `steps` ("REQUIRED"). -/
def createWorkflowRequestS : Schema :=
  obj [ ("id", str), ("initialStep", str), ("controller", str)
      , ("authorization", obj [("oauth2", obj [("issuerConfigUrl", str)] [])] [])
      , ("credentialTemplates", arr (obj [("id", str), ("type", str), ("template", str)] []))
      , ("steps", anyObj) ] ["initialStep", "steps"]

def createWorkflowRequestOk (j : Json) : Bool :=
  createWorkflowRequestS.ok j && (match j.get? "steps" with | some s => stepsOk s | none => false)

/-- 3.6.2 200 body: the same members (all printed as optional except `initialStep`). -/
def workflowConfigS : Schema :=
  obj [ ("id", str), ("initialStep", str), ("controller", str)
      , ("authorization", obj [("oauth2", obj [("issuerConfigUrl", str)] [])] [])
      , ("credentialTemplates", arr (obj [("type", str), ("template", str)] []))
      , ("steps", anyObj) ] []

/-- 3.6.3 request: `expires` (an XML Schema `dateTimeStamp`, checked by a parameter),
`variables`, `openId`. -/
def createExchangeRequestS : Schema :=
  obj [("expires", str), ("variables", anyObj), ("openId", openIdS)] []

/-- 3.6.4 200 body: `protocols` with `interact`, `inviteRequest`, `vcapi`, `didcomm`,
`oid4vci-1.0`, `oid4vp-1.0`, `OID4VCI`, `OID4VP` (strings). -/
def exchangeProtocolsS : Schema :=
  obj [("protocols", obj [ ("interact", str), ("inviteRequest", str), ("vcapi", str)
    , ("didcomm", str), ("oid4vci-1.0", str), ("oid4vp-1.0", str)
    , ("OID4VCI", str), ("OID4VP", str) ] [])] ["protocols"]

/-- 3.6.5 200 body: `verifiablePresentationRequest`. -/
def currentVprResponseS : Schema := obj [("verifiablePresentationRequest", vprApiS)] []

/-- 3.6.6 request bodies (the alternatives of the table): empty, a VPR, an enveloped VP, an
array of VPs, `exchangeVerifiablePresentation` (object or array, with `exchangeData`),
`redirectUrl`, `done`; each with an optional `referenceId`. -/
def exchangeRequestS : Schema :=
  anyOf [ obj [("verifiablePresentationRequest", vprApiS), ("referenceId", str)] ["verifiablePresentationRequest"]
        , obj [("verifiablePresentation", vpOrEnvelopedS), ("referenceId", str)] ["verifiablePresentation"]
        , obj [("verifiablePresentation", arr vpOrEnvelopedS), ("referenceId", str)] ["verifiablePresentation"]
        , obj [("exchangeVerifiablePresentation", obj [("@context", strArr), ("type", strArr), ("exchangeData", anyObj)] []), ("referenceId", str)] ["exchangeVerifiablePresentation"]
        , obj [("exchangeVerifiablePresentation", arr (obj [("@context", strArr), ("type", strArr), ("exchangeData", anyObj)] [])), ("referenceId", str)] ["exchangeVerifiablePresentation"]
        , obj [("redirectUrl", str), ("referenceId", str)] ["redirectUrl"]
        , obj [("done", bool)] ["done"]
        , emptyObj ]

/-- 3.6.6 200 bodies: "An object empty of exchange continuation properties ... or" a VPR, a VP
(or enveloped VP), an array of VPs, a `redirectUrl`, `done`; each with optional `referenceId`. -/
def exchangeResponseS : Schema :=
  anyOf [ emptyObj
        , obj [("verifiablePresentationRequest", vprApiS), ("referenceId", str)] ["verifiablePresentationRequest"]
        , obj [("verifiablePresentation", vpOrEnvelopedS), ("referenceId", str)] ["verifiablePresentation"]
        , obj [("verifiablePresentation", arr any), ("referenceId", str)] ["verifiablePresentation"]
        , obj [("redirectUrl", str), ("referenceId", str)] ["redirectUrl"]
        , obj [("done", bool)] ["done"] ]

/-- 3.6.7 200 body: `id`, `sequence [integer]`, `expires`, `step`, `state`, `lastError`
(problem details), `variables.results.STEP_NAME.verifiablePresentation`, `openId`,
`inviteRequest.inviteResponse` (`url`, `purpose`, `referenceId`). -/
def exchangeStateS : Schema :=
  obj [ ("id", str), ("sequence", int), ("expires", str), ("step", str), ("state", str)
      , ("lastError", problemDetailsS)
      , ("variables", obj [("results", anyObj)] [])
      , ("openId", obj [("clientProfileId", anyObj), ("authorizationResponse", anyObj),
          ("presentationSubmission", anyObj)] [])
      , ("inviteRequest", obj [("inviteResponse", obj [("url", str), ("purpose", str),
          ("referenceId", str)] [])] []) ] []

/-- 3.6.7: "The status ("pending" | "active" | "complete" | "invalid") of the exchange". -/
def exchangeStateValues : List String := ["pending", "active", "complete", "invalid"]

def exchangeStateOk (j : Json) : Bool :=
  exchangeStateS.ok j &&
    (match j.str? "state" with | some s => exchangeStateValues.contains s | none => true)

/-- 3.6.8 callback request: `event.data.exchangeId` ("A URL to the exchange state"). -/
def callbackRequestS : Schema :=
  obj [("event", obj [("data", obj [("exchangeId", str)] [])] [])] []

/-! ## 3.7 Interactions -/

/-- 3.7.5 inviteRequest POST data: `url`, `purpose`, `referenceId`. -/
def inviteResponseS : Schema := obj [("url", str), ("purpose", str), ("referenceId", str)] []

/-! ## Appendix E: status lists -/

/-- E.1 request: `statusPurpose`, `id`, `indexAllocator`, `options`. -/
def createStatusListRequestS : Schema :=
  obj [("statusPurpose", str), ("id", str), ("indexAllocator", str), ("options", anyObj)] []

/-- E.1 201 body: `verifiableCredential`, `id`. -/
def createStatusListResponseS : Schema := obj [("verifiableCredential", credentialS), ("id", str)] []

/-- E.2 200 body: a credential. -/
def getStatusListResponseS : Schema := credentialS

/-- E.3 request: `credentialId`, `credentialStatus` (`id`, `type`, `statusPurpose`,
`statusListIndex`, `statusListCredential`, all strings), `status [boolean]`,
`indexAllocator`. -/
def updateStatusRequestS : Schema :=
  obj [ ("credentialId", str)
      , ("credentialStatus", obj [("id", str), ("type", str), ("statusPurpose", str),
          ("statusListIndex", str), ("statusListCredential", str)] [])
      , ("status", bool), ("indexAllocator", str) ] []

/-! ## Response tables -/

/-- One documented response: status code, and the body schema when the table gives one. -/
structure ResponseSpec where
  code : Nat
  body : Option Schema

/-- The documented request schema and responses of every endpoint. -/
structure EndpointSpec where
  endpoint : Endpoint
  request : Option Schema
  responses : List ResponseSpec

def r (c : Nat) : ResponseSpec := ⟨c, none⟩
def rb (c : Nat) (s : Schema) : ResponseSpec := ⟨c, some s⟩

/-- All endpoint tables, in document order. -/
def endpointSpecs : List EndpointSpec :=
  [ ⟨(.post, "/credentials/issue"), some issueCredentialRequestS, [rb 201 issueCredentialResponseS, r 400]⟩
  , ⟨(.get, "/credentials/{id}"), none, [rb 200 getCredentialResponseS, r 400, r 401, r 404, r 410, r 418]⟩
  , ⟨(.delete, "/credentials/{id}"), none, [r 202, r 400, r 401, r 404, r 410]⟩
  , ⟨(.post, "/credentials/verify"), some verifyCredentialRequestS, [rb 200 credentialVerificationResultS, r 400]⟩
  , ⟨(.post, "/presentations/verify"), some verifyPresentationRequestS, [rb 200 presentationVerificationResultS, r 400, r 413, r 429]⟩
  , ⟨(.post, "/challenges"), none, [rb 200 challengeResponseS, r 400]⟩
  , ⟨(.post, "/credentials/derive"), some deriveCredentialRequestS, [rb 201 deriveCredentialResponseS, r 400]⟩
  , ⟨(.post, "/presentations"), some createPresentationRequestS, [rb 201 createPresentationResponseS, r 400]⟩
  , ⟨(.get, "/presentations"), none, [rb 200 getPresentationsResponseS, r 400, r 401, r 410]⟩
  , ⟨(.get, "/presentations/{id}"), none, [rb 200 getPresentationResponseS, r 400, r 401, r 404, r 410]⟩
  , ⟨(.delete, "/presentations/{id}"), none, [r 202, r 400, r 401, r 404, r 410]⟩
  , ⟨(.post, "/workflows"), some createWorkflowRequestS, [r 201, r 204, r 400, r 401, r 500]⟩
  , ⟨(.get, "/workflows/{localWorkflowId}"), none, [rb 200 workflowConfigS, r 400, r 401, r 404, r 500]⟩
  , ⟨(.post, "/workflows/{localWorkflowId}/exchanges"), some createExchangeRequestS, [r 201, r 204, r 400, r 401, r 404, r 500]⟩
  , ⟨(.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/protocols"), none, [rb 200 exchangeProtocolsS, r 400, r 401, r 404, r 500]⟩
  , ⟨(.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}/request"), none, [rb 200 currentVprResponseS, r 404, r 500]⟩
  , ⟨(.post, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}"), some exchangeRequestS, [rb 200 exchangeResponseS, r 400, r 401, r 404, r 500]⟩
  , ⟨(.get, "/workflows/{localWorkflowId}/exchanges/{localExchangeId}"), none, [rb 200 exchangeStateS, r 400, r 401, r 404, r 500]⟩
  , ⟨(.post, "/callbacks/{localCallbackId}"), some callbackRequestS, [r 200, r 400]⟩
  , ⟨(.post, "/status-lists"), some createStatusListRequestS, [rb 201 createStatusListResponseS, r 400]⟩
  , ⟨(.get, "/status-lists/{id}"), none, [rb 200 getStatusListResponseS, r 404]⟩
  , ⟨(.post, "/credentials/status"), some updateStatusRequestS, [r 200, r 400, r 404]⟩ ]

/-- The documented status codes of an endpoint. -/
def documentedCodes (e : Endpoint) : List Nat :=
  match endpointSpecs.find? (fun s => s.endpoint == e) with
  | some s => s.responses.map (·.code)
  | none => []

/-- A response conforms to its table: a documented code, and a body matching the documented
schema if one is given. -/
def responseDocumented (e : Endpoint) (code : Nat) (body : Option Json) : Bool :=
  match endpointSpecs.find? (fun s => s.endpoint == e) with
  | none => false
  | some s =>
    match s.responses.find? (fun rs => rs.code == code) with
    | none => false
    | some rs => match rs.body, body with
      | some sch, some b => sch.ok b
      | some _, none => false
      | none, _ => true

/-- 3.2.2: "418 | I'm a teapot - MUST not be returned outside of pre-arranged scenarios between
both parties". -/
def TeapotRule (preArranged : Bool) (code : Nat) : Prop := code = 418 → preArranged = true

/-- Every endpoint with a table has a defining section (consistency of the two lists). -/
theorem specs_defined :
    (endpointSpecs.map (·.endpoint)).all
      (fun e => (definedEndpoints.map (·.1)).contains e) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Vcalm
