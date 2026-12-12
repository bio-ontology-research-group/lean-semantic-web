import Owl2Verify.SemWeb.Full.VerifiableCredentials.BaseContext

/-!
# Verifiable Credentials Data Model v2.0: which terms a document's contexts define
(sections 4.3, 5.2, 6.1, B.1)

Section 5.2: "If a conforming document does not use JSON-LD Contexts that define all terms
used, it MUST include the https://www.w3.org/ns/credentials/undefined-terms/v2 as the last value
in the @context property."  Whether a term is defined at a given place of a JSON-LD document
depends on the JSON-LD 1.1 context rules.  This file transcribes the part of those rules that
decides *which* terms are in scope (not what they expand to):

* an embedded `@context` (string, object, array, `null`) changes the active context of its node
  and of everything below it;
* a type-scoped context (the `@context` inside the definition of a type term such as
  `VerifiableCredential`) applies to the properties of the node that has the type, and is not
  propagated to nested nodes (JSON-LD 1.1, `@propagate` defaults to `false`);
* a property-scoped context (the `@context` inside the definition of a property term such as
  `proofPurpose`) applies to the value of that property and everything below it;
* `"@context": null` in a property-scoped definition (`verifiableCredential`) clears the active
  context: the embedded credential has to bring its own `@context`;
* `@vocab` makes every term defined; a key containing `:` is an IRI or compact IRI, not a term;
* values of `@json` terms, of keyword aliases (`id`, `type`) and value objects are not entered.

Modelling notes: JSON-LD features the base context does not use (`@propagate`, `@import`,
`@nest`, `@reverse`, `@included`, `@prefix`) are not modelled; a context URL whose content is
unknown to the check (`ContextInfo` absent) is assumed to define every term, as before.
Type values are not counted as terms here: they are checked by section 4.5 (`Req.typeInvalid`).
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- What a context URL defines: the terms it maps, and whether it sets `@vocab` (then every
term is defined, section 6.1). -/
structure ContextInfo where
  terms : List String
  vocab : Bool

/-- Structural comparison of term definitions with fuel (decidable by evaluation). -/
def TermDef.eqF : Nat → TermDef → TermDef → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    a.term == b.term && a.iri == b.iri && a.coercion == b.coercion && a.container == b.container
      && a.innerNull == b.innerNull && a.isProtected == b.isProtected
      && (match a.inner, b.inner with
          | none, none => true
          | some xs, some ys => xs.length == ys.length && (xs.zip ys).all (fun p => TermDef.eqF n p.1 p.2)
          | _, _ => false)

/-- The term definitions of the base context (B.1) written out: the reader `baseTerms` applied
to `baseContextJson`, evaluated once and stated as a literal (`baseTermsLit_eq`), so that the
checks below do not re-read the context file. -/
def baseTermsLit : List TermDef := [
  ⟨"id", "@id", .none, none, none, false, true⟩,
  ⟨"type", "@type", .none, none, none, false, true⟩,
  ⟨"description", "https://schema.org/description", .none, none, none, false, true⟩,
  ⟨"digestMultibase", "https://w3id.org/security#digestMultibase", (.datatype "https://w3id.org/security#multibase"), none, none, false, true⟩,
  ⟨"digestSRI", "https://www.w3.org/2018/credentials#digestSRI", (.datatype "https://www.w3.org/2018/credentials#sriString"), none, none, false, true⟩,
  ⟨"mediaType", "https://schema.org/encodingFormat", .none, none, none, false, true⟩,
  ⟨"name", "https://schema.org/name", .none, none, none, false, true⟩,
  ⟨"VerifiableCredential", "https://www.w3.org/2018/credentials#VerifiableCredential", .none, none, (some [
      ⟨"id", "@id", .none, none, none, false, true⟩,
      ⟨"type", "@type", .none, none, none, false, true⟩,
      ⟨"confidenceMethod", "https://www.w3.org/2018/credentials#confidenceMethod", .id, none, none, false, true⟩,
      ⟨"credentialSchema", "https://www.w3.org/2018/credentials#credentialSchema", .id, none, none, false, true⟩,
      ⟨"credentialStatus", "https://www.w3.org/2018/credentials#credentialStatus", .id, none, none, false, true⟩,
      ⟨"credentialSubject", "https://www.w3.org/2018/credentials#credentialSubject", .id, none, none, false, true⟩,
      ⟨"description", "https://schema.org/description", .none, none, none, false, true⟩,
      ⟨"evidence", "https://www.w3.org/2018/credentials#evidence", .id, none, none, false, true⟩,
      ⟨"issuer", "https://www.w3.org/2018/credentials#issuer", .id, none, none, false, true⟩,
      ⟨"name", "https://schema.org/name", .none, none, none, false, true⟩,
      ⟨"proof", "https://w3id.org/security#proof", .id, (some "@graph"), none, false, true⟩,
      ⟨"refreshService", "https://www.w3.org/2018/credentials#refreshService", .id, none, none, false, true⟩,
      ⟨"relatedResource", "https://www.w3.org/2018/credentials#relatedResource", .id, none, none, false, true⟩,
      ⟨"renderMethod", "https://www.w3.org/2018/credentials#renderMethod", .id, none, none, false, true⟩,
      ⟨"termsOfUse", "https://www.w3.org/2018/credentials#termsOfUse", .id, none, none, false, true⟩,
      ⟨"validFrom", "https://www.w3.org/2018/credentials#validFrom", (.datatype "http://www.w3.org/2001/XMLSchema#dateTime"), none, none, false, true⟩,
      ⟨"validUntil", "https://www.w3.org/2018/credentials#validUntil", (.datatype "http://www.w3.org/2001/XMLSchema#dateTime"), none, none, false, true⟩]), false, true⟩,
  ⟨"EnvelopedVerifiableCredential", "https://www.w3.org/2018/credentials#EnvelopedVerifiableCredential", .none, none, none, false, true⟩,
  ⟨"VerifiablePresentation", "https://www.w3.org/2018/credentials#VerifiablePresentation", .none, none, (some [
      ⟨"id", "@id", .none, none, none, false, true⟩,
      ⟨"type", "@type", .none, none, none, false, true⟩,
      ⟨"holder", "https://www.w3.org/2018/credentials#holder", .id, none, none, false, true⟩,
      ⟨"proof", "https://w3id.org/security#proof", .id, (some "@graph"), none, false, true⟩,
      ⟨"termsOfUse", "https://www.w3.org/2018/credentials#termsOfUse", .id, none, none, false, true⟩,
      ⟨"verifiableCredential", "https://www.w3.org/2018/credentials#verifiableCredential", .id, (some "@graph"), none, true, true⟩]), false, true⟩,
  ⟨"EnvelopedVerifiablePresentation", "https://www.w3.org/2018/credentials#EnvelopedVerifiablePresentation", .none, none, none, false, true⟩,
  ⟨"JsonSchemaCredential", "https://www.w3.org/2018/credentials#JsonSchemaCredential", .none, none, none, false, true⟩,
  ⟨"JsonSchema", "https://www.w3.org/2018/credentials#JsonSchema", .none, none, (some [
      ⟨"id", "@id", .none, none, none, false, true⟩,
      ⟨"type", "@type", .none, none, none, false, true⟩,
      ⟨"jsonSchema", "https://www.w3.org/2018/credentials#jsonSchema", .json, none, none, false, true⟩]), false, true⟩,
  ⟨"BitstringStatusListCredential", "https://www.w3.org/ns/credentials/status#BitstringStatusListCredential", .none, none, none, false, true⟩,
  ⟨"BitstringStatusList", "https://www.w3.org/ns/credentials/status#BitstringStatusList", .none, none, (some [
      ⟨"id", "@id", .none, none, none, false, true⟩,
      ⟨"type", "@type", .none, none, none, false, true⟩,
      ⟨"encodedList", "https://www.w3.org/ns/credentials/status#encodedList", (.datatype "https://w3id.org/security#multibase"), none, none, false, true⟩,
      ⟨"statusPurpose", "https://www.w3.org/ns/credentials/status#statusPurpose", .none, none, none, false, true⟩,
      ⟨"ttl", "https://www.w3.org/ns/credentials/status#ttl", .none, none, none, false, true⟩]), false, true⟩,
  ⟨"BitstringStatusListEntry", "https://www.w3.org/ns/credentials/status#BitstringStatusListEntry", .none, none, (some [
      ⟨"id", "@id", .none, none, none, false, true⟩,
      ⟨"type", "@type", .none, none, none, false, true⟩,
      ⟨"statusListCredential", "https://www.w3.org/ns/credentials/status#statusListCredential", .id, none, none, false, true⟩,
      ⟨"statusListIndex", "https://www.w3.org/ns/credentials/status#statusListIndex", .none, none, none, false, true⟩,
      ⟨"statusPurpose", "https://www.w3.org/ns/credentials/status#statusPurpose", .none, none, none, false, true⟩,
      ⟨"statusMessage", "https://www.w3.org/ns/credentials/status#statusMessage", .none, none, (some [
          ⟨"id", "@id", .none, none, none, false, true⟩,
          ⟨"type", "@type", .none, none, none, false, true⟩,
          ⟨"message", "https://www.w3.org/ns/credentials/status#message", .none, none, none, false, true⟩,
          ⟨"status", "https://www.w3.org/ns/credentials/status#status", .none, none, none, false, true⟩]), false, true⟩,
      ⟨"statusReference", "https://www.w3.org/ns/credentials/status#statusReference", .id, none, none, false, true⟩,
      ⟨"statusSize", "https://www.w3.org/ns/credentials/status#statusSize", (.datatype "https://www.w3.org/2001/XMLSchema#integer"), none, none, false, true⟩]), false, true⟩,
  ⟨"DataIntegrityProof", "https://w3id.org/security#DataIntegrityProof", .none, none, (some [
      ⟨"id", "@id", .none, none, none, false, true⟩,
      ⟨"type", "@type", .none, none, none, false, true⟩,
      ⟨"challenge", "https://w3id.org/security#challenge", .none, none, none, false, true⟩,
      ⟨"created", "http://purl.org/dc/terms/created", (.datatype "http://www.w3.org/2001/XMLSchema#dateTime"), none, none, false, true⟩,
      ⟨"cryptosuite", "https://w3id.org/security#cryptosuite", (.datatype "https://w3id.org/security#cryptosuiteString"), none, none, false, true⟩,
      ⟨"domain", "https://w3id.org/security#domain", .none, none, none, false, true⟩,
      ⟨"expires", "https://w3id.org/security#expiration", (.datatype "http://www.w3.org/2001/XMLSchema#dateTime"), none, none, false, true⟩,
      ⟨"nonce", "https://w3id.org/security#nonce", .none, none, none, false, true⟩,
      ⟨"previousProof", "https://w3id.org/security#previousProof", .id, none, none, false, true⟩,
      ⟨"proofPurpose", "https://w3id.org/security#proofPurpose", .vocab, none, (some [
          ⟨"id", "@id", .none, none, none, false, true⟩,
          ⟨"type", "@type", .none, none, none, false, true⟩,
          ⟨"assertionMethod", "https://w3id.org/security#assertionMethod", .id, (some "@set"), none, false, true⟩,
          ⟨"authentication", "https://w3id.org/security#authenticationMethod", .id, (some "@set"), none, false, true⟩,
          ⟨"capabilityDelegation", "https://w3id.org/security#capabilityDelegationMethod", .id, (some "@set"), none, false, true⟩,
          ⟨"capabilityInvocation", "https://w3id.org/security#capabilityInvocationMethod", .id, (some "@set"), none, false, true⟩,
          ⟨"keyAgreement", "https://w3id.org/security#keyAgreementMethod", .id, (some "@set"), none, false, true⟩]), false, true⟩,
      ⟨"proofValue", "https://w3id.org/security#proofValue", (.datatype "https://w3id.org/security#multibase"), none, none, false, true⟩,
      ⟨"verificationMethod", "https://w3id.org/security#verificationMethod", .id, none, none, false, true⟩]), false, true⟩,
  ⟨"...", "https://www.iana.org/assignments/jwt#...", .none, none, none, false, true⟩,
  ⟨"_sd", "https://www.iana.org/assignments/jwt#_sd", .json, none, none, false, true⟩,
  ⟨"_sd_alg", "https://www.iana.org/assignments/jwt#_sd_alg", .none, none, none, false, true⟩,
  ⟨"aud", "https://www.iana.org/assignments/jwt#aud", .id, none, none, false, true⟩,
  ⟨"cnf", "https://www.iana.org/assignments/jwt#cnf", .none, none, (some [
      ⟨"kid", "https://www.iana.org/assignments/jwt#kid", .id, none, none, false, true⟩,
      ⟨"jwk", "https://www.iana.org/assignments/jwt#jwk", .json, none, none, false, true⟩]), false, true⟩,
  ⟨"exp", "https://www.iana.org/assignments/jwt#exp", (.datatype "https://www.w3.org/2001/XMLSchema#nonNegativeInteger"), none, none, false, true⟩,
  ⟨"iat", "https://www.iana.org/assignments/jwt#iat", (.datatype "https://www.w3.org/2001/XMLSchema#nonNegativeInteger"), none, none, false, true⟩,
  ⟨"iss", "https://www.iana.org/assignments/jose#iss", .id, none, none, false, true⟩,
  ⟨"jku", "https://www.iana.org/assignments/jose#jku", .id, none, none, false, true⟩,
  ⟨"kid", "https://www.iana.org/assignments/jose#kid", .id, none, none, false, true⟩,
  ⟨"nbf", "https://www.iana.org/assignments/jwt#nbf", (.datatype "https://www.w3.org/2001/XMLSchema#nonNegativeInteger"), none, none, false, true⟩,
  ⟨"sub", "https://www.iana.org/assignments/jose#sub", .id, none, none, false, true⟩,
  ⟨"x5u", "https://www.iana.org/assignments/jose#x5u", .id, none, none, false, true⟩]

theorem baseTermsLit_eq :
    (baseTermsLit.length == baseTerms.length
      && (baseTermsLit.zip baseTerms).all (fun p => TermDef.eqF 6 p.1 p.2)) = true := by decide

/-- The active context, reduced to what decides definedness: the term definitions in force
(most recent first), whether `@vocab` is set, and whether a context of unknown content was
applied (`open`: every term counts as defined, a modelling choice). -/
structure ActiveCtx where
  defs : List TermDef
  vocab : Bool
  isOpen : Bool

def ActiveCtx.empty : ActiveCtx := ⟨[], false, false⟩

def ActiveCtx.lookup (a : ActiveCtx) (k : String) : Option TermDef := a.defs.find? (·.term == k)

/-- A key is defined: a term in force, an IRI or compact IRI (contains `:`), or covered by
`@vocab` / an unknown context. -/
def ActiveCtx.defines (a : ActiveCtx) (k : String) : Bool :=
  a.isOpen || a.vocab || hasChar k ':' || (a.lookup k).isSome

def ActiveCtx.push (a : ActiveCtx) (ds : List TermDef) : ActiveCtx := { a with defs := ds ++ a.defs }

/-- A term known only by name (contexts other than the base context, `ContextInfo`). -/
def TermDef.simple (t : String) : TermDef := ⟨t, "", .none, none, none, false, false⟩

/-- Apply one item of a `@context` value (JSON-LD 1.1 context processing, as far as
definedness goes): `null` clears, the base context URL adds its term table, another URL adds
what `info` knows about it (or opens the context when unknown), an object adds its term
definitions and its `@vocab`. -/
def applyContextItem (info : String → Option ContextInfo) (a : ActiveCtx) : Json → ActiveCtx
  | .null => ActiveCtx.empty
  | .str u =>
    if u == baseContextUrl then a.push baseTermsLit
    else match info u with
      | some ci => { a.push (ci.terms.map TermDef.simple) with vocab := a.vocab || ci.vocab }
      | none => { a with isOpen := true }
  | o@(.obj kvs) =>
    let a' := a.push (TermDef.readContext 6 o)
    match kvs.find? (fun p => p.1 == "@vocab") with
    | some (_, .null) => { a' with vocab := false }
    | some _ => { a' with vocab := true }
    | none => a'
  | _ => a

/-- Apply a whole `@context` value (a single item or an array, in order). -/
def applyContext (info : String → Option ContextInfo) (a : ActiveCtx) (c : Json) : ActiveCtx :=
  c.items.foldl (applyContextItem info) a

/-- Decimal numeral for array positions in paths. -/
def idxStr (n : Nat) : String := String.ofList (Nat.toDigits 10 n)

/-- The type values of a node object (`type` or `@type`, string or array of strings). -/
def nodeTypes (kvs : List (String × Json)) : List String :=
  kvs.flatMap (fun p =>
    if p.1 == "type" || p.1 == "@type" then
      p.2.items.filterMap Json.asStr?
    else [])

/-- The paths of the keys that no context in force defines (section 5.2).  `fuel` bounds the
nesting depth of the document (modelling note). -/
def undefinedKeyPaths (info : String → Option ContextInfo) : Nat → ActiveCtx → List String → Json → List (List String)
  | 0, _, _, _ => []
  | n + 1, a, p, .arr xs =>
    (xs.zipIdx).flatMap (fun (x, i) => undefinedKeyPaths info n a (p ++ [idxStr i]) x)
  | n + 1, a, p, .obj kvs =>
    if kvs.any (fun q => q.1 == "@value") then []
    else
      -- embedded context
      let a1 := match kvs.find? (fun q => q.1 == "@context") with
        | some (_, c) => applyContext info a c
        | none => a
      -- type-scoped contexts (not propagated)
      let a2 := (nodeTypes kvs).foldl (fun (acc : ActiveCtx) t =>
        match a1.lookup t with
        | some d => match d.inner with
          | some ds => acc.push ds
          | none => acc
        | none => acc) a1
      kvs.flatMap (fun (k, v) =>
        if startsWith k "@" then []
        else if !(a2.defines k) then [p ++ [k]]
        else
          match a2.lookup k with
          | none => undefinedKeyPaths info n a1 (p ++ [k]) v
          | some d =>
            if d.iri == "@type" || d.iri == "@id" || d.coercion == .json || d.innerNull then []
            else
              let child := match d.inner with
                | some ds => a1.push ds
                | none => a1
              undefinedKeyPaths info n child (p ++ [k]) v)
  | _ + 1, _, _, _ => []

/-- Section 5.2, applied to a document: the keys its contexts do not define. -/
def undefinedTerms (info : String → Option ContextInfo) (j : Json) : List (List String) :=
  undefinedKeyPaths info 16 ActiveCtx.empty [] j

/-- Section 6.1 ("Use of full URLs for JSON-LD terms and types ... instead of the short forms of
any such values ... that are explicitly defined in JSON-LD @context mappings"): the keys and
type values written as absolute URLs whose short form is a term of the base context. -/
def fullUrlTerms (j : Json) : List String :=
  let shortOf (s : String) : Option String :=
    (baseTermsLit.flatMap (fun d => d :: d.inner.getD [])).find? (fun d => d.iri == s) |>.map (·.term)
  let keys := (j.keysDeep 12).filter (fun k => (shortOf k).isSome)
  let tys := (j.strsDeep 12).filter (fun s => (startsWith s "https://www.w3.org/2018/credentials#") && (shortOf s).isSome)
  (keys ++ tys).eraseDups

end Owl2Verify.SemWeb.Full.VerifiableCredentials
