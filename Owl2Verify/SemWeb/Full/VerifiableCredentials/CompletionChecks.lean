import Owl2Verify.SemWeb.Full.VerifiableCredentials.AppendixA
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Figures
import Owl2Verify.SemWeb.Full.VerifiableCredentials.ExampleData

/-!
# Verifiable Credentials Data Model v2.0: checks for the completion pass (December 2026)

One or more checks for every item translated in the completion pass: the JSON-LD term scoping of
5.2 (`TermScope`), the two readings of the 4.3 "ordered set", securing of the credentials of a
presentation after verification, the literal self-asserted rule of 4.13, the reordered
verification algorithm, schemas, related resources over HTTP, context and vocabulary files,
Appendix A, the new advice of 4.3 and 6.1, and Figure 1.  Expected values come from the text of
the Recommendation (quoted in the doc comments), not from running the code.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials.CompletionChecks
open Owl2Verify.SemWeb.Full.VerifiableCredentials
open Owl2Verify.SemWeb.Full.VerifiableCredentials.Examples
open Owl2Verify.SemWeb.Full.VerifiableCredentials.Violations
open Owl2Verify.SemWeb.Full.VerifiableCredentials.Figures
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def baseOnly : Json := .arr [.str "https://www.w3.org/ns/credentials/v2"]
def subj (kvs : List (String × Json)) : Json := okBase.set "credentialSubject" (.obj kvs)

/-! ## 5.2 with JSON-LD scoping (`TermScope`) -/

/-- The base context alone does not define `alumniOf` (Example 2 needs the example context for
it): the nested key is undefined, and the document must end its `@context` with the
undefined-terms context (5.2). -/
theorem scope_nested_undefined :
    (undefinedTerms refEnv.contextInfo (subj [("id", .str "did:example:1"), ("alumniOf", .str "x")])
        == [["credentialSubject", "alumniOf"]]
     && (checkDocument refEnv (subj [("id", .str "did:example:1"), ("alumniOf", .str "x")])).map (·.req)
        == [Req.undefinedTermsContextMissing]) = true := by decide

/-- 6.1 and the base context: `validFrom` is defined in the scoped context of the type
`VerifiableCredential`, which (JSON-LD 1.1, type-scoped contexts do not propagate) applies to the
credential object only.  At the top level it is defined; inside `credentialSubject` it is not.
The coarse key scan used before the completion pass accepted both. -/
theorem scope_type_scoped_not_propagated :
    ((undefinedTerms refEnv.contextInfo (okBase.set "validFrom" (.str "2010-01-01T00:00:00Z"))).isEmpty
     && undefinedTerms refEnv.contextInfo (subj [("id", .str "did:example:1"), ("validFrom", .str "2010-01-01T00:00:00Z")])
        == [["credentialSubject", "validFrom"]]) = true := by decide

/-- The terms of a Data Integrity proof come from the scoped context of `DataIntegrityProof`. -/
theorem scope_proof_terms : (undefinedTerms refEnv.contextInfo okBaseSecured).isEmpty = true := by decide

/-- A property-scoped context: `jwk` is defined inside `cnf` (and is `@json`, so its content is
not read), but not directly in the subject. -/
theorem scope_property_scoped :
    ((undefinedTerms refEnv.contextInfo (subj [("id", .str "did:example:1"),
        ("cnf", .obj [("jwk", .obj [("kty", .str "EC"), ("crv", .str "P-256")])])])).isEmpty
     && undefinedTerms refEnv.contextInfo (subj [("id", .str "did:example:1"), ("jwk", .obj [("kty", .str "EC")])])
        == [["credentialSubject", "jwk"]]) = true := by decide

/-- `verifiableCredential` clears the context (`"@context": null` in its definition): the
presentation's own check does not read the embedded credential, which is checked under its own
`@context` (`checkVC`), where a missing `@context` is reported. -/
theorem scope_graph_container_reset :
    ((undefinedTerms refEnv.contextInfo okVP).isEmpty
     && (undefinedTerms refEnv.contextInfo (vpWith [("holder", .str "did:example:h"),
          ("verifiableCredential", okBaseSecured.del "@context")])).isEmpty
     && ((checkDocument refEnv (vpWith [("holder", .str "did:example:h"),
          ("verifiableCredential", okBaseSecured.del "@context")])).map (·.req)).contains Req.contextMissing) = true := by decide

/-- Example 28 (section 5.2) uses terms that no context defines: without the undefined-terms
context as last item it would violate 5.2. -/
theorem ex28_needs_undefined_terms :
    ((checkDocument refEnv (ex28.set "@context" baseOnly)).map (·.req)).contains Req.undefinedTermsContextMissing = true := by
  decide

/-- An `@vocab` in an inline context defines every term (6.1). -/
theorem scope_inline_vocab :
    (undefinedTerms refEnv.contextInfo ((subj [("id", .str "did:example:1"), ("alumniOf", .str "x")]).set "@context"
      (.arr [.str "https://www.w3.org/ns/credentials/v2", .obj [("@vocab", .str "https://example.org/#")]]))).isEmpty = true := by
  decide

/-! ## 4.3: two readings of "ordered set" -/

def strictContextEnv : Env := { refEnv with contextStringIsSet := false }

/-- A bare string `@context` is a set of one item under the default (JSON-LD) reading and a
violation under the array reading of the W3C VC JSON Schema (review NAP-49). -/
theorem context_string_two_readings :
    ((checkDocument refEnv (okBase.set "@context" (.str "https://www.w3.org/ns/credentials/v2"))).isEmpty
     && (checkDocument strictContextEnv (okBase.set "@context" (.str "https://www.w3.org/ns/credentials/v2"))).map (·.req)
        == [Req.contextShape]
     && (checkDocument strictContextEnv okBase).isEmpty) = true := by decide

/-! ## 4.13: credentials of a presentation, after verification -/

/-- A presentation that names its holder and whose credential has no proof of its own is
reported as unsecured when nothing secures the presentation; after a mechanism has verified the
presentation and removed its proof (5.13), the same document passes step 4 (`outerSecured`). -/
theorem presentation_after_verification :
    ((checkDocument refEnv (vpWith [("holder", .str "did:example:h"), ("verifiableCredential", okBase)])).map (·.req)
        == [Req.presentationCredentialNotSecured]
     && (checkDocument { refEnv with outerSecured := true }
          (vpWith [("holder", .str "did:example:h"), ("verifiableCredential", okBase)])).isEmpty) = true := by decide

/-- Section 4.13, the literal rule can never be violated: a credential is self-asserted only
when the presentation has a `holder` (review NAP-50, Observation 7). -/
theorem literalSelfAssertedHolder_never_violated (vp : Json) :
    literalSelfAssertedHolderViolated vp = false := by
  unfold literalSelfAssertedHolderViolated
  cases h : vp.has "holder"
  · have hn : vp.get? "holder" = none := by
      unfold Json.has at h; cases hg : vp.get? "holder" <;> simp_all
    have hs : ∀ x, selfAssertedIn vp x = false := by
      intro x; unfold selfAssertedIn; rw [hn]; cases x.get? "issuer" <;> rfl
    simp only [hs]
    cases vp.get? "verifiableCredential" <;> simp
  · simp

/-- Example 20: the credential is self-asserted in the sense of 4.13 (issuer = holder). -/
theorem ex20_self_asserted_literal :
    (match ex20.get? "verifiableCredential" with
     | some v => v.items.any (selfAssertedIn ex20)
     | none => false) = true := by decide

/-- The repair (an unsecured embedded credential needs a `holder`) fires where the literal rule
cannot: the violating document of `Violations` has no holder. -/
theorem repair_vs_literal :
    (literalSelfAssertedHolderViolated (vpWith [("proof", .obj [("type", .str "DataIntegrityProof")]), ("verifiableCredential", okBase)]) == false
     && ((checkDocument refEnv (vpWith [("proof", .obj [("type", .str "DataIntegrityProof")]), ("verifiableCredential", okBase)])).map (·.req))
        == [Req.selfAssertedHolderMissing]) = true := by decide

/-! ## 1.3 / 2: secured documents -/

/-- With the toy mechanism of `Figures`, the secured credential `okBaseSecured` is secured and its
verified document (proof removed) is a verifiable credential in the sense of section 2. -/
theorem toy_verifiable_credential :
    IsVerifiableCredential refEnv [toyMech] "application/vc" (.map okBaseSecured) (okBaseSecured.del "proof") := by
  refine ⟨⟨toyMech, List.mem_singleton.mpr rfl, _, rfl, by decide, rfl⟩, by decide, by decide⟩

/-- 1.3: ignoring the optional properties of Example 14 leaves a conforming document. -/
theorem ignore_optional_keeps_conformance :
    ((checkDocument refEnv (ignoreOptional ex14)).isEmpty
     && requiredCredentialProperties.all (ignoreOptional ex14).has) = true := by decide

/-! ## 4.11 / A.9: schemas -/

/-- A stand-in processor (not JSON Schema): `JsonSchema` accepts a credential with a subject. -/
def toySchemas : SchemaProcessors :=
  ⟨fun t _ j => if t == "JsonSchema" then some (j.has "credentialSubject") else none⟩

/-- Example 14 has two `JsonSchema` schemas; both are processed. -/
theorem ex14_schemas :
    ((schemaObjects ex14).length == 2 && schemasValid toySchemas ex14 == some true
     && schemasValid toySchemas (ex14.set "credentialSchema" (objType "OtherSchema")) == none) = true := by decide

/-! ## 5.3: HTTP retrieval -/

theorem http_accept_and_reject :
    (acceptHeaderFor (.obj [("id", .str u), ("mediaType", .str "application/ld+json")]) == some "application/ld+json"
     && rejectResponse (.obj [("id", .str u), ("mediaType", .str "application/ld+json")]) (some "text/html")
     && !rejectResponse (.obj [("id", .str u), ("mediaType", .str "application/ld+json")]) (some "application/ld+json; charset=utf-8")
     && !rejectResponse (.obj [("id", .str u)]) (some "text/html")) = true := by decide

/-- Example 25 lists the base context as a related resource; if it were marked for selective
disclosure, the SHOULD NOT of 5.3 would be reported. -/
theorem ex25_disclosure_clash :
    relatedResourceDisclosureClash ["https://www.w3.org/ns/credentials/v2"] ex25 = ["https://www.w3.org/ns/credentials/v2"] := by
  decide

/-! ## B.1, B.2 -/

theorem pinned_base_loader : (DocumentLoader.pinBase ⟨fun _ => none⟩).TreatsBaseAsRetrieved :=
  DocumentLoader.pinBase_treats _

/-- B.1: a stand-in digest function (not SHA-256) that returns the stated digest for the right
bytes; a changed file is reported. -/
theorem context_digest_check :
    (contextDigestErrors (fun _ => some [1]) (fun b => if b == [1] then baseContextDigest else "") expectedContextDigests == []
     && contextDigestErrors (fun _ => some [2]) (fun b => if b == [1] then baseContextDigest else "") expectedContextDigests
        == [baseContextUrl]) = true := by decide

/-- B.2 lists two vocabulary files with SHA2-256 digests (64 hexadecimal digits). -/
theorem vocabulary_files : (vocabularyFiles.length == 2 && vocabularyFiles.all (fun v => v.2.2.length == 64)) = true := by
  decide

/-! ## 4.3, 6.1: advice -/

theorem advice_new :
    ((checkWarnings refEnv (okBase.set "type" (.arr [.str "https://www.w3.org/2018/credentials#VerifiableCredential"]))).any
        (fun f => f.warn == Warn.fullUrlTerm)
     && (checkWarnings refEnv (okBase.set "@context" (.arr [.str "https://www.w3.org/ns/credentials/v2",
          .str "https://www.w3.org/ns/credentials/examples/v2", .str "https://www.w3.org/ns/credentials/undefined-terms/v2"]))).any
        (fun f => f.warn == Warn.contextOverride)
     && !((checkWarnings refEnv okBase).any (fun f => f.warn == Warn.examplesContext || f.warn == Warn.fullUrlTerm))) = true := by
  decide

/-! ## Appendix A -/

/-- A policy: requested type `VerifiableCredential`, everyone trusted, every status entry fine. -/
def pol (now : Instant) : ValidationPolicy where
  now := now
  requestedTypes := ["VerifiableCredential"]
  mandatoryClaims := fun _ j => j.has "credentialSubject"
  trustedIssuer := fun _ => true
  controllerMustBeIssuer := false
  statusOk := fun e => if (e.get? "statusPurpose").bind Json.asStr? == some "revocation" then some true else none
  schemas := toySchemas
  fitForPurpose := fun _ => true

def okOut : VerificationOutput := VerificationOutput.failure "application/vc" (ProblemDetails.ofType .parsingError "" "") |>
  fun o => { o with status := true, errors := [] }

/-- A.5 and A.7 on Example 40 (valid from 2024-03-14T22:32:52Z until 2025-01-01T00:00:00Z):
1 June 2024 (1717200000 s) is inside, 1 January 2026 (1767225600 s) is after, 1 January 2024
(1704067200 s) is before. -/
theorem ex40_validation :
    (validateCredential (pol ⟨1717200000, 0, 1⟩) okOut ex40 == []
     && validateCredential (pol ⟨1767225600, 0, 1⟩) okOut ex40 == [ValidationFailure.expired]
     && validateCredential (pol ⟨1704067200, 0, 1⟩) okOut ex40 == [ValidationFailure.notYetValid]) = true := by decide

/-- A.8 on Example 13 (two status entries, revocation and suspension): the policy evaluates the
revocation entry only, so the suspension entry is reported as not evaluable. -/
theorem ex13_status : (statusFailures (pol ⟨1717200000, 0, 1⟩) ex13 == [ValidationFailure.statusUnknown]) = true := by decide

/-- A.6 and A.1: a failed verification and a missing requested type are reported. -/
theorem validation_type_and_proof :
    (validateCredential { pol ⟨1717200000, 0, 1⟩ with requestedTypes := ["ExampleDegreeCredential"] }
        (VerificationOutput.failure "application/vc" (ProblemDetails.ofType .parsingError "" "")) ex40
      == [ValidationFailure.notVerified, ValidationFailure.typeNotRequested]) = true := by decide

/-- A.4 note: the holder is a subject of an included credential. -/
theorem holder_binding :
    (!holderIsSubject okVP && holderIsSubject (okVP.set "holder" (.str "did:example:123"))) = true := by decide

/-! ## Figure 1 -/

theorem figure1_flows :
    (Flow.all.length == 5
     && Flow.all.all (fun f => (f.ends.2 == Role.verifiableDataRegistry) || f == Flow.issueCredentials || f == Flow.sendPresentation)) = true := by
  decide

/-! ## Obligations of application developers and publishers (4.3, 4.4, 5.2)

These sentences are addressed to people and to publishers of vocabularies, not to documents.
They are stated as predicates on a document and on what the application or the publisher knows.
The notions the specification leaves undefined ("understand", "machine-readable information",
"publish human-readable documentation") are explicit arguments whose meaning the text does not
fix, so the rows stay `simplified`. -/

/-- The items of the `@context` property of a document. -/
def contextItemsOf (doc : Json) : List Json :=
  match doc.get? "@context" with
  | some c => c.items
  | none => []

/-- 4.3 "Application developers MUST understand every JSON-LD context used by their application,
at least to the extent that it affects the meaning of the terms used by their application": every
item of the document's `@context` is understood by the application (`understands`). -/
def ApplicationUnderstandsContexts (understands : Json → Bool) (doc : Json) : Bool :=
  (contextItemsOf doc).all understands

/-- 4.4 "It is RECOMMENDED that the URL in the id be one which, if dereferenceable, results in a
document containing machine-readable information about the id": if the `id` dereferences
(`deref`, by the rules of its URL scheme) to a document, the document is machine-readable about
that id (`machineReadable`). -/
def IdDereferencesToMachineReadable (deref : String → Option String)
    (machineReadable : String → String → Bool) (obj : Json) : Bool :=
  match obj.get? "id" with
  | some (.str u) =>
    match deref u with
    | some d => machineReadable u d
    | none => true
  | _ => true

/-- 5.2 "Human-readable documentation MUST be published" for the terms of the extension
contexts: every context URL other than the base context has published documentation
(`documented`). -/
def ExtensionContextsDocumented (documented : String → Bool) (doc : Json) : Bool :=
  (contextItemsOf doc).all fun it =>
    match it with
    | .str u => u == baseContextUrl || documented u
    | _ => true

theorem understands_nil (understands : Json → Bool) (doc : Json)
    (h : contextItemsOf doc = []) : ApplicationUnderstandsContexts understands doc = true := by
  simp [ApplicationUnderstandsContexts, h]

theorem baseContext_needs_no_documentation (doc : Json)
    (h : contextItemsOf doc = [.str baseContextUrl]) :
    ExtensionContextsDocumented (fun _ => false) doc = true := by
  simp [ExtensionContextsDocumented, h]

theorem undereferenceable_id_ok (machineReadable : String → String → Bool) (u : String) :
    IdDereferencesToMachineReadable (fun _ => none) machineReadable (Json.obj [("id", .str u)])
      = true := by
  simp [IdDereferencesToMachineReadable, Json.get?]

end Owl2Verify.SemWeb.Full.VerifiableCredentials.CompletionChecks
