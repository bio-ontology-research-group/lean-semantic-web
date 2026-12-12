import Owl2Verify.SemWeb.Full.SolidAuth.AcpExamples
import Owl2Verify.SemWeb.Full.SolidAuth.Oidc
/-!
  Owl2Verify.SemWeb.Full.SolidAuth.Cross

  How the three documents fit together (not stated as such by any of them): a Solid-OIDC
  access token supplies the agent, client and issuer attributes of an ACP Context (ACP 3.1
  "identity providers used to assert the identity of agents"), and its WebID is a WebID 1.0
  identifier.
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-- The ACP Context of a request authenticated with a Solid-OIDC access token: target,
modes, agent = the `webid` claim, client = `azp`, issuer = `iss`. -/
def contextOfAccessToken (a : AccessToken) (target : Term) (modes : List Term) : Context :=
  [(V.target, target)] ++ modes.map (V.mode, ·) ++
    [(V.agent, .iri a.webid), (V.client, .iri a.azp), (V.issuer, .iri a.iss)]

/-- With the reference Authorization Server, every issuer an ACP Matcher can see in such a
Context is listed in the agent's WebID Profile as `solid:oidcIssuer` (so `acp:issuer`
Matchers test an issuer that is authoritative for the agent). -/
theorem token_context_issuer_authoritative (k : Crypto) (v : Verifier) (t : IdToken)
    (p : Option DPoPProof) (a : AccessToken) (h : refExchange k v t p = some a)
    (target : Term) (modes : List Term) :
    attrValues (contextOfAccessToken a target modes) V.agent = [.iri a.webid] ∧
    ∀ i ∈ attrValues (contextOfAccessToken a target modes) V.issuer,
      ∃ g, v.fetchProfile a.webid = some g ∧ i ∈ oidcIssuers g (.iri a.webid) := by
  obtain ⟨⟨g, hg, hm⟩, _⟩ := refExchange_sound k v t p a h
  have e1 : (V.target == V.agent) = false := by decide
  have e2 : (V.mode == V.agent) = false := by decide
  have e3 : (V.client == V.agent) = false := by decide
  have e4 : (V.issuer == V.agent) = false := by decide
  have f1 : (V.target == V.issuer) = false := by decide
  have f2 : (V.mode == V.issuer) = false := by decide
  have f3 : (V.client == V.issuer) = false := by decide
  have f4 : (V.agent == V.issuer) = false := by decide
  have hf1 : (modes.map (fun m => (V.mode, m))).filter (fun q => q.1 == V.agent) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; simp [e2]
  have hf2 : (modes.map (fun m => (V.mode, m))).filter (fun q => q.1 == V.issuer) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; simp [f2]
  constructor
  · unfold contextOfAccessToken attrValues
    simp [List.filter_append, hf1, List.filter, e1, e3, e4]
  · intro i hi
    unfold contextOfAccessToken attrValues at hi
    simp [List.filter_append, hf2, List.filter, f1, f3, f4] at hi
    subst hi
    exact ⟨g, hg, hm⟩

namespace CrossEx
open OidcEx AcpEx

def jane : String := "https://janedoe.com/web#id"
def idp : String := "https://idp.example.com"

/-- Stub cryptography: every proof valid, the thumbprint is the example's `jkt`. -/
def kStub : Crypto :=
  ⟨fun _ => true, fun _ => "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I", fun _ => true⟩

/-- A verifier whose only WebID profile lists the example issuer. -/
def vStub : Verifier :=
  ⟨fun _ => true, fun w => if w = jane then some [⟨.iri jane, .iri oidcIssuerP, .iri idp⟩] else none⟩

def proofStub : DPoPProof := ⟨"jwk", "GET", "https://pod.example/X", 1311280980⟩

/-- The example ID Token of Solid-OIDC 8.1 is exchanged for an access token. -/
theorem jane_exchanged :
    refExchange kStub vStub janeToken (some proofStub) =
      some ⟨jane, idp, "https://client.example.com/web#id",
        "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I"⟩ := by decide +kernel

/-- An ACP Policy allowing Read to Jane when her identity is asserted by the example issuer. -/
def authJane : Graph :=
  [T (E "acr") (I V.resource) (E "X"), T (E "acr") (I V.accessControl) (E "ac"),
   T (E "ac") (I V.apply) (E "p"), T (E "p") (I V.allow) (I V.aclRead),
   T (E "p") (I V.anyOf) (E "m"), T (E "m") (I V.agent) (I jane), T (E "m") (I V.issuer) (I idp)]

/-- End to end: the exchanged token's Context is granted Read. -/
theorem jane_reads :
    (match refExchange kStub vStub janeToken (some proofStub) with
     | some a => grantOf authJane noParent (E "X") (contextOfAccessToken a (E "X") [I V.aclRead])
     | none => []) = [I V.aclRead] := by decide +kernel

/-- Without a DPoP proof no access token is issued (Solid-OIDC 9.3). -/
theorem no_proof_no_token : refExchange kStub vStub janeToken none = none := by decide +kernel

end CrossEx

end Owl2Verify.SemWeb.Full.SolidAuth
