import Owl2Verify.SemWeb.Full.Did11.Methods
import Owl2Verify.SemWeb.Full.Did11.DidWeb
/-!
# DID v1.1: registration in the DID Extensions repository; did:web DNS lookup

The repository of DID Extensions [DID-EXTENSIONS] is another document, so it is a parameter
(`ExtensionsRepository`): which terms, JSON-LD contexts, representations and DID methods it
lists.  The SHOULD / RECOMMENDED statements of 4.1, 6.1, 6.2.3 and 7.1 are predicates on that
parameter.  The did:web client rule "SHOULD utilize [RFC8484]" is a predicate on a client
whose DNS lookup is either plain or an RFC 8484 lookup (a parameter).
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-- The repository of DID Extensions [DID-EXTENSIONS]: what is registered in it. -/
structure ExtensionsRepository where
  hasTerm : String → Bool
  hasContext : String → Bool
  hasRepresentation : String → Bool
  hasMethod : String → Bool

/-- 4.1 "Such terms ... are expected to be registered in the repository of DID Extensions
with links to both a formal definition and a JSON-LD context" (RECOMMENDED): every extension
term used by a document is registered. -/
def ExtensionsRepository.termsRegistered (R : ExtensionsRepository) (terms : List String) : Prop :=
  ∀ t ∈ terms, R.hasTerm t = true

/-- 6.1 "representation specification authors SHOULD register their representation". -/
def ExtensionsRepository.representationRegistered (R : ExtensionsRepository)
    (name : String) : Prop := R.hasRepresentation name = true

/-- 6.2.3 "all JSON-LD Contexts and their terms SHOULD be registered in the repository of
Decentralized Identifier Extensions". -/
def ExtensionsRepository.contextsAndTermsRegistered (R : ExtensionsRepository)
    (contexts terms : List String) : Prop :=
  (∀ c ∈ contexts, R.hasContext c = true) ∧ R.termsRegistered terms

/-- 7.1 "a DID method specification SHOULD be registered in the repository of DID
Extensions". -/
def ExtensionsRepository.methodRegistered (R : ExtensionsRepository) (M : MethodSpec) : Prop :=
  R.hasMethod M.methodName = true

theorem methodRegistered_iff (R : ExtensionsRepository) (M : MethodSpec) :
    R.methodRegistered M ↔ R.hasMethod M.methodName = true := Iff.rfl

end Owl2Verify.SemWeb.Full.Did11

namespace Owl2Verify.SemWeb.Full.Did11.DidWeb

/-- The DNS lookup of a did:web client: plain, or the DNS-over-HTTPS lookup of [RFC8484] (a
parameter: the name-to-address function of that document). -/
inductive DnsLookup where
  | plain : DnsLookup
  | rfc8484 (resolve : String → Option String) : DnsLookup

structure WebClient where
  dns : DnsLookup

/-- Read, last step: "When performing the DNS resolution during the HTTP GET request, the
client SHOULD utilize [RFC8484] in order to prevent tracking of the identity being resolved." -/
def WebClient.dnsOverHttps (c : WebClient) : Prop :=
  match c.dns with
  | .rfc8484 _ => True
  | .plain => False

theorem plain_client_not_doh : ¬ (WebClient.mk .plain).dnsOverHttps := by
  intro h; exact h

theorem rfc8484_client_doh (f : String → Option String) :
    (WebClient.mk (.rfc8484 f)).dnsOverHttps := trivial

end Owl2Verify.SemWeb.Full.Did11.DidWeb
