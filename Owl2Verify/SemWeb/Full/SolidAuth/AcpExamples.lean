import Owl2Verify.SemWeb.Full.SolidAuth.AcpServer
/-!
  Owl2Verify.SemWeb.Full.SolidAuth.AcpExamples

  The worked examples of ACP 1.4, 3, 4, 6 as checks of the translation.  Expected values come
  from the prose that accompanies each example in the document (quoted in each doc comment),
  not from running the code.  Syntax slips in the example boxes (Observations 4, 5) are
  repaired in the obvious way.
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth
namespace AcpEx

def I (s : String) : Term := .iri s
def E (s : String) : Term := .iri (ex s)
def T (s p o : Term) : Triple := ⟨s, p, o⟩
def noParent : Term → Option Term := fun _ => none

/-- Granted modes for resource `res`, authorization graph `g`, Context `c`. -/
def grantOf (g : Graph) (parent : Term → Option Term) (res : Term) (c : Context)
    (r : PolicyReading := .literal) : List Term :=
  (resolve r (envOf g noExt) (storeOf g parent 5) res c).grant

/-! ### ACP 1.4 -/

/-- ACP 1.4 context graph: "Bob is trying to read resource X using client application Y
with their identity asserted by identity provider Z." -/
def ctxG14 : Graph :=
  let c := Term.bnode "c"
  [T c (I V.target) (E "resourceX"), T c (I V.agent) (E "Bob"), T c (I V.mode) (I V.aclRead),
   T c (I V.client) (E "clientApplicationY"), T c (I V.issuer) (E "identityProviderZ")]

/-- ACP 1.4 authorization graph: "Access to resource X is mandated by one Access Control that
applies one Policy which allows access mode acl:Read when Alice or Bob are the agent". -/
def authG14 : Graph :=
  let a := Term.bnode "a"; let ac := Term.bnode "ac"; let p := Term.bnode "p"
  let m := Term.bnode "m"
  [T a (I rdfType) (I V.AccessControlResource), T a (I V.resource) (E "resourceX"),
   T a (I V.accessControl) ac, T ac (I rdfType) (I V.AccessControl), T ac (I V.apply) p,
   T p (I rdfType) (I V.Policy), T p (I V.allow) (I V.aclRead), T p (I V.anyOf) m,
   T m (I rdfType) (I V.Matcher), T m (I V.agent) (E "Alice"), T m (I V.agent) (E "Bob")]

def ctx14 : Context := contextOf (declaredAttributes ctxG14) ctxG14 (.bnode "c")

/-- ACP 1.4 access grant graph: "The access mode acl:Read is granted to Bob". -/
theorem ex14_grant : grantOf authG14 noParent (E "resourceX") ctx14 = [I V.aclRead] := by
  decide +kernel

/-- The grant graph carries the Context it was computed for (`acp:context`). -/
theorem ex14_grant_graph_context :
    (resolve .literal (envOf authG14 noExt) (storeOf authG14 noParent 5) (E "resourceX")
      ctx14).context = ctx14 := rfl

/-- Carol is not matched: nothing is granted. -/
theorem ex14_carol :
    grantOf authG14 noParent (E "resourceX") [(V.agent, E "Carol")] = [] := by decide +kernel

/-! ### ACP 3.2.1 / 4.5.1: extension attribute `ex:tag` -/

/-- ACP 3.2.1 context graph with `ex:tag` declared `rdfs:subPropertyOf acp:attribute`. -/
def ctxG321 : Graph :=
  [T (E "tag") (I rdfsSubPropertyOf) (I V.attr),
   T (E "contextA") (I V.target) (E "resourceX"), T (E "contextA") (I V.agent) (E "Bob"),
   T (E "contextA") (I (ex "tag")) (E "Music"),
   T (E "contextA") (I (ex "tag")) (E "FavouriteRecord")]

/-- The Context read from it contains both tags (the declared extension is an attribute). -/
theorem ex321_context :
    attrValues (contextOf (declaredAttributes ctxG321) ctxG321 (E "contextA")) (ex "tag") =
      [E "Music", E "FavouriteRecord"] := by decide +kernel

/-- ACP 4.5.1 Policy 1: "allows Read and is satisfied by instances of resource access
initiated over a resource that was tagged ex:FavouriteRecord or ex:Wishlist". -/
def authG451 : Graph :=
  let m := Term.bnode "m"
  [T (E "tag") (I rdfsSubPropertyOf) (I V.attr),
   T (E "acr") (I V.resource) (E "resourceX"), T (E "acr") (I V.accessControl) (E "ac"),
   T (E "ac") (I V.apply) (E "policy1"),
   T (E "policy1") (I V.allow) (I V.aclRead), T (E "policy1") (I V.anyOf) m,
   T m (I (ex "tag")) (E "FavouriteRecord"), T m (I (ex "tag")) (E "Wishlist")]

/-- An implementation's matching algorithm for `ex:tag` (ACP 4.5: "SHOULD also define and
implement corresponding matching algorithms"): membership. -/
def tagMatch : String → Term → Context → Bool :=
  fun a v c => (attrValues c a).contains v

theorem ex451_tagged :
    (resolve .literal (envOf authG451 tagMatch) (storeOf authG451 noParent 5) (E "resourceX")
      (contextOf (declaredAttributes ctxG321) ctxG321 (E "contextA"))).grant = [I V.aclRead] := by
  decide +kernel

/-- Without an algorithm for the extension attribute, its values match nothing. -/
theorem ex451_no_algorithm :
    grantOf authG451 noParent (E "resourceX")
      (contextOf (declaredAttributes ctxG321) ctxG321 (E "contextA")) = [] := by
  decide +kernel

/-! ### ACP 4.1.1 and the inverse property -/

/-- ACP 4.1.1: ACR A controls X with Access Controls B and C. -/
def authG411 : Graph :=
  [T (E "accessControlResourceA") (I V.resource) (E "resourceX"),
   T (E "accessControlResourceA") (I V.accessControl) (E "accessControlB"),
   T (E "accessControlResourceA") (I V.accessControl) (E "accessControlC"),
   T (E "accessControlResourceA") (I V.memberAccessControl) (E "accessControlD")]

theorem ex411_acr :
    ((storeOf authG411 noParent 5).acrsOf (E "resourceX")).map
      (fun a => (a.id, a.accessControl.map (·.id), a.memberAccessControl.map (·.id))) =
    [(E "accessControlResourceA", [E "accessControlB", E "accessControlC"],
      [E "accessControlD"])] := by decide +kernel

/-- Ontology comment: an ACR linked only by `acp:accessControlResource` is also taken into
account. -/
theorem inverse_link_counts :
    ((storeOf [T (E "resourceY") (I V.accessControlResource) (E "acrY")] noParent 5).acrsOf
      (E "resourceY")).map (·.id) = [E "acrY"] := by decide +kernel

/-! ### ACP 4.3.1 Example Policy (Observation 1) -/

/-- "Policy A will allow acl:Read for instances of resource access satisfying both Matcher B
and Matcher C" (Matchers B and C given as agent Bob and issuer Z). -/
def authG431 : Graph :=
  [T (E "acr") (I V.resource) (E "X"), T (E "acr") (I V.accessControl) (E "ac"),
   T (E "ac") (I V.apply) (E "policyA"),
   T (E "policyA") (I V.allow) (I V.aclRead),
   T (E "policyA") (I V.allOf) (E "matcherB"), T (E "policyA") (I V.allOf) (E "matcherC"),
   T (E "matcherB") (I V.agent) (E "Bob"), T (E "matcherC") (I V.issuer) (E "Z")]

def ctxBobZ : Context := [(V.agent, E "Bob"), (V.issuer, E "Z")]

/-- The intended reading gives the outcome the prose states. -/
theorem ex431_intended :
    grantOf authG431 noParent (E "X") ctxBobZ .intended = [I V.aclRead] := by decide +kernel

/-- The literal normative text of 6.4 grants nothing: an `acp:allOf`-only Policy is never
satisfied (Observation 1, possible defect in normative text). -/
theorem ex431_literal : grantOf authG431 noParent (E "X") ctxBobZ .literal = [] := by
  decide +kernel

/-! ### ACP 4.4.1 Example Matcher -/

/-- "Matcher A will be satisfied when either Alice or the owner of the access controlled
resource are requesting access." -/
def matcherA441 : Matcher := ⟨E "matcherA", [(V.agent, E "Alice"), (V.agent, I V.OwnerAgent)]⟩
def env0 : MatchEnv := ⟨[I V.PublicAgent, I V.PublicClient, I V.PublicIssuer], noExt⟩

theorem ex441_alice : matcherSat env0 matcherA441 [(V.agent, E "Alice")] = true := by
  decide +kernel
theorem ex441_owner :
    matcherSat env0 matcherA441 [(V.agent, E "Dan"), (V.owner, E "Dan")] = true := by
  decide +kernel
theorem ex441_other :
    matcherSat env0 matcherA441 [(V.agent, E "Dan"), (V.owner, E "Eve")] = false := by
  decide +kernel

/-- "matcher A will be satisfied only if either Alice or Bob are the agent requesting resource
access and their identity was asserted by Identity Provider B." -/
def matcherAB : Matcher :=
  ⟨E "matcherA", [(V.agent, E "Bob"), (V.agent, E "Alice"), (V.issuer, E "IdentityProviderB")]⟩

theorem ex441_issuer_needed :
    matcherSat env0 matcherAB [(V.agent, E "Bob"), (V.issuer, E "IdentityProviderB")] = true ∧
    matcherSat env0 matcherAB [(V.agent, E "Bob"), (V.issuer, E "IdentityProviderC")] = false := by
  decide +kernel

/-- Last example of 4.4.1 (with `acp:client:PublicClient` read as `acp:client
acp:PublicClient`, and the `,` before `acp:noneOf` read as `;`, Observation 4): "Policy A
denies Read and Write access to all clients but client C and policy B allows read to all
clients. ... anyone using client C will have Read access to that resource." -/
def authG441 : Graph :=
  let m1 := Term.bnode "m1"; let m2 := Term.bnode "m2"; let m3 := Term.bnode "m3"
  [T (E "acr") (I V.resource) (E "X"), T (E "acr") (I V.accessControl) (E "ac"),
   T (E "ac") (I V.apply) (E "policyA"), T (E "ac") (I V.apply) (E "policyB"),
   T (E "policyA") (I V.deny) (I V.aclRead), T (E "policyA") (I V.deny) (I V.aclWrite),
   T (E "policyA") (I V.anyOf) m1, T m1 (I V.client) (I V.PublicClient),
   T (E "policyA") (I V.noneOf) m2, T m2 (I V.client) (E "clientC"),
   T (E "policyB") (I V.allow) (I V.aclRead),
   T (E "policyB") (I V.anyOf) m3, T m3 (I V.client) (I V.PublicClient)]

theorem ex441_clientC :
    grantOf authG441 noParent (E "X") [(V.client, E "clientC")] = [I V.aclRead] := by
  decide +kernel

/-- ... and with any other client, Read is denied. -/
theorem ex441_clientD : grantOf authG441 noParent (E "X") [(V.client, E "clientD")] = [] := by
  decide +kernel

/-! ### ACP 6.2.1 Effective Policies example -/

def authG621 : Graph :=
  [T (E "accessControlResourceA") (I V.resource) (E "X"),
   T (E "accessControlResourceA") (I V.accessControl) (E "accessControlB"),
   T (E "accessControlResourceA") (I V.accessControl) (E "accessControlC"),
   T (E "accessControlResourceA") (I V.memberAccessControl) (E "accessControlD"),
   T (E "accessControlB") (I V.apply) (E "PolicyE"),
   T (E "accessControlC") (I V.apply) (E "PolicyF"),
   T (E "accessControlD") (I V.apply) (E "PolicyG")]

/-- Y is a member of X, Z a member of Y. -/
def parent621 : Term → Option Term := fun t =>
  if t = E "Y" then some (E "X") else if t = E "Z" then some (E "Y") else none

/-- "access to resource X is therefore controlled by Policy E and Policy F. The member Access
Controls are not taken into account at this level ... Policy G will be part of the set of
effective Policies controlling access to resource X's members and transitively to further
members of member resources." -/
theorem ex621 :
    (effectivePolicies (storeOf authG621 parent621 5) (E "X")).map (·.id) =
      [E "PolicyE", E "PolicyF"] ∧
    (effectivePolicies (storeOf authG621 parent621 5) (E "Y")).map (·.id) = [E "PolicyG"] ∧
    (effectivePolicies (storeOf authG621 parent621 5) (E "Z")).map (·.id) = [E "PolicyG"] := by
  decide +kernel

/-! ### ACP 6.3.1 Granted Access Modes example -/

/-- Policies B (allow Read, Write) and C (deny Write).  The example gives them no Matchers,
so neither can be satisfied (Observation 7); here B is satisfied by VC type `ex:vB` and C by
`ex:vC`, to realise the three situations of the prose. -/
def authG631 : Graph :=
  [T (E "acr") (I V.resource) (E "X"), T (E "acr") (I V.accessControl) (E "ac"),
   T (E "ac") (I V.apply) (E "policyB"), T (E "ac") (I V.apply) (E "policyC"),
   T (E "policyB") (I V.allow) (I V.aclRead), T (E "policyB") (I V.allow) (I V.aclWrite),
   T (E "policyC") (I V.deny) (I V.aclWrite),
   T (E "policyB") (I V.anyOf) (E "mB"), T (E "mB") (I V.vc) (E "vB"),
   T (E "policyC") (I V.anyOf) (E "mC"), T (E "mC") (I V.vc) (E "vC")]

/-- "If only Policy B is satisfied, then Access Modes acl:Read and acl:Write will be granted.
If both Policy B and Policy C are satisfied, then only Access Mode acl:Read will be granted.
If only Policy C is satisfied, then no Access Mode will be granted." -/
theorem ex631 :
    grantOf authG631 noParent (E "X") [(V.vc, E "vB")] = [I V.aclRead, I V.aclWrite] ∧
    grantOf authG631 noParent (E "X") [(V.vc, E "vB"), (V.vc, E "vC")] = [I V.aclRead] ∧
    grantOf authG631 noParent (E "X") [(V.vc, E "vC")] = [] := by
  decide +kernel

/-- As written (no Matchers), neither Policy is ever satisfied. -/
theorem ex631_as_written :
    grantOf [T (E "acr") (I V.resource) (E "X"), T (E "acr") (I V.accessControl) (E "ac"),
      T (E "ac") (I V.apply) (E "policyB"), T (E "policyB") (I V.allow) (I V.aclRead)]
      noParent (E "X") [(V.agent, E "Bob")] = [] := by decide +kernel

/-! ### ACP 6.4.1 Satisfied Policy example -/

/-- Policy A: allOf B, C; anyOf D, E; noneOf F, G (the unprefixed `matcherE` read as
`ex:matcherE`, Observation 5).  Matcher `X` is satisfied iff VC type `ex:vX` is presented. -/
def policyA641 : Policy :=
  let m := fun (n : String) => (⟨E ("matcher" ++ n), [(V.vc, E ("v" ++ n))]⟩ : Matcher)
  { id := E "policyA", allow := [], deny := [], allOf := [m "B", m "C"],
    anyOf := [m "D", m "E"], noneOf := [m "F", m "G"] }

def satWith (ns : List String) : Bool :=
  policySat .literal env0 policyA641 (ns.map (fun n => (V.vc, E ("v" ++ n))))

/-- The four bullets of 6.4.1. -/
theorem ex641 :
    satWith ["C", "D"] = false ∧ satWith ["B", "D"] = false ∧     -- B or C not satisfied
    satWith ["B", "C"] = false ∧                                  -- neither D nor E
    satWith ["B", "C", "D", "F"] = false ∧ satWith ["B", "C", "E", "G"] = false ∧
    satWith ["B", "C", "D"] = true ∧ satWith ["B", "C", "E"] = true ∧
    satWith ["B", "C", "D", "E"] = true := by
  decide +kernel

/-! ### ACP 6.5.1 Satisfied Matcher example -/

def authG651 : Graph :=
  let p := Term.bnode "p"
  [T (E "acr") (I V.resource) (E "X"), T (E "acr") (I V.accessControl) (E "ac"),
   T (E "ac") (I V.apply) p, T p (I V.allow) (I V.aclRead),
   T p (I V.anyOf) (E "matcherA"), T p (I V.anyOf) (E "matcherB"),
   T (E "matcherA") (I V.agent) (E "Alice"), T (E "matcherA") (I V.agent) (E "Bob"),
   T (E "matcherA") (I V.agent) (I V.CreatorAgent), T (E "matcherA") (I V.agent) (I V.OwnerAgent),
   T (E "matcherA") (I V.client) (E "client1"), T (E "matcherA") (I V.issuer) (E "issuer2"),
   T (E "matcherB") (I V.vc) (E "FamilyMember")]

/-- "Matcher A will be satisfied if: either Alice or Bob are the requesting agent or if the
requesting agent is an owner or creator; and, client 1 is used ...; and, issuer 2 ...
Matcher B will be satisfied if: a valid VC of type "Family Member" is presented." -/
theorem ex651 :
    grantOf authG651 noParent (E "X")
      [(V.agent, E "Bob"), (V.client, E "client1"), (V.issuer, E "issuer2")] = [I V.aclRead] ∧
    grantOf authG651 noParent (E "X")
      [(V.agent, E "Carol"), (V.creator, E "Carol"), (V.client, E "client1"),
       (V.issuer, E "issuer2")] = [I V.aclRead] ∧
    grantOf authG651 noParent (E "X")
      [(V.agent, E "Bob"), (V.client, E "client2"), (V.issuer, E "issuer2")] = [] ∧
    grantOf authG651 noParent (E "X") [(V.vc, E "FamilyMember")] = [I V.aclRead] := by
  decide +kernel

/-! ### ACP 4.4 named individuals and the pseudocode constants (Observation 3) -/

/-- `acp:PublicAgent` "MUST match all Contexts", including one without an agent. -/
theorem publicAgent_matches_all :
    matcherSat env0 ⟨E "m", [(V.agent, I V.PublicAgent)]⟩ [] = true := by decide +kernel

/-- `acp:AuthenticatedAgent` matches "Contexts that contain an agent" and no others. -/
theorem authenticatedAgent :
    matcherSat env0 ⟨E "m", [(V.agent, I V.AuthenticatedAgent)]⟩ [(V.agent, E "Bob")] = true ∧
    matcherSat env0 ⟨E "m", [(V.agent, I V.AuthenticatedAgent)]⟩ [(V.client, E "c")] = false := by
  decide +kernel

/-- The pseudocode as written compares with `https://www.w3.org/ns/solid/acp#PublicAgent`,
so a Matcher using the namespace IRI of ACP 1.2 does not match an agentless Context. -/
theorem pseudocode_https_constant :
    isSatisfiedMatcherPC pcAsWritten ⟨[V.PublicAgent], [], [], []⟩ ⟨none, [], [], none, none, []⟩
      = false ∧
    isSatisfiedMatcherPC pcOntology ⟨[V.PublicAgent], [], [], []⟩ ⟨none, [], [], none, none, []⟩
      = true := by
  decide +kernel

/-- With the namespace constants the pseudocode agrees with the normative Matcher on the
6.5.1 Matcher A and a sample of Contexts. -/
theorem pseudocode_agrees_651 :
    let m : PCMatcher := ⟨[ex "Alice", ex "Bob", V.CreatorAgent, V.OwnerAgent], [ex "client1"],
      [ex "issuer2"], []⟩
    let cs : List PCContext :=
      [⟨some (ex "Bob"), [], [], some (ex "client1"), some (ex "issuer2"), []⟩,
       ⟨some (ex "Carol"), [ex "Carol"], [], some (ex "client1"), some (ex "issuer2"), []⟩,
       ⟨some (ex "Carol"), [], [ex "Carol"], some (ex "client1"), some (ex "issuer2"), []⟩,
       ⟨some (ex "Carol"), [], [], some (ex "client1"), some (ex "issuer2"), []⟩,
       ⟨some (ex "Bob"), [], [], some (ex "client2"), some (ex "issuer2"), []⟩,
       ⟨none, [], [], some (ex "client1"), some (ex "issuer2"), []⟩]
    cs.map (isSatisfiedMatcherPC pcOntology m) =
      cs.map (fun c => matcherSat env0 m.toMatcher c.toContext) := by
  decide +kernel

/-! ### ACP 7: reference server on the 4.1.1 / 6.2.1 graph -/

def srv : RefServer :=
  { graph := authG621 ++ [T (E "PolicyE") (I V.allow) (I V.aclRead),
      T (E "PolicyE") (I V.anyOf) (E "mPub"), T (E "mPub") (I V.agent) (I V.PublicAgent)],
    parent := parent621, fuel := 5, creators := fun _ => [], owners := fun _ => [],
    supportedModes := [I V.aclRead, I V.aclWrite] }

def getX (modes : List Term) : Request :=
  ⟨.get, E "X", modes, none, none, none, []⟩

/-- Reading X is public (Policy E), and the response links X's ACR with rel `acl`. -/
theorem srv_get_x :
    srv.serve (getX [I V.aclRead]) = ⟨200, [⟨"acl", E "accessControlResourceA"⟩]⟩ := by
  decide +kernel

/-- Writing X without an agent: 401. -/
theorem srv_write_x : (srv.serve (getX [I V.aclWrite])).status = 401 := by decide +kernel

/-- OPTIONS on the ACR: `rel=type` with `acp:AccessControlResource`, one `acp:grant` link per
supported mode, one `acp:attribute` link per supported attribute (ACP 7.2). -/
theorem srv_options_acr :
    (srv.serve ⟨.options, E "accessControlResourceA", [], none, none, none, []⟩).links =
      [⟨"type", I V.AccessControlResource⟩, ⟨V.grant, I V.aclRead⟩, ⟨V.grant, I V.aclWrite⟩] ++
      specAttributes.map (fun a => ⟨V.attr, I a⟩) := by
  decide +kernel

/-- A chain: `ex:tag2` is a sub-property of `ex:tag`, which is a sub-property of `acp:attribute`;
both are attributes, and an unrelated property is not. -/
def ctxGChain : Graph :=
  [T (E "tag") (I rdfsSubPropertyOf) (I V.attr),
   T (E "tag2") (I rdfsSubPropertyOf) (I (ex "tag")),
   T (E "other") (I rdfsSubPropertyOf) (I (ex "unrelated"))]

theorem declaredAttributes_chain :
    (ex "tag") ∈ declaredAttributes ctxGChain ∧ (ex "tag2") ∈ declaredAttributes ctxGChain ∧
    (ex "other") ∉ declaredAttributes ctxGChain := by
  decide +kernel

end AcpEx
end Owl2Verify.SemWeb.Full.SolidAuth
