import Owl2Verify.SemWeb.Full.SolidAuth.Acp
/-!
  Owl2Verify.SemWeb.Full.SolidAuth.AcpServer

  ACP 6.4.2 / 6.5.2 pseudocode transcribed as written (it is non-normative, ACP 2), and
  ACP 7 (server implementation): the conformance clauses for resource servers and ACP
  servers as predicates over a server function, and a reference server that meets them.
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-! ## ACP 6.4.2: `isSatisfiedPolicy` as written -/

/-- ACP 6.4.2 `isSatisfiedPolicy(policy, context)`, transcribed literally, with Matcher
satisfaction from 6.5.  The final line `return policy.allOfMatchers.size !== 0 &&
policy.anyOfMatchers === 0` compares a Set with the number 0, which is always false in
JavaScript; `asWritten = true` keeps that, `asWritten = false` reads it as
`policy.anyOfMatchers.size === 0` (Observation 2). -/
def isSatisfiedPolicyPC (asWritten : Bool) (env : MatchEnv) (p : Policy) (c : Context) : Bool :=
  let s := fun m => matcherSat env m c
  if p.noneOf.any s then false
  else if !(p.allOf.all s) then false
  else if p.anyOf.any s then true
  else !p.allOf.isEmpty && (if asWritten then false else p.anyOf.isEmpty)

/-- The pseudocode as written agrees with the literal reading of the normative text. -/
theorem pseudocode_asWritten_eq_literal (env : MatchEnv) (p : Policy) (c : Context) :
    isSatisfiedPolicyPC true env p c = policySat .literal env p c := by
  unfold isSatisfiedPolicyPC policySat
  dsimp only
  have key : p.anyOf.any (fun m => matcherSat env m c) = true → p.anyOf.isEmpty = false := by
    intro h; cases ha : p.anyOf with
    | nil => rw [ha] at h; cases h
    | cons _ _ => rfl
  revert key
  generalize p.allOf.isEmpty = A
  generalize p.anyOf.isEmpty = B
  generalize p.allOf.all (fun m => matcherSat env m c) = x
  generalize p.anyOf.any (fun m => matcherSat env m c) = y
  generalize p.noneOf.any (fun m => matcherSat env m c) = z
  cases A <;> cases B <;> cases x <;> cases y <;> cases z <;> decide

/-- The pseudocode with the intended last line agrees with the intended reading. -/
theorem pseudocode_fixed_eq_intended (env : MatchEnv) (p : Policy) (c : Context) :
    isSatisfiedPolicyPC false env p c = policySat .intended env p c := by
  unfold isSatisfiedPolicyPC policySat
  dsimp only
  have key : p.anyOf.any (fun m => matcherSat env m c) = true → p.anyOf.isEmpty = false := by
    intro h; cases ha : p.anyOf with
    | nil => rw [ha] at h; cases h
    | cons _ _ => rfl
  revert key
  generalize p.allOf.isEmpty = A
  generalize p.anyOf.isEmpty = B
  generalize p.allOf.all (fun m => matcherSat env m c) = x
  generalize p.anyOf.any (fun m => matcherSat env m c) = y
  generalize p.noneOf.any (fun m => matcherSat env m c) = z
  cases A <;> cases B <;> cases x <;> cases y <;> cases z <;> decide

/-! ## ACP 6.5.2: `isSatisfiedMatcher` as written -/

/-- The Matcher of the pseudocode: only the four attributes agent, client, issuer, vc. -/
structure PCMatcher where
  agents : List String
  clients : List String
  issuers : List String
  vcs : List String
  deriving DecidableEq, Repr

/-- The Context of the pseudocode: one agent, client and issuer (possibly null), lists of
creators, owners and VC types. -/
structure PCContext where
  agent : Option String
  creators : List String
  owners : List String
  client : Option String
  issuer : Option String
  vcs : List String
  deriving DecidableEq, Repr

/-- The constants of the pseudocode. -/
structure PCConsts where
  publicAgent : String
  authenticatedAgent : String
  creatorAgent : String
  ownerAgent : String
  publicClient : String
  publicIssuer : String

/-- ACP 6.5.2 as written: `const publicAgent = "https://www.w3.org/ns/solid/acp#PublicAgent"`
etc. use the `https` scheme, while the namespace of ACP 1.2 is `http://` (Observation 3). -/
def pcAsWritten : PCConsts :=
  ⟨"https://www.w3.org/ns/solid/acp#PublicAgent",
   "https://www.w3.org/ns/solid/acp#AuthenticatedAgent",
   "https://www.w3.org/ns/solid/acp#CreatorAgent",
   "https://www.w3.org/ns/solid/acp#OwnerAgent",
   "https://www.w3.org/ns/solid/acp#PublicClient",
   "https://www.w3.org/ns/solid/acp#PublicIssuer"⟩

/-- The constants with the namespace of ACP 1.2. -/
def pcOntology : PCConsts :=
  ⟨V.PublicAgent, V.AuthenticatedAgent, V.CreatorAgent, V.OwnerAgent, V.PublicClient,
   V.PublicIssuer⟩

/-- ACP 6.5.2 `agentMatches(agent, context)` (a function that falls off the end returns
`undefined`, read as false). -/
def agentMatchesPC (k : PCConsts) (agent : String) (c : PCContext) : Bool :=
  agent == k.publicAgent ||
  (agent == k.authenticatedAgent && c.agent.isSome) ||
  (agent == k.creatorAgent && (match c.agent with | some a => c.creators.contains a | none => false)) ||
  (agent == k.ownerAgent && (match c.agent with | some a => c.owners.contains a | none => false)) ||
  c.agent == some agent

/-- ACP 6.5.2 `clientMatches`. -/
def clientMatchesPC (k : PCConsts) (client : String) (c : PCContext) : Bool :=
  client == k.publicClient || c.client == some client

/-- ACP 6.5.2 `issuerMatches`. -/
def issuerMatchesPC (k : PCConsts) (issuer : String) (c : PCContext) : Bool :=
  issuer == k.publicIssuer || c.issuer == some issuer

/-- ACP 6.5.2 `vcMatches`. -/
def vcMatchesPC (vc : String) (c : PCContext) : Bool := c.vcs.contains vc

/-- ACP 6.5.2 `isSatisfiedMatcher(matcher, context)`. -/
def isSatisfiedMatcherPC (k : PCConsts) (m : PCMatcher) (c : PCContext) : Bool :=
  if m.agents.isEmpty && m.clients.isEmpty && m.issuers.isEmpty && m.vcs.isEmpty then false
  else
    (m.agents.isEmpty || m.agents.any (agentMatchesPC k · c)) &&
    (m.clients.isEmpty || m.clients.any (clientMatchesPC k · c)) &&
    (m.issuers.isEmpty || m.issuers.any (issuerMatchesPC k · c)) &&
    (m.vcs.isEmpty || m.vcs.any (vcMatchesPC · c))

/-- The pseudocode Matcher as a Matcher of the normative model. -/
def PCMatcher.toMatcher (m : PCMatcher) : Matcher :=
  ⟨.bnode "m", m.agents.map (fun a => (V.agent, .iri a)) ++
    m.clients.map (fun a => (V.client, .iri a)) ++
    m.issuers.map (fun a => (V.issuer, .iri a)) ++ m.vcs.map (fun a => (V.vc, .iri a))⟩

/-- The pseudocode Context as a Context of the normative model. -/
def PCContext.toContext (c : PCContext) : Context :=
  (c.agent.toList.map (fun a => (V.agent, .iri a))) ++
  c.creators.map (fun a => (V.creator, .iri a)) ++ c.owners.map (fun a => (V.owner, .iri a)) ++
  (c.client.toList.map (fun a => (V.client, .iri a))) ++
  (c.issuer.toList.map (fun a => (V.issuer, .iri a))) ++ c.vcs.map (fun a => (V.vc, .iri a))

/-! ## ACP 7: server implementation -/

/-- HTTP methods (only OPTIONS is distinguished by ACP 7.2). -/
inductive Method where
  | get | head | options | put | post | patch | delete
  deriving DecidableEq, Repr

/-- A request as seen by a resource server: target, requested modes, and the authenticated
agent, client, issuer and presented VC types (authentication is outside ACP: these come from
e.g. Solid-OIDC). -/
structure Request where
  method : Method
  target : Term
  modes : List Term
  agent : Option Term
  client : Option Term
  issuer : Option Term
  vcs : List Term
  deriving DecidableEq, Repr

/-- An RFC 8288 link: relation type and target. -/
structure LinkH where
  rel : String
  target : Term
  deriving DecidableEq, Repr

/-- A response: status code and Link headers (other headers and the body are not modelled). -/
structure Response where
  status : Nat
  links : List LinkH
  deriving DecidableEq, Repr

/-- A 2xx status. -/
def success (n : Nat) : Bool := 200 ≤ n && n < 300

/-- ACP 7.1 "Conforming resource servers MUST provide ACP servers with resource access
Contexts": the Context of a request (target, modes, agent, client, issuer, VC types, and the
creators and owners of the target, which the resource server knows). -/
def contextOfRequest (creators owners : Term → List Term) (q : Request) : Context :=
  [(V.target, q.target)] ++ q.modes.map (V.mode, ·) ++ q.agent.toList.map (V.agent, ·) ++
  (creators q.target).map (V.creator, ·) ++ (owners q.target).map (V.owner, ·) ++
  q.client.toList.map (V.client, ·) ++ q.issuer.toList.map (V.issuer, ·) ++
  q.vcs.map (V.vc, ·)

/-- ACP 7.1 "... and MUST authorize resource access according to grant graphs produced by a
conforming ACP server": a successful response only when every requested mode is granted in
the grant graph of the request's Context. -/
def AuthorizesPerGrant (engine : Term → Context → GrantGraph) (ctxOf : Request → Context)
    (serve : Request → Response) : Prop :=
  ∀ q, success (serve q).status = true → ∀ m ∈ q.modes, m ∈ (engine q.target (ctxOf q)).grant

/-- ACP 7.1 "When responding to requests targetting access controlled resources, conforming
resource servers MUST include a Link header with the rel value of acl and controlled
resources' ACRs as the link target." -/
def LinksAcl (acrsOf : Term → List Term) (serve : Request → Response) : Prop :=
  ∀ q, ∀ x ∈ acrsOf q.target, ⟨"acl", x⟩ ∈ (serve q).links

/-- ACP 7.2 "When responding to requests targetting an ACR, conforming ACP servers MUST
include a Link header with the rel value of type and the
http://www.w3.org/ns/solid/acp#AccessControlResource IRI as the link target." -/
def AcrTypeLink (isAcr : Term → Bool) (serve : Request → Response) : Prop :=
  ∀ q, isAcr q.target = true → ⟨"type", .iri V.AccessControlResource⟩ ∈ (serve q).links

/-- ACP 7.2 OPTIONS: "a Link header for each supported Access Mode with the rel value of
http://www.w3.org/ns/solid/acp#grant and the full IRI of the supported Access Mode". -/
def OptionsGrantLinks (isAcr : Term → Bool) (modes : List Term) (serve : Request → Response) :
    Prop :=
  ∀ q, q.method = .options → isAcr q.target = true → ∀ m ∈ modes, ⟨V.grant, m⟩ ∈ (serve q).links

/-- ACP 7.2 OPTIONS: "a Link header for each supported attribute with the rel value of
http://www.w3.org/ns/solid/acp#attribute and the full IRI of the supported attribute". -/
def OptionsAttributeLinks (isAcr : Term → Bool) (attrs : List String)
    (serve : Request → Response) : Prop :=
  ∀ q, q.method = .options → isAcr q.target = true →
    ∀ a ∈ attrs, ⟨V.attr, .iri a⟩ ∈ (serve q).links

/-- A reference resource server that is also an ACP server (ACP 7.2 "Conforming ACP engines
MAY be conforming resource servers"). -/
structure RefServer where
  /-- the authorization graph (all ACRs) -/
  graph : Graph
  /-- ACP 7.1 resource membership information (parameter) -/
  parent : Term → Option Term
  fuel : Nat
  creators : Term → List Term
  owners : Term → List Term
  /-- supported Access Modes (ACP 5.2: not fixed by ACP) -/
  supportedModes : List Term
  reading : PolicyReading := .literal
  extMatch : String → Term → Context → Bool := noExt

def RefServer.store (s : RefServer) : AuthStore := storeOf s.graph s.parent s.fuel
def RefServer.env (s : RefServer) : MatchEnv := envOf s.graph s.extMatch
/-- The attributes the server supports: those of ACP 3.1 and those declared in its graph. -/
def RefServer.attrs (s : RefServer) : List String := declaredAttributes s.graph
def RefServer.ctxOf (s : RefServer) : Request → Context := contextOfRequest s.creators s.owners
def RefServer.engine (s : RefServer) (r : Term) (c : Context) : GrantGraph :=
  resolve s.reading s.env s.store r c
def RefServer.isAcr (s : RefServer) (t : Term) : Bool := (acrNodes s.graph).contains t
def RefServer.acrIds (s : RefServer) (t : Term) : List Term := (s.store.acrsOf t).map (·.id)

/-- The reference server: 200 if every requested mode is granted, otherwise 401 without an
agent and 403 with one; Link headers as ACP 7 requires. -/
def RefServer.serve (s : RefServer) (q : Request) : Response :=
  let g := s.engine q.target (s.ctxOf q)
  let ok := q.modes.all (fun m => g.grant.contains m)
  let status := if ok then 200 else if q.agent.isNone then 401 else 403
  let acrLinks := (s.acrIds q.target).map (fun x => (⟨"acl", x⟩ : LinkH))
  let typeLinks : List LinkH :=
    if s.isAcr q.target then [⟨"type", .iri V.AccessControlResource⟩] else []
  let optLinks : List LinkH :=
    if q.method = .options ∧ s.isAcr q.target = true then
      s.supportedModes.map (fun m => ⟨V.grant, m⟩) ++ s.attrs.map (fun a => ⟨V.attr, .iri a⟩)
    else []
  ⟨status, acrLinks ++ typeLinks ++ optLinks⟩

theorem ref_authorizesPerGrant (s : RefServer) : AuthorizesPerGrant s.engine s.ctxOf s.serve := by
  intro q hs m hm
  unfold RefServer.serve at hs
  simp only at hs
  by_cases hok : (q.modes.all fun m => (s.engine q.target (s.ctxOf q)).grant.contains m) = true
  · have := List.all_eq_true.mp hok m hm
    simpa using this
  · rw [if_neg hok] at hs
    split at hs <;> simp [success] at hs

theorem ref_linksAcl (s : RefServer) : LinksAcl s.acrIds s.serve := by
  intro q x hx
  unfold RefServer.serve
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨x, hx, rfl⟩)

theorem ref_acrTypeLink (s : RefServer) : AcrTypeLink s.isAcr s.serve := by
  intro q h
  unfold RefServer.serve
  simp [h]

theorem ref_optionsGrantLinks (s : RefServer) :
    OptionsGrantLinks s.isAcr s.supportedModes s.serve := by
  intro q hm ha m hmem
  unfold RefServer.serve
  simp only [hm, ha, and_self, ite_true, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl ⟨m, hmem, rfl⟩)

theorem ref_optionsAttributeLinks (s : RefServer) :
    OptionsAttributeLinks s.isAcr s.attrs s.serve := by
  intro q hm ha a hmem
  unfold RefServer.serve
  simp only [hm, ha, and_self, ite_true, List.mem_append, List.mem_map]
  exact Or.inr (Or.inr ⟨a, hmem, rfl⟩)

/-- The reference server grants exactly per ACP 6.3: a request succeeds iff every requested
mode satisfies the normative grant condition over the Effective Policies. -/
theorem ref_success_iff (s : RefServer) (q : Request) :
    success (s.serve q).status = true ↔
      ∀ m ∈ q.modes, Granted s.reading s.env (effectivePolicies s.store q.target) (s.ctxOf q) m := by
  unfold RefServer.serve RefServer.engine resolve
  simp only
  constructor
  · intro hs m hm
    rw [← mem_grantAccessModes]
    by_cases hok : (q.modes.all fun m => (grantAccessModes s.reading s.env
        (effectivePolicies s.store q.target) (s.ctxOf q)).contains m) = true
    · simpa using List.all_eq_true.mp hok m hm
    · rw [if_neg hok] at hs
      split at hs <;> simp [success] at hs
  · intro h
    have hok : (q.modes.all fun m => (grantAccessModes s.reading s.env
        (effectivePolicies s.store q.target) (s.ctxOf q)).contains m) = true := by
      apply List.all_eq_true.mpr
      intro m hm
      have := (mem_grantAccessModes _ _ _ _ _).mpr (h m hm)
      simpa using this
    rw [if_pos hok]; rfl

end Owl2Verify.SemWeb.Full.SolidAuth
