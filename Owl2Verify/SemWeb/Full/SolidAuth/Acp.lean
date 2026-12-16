import Owl2Verify.SemWeb.Full.SolidAuth.Rdf
/-!
  Owl2Verify.SemWeb.Full.SolidAuth.Acp

  Access Control Policy (ACP), Version 0.9.0 (Solid Community Group, 2022-05-18): the
  normative core.

  * ACP 3: Contexts as sets of (attribute, value) pairs, read from a context graph;
  * ACP 4: Matchers, Policies, Access Controls, Access Control Resources, read from an
    authorization graph (both `acp:resource` and its inverse `acp:accessControlResource`);
  * ACP 6.5: Satisfied Matcher (normative text, with every named individual of 4.4);
  * ACP 6.4: Satisfied Policy, in the literal reading of the normative text and in the
    reading the pseudocode comments intend (Observation 1);
  * ACP 6.2: Effective Policies over a resource hierarchy (the hierarchy is a parameter);
  * ACP 6.3: Granted Access Modes ("deny overrules allow");
  * ACP 6.1 / 5: resolution to an access grant graph.

  Each executable definition comes with the `Prop` that transcribes the normative sentence
  and a proof that the two agree.
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-! ## ACP 3: Contexts -/

/-- ACP 3.1 `acp:Context`: "Instances of the Context class describe instances of resource
access."  A Context is the set of its attribute statements: pairs (attribute IRI, value). -/
abbrev Context := List (String × Term)

/-- The values of one attribute in a Context (or in a Matcher). -/
def attrValues (c : List (String × Term)) (a : String) : List Term :=
  (c.filter (fun p => p.1 == a)).map (·.2)

theorem mem_attrValues (c : List (String × Term)) (a : String) (v : Term) :
    v ∈ attrValues c a ↔ (a, v) ∈ c := by
  unfold attrValues
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
    simp only at h2 h3
    subst h2; subst h3; exact h1
  · intro h; exact ⟨(a, v), ⟨h, rfl⟩, rfl⟩

/-- The IRIs that `g` declares `rdfs:subPropertyOf` one of the IRIs in `acc`, added to `acc`. -/
def subPropStep (g : Graph) (acc : List String) : List String :=
  acc ++ acc.flatMap (fun a =>
    (subjs g rdfsSubPropertyOf (.iri a)).filterMap
      (fun t => match t with | .iri s => some s | _ => none))

/-- The IRIs reachable from `acc` by at most `n` further sub-property steps. -/
def subPropClosure (g : Graph) : Nat -> List String -> List String
  | 0, acc => acc
  | n + 1, acc => subPropClosure g n (dedup (subPropStep g acc))

/-- ACP 3.2 "Sub-properties of acp:attribute can be created": the attributes known in a
graph are the eight of ACP 3.1 plus every IRI that the graph declares a sub-property of
`acp:attribute`, directly or through a chain of `rdfs:subPropertyOf` statements (the closure is
computed for as many rounds as the graph has statements, which suffices for any chain). -/
def declaredAttributes (g : Graph) : List String :=
  specAttributes ++ (subPropClosure g (g.length + 1) [V.attr]).filter (fun a => a != V.attr)

/-- ACP 3.1: the Context described by node `c` of a context graph: every statement
`c a v` whose predicate `a` is an attribute. -/
def contextOf (attrs : List String) (g : Graph) (c : Term) : Context :=
  g.filterMap (fun t =>
    if t.s = c then
      match t.p with
      | .iri a => if a ∈ attrs then some (a, t.o) else none
      | _ => none
    else none)

/-- ACP 4.4 "A VC type present in the Context MUST be a valid VC presented as part of the
resource access request": a condition on the producer of the Context.  `validPresented` is a
parameter (VC validation is delegated to the VC Data Model). -/
def ContextVcsValid (validPresented : Term → Prop) (c : Context) : Prop :=
  ∀ v ∈ attrValues c V.vc, validPresented v

/-! ## ACP 4.4: Matchers and matching -/

/-- ACP 4.4 `acp:Matcher`: "descriptions of matching Contexts"; the Matcher's attribute
statements, as (attribute, value) pairs. -/
structure Matcher where
  id : Term
  attrs : List (String × Term)
  deriving DecidableEq, Repr

/-- Parameters of matching.
* `always`: the defined instances of `acp:AlwaysSatisfiedRestriction` (ACP 4.4);
* `extMatch`: ACP 4.5 "corresponding matching algorithms" for attributes other than the
  eight defined by ACP; left to implementations. -/
structure MatchEnv where
  always : List Term
  extMatch : String → Term → Context → Bool

/-- ACP 4.4 `acp:agent` with `acp:PublicAgent` ("MUST match all Contexts"),
`acp:AuthenticatedAgent` ("MUST match Contexts that contain an agent"), `acp:CreatorAgent`
("where a defined creator matches the defined agent"), `acp:OwnerAgent` (likewise for
owners), and any other value by IRI / literal term equality (ACP 6.5). -/
def agentMatches (v : Term) (c : Context) : Bool :=
  let agents := attrValues c V.agent
  v == .iri V.PublicAgent ||
  (v == .iri V.AuthenticatedAgent && !agents.isEmpty) ||
  (v == .iri V.CreatorAgent && agents.any (fun a => (attrValues c V.creator).contains a)) ||
  (v == .iri V.OwnerAgent && agents.any (fun a => (attrValues c V.owner).contains a)) ||
  agents.contains v

/-- ACP 4.4 `acp:client` with `acp:PublicClient` ("MUST match all Contexts"). -/
def clientMatches (v : Term) (c : Context) : Bool :=
  v == .iri V.PublicClient || (attrValues c V.client).contains v

/-- ACP 4.4 `acp:issuer` with `acp:PublicIssuer` ("MUST match all Contexts"). -/
def issuerMatches (v : Term) (c : Context) : Bool :=
  v == .iri V.PublicIssuer || (attrValues c V.issuer).contains v

/-- ACP 4.4 `acp:vc`: "a set of types of Verifiable Credentials ... at least one of which
MUST match the Context". -/
def vcMatches (v : Term) (c : Context) : Bool :=
  (attrValues c V.vc).contains v

/-- ACP 4.4 / 6.5: does value `v` of attribute `a` of a Matcher match Context `c`?
Defined instances of `acp:AlwaysSatisfiedRestriction` always match; the four attributes with
named individuals use the rules above; the other four attributes of ACP 3.1 (target, mode,
creator, owner) match "according to IRI equality and literal term equality" (ACP 6.5);
extension attributes use the implementation's algorithm (ACP 4.5). -/
def valueMatches (env : MatchEnv) (a : String) (v : Term) (c : Context) : Bool :=
  env.always.contains v ||
  (if a = V.agent then agentMatches v c
   else if a = V.client then clientMatches v c
   else if a = V.issuer then issuerMatches v c
   else if a = V.vc then vcMatches v c
   else if a ∈ specAttributes then (attrValues c a).contains v
   else env.extMatch a v c)

/-- The attributes a Matcher defines. -/
def Matcher.defined (m : Matcher) : List String := dedup (m.attrs.map (·.1))

/-- ACP 6.5 (executable): "A Matcher MUST be satisfied if and only if: it defines at least
one attribute; and, at least one value of each defined attribute matches the Context." -/
def matcherSat (env : MatchEnv) (m : Matcher) (c : Context) : Bool :=
  !m.attrs.isEmpty &&
  m.defined.all (fun a => (attrValues m.attrs a).any (fun v => valueMatches env a v c))

/-- ACP 6.5 (the normative sentence as a proposition). -/
def MatcherSatisfied (env : MatchEnv) (m : Matcher) (c : Context) : Prop :=
  (∃ a v, (a, v) ∈ m.attrs) ∧
  ∀ a, (∃ v, (a, v) ∈ m.attrs) → ∃ v, (a, v) ∈ m.attrs ∧ valueMatches env a v c = true

theorem matcherSat_iff (env : MatchEnv) (m : Matcher) (c : Context) :
    matcherSat env m c = true ↔ MatcherSatisfied env m c := by
  unfold matcherSat MatcherSatisfied Matcher.defined
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
    List.all_eq_true, mem_dedup, List.mem_map, List.any_eq_true, mem_attrValues]
  constructor
  · rintro ⟨⟨⟨a, v⟩, h⟩, h2⟩
    refine ⟨⟨a, v, h⟩, ?_⟩
    rintro a' ⟨v', hv'⟩
    exact h2 a' ⟨(a', v'), hv', rfl⟩
  · rintro ⟨⟨a, v, h⟩, h2⟩
    refine ⟨⟨(a, v), h⟩, ?_⟩
    rintro a' ⟨⟨x, y⟩, hxy, rfl⟩
    exact h2 x ⟨y, hxy⟩

/-- ACP 4.4 `acp:AlwaysSatisfiedRestriction`: "The default behaviour of a Matcher is to not
be satisfied": a Matcher with no attribute is never satisfied. -/
theorem empty_matcher_unsatisfied (env : MatchEnv) (id : Term) (c : Context) :
    matcherSat env ⟨id, []⟩ c = false := rfl

/-! ## ACP 4.3: Policies; ACP 6.4: Satisfied Policy -/

/-- ACP 4.3 `acp:Policy`: allowed and denied Access Modes and the three sets of Matchers. -/
structure Policy where
  id : Term
  allow : List Term
  deny : List Term
  allOf : List Matcher
  anyOf : List Matcher
  noneOf : List Matcher
  deriving Repr

/-- Two readings of ACP 6.4 (Observation 1).
* `literal`: the normative bullets as written ("at least one of its acp:anyOf Matchers is
  satisfied" is false when there are none);
* `intended`: the third bullet applies only when the Policy has `acp:anyOf` Matchers, as
  the pseudocode comments of 6.4.2 and the examples of 4.3.1 intend. -/
inductive PolicyReading where
  | literal
  | intended
  deriving DecidableEq, Repr

/-- ACP 6.4 (executable). -/
def policySat (r : PolicyReading) (env : MatchEnv) (p : Policy) (c : Context) : Bool :=
  let s := fun m => matcherSat env m c
  !(p.allOf.isEmpty && p.anyOf.isEmpty) &&
  p.allOf.all s &&
  (match r with
   | .literal => p.anyOf.any s
   | .intended => p.anyOf.isEmpty || p.anyOf.any s) &&
  !(p.noneOf.any s)

/-- ACP 6.4, the normative sentence (literal reading) as a proposition: "A Policy MUST be
satisfied if and only if: it references at least one Matcher via an acp:allOf or acp:anyOf
property; and, all of its acp:allOf Matchers are satisfied; and, at least one of its
acp:anyOf Matchers is satisfied; and, none of its acp:noneOf Matchers are satisfied." -/
def PolicySatisfied (env : MatchEnv) (p : Policy) (c : Context) : Prop :=
  (p.allOf ≠ [] ∨ p.anyOf ≠ []) ∧
  (∀ m ∈ p.allOf, MatcherSatisfied env m c) ∧
  (∃ m ∈ p.anyOf, MatcherSatisfied env m c) ∧
  (∀ m ∈ p.noneOf, ¬ MatcherSatisfied env m c)

theorem policySat_literal_iff (env : MatchEnv) (p : Policy) (c : Context) :
    policySat .literal env p c = true ↔ PolicySatisfied env p c := by
  unfold policySat PolicySatisfied
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    ← matcherSat_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨?_, h2, h3, ?_⟩
    · cases ha : p.allOf with
      | nil => cases hb : p.anyOf with
        | nil => simp [ha, hb] at h1
        | cons _ _ => exact Or.inr (by simp)
      | cons _ _ => exact Or.inl (by simp)
    · intro m hm hs
      have : (p.noneOf.any fun m => matcherSat env m c) = true :=
        List.any_eq_true.mpr ⟨m, hm, hs⟩
      rw [this] at h4; cases h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨?_, h2⟩, h3⟩, ?_⟩
    · cases h1 with
      | inl h => cases ha : p.allOf with
        | nil => exact absurd ha h
        | cons _ _ => simp
      | inr h => cases hb : p.anyOf with
        | nil => exact absurd hb h
        | cons _ _ => simp
    · cases hn : (p.noneOf.any fun m => matcherSat env m c) with
      | false => rfl
      | true =>
        obtain ⟨m, hm, hs⟩ := List.any_eq_true.mp hn
        exact absurd hs (h4 m hm)

/-- Under the literal reading a Policy with no `acp:anyOf` Matcher is never satisfied, so the
first bullet of 6.4 is redundant (Observation 1). -/
theorem literal_needs_anyOf (env : MatchEnv) (p : Policy) (c : Context) (h : p.anyOf = []) :
    policySat .literal env p c = false := by
  simp [policySat, h]

/-- The two readings agree on every Policy that has at least one `acp:anyOf` Matcher. -/
theorem readings_agree_with_anyOf (env : MatchEnv) (p : Policy) (c : Context)
    (h : p.anyOf ≠ []) : policySat .literal env p c = policySat .intended env p c := by
  cases ha : p.anyOf with
  | nil => exact absurd ha h
  | cons _ _ => simp [policySat, ha]

/-! ## ACP 4.1 / 4.2: Access Controls and Access Control Resources -/

/-- ACP 4.2 `acp:AccessControl`, with the Policies it applies (`acp:apply`). -/
structure AccessControl where
  id : Term
  apply : List Policy
  deriving Repr

/-- ACP 4.1 `acp:AccessControlResource`: the resources it controls (`acp:resource`), its
Access Controls (`acp:accessControl`) and member Access Controls
(`acp:memberAccessControl`). -/
structure Acr where
  id : Term
  resource : List Term
  accessControl : List AccessControl
  memberAccessControl : List AccessControl
  deriving Repr

/-! ## Reading an authorization graph (ACP 4) -/

/-- ACP 4.4: the Matcher described by node `m` (its attribute statements). -/
def matcherOf (attrs : List String) (g : Graph) (m : Term) : Matcher :=
  ⟨m, contextOf attrs g m⟩

/-- ACP 4.3: the Policy described by node `p`. -/
def policyOf (attrs : List String) (g : Graph) (p : Term) : Policy :=
  { id := p, allow := objs g p V.allow, deny := objs g p V.deny,
    allOf := (objs g p V.allOf).map (matcherOf attrs g),
    anyOf := (objs g p V.anyOf).map (matcherOf attrs g),
    noneOf := (objs g p V.noneOf).map (matcherOf attrs g) }

/-- ACP 4.2: the Access Control described by node `ac`. -/
def accessControlOf (attrs : List String) (g : Graph) (ac : Term) : AccessControl :=
  ⟨ac, (objs g ac V.apply).map (policyOf attrs g)⟩

/-- ACP 4.1 with the ontology comment on `acp:AccessControlResource`: "Both the acp:resource
property and its inverse acp:accessControlResource MUST be taken into account". -/
def acrOf (attrs : List String) (g : Graph) (x : Term) : Acr :=
  { id := x,
    resource := dedup (objs g x V.resource ++ subjs g V.accessControlResource x),
    accessControl := (objs g x V.accessControl).map (accessControlOf attrs g),
    memberAccessControl := (objs g x V.memberAccessControl).map (accessControlOf attrs g) }

/-- The ACR nodes of a graph: subjects of `acp:resource`, `acp:accessControl`,
`acp:memberAccessControl`, objects of `acp:accessControlResource`, instances of
`acp:AccessControlResource`. -/
def acrNodes (g : Graph) : List Term :=
  dedup (g.filterMap (fun t =>
    if t.p = .iri V.resource ∨ t.p = .iri V.accessControl ∨ t.p = .iri V.memberAccessControl ∨
       (t.p = .iri rdfType ∧ t.o = .iri V.AccessControlResource) then some t.s
    else if t.p = .iri V.accessControlResource then some t.o else none))

/-- ACP 4.4 `acp:AlwaysSatisfiedRestriction`: its defined instances in the authorization graph
together with the ontology (`acp:PublicAgent`, `acp:PublicClient`, `acp:PublicIssuer`). -/
def alwaysOf (g : Graph) : List Term :=
  dedup (subjs (g ++ ontologyGraph) rdfType (.iri V.AlwaysSatisfiedRestriction))

/-! ## ACP 6.2: Effective Policies -/

/-- The ancestors of a resource, nearest first, following `parent` at most `fuel` times.
ACP leaves the resource hierarchy to the resource server (7.1 "sufficient resource
membership information to resolve ancestor ACRs"), so `parent` is a parameter; `fuel` is a
modelling device (theorem `ancestorsF_complete`). -/
def ancestorsF (parent : Term → Option Term) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, r => match parent r with
    | none => []
    | some p => p :: ancestorsF parent n p

/-- "ancestor of the resource": the transitive closure of `parent`. -/
inductive IsAncestor (parent : Term → Option Term) : Term → Term → Prop
  | parent {a r : Term} : parent r = some a → IsAncestor parent a r
  | step {a b r : Term} : parent r = some b → IsAncestor parent a b → IsAncestor parent a r

theorem ancestorsF_sound (parent : Term → Option Term) :
    ∀ (n : Nat) (a r : Term), a ∈ ancestorsF parent n r → IsAncestor parent a r
  | 0, _, _, h => by simp [ancestorsF] at h
  | n + 1, a, r, h => by
    unfold ancestorsF at h
    cases hp : parent r with
    | none => rw [hp] at h; simp at h
    | some p =>
      rw [hp] at h
      cases List.mem_cons.mp h with
      | inl e => subst e; exact .parent hp
      | inr h' => exact .step hp (ancestorsF_sound parent n a p h')

/-- With a depth function that strictly decreases along `parent`, fuel at least the depth
finds every ancestor. -/
theorem ancestorsF_complete (parent : Term → Option Term) (depth : Term → Nat)
    (hd : ∀ r p, parent r = some p → depth p < depth r) {a r : Term}
    (h : IsAncestor parent a r) : ∀ n, depth r ≤ n → a ∈ ancestorsF parent n r := by
  induction h with
  | parent hp =>
    intro n hn
    have := hd _ _ hp
    cases n with
    | zero => omega
    | succ m => simp [ancestorsF, hp]
  | step hp _ ih =>
    intro n hn
    have := hd _ _ hp
    cases n with
    | zero => omega
    | succ m =>
      simp only [ancestorsF, hp]
      exact List.mem_cons_of_mem _ (ih m (by omega))

/-- An authorization store: ACRs, the resource hierarchy (parameter), and the fuel used for
ancestor search. -/
structure AuthStore where
  acrs : List Acr
  parent : Term → Option Term
  fuel : Nat

/-- "an ACR of the resource": every ACR whose `acp:resource` includes it. -/
def AuthStore.acrsOf (st : AuthStore) (r : Term) : List Acr :=
  st.acrs.filter (fun a => a.resource.contains r)

/-- ACP 6.2.2 `gatherEffectivePolicies(acr, ancestorAcrs)`: the Policies applied by the Access
Controls of `acr` and by the member Access Controls of the ancestor ACRs. -/
def gatherEffectivePolicies (acr : Acr) (ancestorAcrs : List Acr) : List Policy :=
  acr.accessControl.flatMap (·.apply) ++
    ancestorAcrs.flatMap (fun a => a.memberAccessControl.flatMap (·.apply))

/-- ACP 6.2 (executable): the Effective Policies of resource `r`, over all of its ACRs. -/
def effectivePolicies (st : AuthStore) (r : Term) : List Policy :=
  (st.acrsOf r).flatMap (fun a => a.accessControl.flatMap (·.apply)) ++
    (ancestorsF st.parent st.fuel r).flatMap (fun anc =>
      (st.acrsOf anc).flatMap (fun a => a.memberAccessControl.flatMap (·.apply)))

/-- ACP 6.2, the normative sentence: "A Policy MUST control access to a resource if: it is
applied by an Access Control of an ACR of the resource; or, it is applied by a member Access
Control of an ACR of an ancestor of the resource."  Policies are identified by their node;
"Effective Policies are the Policies controlling access to a resource" is read as "exactly
these". -/
def ControlsAccess (st : AuthStore) (p : Term) (r : Term) : Prop :=
  (∃ acr ∈ st.acrsOf r, ∃ ac ∈ acr.accessControl, ∃ q ∈ ac.apply, q.id = p) ∨
  (∃ anc, IsAncestor st.parent anc r ∧
    ∃ acr ∈ st.acrsOf anc, ∃ ac ∈ acr.memberAccessControl, ∃ q ∈ ac.apply, q.id = p)

theorem effectivePolicies_iff (st : AuthStore) (depth : Term → Nat)
    (hd : ∀ r p, st.parent r = some p → depth p < depth r) (r : Term)
    (hf : depth r ≤ st.fuel) (p : Term) :
    (∃ q ∈ effectivePolicies st r, q.id = p) ↔ ControlsAccess st p r := by
  unfold effectivePolicies ControlsAccess
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq | hq, rfl⟩
    · obtain ⟨acr, h1, ac, h2, h3⟩ := hq
      exact Or.inl ⟨acr, h1, ac, h2, q, h3, rfl⟩
    · obtain ⟨anc, h0, acr, h1, ac, h2, h3⟩ := hq
      exact Or.inr ⟨anc, ancestorsF_sound _ _ _ _ h0, acr, h1, ac, h2, q, h3, rfl⟩
  · rintro (⟨acr, h1, ac, h2, q, h3, rfl⟩ | ⟨anc, h0, acr, h1, ac, h2, q, h3, rfl⟩)
    · exact ⟨q, Or.inl ⟨acr, h1, ac, h2, h3⟩, rfl⟩
    · exact ⟨q, Or.inr ⟨anc, ancestorsF_complete _ depth hd h0 _ hf, acr, h1, ac, h2, h3⟩, rfl⟩

/-- Ontology comment on `acp:AccessControl` and ACP 6.2.1: the effective authorization graph
of a resource, in which the member Access Controls of ancestor ACRs are "included ... both
as an Access Control and a member Access Control" (Observation 6 on the reading). -/
def effectiveAcr (st : AuthStore) (r : Term) : Acr :=
  let anc := (ancestorsF st.parent st.fuel r).flatMap (fun a =>
    (st.acrsOf a).flatMap (·.memberAccessControl))
  { id := .bnode "effective", resource := [r],
    accessControl := (st.acrsOf r).flatMap (·.accessControl) ++ anc,
    memberAccessControl := (st.acrsOf r).flatMap (·.memberAccessControl) ++ anc }

/-- The Policies applied by the Access Controls of the effective ACR are the Effective
Policies (as lists). -/
theorem effectiveAcr_policies (st : AuthStore) (r : Term) :
    gatherEffectivePolicies (effectiveAcr st r) [] = effectivePolicies st r := by
  simp [gatherEffectivePolicies, effectiveAcr, effectivePolicies, List.flatMap_append,
    List.flatMap_assoc]

/-! ## ACP 6.3: Granted Access Modes -/

/-- ACP 6.3.2 `grantAccessModes(policies, context)`: modes allowed by a satisfied policy,
minus modes denied by a satisfied policy ("Deny overrules allow"). -/
def grantAccessModes (r : PolicyReading) (env : MatchEnv) (ps : List Policy) (c : Context) :
    List Term :=
  let sat := ps.filter (fun p => policySat r env p c)
  let denied := sat.flatMap (·.deny)
  (dedup (sat.flatMap (·.allow))).filter (fun m => decide (m ∉ denied))

/-- ACP 6.3: "An Access Mode MUST be granted if and only if in the set of Effective Policies:
a satisfied policy allows the Access Mode; and, no satisfied policy denies it." -/
def Granted (r : PolicyReading) (env : MatchEnv) (ps : List Policy) (c : Context) (m : Term) :
    Prop :=
  (∃ p ∈ ps, policySat r env p c = true ∧ m ∈ p.allow) ∧
  ¬ ∃ p ∈ ps, policySat r env p c = true ∧ m ∈ p.deny

theorem mem_grantAccessModes (r : PolicyReading) (env : MatchEnv) (ps : List Policy)
    (c : Context) (m : Term) : m ∈ grantAccessModes r env ps c ↔ Granted r env ps c m := by
  unfold grantAccessModes Granted
  simp only [List.mem_filter, mem_dedup, List.mem_flatMap, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, ⟨hp, hs⟩, hm⟩, hn⟩
    refine ⟨⟨p, hp, hs, hm⟩, ?_⟩
    rintro ⟨q, hq, hqs, hqm⟩
    exact hn ⟨q, ⟨hq, hqs⟩, hqm⟩
  · rintro ⟨⟨p, hp, hs, hm⟩, hn⟩
    refine ⟨⟨p, ⟨hp, hs⟩, hm⟩, ?_⟩
    rintro ⟨q, ⟨hq, hqs⟩, hqm⟩
    exact hn ⟨q, hq, hqs, hqm⟩

/-- "Deny overrules allow": a mode denied by a satisfied Effective Policy is never granted. -/
theorem deny_overrules (r : PolicyReading) (env : MatchEnv) (ps : List Policy) (c : Context)
    (p : Policy) (hp : p ∈ ps) (hs : policySat r env p c = true) (m : Term) (hm : m ∈ p.deny) :
    m ∉ grantAccessModes r env ps c := by
  rw [mem_grantAccessModes]
  exact fun h => h.2 ⟨p, hp, hs, hm⟩

/-- Granting is monotone in allowing Policies: adding a Policy without denied modes never
removes a granted mode. -/
theorem grant_mono_allow_only (r : PolicyReading) (env : MatchEnv) (ps : List Policy)
    (c : Context) (q : Policy) (hq : q.deny = []) (m : Term)
    (h : m ∈ grantAccessModes r env ps c) : m ∈ grantAccessModes r env (q :: ps) c := by
  rw [mem_grantAccessModes] at h ⊢
  obtain ⟨⟨p, hp, hs, hm⟩, hn⟩ := h
  refine ⟨⟨p, List.mem_cons_of_mem _ hp, hs, hm⟩, ?_⟩
  rintro ⟨p', hp', hs', hm'⟩
  cases List.mem_cons.mp hp' with
  | inl e => subst e; rw [hq] at hm'; cases hm'
  | inr h' => exact hn ⟨p', h', hs', hm'⟩

/-! ## ACP 6.1 and 5: resolution and access grant graphs -/

/-- ACP 5.1 `acp:AccessGrant`: the granted modes (`acp:grant`) in a Context
(`acp:context`). -/
structure GrantGraph where
  context : Context
  grant : List Term
  deriving DecidableEq, Repr

/-- ACP 6.1.1 `resolveAccessControl(acr, ancestorAcrs, context)`. -/
def resolveAccessControl (r : PolicyReading) (env : MatchEnv) (acr : Acr)
    (ancestorAcrs : List Acr) (c : Context) : GrantGraph :=
  ⟨c, grantAccessModes r env (gatherEffectivePolicies acr ancestorAcrs) c⟩

/-- ACP 6.1 over a store: "An ACP engine MUST grant exactly those Access Modes allowed by
Effective Policies" (read together with 6.3). -/
def resolve (r : PolicyReading) (env : MatchEnv) (st : AuthStore) (res : Term) (c : Context) :
    GrantGraph :=
  ⟨c, grantAccessModes r env (effectivePolicies st res) c⟩

/-- The store-level resolution equals the pseudocode applied to the effective ACR. -/
theorem resolve_eq_pseudocode (r : PolicyReading) (env : MatchEnv) (st : AuthStore)
    (res : Term) (c : Context) :
    resolve r env st res c = resolveAccessControl r env (effectiveAcr st res) [] c := by
  simp [resolve, resolveAccessControl, effectiveAcr_policies]

/-- ACP 5.1: the access grant graph as RDF, with node `gn` for the Access Grant and `cn` for
its Context. -/
def GrantGraph.toGraph (g : GrantGraph) (gn cn : Term) : Graph :=
  g.grant.map (fun m => ⟨gn, .iri V.grant, m⟩) ++
  [⟨gn, .iri V.context, cn⟩] ++
  g.context.map (fun p => ⟨cn, .iri p.1, p.2⟩)

/-- Reading back the granted modes from the RDF form gives the grant list. -/
theorem toGraph_grants (g : GrantGraph) (gn cn : Term) (hne : gn ≠ cn) :
    objs (g.toGraph gn cn) gn V.grant = g.grant := by
  unfold GrantGraph.toGraph objs
  simp only [List.filter_append, List.map_append]
  have h1 : (List.map (fun m => (⟨gn, Term.iri V.grant, m⟩ : Triple)) g.grant).filter
      (fun t => decide (t.s = gn ∧ t.p = Term.iri V.grant)) =
      List.map (fun m => (⟨gn, Term.iri V.grant, m⟩ : Triple)) g.grant := by
    rw [List.filter_eq_self]; intro t ht
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ht; simp
  have h2 : ([⟨gn, Term.iri V.context, cn⟩] : List Triple).filter
      (fun t => decide (t.s = gn ∧ t.p = Term.iri V.grant)) = [] := by
    simp [V.context, V.grant, acp]
  have h3 : (List.map (fun p : String × Term => (⟨cn, Term.iri p.1, p.2⟩ : Triple)) g.context).filter
      (fun t => decide (t.s = gn ∧ t.p = Term.iri V.grant)) = [] := by
    rw [List.filter_eq_nil_iff]; intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    simp only [decide_eq_true_eq, not_and]
    intro h; exact absurd h.symm hne
  rw [h1, h2, h3]; simp [List.map_map, Function.comp_def]

/-- The authorization store read from an authorization graph `g` (ACP 4), with the resource
hierarchy and fuel supplied by the resource server. -/
def storeOf (g : Graph) (parent : Term → Option Term) (fuel : Nat) : AuthStore :=
  { acrs := (acrNodes g).map (acrOf (declaredAttributes g) g), parent, fuel }

/-- The matching environment of an authorization graph. -/
def envOf (g : Graph) (extMatch : String → Term → Context → Bool) : MatchEnv :=
  ⟨alwaysOf g, extMatch⟩

/-- No extension matching algorithm: extension attribute values never match. -/
def noExt : String → Term → Context → Bool := fun _ _ _ => false

end Owl2Verify.SemWeb.Full.SolidAuth
