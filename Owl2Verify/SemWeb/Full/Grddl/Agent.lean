import Owl2Verify.SemWeb.Full.Grddl.Rules
/-!
  Owl2Verify.SemWeb.Full.Grddl.Agent

  Section 7 (GRDDL-aware agents) as a total executable algorithm, proved sound against the
  declarative rules of `Grddl.Rules`; the cache advice of Section 3; Section 8 (security
  considerations) as a sandbox around the XSLT processor, proved to only remove results.

  Recursion through namespace and profile documents ("discovery by namespace or profile
  document is recursive") is bounded by FUEL: `agentResults W P n` follows at most `n` levels
  of namespace / profile documents. Loop detection ("Loops in the profile/namespace structure
  should be detected") is the `visited` list, switched by `Policy.loopCheck`.
-/

namespace Owl2Verify.SemWeb.Full.Grddl

/-- Section 7: "Subject to security considerations below and local policy as expressed in its
configuration". The agent's configuration. -/
structure Policy where
  /-- "Selectively apply any or all discovered transformations ... selection may be guided by
  the agent's capabilities, local security policies and possibly user/client intervention." -/
  select : IRI → Bool := fun _ => true
  /-- Section 3 `#rule_rdfxbase`: use the RDF/XML base case. -/
  useRdfXml : Bool := true
  /-- Section 7 first bullet: transformations via the `grddl:transformation` attribute. -/
  useAttr : Bool := true
  /-- Section 7 second bullet: HTML links of type transformation (GRDDL profile present). -/
  useTlrel : Bool := true
  /-- Section 7 third bullet: "each transformation indicated by any available namespace
  document". -/
  useNs : Bool := true
  /-- Section 7 fourth bullet: "each transformation indicated by any XHTML profiles". -/
  useProfiles : Bool := true
  /-- Section 7: "Loops in the profile/namespace structure should be detected in order to
  avoid infinite recursion": do not follow a namespace / profile document whose results are
  already being computed. -/
  loopCheck : Bool := true

/-- Objects `o` of the triples `⟨subj, pred, o⟩` of `G` with an IRI object: the explicit
`namespaceTransformation` / `profileTransformation` triples (Section 9: "only explicit ...
triples satisfy the premise of the rule"). -/
def objectsOf (subj pred : IRI) (G : Graph) : List IRI :=
  G.filterMap fun t =>
    if t.s = .iri subj ∧ t.p = .iri pred then
      match t.o with
      | .iri o => some o
      | _ => none
    else none

theorem mem_objectsOf {subj pred o : IRI} {G : Graph} (h : o ∈ objectsOf subj pred G) :
    Triple.mk (.iri subj) (.iri pred) (.iri o) ∈ G := by
  simp only [objectsOf, List.mem_filterMap] at h
  obtain ⟨t, ht, he⟩ := h
  split at he
  · rename_i hc
    obtain ⟨hs, hp⟩ := hc
    split at he
    · rename_i o' ho
      cases he
      have : t = ⟨.iri subj, .iri pred, .iri o⟩ := by
        cases t; simp_all
      exact this ▸ ht
    · cases he
  · cases he

/-- Whether to follow the namespace / profile document `d` given the documents being
visited. -/
def Policy.follow (P : Policy) (vis : List IRI) (d : IRI) : Bool :=
  !(P.loopCheck && vis.contains d)

/-- Section 7, step 1: "Find each transformation associated with N", given `sub vis ir`, the
results the agent computes for namespace / profile documents (one level down). -/
def agentTxsWith (W : Web) (P : Policy) (sub : List IRI → IRI → List Graph) (vis : List IRI)
    (N : Doc) : List IRI :=
  (if P.useAttr then attrTransformations W.res N else []) ++
  (if P.useTlrel then tlrelTransformations W.res N else []) ++
  (if P.useNs && P.follow vis N.name.ns then
    (sub vis N.name.ns).flatMap (objectsOf N.name.ns nsTransformationP) else []) ++
  (if P.useProfiles then
    (profileNames W.res N).flatMap fun pn =>
      if P.follow vis pn then (sub vis pn).flatMap (objectsOf pn profileTransformationP)
      else []
   else [])

/-- Section 7, steps 1 and 2 for one information resource: for each representation, the
RDF/XML base case, then each selected transformation applied with each of its
transformation properties. -/
def agentResultsWith (W : Web) (P : Policy) (sub : List IRI → IRI → List Graph)
    (vis : List IRI) (ir : IRI) : List Graph :=
  (W.reps ir).flatMap fun p =>
    (if P.useRdfXml && p.IsRdfXml then (W.rdfParse p.doc p.doc.entityBase).toList else []) ++
    ((agentTxsWith W P sub (ir :: vis) p.doc).filter P.select).flatMap fun tx =>
      (tpsOf W tx).filterMap fun tp => tpApply W tp p.doc

/-- The agent with `n` levels of namespace / profile recursion (fuel). -/
def agentResults (W : Web) (P : Policy) : Nat → List IRI → IRI → List Graph
  | 0, vis, ir => agentResultsWith W P (fun _ _ => []) vis ir
  | n + 1, vis, ir => agentResultsWith W P (agentResults W P n) vis ir

/-- Section 7, step 3: "Merge those GRDDL results" (none when there is nothing to merge). -/
def agentMerged (W : Web) (P : Policy) (n : Nat) (ir : IRI) : Option Graph :=
  match agentResults W P n [] ir with
  | [] => none
  | gs => some (mergeAll gs)

/-- The transformations found for a node (with `n` levels of recursion). -/
def agentTxs (W : Web) (P : Policy) (n : Nat) (N : Doc) : List IRI :=
  match n with
  | 0 => agentTxsWith W P (fun _ _ => []) [] N
  | n + 1 => agentTxsWith W P (agentResults W P n) [] N

/-! ## Soundness -/

/-- Step 1 is sound: every transformation found is a GRDDL transformation of `N`, provided the
sub-results are GRDDL results. -/
theorem agentTxsWith_sound (W : Web) (P : Policy) (sub : List IRI → IRI → List Graph)
    (hsub : ∀ vis ir G, G ∈ sub vis ir → IsResult W ir G) (vis : List IRI) (N : Doc)
    (tx : IRI) (h : tx ∈ agentTxsWith W P sub vis N) : IsTx W N tx := by
  simp only [agentTxsWith, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · split at h
    · exact .attr h
    · simp at h
  · split at h
    · exact .tlrel h
    · simp at h
  · split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨G, hG, ho⟩ := h
      exact .nstx (hsub _ _ _ hG) (mem_objectsOf ho) rfl
    · simp at h
  · split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨pn, hpn, h⟩ := h
      split at h
      · simp only [List.mem_flatMap] at h
        obtain ⟨G, hG, ho⟩ := h
        exact .profiletrans (hsub _ _ _ hG) (mem_objectsOf ho) hpn
      · simp at h
    · simp at h

/-- Steps 1 and 2 are sound for one level. -/
theorem agentResultsWith_sound (W : Web) (P : Policy) (sub : List IRI → IRI → List Graph)
    (hsub : ∀ vis ir G, G ∈ sub vis ir → IsResult W ir G) (vis : List IRI) (ir : IRI)
    (G : Graph) (h : G ∈ agentResultsWith W P sub vis ir) : IsResult W ir G := by
  simp only [agentResultsWith, List.mem_flatMap, List.mem_append] at h
  obtain ⟨p, hp, h⟩ := h
  rcases h with h | h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases hparse : W.rdfParse p.doc p.doc.entityBase with
      | none => simp [hparse] at h
      | some G' =>
        simp only [hparse, Option.toList_some, List.mem_singleton] at h
        subst h
        exact .rdfxbase hp hc.2 hparse
    · simp at h
  · simp only [List.mem_filter, List.mem_filterMap] at h
    obtain ⟨tx, ⟨htx, -⟩, tp, htp, happ⟩ := h
    exact .result hp (agentTxsWith_sound W P sub hsub _ _ tx htx) (mem_tpsOf htp) happ

/-- Main theorem (Section 7): every graph the agent computes, at any recursion depth and with
any policy, is a GRDDL result of the information resource in the sense of the rules of
Sections 2 to 6. -/
theorem agentResults_sound (W : Web) (P : Policy) :
    ∀ n vis ir G, G ∈ agentResults W P n vis ir → IsResult W ir G := by
  intro n
  induction n with
  | zero =>
    intro vis ir G h
    exact agentResultsWith_sound W P _ (fun _ _ _ h => by simp at h) vis ir G h
  | succ n ih =>
    intro vis ir G h
    exact agentResultsWith_sound W P _ ih vis ir G h

/-- Section 7 step 3 is sound: the merged output is a GRDDL result (`#rule_merge`). -/
theorem agentMerged_sound (W : Web) (P : Policy) (n : Nat) (ir : IRI) (G : Graph)
    (h : agentMerged W P n ir = some G) : IsResult W ir G := by
  unfold agentMerged at h
  split at h
  · cases h
  · rename_i gs hne
    cases h
    exact isResult_mergeAll W ir _ (by simpa using hne)
      (fun g hg => agentResults_sound W P n [] ir g hg)

/-- The agent as a `GrddlAwareAgent` (Section 7 definition) is sound. -/
theorem agent_isSound (W : Web) (P : Policy) (n : Nat) :
    GrddlAwareAgent.Sound W (agentResults W P n []) :=
  fun ir G h => agentResults_sound W P n [] ir G h

/-- Transformations the agent finds are GRDDL transformations. -/
theorem agentTxs_sound (W : Web) (P : Policy) (n : Nat) (N : Doc) (tx : IRI)
    (h : tx ∈ agentTxs W P n N) : IsTx W N tx := by
  cases n with
  | zero =>
    exact agentTxsWith_sound W P (fun _ _ => []) (fun _ _ _ h => by simp at h) [] N tx h
  | succ n => exact agentTxsWith_sound W P _ (agentResults_sound W P n) [] N tx h

/-- Section 7, first two bullets: the transformations of the attribute and link rules are
always found (with the default switches). -/
theorem agentTxsWith_direct (W : Web) (P : Policy) (sub : List IRI → IRI → List Graph)
    (vis : List IRI) (N : Doc) (hA : P.useAttr = true) (hT : P.useTlrel = true) (tx : IRI)
    (h : tx ∈ attrTransformations W.res N ∨ tx ∈ tlrelTransformations W.res N) :
    tx ∈ agentTxsWith W P sub vis N := by
  simp only [agentTxsWith, hA, hT, ite_true, List.mem_append]
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))

/-! ## Section 3: caching namespace documents -/

/-- Section 3: "GRDDL-aware agents therefore should not retrieve such documents on every
reference and should retain some cache or local memory of the transformations those documents
indicate should be applied." A cache of representations; `none` = not cached. -/
abbrev Cache := IRI → Option (List Rep)

/-- The Web as seen through a cache. -/
def Web.withCache (W : Web) (c : Cache) : Web :=
  { W with reps := fun ir => (c ir).getD (W.reps ir) }

/-- Section 3: "GRDDL-aware agents should ensure that this local memory is up to date". -/
def Cache.UpToDate (W : Web) (c : Cache) : Prop := ∀ ir reps, c ir = some reps → reps = W.reps ir

/-- An up-to-date cache changes no result ("To avoid misrepresentation of published
information"). -/
theorem withCache_upToDate (W : Web) (c : Cache) (h : Cache.UpToDate W c) : W.withCache c = W := by
  cases W with
  | mk res reps rdfParse xslt other =>
    simp only [Web.withCache, Web.mk.injEq, and_true, true_and]
    funext ir
    cases hc : c ir with
    | none => rfl
    | some r => exact h ir r hc

/-- Section 3: agents "should support user options to configure or disable the cache": the
disabled cache. -/
def Cache.disabled : Cache := fun _ => none

theorem withCache_disabled (W : Web) : W.withCache Cache.disabled = W := rfl

/-! ## Section 8: security considerations -/

/-- Operations of a transformation language that Section 8 discusses. -/
inductive XsltOp where
  /-- `document()`: reads a URL. -/
  | document
  /-- `doc()`: reads a URL. -/
  | doc
  /-- `unparsed-text()`: reads a URL. -/
  | unparsedText
  /-- `unparsed-text-available()`: reads a URL. -/
  | unparsedTextAvailable
  /-- `xsl:result-document`: writes to a URL. -/
  | resultDocument
  /-- `xsl:include`, `xsl:import`. -/
  | includeImport
  /-- "facilities for loading and executing other programming language code" (e.g. Java). -/
  | foreignCode
  /-- implementation extensions (named). -/
  | extension (name : String)
  deriving DecidableEq, Repr

/-- Section 8: "Dangerous operations in the XSLT language include, but may not be limited to,
the operations involving getting a URL: document(), doc(), unparsed-text() and
unparsed-text-available(), and xsl:result-document which involves writing to a URL." -/
def XsltOp.Dangerous : XsltOp → Bool
  | .document | .doc | .unparsedText | .unparsedTextAvailable | .resultDocument => true
  | _ => false

/-- Privileges with which URL operations are executed. -/
inductive Privilege where
  | currentUser | untrusted
  deriving DecidableEq, Repr

/-- The sandbox configuration of software executing GRDDL transformations (Section 8). -/
structure Sandbox where
  /-- Which operations are enabled. -/
  enabled : XsltOp → Bool
  /-- Privileges of URL reads and writes. -/
  urlPrivilege : Privilege
  /-- `xsl:include` / `xsl:import` processed before execution, not during it. -/
  includesPreprocessed : Bool
  /-- "mechanisms to abort processing after a reasonable amount of time": a step limit. -/
  stepLimit : Nat
  /-- "limited to the consumption of only a reasonable amount of any given system resource". -/
  memoryLimit : Nat

/-- Section 8 advice as one condition: dangerous URL operations "either completely disable[d]
... or take special care not to delegate any special authority to their operation. In
particular, operations to read or write URLs are more safely executed with the privileges
associated with an untrusted party"; foreign code "should protect against"; extensions
"secure" (here: disabled); include/import processed beforehand. -/
def Sandbox.Safe (s : Sandbox) : Prop :=
  (∀ op, op.Dangerous = true → s.enabled op = false ∨ s.urlPrivilege = .untrusted) ∧
  s.enabled .foreignCode = false ∧
  (∀ n, s.enabled (.extension n) = false) ∧
  (s.enabled .includeImport = true → s.includesPreprocessed = true)

/-- The strictest sandbox: every listed operation except pre-processed include/import is
disabled. -/
def Sandbox.strict (steps mem : Nat) : Sandbox where
  enabled := fun op => op == .includeImport
  urlPrivilege := .untrusted
  includesPreprocessed := true
  stepLimit := steps
  memoryLimit := mem

theorem Sandbox.strict_safe (steps mem : Nat) : (Sandbox.strict steps mem).Safe := by
  refine ⟨fun _ _ => Or.inr rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- An XSLT processor instrumented for the sandbox (parameters): the operations a
transformation would perform on a source, and the steps and memory it would need. -/
structure XsltCost where
  ops : Doc → Doc → List XsltOp
  steps : Doc → Doc → Nat
  memory : Doc → Doc → Nat

/-- The sandboxed processor: refuses a run that uses a disabled operation or exceeds the
limits (abort). -/
def sandboxed (s : Sandbox) (c : XsltCost) (xslt : Doc → Doc → Option Doc) :
    Doc → Doc → Option Doc :=
  fun tx src =>
    if (c.ops tx src).all s.enabled && decide (c.steps tx src ≤ s.stepLimit) &&
        decide (c.memory tx src ≤ s.memoryLimit) then xslt tx src else none

/-- The Web with the sandboxed processor (and no other mechanisms: "Non-XSLT transforms" are
not executed). -/
def Web.secure (W : Web) (s : Sandbox) (c : XsltCost) : Web :=
  { W with xslt := sandboxed s c W.xslt, other := fun _ _ => none }

theorem Web.secure_extends (W : Web) (s : Sandbox) (c : XsltCost) : (W.secure s c).Extends W := by
  refine ⟨rfl, rfl, ?_, ?_, fun ir => ⟨[], by simp [Web.secure]⟩⟩
  · intro a b d h
    simp only [Web.secure, sandboxed] at h
    split at h
    · exact h
    · cases h
  · intro _ _ _ h; cases h

/-- Security restrictions only remove GRDDL results: everything an agent computes under a
sandbox is a GRDDL result of the unrestricted Web. (This is the reading of the test
document's `loopx` note: an implementation may "only pass the first test due to security
restrictions".) -/
theorem secure_results_sound (W : Web) (s : Sandbox) (c : XsltCost) (ir : IRI) (G : Graph)
    (h : IsResult (W.secure s c) ir G) : IsResult W ir G :=
  IsResult.mono (Web.secure_extends W s c) h

/-- A run that is refused by the sandbox produces nothing ("abort processing"). -/
theorem sandboxed_refuses (s : Sandbox) (c : XsltCost) (xslt : Doc → Doc → Option Doc)
    (tx src : Doc) (op : XsltOp) (hop : op ∈ c.ops tx src) (hd : s.enabled op = false) :
    sandboxed s c xslt tx src = none := by
  have : (c.ops tx src).all s.enabled = false := by
    rw [List.all_eq_false]; exact ⟨op, hop, by simp [hd]⟩
  simp [sandboxed, this]

/-- Steps beyond the limit abort the run. -/
theorem sandboxed_timeout (s : Sandbox) (c : XsltCost) (xslt : Doc → Doc → Option Doc)
    (tx src : Doc) (h : s.stepLimit < c.steps tx src) : sandboxed s c xslt tx src = none := by
  have : decide (c.steps tx src ≤ s.stepLimit) = false := by simp; omega
  simp [sandboxed, this]

end Owl2Verify.SemWeb.Full.Grddl
