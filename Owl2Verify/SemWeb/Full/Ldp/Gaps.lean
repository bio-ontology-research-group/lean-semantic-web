import Owl2Verify.SemWeb.Full.Ldp.Client
/-!
  Owl2Verify.SemWeb.Full.Ldp.Gaps

  Client assumptions of Section 4.3.1 (4.3.1.7, 4.3.1.8, 4.3.1.9, 4.3.1.13) as predicates on
  what a client treats as possible, the Section 3 conforming client built from them, and the
  vocabulary SHOULDs 4.3.1.5, 4.3.1.6 and 5.4.1.2.

  A client's assumption about an LDP-RS is the set `possible` of graphs it treats as possible
  states of an LDP-RS ("in the absence of special knowledge of the application or domain").
  "MUST assume that X can happen" is the closure of `possible` under X.
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-- What a client assumes about the state of an LDP-RS: the graphs it treats as possible, and
how it processes a response (4.3.1.13). -/
structure ClientAssumptions where
  possible : Graph → Prop
  processes : Req → Resp → Bool

/-- 4.3.1.7: "LDP clients MUST assume that any LDP-RS can have multiple rdf:type triples with
different objects": a possible state with an `rdf:type` triple stays possible when a second
`rdf:type` triple with a different object is added. -/
def AssumesMultipleTypes (c : ClientAssumptions) : Prop :=
  ∀ g t o', c.possible g → t ∈ g → t.p = V.rdfType → o' ≠ t.o →
    c.possible (⟨t.s, V.rdfType, o'⟩ :: g)

/-- 4.3.1.8: "LDP clients MUST assume that the rdf:type values of a given LDP-RS can change
over time": replacing an `rdf:type` triple by one with another object, in a possible state,
gives a possible state. -/
def AssumesTypesChange (c : ClientAssumptions) : Prop :=
  ∀ g t o', c.possible g → t ∈ g → t.p = V.rdfType →
    c.possible (⟨t.s, V.rdfType, o'⟩ :: g.erase t)

/-- 4.3.1.9: "LDP clients SHOULD always assume that the set of predicates ... is open": adding
a triple with a predicate that the state does not yet use gives a possible state, so no
pre-defined set of predicates limits the possible states. -/
def AssumesOpenPredicates (c : ClientAssumptions) : Prop :=
  ∀ g t, c.possible g → (∀ u ∈ g, u.p ≠ t.p) → c.possible (t :: g)

/-- 4.3.1.13: "LDP clients MUST be capable of processing responses formed by a LDP server that
ignores hints, including LDP-defined hints": for every conforming server and state, the
response to the request with its `Prefer` header removed (which is what a server that ignores
the hints sends) is processed. -/
def ProcessesIgnoredHints (P : Policy) (c : ClientAssumptions) : Prop :=
  ∀ (step : ServerProgram), ConformingServer P step → ∀ σ rq,
    c.processes rq (step σ { rq with prefer := none }).1 = true

/-- Section 3: "A conforming LDP client is a conforming HTTP client [RFC7230] that follows the
rules defined by LDP in section 4 ... and section 5 ... that are relevant to clients": the
HTTP client conformance `httpConforming` (RFC 7230) is an argument; the LDP rules are
4.3.1.7, 4.3.1.8, 4.3.1.9, 4.3.1.13 on the assumptions and 4.3.1.11 (and the SHOULDs 4.2.4.5,
5.2.3.1) on the exchange log. -/
def ConformingClient (P : Policy) (httpConforming : Client → Prop) (a : ClientAssumptions)
    (changed : Graph) (cl : Client) (log : Log) : Prop :=
  httpConforming cl ∧ AssumesMultipleTypes a ∧ AssumesTypesChange a ∧ AssumesOpenPredicates a ∧
    ProcessesIgnoredHints P a ∧ ConformingClientLog P changed log ∧
    clientUsesIfMatch log = true ∧ clientPostsToKnownLdpc log = true

/-- The assumptions that treat every graph as possible satisfy 4.3.1.7 to 4.3.1.9. -/
def anyGraph : ClientAssumptions := ⟨fun _ => True, fun _ _ => true⟩

theorem anyGraph_multiple : AssumesMultipleTypes anyGraph := fun _ _ _ _ _ _ _ => trivial
theorem anyGraph_change : AssumesTypesChange anyGraph := fun _ _ _ _ _ _ => trivial
theorem anyGraph_open : AssumesOpenPredicates anyGraph := fun _ _ _ _ => trivial
theorem anyGraph_processes (P : Policy) : ProcessesIgnoredHints P anyGraph :=
  fun _ _ _ _ => rfl

/-- A client that treats only graphs of at most one triple as possible violates 4.3.1.9
(adding a triple with a new predicate to a one-triple state leaves the set). -/
theorem small_violates_open : ¬ AssumesOpenPredicates
    ⟨fun g => g.length ≤ 1, fun _ _ => true⟩ := by
  intro h
  have := h [⟨.iri "a", "p", .iri "b"⟩] ⟨.iri "a", "q", .iri "b"⟩ (by simp) (by simp)
  simp at this

/-! ## Vocabulary SHOULDs -/

/-- 4.3.1.5: "LDP-RSs SHOULD reuse existing vocabularies instead of creating their own
duplicate vocabulary terms": no predicate of the representation is a duplicate; what makes a
term a duplicate of an existing one is the argument `duplicate` (the text gives no criterion). -/
def ReusesVocabularies (duplicate : String → Bool) (g : Graph) : Prop :=
  ∀ t ∈ g, duplicate t.p = false

/-- 4.3.1.6: "LDP-RSs predicates SHOULD use standard vocabularies such as Dublin Core [DC-TERMS],
RDF [rdf11-concepts] and RDF Schema [rdf-schema], whenever possible": each predicate for which a
standard term is possible (argument `possible`) is a term of a standard vocabulary (argument
`standard`, containing at least the three named). -/
def UsesStandardVocabularies (standard possible : String → Bool) (g : Graph) : Prop :=
  ∀ t ∈ g, possible t.p = true → standard t.p = true

/-- 5.4.1.2: "LDP Direct Containers SHOULD use the ldp:member predicate as a LDPC's membership
predicate if there is no obvious predicate from an application vocabulary to use": `obvious` is
the application predicate, if there is one. -/
def DcUsesMember (obvious : Option String) (cf : Config) : Prop :=
  obvious = none → cf.rel = V.member ∧ cf.memberOf = false

theorem dcUsesMember_default : DcUsesMember none ⟨"http://example.org/r", V.member, false, V.MemberSubject⟩ := by
  intro _; exact ⟨rfl, rfl⟩

theorem dcUsesMember_obvious (p : String) (cf : Config) : DcUsesMember (some p) cf := by
  intro h; cases h

theorem dcUsesMember_other :
    ¬ DcUsesMember none ⟨"http://example.org/r", "http://example.org/p", false, V.MemberSubject⟩ := by
  intro h
  have := (h rfl).1
  simp [V.member, ldp, ns] at this

end Owl2Verify.SemWeb.Full.Ldp
