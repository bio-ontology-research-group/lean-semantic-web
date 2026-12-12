import Owl2Verify.SemWeb.Full.Ldp.Proofs6
/-!
  Owl2Verify.SemWeb.Full.Ldp.Misc

  Section 2 terms as definitions with their cheap structural facts, the table of 5.1
  (effects of completed requests), and the bundle `ServerClauses`: all transition clauses at
  once, with the theorem that `serve` satisfies them (Section 3: "A conforming LDP server ...
  follows the rules defined by LDP in section 4 ... when it is serving LDPRs, and also section
  5 ... when it is serving LDPCs").
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ## Section 2: terms -/

/-- Section 2, "Containment triples": "A set of triples, maintained by the LDPC, that lists
documents created by the LDPC but not yet deleted. These triples always have the form: ( LDPC
URI, ldp:contains , document-URI )." -/
def containmentTriples (c : Res) : Graph := c.graph.filter (containmentShape c.uri)

/-- Section 2, "Membership triples": the triples the LDPC maintains, of one of the two
patterns (`Config.triple`). -/
def membershipTriples (c : Res) : Graph := c.members

/-- Section 2, "Minimal-container triples": "The portion of an LDPC's triples that would be
present when the container is empty ... all the LDPC's triples minus its containment triples,
and minus its membership triples". -/
def minimalContainerTriples (c : Res) : Graph :=
  c.graph.filter (fun t => !containmentShape c.uri t)

/-- Section 2, "LDP-server-managed triples": containment and membership triples. -/
def serverManagedTriples (σ : Server) (r : Res) : Graph := managedNow σ r

/-- The stored triples of an LDPC split into containment and minimal-container triples
(nothing is lost, nothing is in both). -/
theorem stored_split (c : Res) (t : Triple) :
    t ∈ c.graph ↔ t ∈ containmentTriples c ∨ t ∈ minimalContainerTriples c := by
  unfold containmentTriples minimalContainerTriples
  simp only [List.mem_filter]
  by_cases h : containmentShape c.uri t = true <;> simp [h]

theorem containment_minimal_disjoint (c : Res) (t : Triple) :
    t ∈ containmentTriples c → t ∉ minimalContainerTriples c := by
  unfold containmentTriples minimalContainerTriples
  simp only [List.mem_filter]
  intro h1 h2
  simp [h1.2] at h2

/-- Section 2, "Membership triples": the two patterns. -/
theorem membership_patterns (cf : Config) (m : String) :
    (cf.memberOf = false → cf.triple m = tri cf.mr cf.rel m) ∧
    (cf.memberOf = true → cf.triple m = tri m cf.rel cf.mr) := by
  unfold Config.triple
  cases cf.memberOf <;> simp

/-! ## The table of 5.1 -/

/-- "LDPR created in LDP-BC: New triple: (LDPC, ldp:contains, LDPR)", no membership triple. -/
theorem table_basic_create (c : Res) (p : Plan) (h : c.cfg = none) :
    p.memberTriple c.cfg = none := by
  simp [Plan.memberTriple, h]

/-- A Direct Container's configuration has `ldp:MemberSubject`. -/
theorem direct_cfg_icr (c : String) (g : Graph) (cf : Config)
    (h : readConfig .direct c g = some cf) : cf.icr = V.MemberSubject :=
  ((readConfig_sound .direct c g cf h).2.2.2.2.2.1 rfl).1

/-- "LDPR created in LDP-DC: New triple links LDP-RS to created LDPR": the membership triple
is `cf.triple u` for the created URI `u`. -/
theorem table_direct_create (c : Res) (p : Plan) (cf : Config) (h : c.cfg = some cf)
    (hm : c.model = .direct) : p.memberTriple c.cfg = some (cf.triple p.uri) := by
  have hicr : cf.icr = V.MemberSubject := direct_cfg_icr c.uri c.graph cf (by rw [← hm]; exact h)
  simp [Plan.memberTriple, h, memberDerived_subject cf p.uri p.graph hicr]

/-- "LDPR created in LDP-IC: New triple links LDP-RS to content indicated URI": the membership
triple is `cf.triple m` for the member-derived URI `m` of the entity. -/
theorem table_indirect_create (c : Res) (p : Plan) (cf : Config) (m : String) (h : c.cfg = some cf)
    (hm : memberDerived cf p.uri p.graph = some m) :
    p.memberTriple c.cfg = some (cf.triple m) := by
  simp [Plan.memberTriple, h, hm]

/-- "LDPC is deleted: ... contained LDPRs may be removed": the resources the LDPC created are
removed with it. -/
theorem table_delete_ldpc (σ : Server) (r x : Res) (hr : r ∈ σ.res) (hxm : x ∈ σ.res)
    (hx : x.parent = some r.uri) :
    x.uri ∈ goneSet σ r := by
  unfold goneSet
  apply List.mem_append.2; left
  have hlen : σ.res.length = (σ.res.length - 1) + 1 := by
    have : 0 < σ.res.length := List.length_pos_of_mem hr
    omega
  rw [hlen]
  simp only [descendants]
  apply descendants_mono
  apply List.mem_append.2
  by_cases hin : x.uri ∈ [r.uri]
  · exact Or.inl hin
  · exact Or.inr (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hxm, by simp [hx, hin]⟩, rfl⟩)

/-! ## The clauses that are statements about the type hierarchy and the configuration -/

theorem holds_c4_3_1_1 : c4_3_1_1 := by
  intro m _; exact typeLinks_resource m

theorem holds_c4_4_1_1 : c4_4_1_1 := typeLinks_resource _

theorem holds_c5_2_1_1 : c5_2_1_1 := by
  intro m h; cases m <;> simp_all [Model.isContainer, Model.cls, LdpClass.isA, LdpClass.isAAux,
    LdpClass.parent]

theorem holds_c5_x_1_1 : c5_x_1_1 := by
  unfold c5_x_1_1; decide

theorem holds_c5_4_1_5 (cf : Config) (u : String) (g : Graph) : c5_4_1_5 cf u g :=
  fun h => memberDerived_subject cf u g h

/-! ## Section 3: the bundle -/

/-- All clauses over a transition (the completion pass added `c4_2_1_5_put`, `c4_2_4_3_body`,
`c4_2_4_4_body`, `c4_2_4_5_require`, `c4_2_6_1` in its corrected one-transition form,
`c5_2_1_5_all`, `c5_2_3_4_fixed`, `c5_2_3_6`, `c5_5_1_2_rdfOnly`; `c4_2_1_6` and `c4_3_1_10`
now take the policy). -/
def ServerClauses (P : Policy) (σ : Server) (rq : Req) (rs : Resp) (σ' : Server) : Prop :=
  c4_2_1_3 σ rq rs ∧ c4_2_1_4 σ rq rs ∧ c4_2_1_5 σ rq rs ∧ c4_2_1_6 P σ rq rs ∧
  c4_2_2_1 σ rq rs ∧ c4_2_2_2 σ rq rs ∧
  c4_2_1_PutReplace P σ σ' rq rs ∧ c4_2_4_3 P σ σ' rq rs ∧ c4_2_4_4 P σ σ' rq rs ∧
  c4_2_4_5a P σ σ' rq rs ∧ c4_2_4_5b P σ σ' rq rs ∧
  c4_2_7_1 σ rq rs ∧ c4_2_8_1 σ rq rs ∧ c4_2_8_2 σ rq rs ∧ c4_2_8_2' σ rq rs ∧
  c4_3_1_4 σ rq rs ∧ c4_3_1_10 P σ rq rs ∧ c4_3_2_1 σ rq rs ∧ c4_3_2_2 σ rq rs ∧ c4_3_2_3 σ rq rs ∧
  c4_4_1_2 σ rq rs ∧ c5_2_1_4 σ rq rs ∧ c5_2_1_5 σ rq rs ∧
  c5_2_3_1 σ σ' rq rs ∧ c5_2_3_2 σ σ' rq rs ∧ c5_2_3_4 σ σ' rq rs ∧ c5_2_3_4' σ rq rs ∧
  c5_2_3_4'' σ σ' rq rs ∧ c5_2_3_5 P σ rq rs ∧ c5_2_3_14 P σ rq rs ∧
  c5_2_3_7 P σ σ' rq rs ∧ c5_2_3_11 σ σ' rq rs ∧ c5_2_3_12 σ σ' rq rs ∧ c5_2_3_13 σ rq rs ∧
  c5_2_4_2 σ σ' rq ∧ c5_2_5_1 σ σ' rq rs ∧ c5_2_5_2 σ σ' rq rs ∧ c5_2_8_1 σ rq rs ∧
  c5_4_2_1 σ σ' rq rs ∧ c5_4_3_1 σ σ' rq rs ∧ c5_5_2_1 σ σ' rq rs ∧ c7_1_2 σ rq rs ∧
  c4_2_1_5_put σ rq rs ∧ c4_2_4_3_body P σ rq rs ∧ c4_2_4_4_body P σ rq rs ∧
  c4_2_4_5_require P σ σ' rq rs ∧ c4_2_6_1 σ rq rs ∧ c5_2_1_5_all σ rq rs ∧
  c5_2_3_4_fixed σ σ' ∧ c5_2_3_6 P σ rq rs ∧ c5_5_1_2_rdfOnly σ rq rs

/-- Section 3: the reference server satisfies every clause on every request in every state. -/
theorem serve_conforms (P : Policy) (σ : Server) (rq : Req) :
    ServerClauses P σ rq (serve P σ rq).1 (serve P σ rq).2 :=
  ⟨serve_c4_2_1_3 P σ rq, serve_c4_2_1_4 P σ rq, serve_c4_2_1_5 P σ rq, serve_c4_2_1_6 P σ rq,
   serve_c4_2_2_1 P σ rq, serve_c4_2_2_2 P σ rq,
   serve_putReplace P σ rq, serve_c4_2_4_3 P σ rq, serve_c4_2_4_4 P σ rq,
   serve_c4_2_4_5a P σ rq, serve_c4_2_4_5b P σ rq,
   serve_c4_2_7_1 P σ rq, serve_c4_2_8_1 P σ rq, serve_c4_2_8_2 P σ rq, serve_c4_2_8_2' P σ rq,
   serve_c4_3_1_4 P σ rq, serve_c4_3_1_10 P σ rq, serve_c4_3_2_1 P σ rq, serve_c4_3_2_2 P σ rq,
   serve_c4_3_2_3 P σ rq,
   serve_c4_4_1_2 P σ rq, serve_c5_2_1_4 P σ rq, serve_c5_2_1_5 P σ rq,
   serve_c5_2_3_1 P σ rq, serve_c5_2_3_2 P σ rq, serve_c5_2_3_4 P σ rq, serve_c5_2_3_4' P σ rq,
   serve_c5_2_3_4'' P σ rq, serve_c5_2_3_5 P σ rq, serve_c5_2_3_14 P σ rq,
   serve_c5_2_3_7 P σ rq, serve_c5_2_3_11 P σ rq, serve_c5_2_3_12 P σ rq, serve_c5_2_3_13 P σ rq,
   serve_c5_2_4_2 P σ rq, serve_c5_2_5_1 P σ rq, serve_c5_2_5_2 P σ rq, serve_c5_2_8_1 P σ rq,
   serve_c5_4_2_1 P σ rq, serve_c5_4_3_1 P σ rq, serve_c5_5_2_1 P σ rq, serve_c7_1_2 P σ rq,
   serve_c4_2_1_5_put P σ rq, serve_c4_2_4_3_body P σ rq, serve_c4_2_4_4_body P σ rq,
   serve_c4_2_4_5_require P σ rq, serve_c4_2_6_1 P σ rq, serve_c5_2_1_5_all P σ rq,
   serve_c5_2_3_4_fixed P σ rq, serve_c5_2_3_6 P σ rq, serve_c5_5_1_2_rdfOnly P σ rq⟩

/-- 5.2.3.5 and 5.2.3.14 as a property of a policy: Turtle and JSON-LD are accepted on POST
(the reference policy does). -/
def Policy.AcceptsRdfOnPost (P : Policy) : Prop := turtle ∈ P.acceptPost ∧ jsonld ∈ P.acceptPost

theorem base_accepts_rdf : Policy.base.AcceptsRdfOnPost := by
  unfold Policy.AcceptsRdfOnPost; decide

end Owl2Verify.SemWeb.Full.Ldp
