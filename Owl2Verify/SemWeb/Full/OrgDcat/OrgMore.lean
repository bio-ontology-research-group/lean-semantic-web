import Owl2Verify.SemWeb.Full.OrgDcat.OrgExamples
import Owl2Verify.SemWeb.Full.OrgDcat.OrgExData
import Owl2Verify.SemWeb.Full.OrgDcat.Conformance

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.OrgMore
  Completion pass (December 2026) for "The Organization Ontology": the Turtle examples of the
  document re-checked from the generated literal transcriptions (`OrgExData`), the declarative
  reading of the SPARQL rules of section 2.2, the formal content of the prose of sections 2.1-2.5,
  and an ORG profile with the conformance consequences.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Org

open Owl2Verify.SemWeb.Full.OrgDcat

/-! ## Literal transcriptions of the examples -/

theorem orgEx_sizes :
    orgEx11.length = 11 ∧ orgEx22Head.length = 1 ∧ orgEx22Membership.length = 12
    ∧ orgEx22RoleProperty.length = 7 ∧ orgEx24.length = 8 := by decide +kernel

/-- Section 1.1 as printed (modulo the stray full stop, Observation 3): the facts the text states
    are present, and the closure under ORG gives the hierarchy facts the text describes. -/
theorem orgEx11_entailed :
    (orgClosure orgEx11).contains (ty "http://reference.data.gov.uk/id/department/co/post/246" "org:Post") = true
    ∧ (orgClosure orgEx11).contains
        (tr "http://reference.data.gov.uk/id/department/co" "org:hasSubOrganization"
          "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications") = true
    ∧ (orgClosure orgEx11).contains
        (tr "#person161" "org:holds" "http://reference.data.gov.uk/id/department/co/post/246") = true := by
  decide +kernel

/-- The relative IRI `#person161` in the example is used as written (no base IRI is given;
    parameter: IRI resolution): the example is clean against the document once its post and holder
    are typed, as in `ex11Typed`. -/
theorem orgEx11_clean_when_typed :
    checkAll basicDatatypes orgDocCorrected
      (orgEx11 ++ [ty "http://reference.data.gov.uk/id/department/co/post/246" "org:Post",
                   ty "#person161" "foaf:Person", ty "#person161" "foaf:Agent"]) = [] := by
  decide +kernel

/-- Section 2.2, "Direct membership relation". -/
theorem orgEx22Head_entails :
    (orgClosure orgEx22Head).contains (tr "http://example.com/people#ceo" "org:memberOf" "http://example.com/org#id") = true
    ∧ (orgClosure orgEx22Head).contains (tr "http://example.com/org#id" "org:hasMember" "http://example.com/people#ceo") = true := by
  decide +kernel

/-- Section 2.2, "Membership n-ary relationship": the first rule gives the direct `org:memberOf`. -/
theorem orgEx22Membership_rule :
    (ruleMembershipMemberOf orgEx22Membership).contains
      (tr "http://example.com/people#jo" "org:memberOf" "http://example.com/org#id") = true := by
  decide +kernel

/-- The graph is consistent with the document's axioms after typing the person. -/
theorem orgEx22Membership_clean :
    checkAll basicDatatypes orgDocCorrected
      (orgEx22Membership ++ [ty "http://example.com/people#jo" "foaf:Agent"]) = [] := by
  decide +kernel

/-- Section 2.2, `org:roleProperty` extension: the second rule yields `jo eg:ctoOf <org>` for the
    membership of the previous example combined with the role-property statements. -/
theorem orgEx22RoleProperty_rule :
    (ruleRoleProperty (orgEx22Membership ++ orgEx22RoleProperty)).contains
      (tr "http://example.com/people#jo" "eg:ctoOf" "http://example.com/org#id") = true
    ∧ (orgClosure (orgEx22Membership ++ orgEx22RoleProperty)).contains
      (tr "http://example.com/people#jo" "org:memberOf" "http://example.com/org#id") = true := by
  decide +kernel

/-- Section 2.4: the change event gives the derivation by the chain axiom of section 2.4. -/
theorem orgEx24_chain :
    (closureS (orgFile ++ [orgChainAxiom]) orgEx24).contains
      (tr "http://example.com/regorgMay2010" "org:originalOrganization" "http://example.com/DfE") = true
    ∧ (closureS [orgChainAxiom] (orgEx24 ++
        [tr "http://example.com/DCSF" "org:resultedFrom" "http://example.com/regorgMay2010"])).contains
        (tr "http://example.com/DCSF" "prov:wasDerivedFrom" "http://example.com/DfE") = true := by
  decide +kernel

/-! ## Declarative reading of the SPARQL rules of section 2.2 -/

/-- First rule: the constructed triples are exactly the instances of the template over the
    solutions of the pattern. -/
theorem ruleMembershipMemberOf_spec (g : Graph) (t : Triple) :
    t ∈ ruleMembershipMemberOf g ↔
      ∃ m, (⟨m, rdfType, .iri "org:Membership"⟩ : Triple) ∈ g ∧
        (⟨m, "org:member", t.s⟩ : Triple) ∈ g ∧ t.p = "org:memberOf" ∧
        (⟨m, "org:organization", t.o⟩ : Triple) ∈ g := by
  unfold ruleMembershipMemberOf
  simp only [List.mem_flatMap, List.mem_map, Graph.mem_subjs, Graph.mem_objs]
  constructor
  · rintro ⟨m, hm, a, ha, o, ho, rfl⟩
    exact ⟨m, hm, ha, rfl, ho⟩
  · rintro ⟨m, hm, ha, hp, ho⟩
    refine ⟨m, hm, t.s, ha, t.o, ho, ?_⟩
    cases t; simp_all

/-- Third rule: `?agent org:holds ?post. ?post org:postIn ?org` gives `?agent org:memberOf ?org`. -/
theorem ruleHoldsPostIn_spec (g : Graph) (t : Triple) :
    t ∈ ruleHoldsPostIn g ↔
      ∃ post, (⟨t.s, "org:holds", post⟩ : Triple) ∈ g ∧ t.p = "org:memberOf" ∧
        (⟨post, "org:postIn", t.o⟩ : Triple) ∈ g := by
  unfold ruleHoldsPostIn
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Graph.mem_objs]
  constructor
  · rintro ⟨u, ⟨hu, hp⟩, o, ho, rfl⟩
    refine ⟨u.o, ?_, rfl, ho⟩
    have : u.p = "org:holds" := by simpa using hp
    cases u; simp_all
  · rintro ⟨post, h1, hp, h2⟩
    refine ⟨⟨t.s, "org:holds", post⟩, ⟨h1, by simp⟩, t.o, h2, ?_⟩
    cases t; simp_all

/-- Fourth rule: the solutions of the WHERE clause are the triples `agent holds post`,
    `post postIn org`, `post role role`. -/
theorem postSolutions_spec (g : Graph) (a o r : Term) :
    (a, o, r) ∈ postSolutions g ↔
      ∃ post, (⟨a, "org:holds", post⟩ : Triple) ∈ g ∧ (⟨post, "org:postIn", o⟩ : Triple) ∈ g
        ∧ (⟨post, "org:role", r⟩ : Triple) ∈ g := by
  unfold postSolutions
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Graph.mem_objs]
  constructor
  · rintro ⟨u, ⟨hu, hp⟩, o', ho, r', hr, he⟩
    have hp' : u.p = "org:holds" := by simpa using hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨u.o, ?_, ho, hr⟩
    cases u; simp_all
  · rintro ⟨post, h1, h2, h3⟩
    exact ⟨⟨a, "org:holds", post⟩, ⟨h1, by simp⟩, o, h2, r, h3, rfl⟩

/-- Fourth rule, number of constructed memberships: one per solution row, four triples each, with
    fresh nodes (the template's blank node is fresh per row: modelling note of the definition). -/
theorem ruleHoldsPostMembership_length (g : Graph) :
    (ruleHoldsPostMembership g).length = 4 * (postSolutions g).length := by
  unfold ruleHoldsPostMembership
  have key : ∀ (n : Nat) (l : List (Term × Term × Term)),
      ((indexed n l).flatMap fun ir =>
        [(⟨Term.bnode s!"post-m{ir.1}", rdfType, .iri "org:Membership"⟩ : Triple),
         ⟨Term.bnode s!"post-m{ir.1}", "org:member", ir.2.1⟩,
         ⟨Term.bnode s!"post-m{ir.1}", "org:organization", ir.2.2.1⟩,
         ⟨Term.bnode s!"post-m{ir.1}", "org:role", ir.2.2.2⟩]).length = 4 * l.length := by
    intro n l
    induction l generalizing n with
    | nil => simp [indexed]
    | cons x xs ih =>
      simp only [indexed, List.flatMap_cons, List.length_append, ih (n + 1), List.length_cons, List.length_nil]
      omega
  exact key 0 _

/-! ## Formal content of sections 2.1-2.5 (prose with formal consequences) -/

/-- 2.1: "a FormalOrganization may contain other FormalOrganizations" (the containment hierarchy
    is open): a graph with a formal organization having a formal organization as unit is
    consistent with the file, and the unit's type and the transitive link follow. -/
def exContainment : Graph :=
  [ty "grp" "org:FormalOrganization", ty "sub" "org:FormalOrganization",
   tr "grp" "org:hasSubOrganization" "sub", ty "leaf" "org:FormalOrganization",
   tr "sub" "org:hasSubOrganization" "leaf"]

theorem exContainment_clean : checkAll basicDatatypes orgFile exContainment = [] := by
  decide +kernel

theorem exContainment_transitive :
    (closureS orgFile exContainment).contains (tr "leaf" "org:transitiveSubOrganizationOf" "grp") = true := by
  decide +kernel

/-- 2.1: "hasUnit and unitOf are sub-properties of hasSubOrganization / subOrganizationOf": a
    unit is a sub-organisation, and the domain/range of the file give `FormalOrganization`. -/
theorem hasUnit_is_hasSubOrganization :
    (closureS orgFile [tr "o" "org:hasUnit" "u"]).contains (tr "o" "org:hasSubOrganization" "u") = true
    ∧ (closureS orgFile [tr "u" "org:unitOf" "o"]).contains (tr "u" "org:subOrganizationOf" "o") = true := by
  decide +kernel

/-- 2.3: "hasRegisteredSite and hasPrimarySite are specialisations of hasSite": a registered site
    is a primary site and a site; `siteOf` is the inverse. -/
theorem site_hierarchy :
    (closureS orgFile [tr "o" "org:hasRegisteredSite" "s"]).contains (tr "o" "org:hasPrimarySite" "s") = true
    ∧ (closureS orgFile [tr "o" "org:hasRegisteredSite" "s"]).contains (tr "o" "org:hasSite" "s") = true
    ∧ (closureS orgFile [tr "o" "org:hasSite" "s"]).contains (tr "s" "org:siteOf" "o") = true := by
  decide +kernel

/-- 2.2: "a Post may exist without being held" -- a post with no `org:heldBy` is consistent with
    the file (no minimum cardinality). -/
theorem post_without_holder :
    checkAll basicDatatypes orgFile [ty "p" "org:Post", tr "p" "org:postIn" "o", ty "o" "org:Organization"] = [] := by
  decide +kernel

/-! ## ORG profile -/

/-- A profile of ORG in the sense of section 3: it requires `skos:prefLabel` on organizations (a
    "minimum set of required terms") and at least one `org:memberOf`-style link is not required. -/
def orgProfileX : ProfileX where
  extraAxioms := []
  requiredTerms := ["skos:prefLabel"]
  allowedValues := fun _ => none
  cardReqs := [⟨"org:Organization", "skos:prefLabel", 1, none⟩]
  access := fun _ => True

theorem orgProfileX_conforms_org (g : Graph) : orgProfileX.Conforms orgFile g → OrgConformant g :=
  ProfileX.conforms_base orgProfileX orgFile g

/-- Section 3: "a conforming interchange may include terms from other vocabularies": adding triples
    with predicates outside ORG keeps conformance. -/
theorem org_extra_terms_allowed (g e : Graph) (h : FreshFor orgFile e = true) :
    OrgConformant g → OrgConformant (g ++ e) :=
  consistent_extend orgFile g e (freshFor_sound orgFile e h)

end Owl2Verify.SemWeb.Full.OrgDcat.Org
