import Owl2Verify.SemWeb.Full.OrgDcat.Org

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.OrgExamples
  The worked examples of "The Organization Ontology" (sections 1.1, 2.2, 2.4) and checks of
  the usage constraints on small graphs, validated against `orgFile` / `orgDocCorrected`.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Org

open Owl2Verify.SemWeb.Full.OrgDcat

/-! ## Examples of the document -/

/-- §1.1 Example (UK Cabinet Office), as intended (the document's Turtle has a stray full stop
    after the post label; see Observations). `rdf:type central-government:Department` is kept. -/
def ex11 : Graph :=
  [ty "co" "org:Organization", ty "co" "cg:Department",
   ⟨.iri "co", "skos:prefLabel", ls "Cabinet Office" ""⟩, tr "co" "org:hasUnit" "coComm",
   ty "coComm" "org:OrganizationalUnit",
   ⟨.iri "coComm", "skos:prefLabel", ls "Cabinet Office Communications" ""⟩,
   tr "coComm" "org:unitOf" "co", tr "coComm" "org:hasPost" "post246",
   ⟨.iri "post246", "skos:prefLabel", ls "Deputy Director" ""⟩,
   tr "post246" "org:postIn" "coComm", tr "post246" "org:heldBy" "person161"]

/-- Under ORG the example entails the missing types (post, agent) and the hierarchy facts. -/
theorem ex11_entailed :
    (orgClosure ex11).contains (ty "post246" "org:Post") = true
    ∧ (orgClosure ex11).contains (ty "person161" "foaf:Agent") = true
    ∧ (orgClosure ex11).contains (tr "co" "org:hasSubOrganization" "coComm") = true
    ∧ (orgClosure ex11).contains (tr "coComm" "org:subOrganizationOf" "co") = true
    ∧ (orgClosure ex11).contains (tr "coComm" "org:transitiveSubOrganizationOf" "co") = true
    ∧ (orgClosure ex11).contains (tr "person161" "org:holds" "post246") = true := by
  decide +kernel

/-- In the file, `hasUnit` has domain `FormalOrganization`: the example's Department is
    inferred to be a `FormalOrganization`, which the document (domain `Organization`) does not
    say (Observation).  With the corrected document the type is not inferred. -/
theorem ex11_formal_inferred_by_file :
    (closureS orgFile ex11).contains (ty "co" "org:FormalOrganization") = true
    ∧ (closureS orgDocCorrected ex11).contains (ty "co" "org:FormalOrganization") = false := by
  decide +kernel

/-- Constraint reading: the example never types `post246` as `org:Post`; the check reports the
    domain violations of `postIn`, `heldBy` (and, for the file, `hasUnit`). -/
theorem ex11_constraint_reading :
    (checkAll basicDatatypes orgFile ex11).any (fun v => v.kind == "domain" && v.subject == .iri "post246") = true
    ∧ (checkAll basicDatatypes orgDocCorrected ex11).any
        (fun v => v.kind == "domain" && v.subject == .iri "co") = false := by
  decide +kernel

/-- Same graph with the post typed: the generic checks report nothing against the document's
    axioms. -/
def ex11Typed : Graph := ex11 ++ [ty "post246" "org:Post", ty "person161" "foaf:Person",
  ty "person161" "foaf:Agent"]

theorem ex11Typed_clean_doc : checkAll basicDatatypes orgDocCorrected ex11Typed = [] := by
  decide +kernel

/-- §2.2 "Direct membership relation": `<ceo> org:headOf <id>`. -/
def exHeadOf : Graph := [tr "ceo" "org:headOf" "orgId"]

theorem exHeadOf_entails :
    (orgClosure exHeadOf).contains (tr "ceo" "org:memberOf" "orgId") = true
    ∧ (orgClosure exHeadOf).contains (tr "orgId" "org:hasMember" "ceo") = true := by
  decide +kernel

/-- §2.2 "Membership n-ary relationship" example (Jo as CTO), with the `org:roleProperty`
    extension (`eg:ctoOf rdfs:subPropertyOf org:memberOf`). -/
def exMembership : Graph :=
  [ty "orgId" "org:FormalOrganization", ty "ctoRole" "org:Role",
   ⟨.bnode "m", rdfType, .iri "org:Membership"⟩, ⟨.bnode "m", "org:member", .iri "jo"⟩,
   ⟨.bnode "m", "org:organization", .iri "orgId"⟩, ⟨.bnode "m", "org:role", .iri "ctoRole"⟩,
   ⟨.bnode "m", "org:memberDuring", .bnode "i"⟩, ⟨.bnode "i", rdfType, .iri "time:Interval"⟩,
   tr "ctoRole" "org:roleProperty" "ctoOf", tr "ctoOf" "rdfs:subPropertyOf" "org:memberOf",
   ty "ctoOf" "owl:ObjectProperty", ty "ctoOf" "rdf:Property"]

/-- The first closure rule yields `jo org:memberOf orgId`; the second yields `jo eg:ctoOf orgId`. -/
theorem exMembership_rules :
    (ruleMembershipMemberOf exMembership).contains (tr "jo" "org:memberOf" "orgId") = true
    ∧ (ruleRoleProperty exMembership).contains (tr "jo" "ctoOf" "orgId") = true := by
  decide +kernel

/-- ... and `ctoOf ⊑ memberOf` agrees with the first rule. -/
theorem exMembership_closure :
    (orgClosure exMembership).contains (tr "orgId" "org:hasMember" "jo") = true
    ∧ (orgClosure exMembership).contains (ty "jo" "foaf:Agent") = true := by
  decide +kernel

/-- No constraint is violated by the Membership example. -/
theorem exMembership_clean :
    checkAll basicDatatypes orgFile
      (exMembership ++ [ty "jo" "foaf:Person", ty "jo" "foaf:Agent", ty "i" "time:Interval"]) = [] := by
  decide +kernel

/-- Functionality of `org:member` (§5.3.4): a membership with two members is reported. -/
theorem membership_two_members_violates :
    (checkFunctional orgFile (exMembership ++ [⟨.bnode "m", "org:member", .iri "jane"⟩])).isEmpty
      = false := by
  decide +kernel

/-- §2.2 "Posts": the third and fourth rules on `agent holds post; post postIn org; post role r`. -/
def exPost : Graph :=
  [tr "ann" "org:holds" "p1", tr "p1" "org:postIn" "orgId", tr "p1" "org:role" "ctoRole"]

theorem exPost_rules :
    (ruleHoldsPostIn exPost).contains (tr "ann" "org:memberOf" "orgId") = true
    ∧ (ruleHoldsPostMembership exPost).length = 4
    ∧ (ruleHoldsPostMembership exPost).contains
        ⟨.bnode "post-m0", "org:member", .iri "ann"⟩ = true
    ∧ (ruleHoldsPostMembership exPost).contains
        ⟨.bnode "post-m0", "org:organization", .iri "orgId"⟩ = true := by
  decide +kernel

/-- With the erratum applied (`holds` is not a sub-property of `memberOf`), `memberOf` still
    follows from `holds` + `postIn` only through the §2.2 rule, not from the axioms. -/
theorem holds_memberOf_only_by_rule :
    (closureS orgFile exPost).contains (tr "ann" "org:memberOf" "orgId") = false
    ∧ (orgClosure exPost).contains (tr "ann" "org:memberOf" "orgId") = true := by
  decide +kernel

/-- §2.4 example (merger / rebranding): the change event of the document. -/
def ex24 : Graph :=
  [ty "DfE" "org:Organization", ty "DCSF" "org:Organization", ty "regorgMay2010" "org:ChangeEvent",
   ⟨.iri "regorgMay2010", "rdfs:comment", ls "Post-election re-organization and rebranding" "en"⟩,
   tr "regorgMay2010" "org:originalOrganization" "DfE",
   tr "regorgMay2010" "org:resultingOrganization" "DCSF"]

/-- §2.4 / erratum 4: the chain axiom derives `DCSF prov:wasDerivedFrom DfE`.  The text of the
    published document ("we can deduce <DfE> prov:wasDerivedFrom <DCSF>") has the direction
    reversed, as erratum 4 states. -/
theorem ex24_chain :
    (closureS orgFile ex24).contains (tr "DCSF" "prov:wasDerivedFrom" "DfE") = true
    ∧ (closureS orgFile ex24).contains (tr "DfE" "prov:wasDerivedFrom" "DCSF") = false
    ∧ (closureS orgFile ex24).contains (tr "regorgMay2010" "prov:used" "DfE") = true
    ∧ (closureS orgFile ex24).contains (tr "DCSF" "org:resultedFrom" "regorgMay2010") = true
    ∧ (closureS orgFile ex24).contains (tr "DfE" "org:changedBy" "regorgMay2010") = true
    ∧ (closureS orgFile ex24).contains (tr "DCSF" "prov:wasGeneratedBy" "regorgMay2010") = true
    ∧ (closureS orgFile ex24).contains (ty "regorgMay2010" "prov:Activity") = true := by
  decide +kernel

/-- The SPARQL CONSTRUCT of §2.4 (`?orgR org:resultedFrom / org:originalOrganization ?orgO`) on the
    data after inverse closure agrees with the chain rule. -/
def constructDerived (g : Graph) : Graph :=
  (g.filter (·.p == "org:resultedFrom")).flatMap fun t =>
    (g.objs t.o "org:originalOrganization").map fun o => ⟨t.s, "prov:wasDerivedFrom", o⟩

theorem ex24_construct_agrees :
    constructDerived (closureS orgFile ex24) = [tr "DCSF" "prov:wasDerivedFrom" "DfE"] := by
  decide +kernel

/-- §5.5 OrganizationalCollaboration: all members must be organizations (constraint reading of
    the equivalent-class definition). -/
theorem collaboration_members :
    (checkClassRestrictions basicDatatypes orgFile
      [ty "proj" "org:OrganizationalCollaboration", tr "proj" "org:hasMember" "a", ty "a" "org:Organization"]).isEmpty = true
    ∧ (checkClassRestrictions basicDatatypes orgFile
      [ty "proj" "org:OrganizationalCollaboration", tr "proj" "org:hasMember" "bob", ty "bob" "foaf:Person"]).isEmpty = false := by
  decide +kernel

/-- §5.2.1 key `org:identifier`: two different organizations with the same identifier. -/
theorem identifier_key :
    (checkKeys orgFile
      [ty "o1" "org:Organization", ty "o2" "org:Organization",
       ⟨.iri "o1", "org:identifier", lt "0123" "xsd:string"⟩,
       ⟨.iri "o2", "org:identifier", lt "0123" "xsd:string"⟩]).isEmpty = false := by
  decide +kernel

/-- Disjointness of the backbone: a term cannot be both Organization and Site. -/
theorem backbone_disjoint :
    (checkDisjoint orgFile [ty "x" "org:Organization", ty "x" "org:Site"]).isEmpty = false := by
  decide +kernel

/-- Datatype range: `org:location` takes an `xsd:string`. -/
theorem location_range :
    (checkDomainRange basicDatatypes orgFile
      [ty "p" "foaf:Person", ⟨.iri "p", "org:location", lt "Mail Stop 4" "xsd:string"⟩]).isEmpty = true
    ∧ (checkDomainRange basicDatatypes orgFile
      [ty "p" "foaf:Person", ⟨.iri "p", "org:location", lt "4" "xsd:integer"⟩]).isEmpty = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OrgDcat.Org
