import Owl2Verify.SemWeb.Full.OrgDcat.Check

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.Org
  Complete Lean translation of "The Organization Ontology" (W3C Recommendation 16 January 2014,
  https://www.w3.org/TR/vocab-org/), together with the ontology file http://www.w3.org/ns/org
  (Turtle) and the errata page https://www.w3.org/2011/gld/org-errata.

  Layout, in document order
  * Section 4   namespace table (`orgPrefixes`)
  * Section 5   `orgDoc`  : every axiom the reference tables of Section 5 state (as published);
                `orgDocErrata`: the two rows the errata remove (erratum 1);
                `orgFile` : every axiom of the Turtle file;
                comparison theorems (document vs file).
  * Section 2.2 the entailment rules written as SPARQL CONSTRUCT queries (`rule...`)
  * Section 2.4 the property chain axiom (in both lists), chain example
  * Section 3   conformance, profiles (`Conformant`, `Profile`, instantiated at ORG)
  * Section 1.1, 2.2, 2.4 examples (`ex...`), checked.
  Sections marked non-normative (1, 2.x prose, 5.1 index list) are mirrored only where they
  state formal content (rules, the chain axiom, examples).
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Org

open Owl2Verify.SemWeb.Full.OrgDcat

/-- §4 Namespaces: prefix and namespace IRI (the table of the document; `gr`, `foaf`, `prov`,
    `time`, `vcard`, `dct` are external). -/
def orgPrefixes : List (String × String) :=
  [("foaf", "http://xmlns.com/foaf/0.1/"), ("gr", "http://purl.org/goodrelations/v1#"),
   ("prov", "http://www.w3.org/ns/prov#"), ("org", "http://www.w3.org/ns/org#"),
   ("owl", "http://www.w3.org/2002/07/owl#"), ("time", "http://www.w3.org/2006/time#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"),
   ("vcard", "http://www.w3.org/2006/vcard/ns#"), ("dct", "http://purl.org/dc/terms/")]

/-! ## Abbreviations for building axioms -/

private abbrev N := ClassExpr.named
private def dom (p c : IRI) : Axiom := .domain p (N c)
private def rng (p c : IRI) : Axiom := .range p (N c)
private def sub (c d : IRI) : Axiom := .subClassOf c (N d)
private def subP (p q : IRI) : Axiom := .subPropertyOf p q
private def inv (p q : IRI) : Axiom := .inverseOf p q
private def agentOrPost : ClassExpr := .union (N "foaf:Agent") (N "org:Post")

/-- §5.1 Index of classes (the nine classes of the vocabulary). -/
def orgClasses : List IRI :=
  ["org:ChangeEvent", "org:FormalOrganization", "org:Membership", "org:OrganizationalCollaboration",
   "org:OrganizationalUnit", "org:Organization", "org:Post", "org:Role", "org:Site"]

/-- §5.1 Index of properties (35 properties; the document's index writes `member` and
    `hasMembership` etc. as listed). -/
def orgProperties : List IRI :=
  ["org:basedAt", "org:changedBy", "org:classification", "org:hasMember", "org:hasMembership",
   "org:hasPost", "org:hasPrimarySite", "org:hasRegisteredSite", "org:hasSite",
   "org:hasSubOrganization", "org:hasUnit", "org:headOf", "org:heldBy", "org:holds",
   "org:identifier", "org:linkedTo", "org:location", "org:memberDuring", "org:memberOf",
   "org:member", "org:organization", "org:originalOrganization", "org:postIn", "org:purpose",
   "org:remuneration", "org:reportsTo", "org:resultedFrom", "org:resultingOrganization",
   "org:role", "org:roleProperty", "org:siteAddress", "org:siteOf", "org:subOrganizationOf",
   "org:transitiveSubOrganizationOf", "org:unitOf"]

/-! ## §5 Ontology Reference, as published (`orgDoc`) -/

/-- §5.2.1 Class: Organization.  "RDFS Class: org:Organization, subClassOf: foaf:Agent,
    equivalentClass: foaf:Organization". -/
def docOrganization : Ontology :=
  [.declClass "org:Organization", sub "org:Organization" "foaf:Agent",
   .equivClass "org:Organization" (N "foaf:Organization")]

/-- §5.2.1 Properties subOrganizationOf, transitiveSubOrganizationOf, hasSubOrganization,
    purpose, classification, identifier, linkedTo.  "Transitive super property of:
    org:subOrganizationOf" is read as: `transitiveSubOrganizationOf` is a transitive property
    and a super-property of `subOrganizationOf` (see Observations). -/
def docOrganizationProps : Ontology :=
  [.declProp "org:subOrganizationOf" .object, dom "org:subOrganizationOf" "org:Organization",
   rng "org:subOrganizationOf" "org:Organization",
   .declProp "org:transitiveSubOrganizationOf" .object, .transitive "org:transitiveSubOrganizationOf",
   dom "org:transitiveSubOrganizationOf" "org:Organization",
   rng "org:transitiveSubOrganizationOf" "org:Organization",
   subP "org:subOrganizationOf" "org:transitiveSubOrganizationOf",
   .declProp "org:hasSubOrganization" .object, dom "org:hasSubOrganization" "org:Organization",
   rng "org:hasSubOrganization" "org:Organization",
   inv "org:subOrganizationOf" "org:hasSubOrganization",
   .declProp "org:purpose" .rdfProperty, dom "org:purpose" "org:Organization",
   .declProp "org:classification" .rdfProperty, dom "org:classification" "org:Organization",
   rng "org:classification" "skos:Concept",
   .declProp "org:identifier" .rdfProperty, dom "org:identifier" "org:Organization",
   subP "org:identifier" "skos:notation",
   .declProp "org:linkedTo" .rdfProperty, dom "org:linkedTo" "org:Organization",
   rng "org:linkedTo" "org:Organization"]

/-- §5.2.2 FormalOrganization (subClassOf org:Organization; usage note: super class of
    gr:BusinessEntity), §5.2.3 OrganizationalUnit, hasUnit, unitOf. -/
def docUnits : Ontology :=
  [.declClass "org:FormalOrganization", sub "org:FormalOrganization" "org:Organization",
   sub "gr:BusinessEntity" "org:FormalOrganization",
   .declClass "org:OrganizationalUnit", sub "org:OrganizationalUnit" "org:Organization",
   .declProp "org:hasUnit" .rdfProperty, dom "org:hasUnit" "org:Organization",
   rng "org:hasUnit" "org:OrganizationalUnit", subP "org:hasUnit" "org:hasSubOrganization",
   .declProp "org:unitOf" .rdfProperty, dom "org:unitOf" "org:OrganizationalUnit",
   rng "org:unitOf" "org:Organization", subP "org:unitOf" "org:subOrganizationOf",
   inv "org:unitOf" "org:hasUnit"]

/-- §5.3.1-5.3.3 memberOf, hasMember, headOf. -/
def docMember : Ontology :=
  [.declProp "org:memberOf" .rdfProperty, dom "org:memberOf" "foaf:Agent",
   rng "org:memberOf" "org:Organization", inv "org:memberOf" "org:hasMember",
   .declProp "org:hasMember" .rdfProperty, dom "org:hasMember" "org:Organization",
   rng "org:hasMember" "foaf:Agent", .equivProp "org:hasMember" "foaf:member",
   .declProp "org:headOf" .rdfProperty, dom "org:headOf" "foaf:Agent",
   rng "org:headOf" "org:Organization", subP "org:headOf" "org:memberOf"]

/-- §5.3.4 Membership, member, organization, role, hasMembership, memberDuring (the range of
    memberDuring is unconstrained: "Formally the interval representation is left open"),
    §5.3.5 Role, roleProperty, remuneration. -/
def docMembership : Ontology :=
  [.declClass "org:Membership",
   .declProp "org:member" .rdfProperty, dom "org:member" "org:Membership",
   rng "org:member" "foaf:Agent", .functional "org:member",
   .declProp "org:organization" .rdfProperty, dom "org:organization" "org:Membership",
   rng "org:organization" "org:Organization", .functional "org:organization",
   .declProp "org:role" .rdfProperty,
   .domain "org:role" (.union (N "org:Membership") (N "org:Post")), rng "org:role" "org:Role",
   .declProp "org:hasMembership" .rdfProperty, dom "org:hasMembership" "foaf:Agent",
   rng "org:hasMembership" "org:Membership", inv "org:hasMembership" "org:member",
   .declProp "org:memberDuring" .rdfProperty, dom "org:memberDuring" "org:Membership",
   .declClass "org:Role", sub "org:Role" "skos:Concept",
   .declProp "org:roleProperty" .rdfProperty, dom "org:roleProperty" "org:Role",
   rng "org:roleProperty" "rdf:Property",
   .declProp "org:remuneration" .rdfProperty, dom "org:remuneration" "org:Role"]

/-- §5.3.6 Post, holds, heldBy, postIn, hasPost (AS PUBLISHED: `holds ⊑ memberOf` and
    `heldBy ⊑ hasMember` are the rows removed by erratum 1, listed in `orgDocErrata`). -/
def docPost : Ontology :=
  [.declClass "org:Post",
   .declProp "org:holds" .rdfProperty, dom "org:holds" "foaf:Agent", rng "org:holds" "org:Post",
   subP "org:holds" "org:memberOf",
   .declProp "org:heldBy" .rdfProperty, dom "org:heldBy" "org:Post", rng "org:heldBy" "foaf:Agent",
   subP "org:heldBy" "org:hasMember", inv "org:holds" "org:heldBy",
   .declProp "org:postIn" .rdfProperty, dom "org:postIn" "org:Post",
   rng "org:postIn" "org:Organization", inv "org:postIn" "org:hasPost",
   .declProp "org:hasPost" .rdfProperty, dom "org:hasPost" "org:Organization",
   rng "org:hasPost" "org:Post"]

/-- §5.3.7 reportsTo: domain and range `owl:unionOf(foaf:Agent org:Post)`. -/
def docReportsTo : Ontology :=
  [.declProp "org:reportsTo" .rdfProperty, .domain "org:reportsTo" agentOrPost,
   .range "org:reportsTo" agentOrPost]

/-- §5.4 Location: Site, siteAddress, hasSite, siteOf, hasPrimarySite, hasRegisteredSite,
    basedAt, location. -/
def docSite : Ontology :=
  [.declClass "org:Site",
   .declProp "org:siteAddress" .rdfProperty, dom "org:siteAddress" "org:Site",
   .declProp "org:hasSite" .rdfProperty, dom "org:hasSite" "org:Organization",
   rng "org:hasSite" "org:Site", inv "org:hasSite" "org:siteOf",
   .declProp "org:siteOf" .rdfProperty, dom "org:siteOf" "org:Site",
   rng "org:siteOf" "org:Organization",
   .declProp "org:hasPrimarySite" .rdfProperty, dom "org:hasPrimarySite" "org:Organization",
   rng "org:hasPrimarySite" "org:Site", subP "org:hasPrimarySite" "org:hasSite",
   .declProp "org:hasRegisteredSite" .rdfProperty, dom "org:hasRegisteredSite" "org:Organization",
   rng "org:hasRegisteredSite" "org:Site", subP "org:hasRegisteredSite" "org:hasPrimarySite",
   .declProp "org:basedAt" .rdfProperty, dom "org:basedAt" "foaf:Person",
   rng "org:basedAt" "org:Site",
   .declProp "org:location" .rdfProperty, dom "org:location" "foaf:Person",
   rng "org:location" "xsd:string"]

/-- §2.4 / §5.6 "Property chain axiom":
    `SubObjectPropertyOf( ObjectPropertyChain( org:resultedFrom org:originalOrganization )
    prov:wasDerivedFrom )`. -/
def orgChainAxiom : Axiom := .chain ["org:resultedFrom", "org:originalOrganization"] "prov:wasDerivedFrom"

/-- §5.5 OrganizationalCollaboration, §5.6 ChangeEvent, originalOrganization, changedBy,
    resultedFrom, resultingOrganization, and the chain axiom. -/
def docHistory : Ontology :=
  [.declClass "org:OrganizationalCollaboration", sub "org:OrganizationalCollaboration" "org:Organization",
   .declClass "org:ChangeEvent", sub "org:ChangeEvent" "prov:Activity",
   .declProp "org:originalOrganization" .rdfProperty, dom "org:originalOrganization" "org:ChangeEvent",
   rng "org:originalOrganization" "org:Organization", inv "org:originalOrganization" "org:changedBy",
   subP "org:originalOrganization" "prov:used",
   .declProp "org:changedBy" .rdfProperty, dom "org:changedBy" "org:Organization",
   rng "org:changedBy" "org:ChangeEvent",
   .declProp "org:resultedFrom" .rdfProperty, dom "org:resultedFrom" "org:Organization",
   rng "org:resultedFrom" "org:ChangeEvent", subP "org:resultedFrom" "prov:wasGeneratedBy",
   inv "org:resultedFrom" "org:resultingOrganization",
   .declProp "org:resultingOrganization" .rdfProperty, dom "org:resultingOrganization" "org:ChangeEvent",
   rng "org:resultingOrganization" "org:Organization", orgChainAxiom]

/-- §5.2-5.6 complete: all reference tables of the document, as published (before errata). -/
def orgDoc : Ontology :=
  docOrganization ++ docOrganizationProps ++ docUnits ++ docMember ++ docMembership ++ docPost ++
  docReportsTo ++ docSite ++ docHistory

/-- Erratum 1 ("Erroneous sub-property axioms for org:holds/heldBy"): "remove the rows beginning
    'subPropertyOf:' from the axiom tables for holds and heldBy". -/
def orgDocErrata : Ontology := [subP "org:holds" "org:memberOf", subP "org:heldBy" "org:hasMember"]

/-- The document after erratum 1. -/
def orgDocCorrected : Ontology := orgDoc.filter (fun ax => !orgDocErrata.contains ax)

/-! ## The ontology file http://www.w3.org/ns/org (Turtle), all axioms -/

/-- The vocabulary file: classes, properties, inverses, equivalences, key, restriction,
    chain, disjointness, and the individual `org:Head` (stated in the file, "not in the Rec
    document").  Translations/labels/comments are annotations and not modelled. -/
def orgFile : Ontology :=
  -- Organizational structure
  [.declClass "org:Organization", sub "org:Organization" "foaf:Agent",
   .equivClass "org:Organization" (N "foaf:Organization"),
   .hasKey "org:Organization" ["org:identifier"],
   .declClass "org:FormalOrganization", sub "org:FormalOrganization" "org:Organization",
   sub "org:FormalOrganization" "foaf:Organization",
   sub "gr:BusinessEntity" "org:FormalOrganization",
   .declClass "org:OrganizationalUnit", sub "org:OrganizationalUnit" "org:Organization",
   .declProp "org:subOrganizationOf" .object, dom "org:subOrganizationOf" "org:Organization",
   rng "org:subOrganizationOf" "org:Organization",
   subP "org:subOrganizationOf" "org:transitiveSubOrganizationOf",
   .declProp "org:transitiveSubOrganizationOf" .object, .transitive "org:transitiveSubOrganizationOf",
   dom "org:transitiveSubOrganizationOf" "org:Organization",
   rng "org:transitiveSubOrganizationOf" "org:Organization",
   .declProp "org:hasSubOrganization" .object, dom "org:hasSubOrganization" "org:Organization",
   rng "org:hasSubOrganization" "org:Organization",
   inv "org:subOrganizationOf" "org:hasSubOrganization",
   inv "org:hasSubOrganization" "org:subOrganizationOf",
   .declProp "org:purpose" .rdfProperty, dom "org:purpose" "org:Organization",
   .declProp "org:hasUnit" .object, dom "org:hasUnit" "org:FormalOrganization",
   rng "org:hasUnit" "org:OrganizationalUnit", subP "org:hasUnit" "org:hasSubOrganization",
   .declProp "org:unitOf" .object, dom "org:unitOf" "org:OrganizationalUnit",
   rng "org:unitOf" "org:FormalOrganization", subP "org:unitOf" "org:subOrganizationOf",
   inv "org:unitOf" "org:hasUnit", inv "org:hasUnit" "org:unitOf",
   .declProp "org:classification" .object, dom "org:classification" "org:Organization",
   rng "org:classification" "skos:Concept",
   .declProp "org:identifier" .datatype, dom "org:identifier" "org:Organization",
   subP "org:identifier" "skos:notation",
   .declProp "org:linkedTo" .object, dom "org:linkedTo" "org:Organization",
   rng "org:linkedTo" "org:Organization",
   -- Reporting relationships and roles
   .declProp "org:memberOf" .object, dom "org:memberOf" "foaf:Agent",
   rng "org:memberOf" "org:Organization",
   .declProp "org:hasMember" .object, dom "org:hasMember" "org:Organization",
   rng "org:hasMember" "foaf:Agent", .equivProp "org:hasMember" "foaf:member",
   inv "org:memberOf" "org:hasMember", inv "org:hasMember" "org:memberOf",
   .declProp "org:reportsTo" .object, .domain "org:reportsTo" agentOrPost,
   .range "org:reportsTo" agentOrPost,
   .declClass "org:Role", sub "org:Role" "skos:Concept",
   .declClass "org:Membership",
   .declProp "org:member" .object, .functional "org:member", dom "org:member" "org:Membership",
   rng "org:member" "foaf:Agent",
   .declProp "org:organization" .object, .functional "org:organization",
   dom "org:organization" "org:Membership", rng "org:organization" "org:Organization",
   .declProp "org:role" .object, .domain "org:role" (.union (N "org:Membership") (N "org:Post")),
   rng "org:role" "org:Role",
   .declProp "org:hasMembership" .object, dom "org:hasMembership" "foaf:Agent",
   rng "org:hasMembership" "org:Membership",
   inv "org:hasMembership" "org:member", inv "org:member" "org:hasMembership",
   .declProp "org:memberDuring" .object, dom "org:memberDuring" "org:Membership",
   .declProp "org:roleProperty" .annotation, dom "org:roleProperty" "org:Role",
   rng "org:roleProperty" "rdf:Property",
   .declProp "org:headOf" .object, dom "org:headOf" "foaf:Agent",
   rng "org:headOf" "org:Organization", subP "org:headOf" "org:memberOf",
   .classAssertion "org:Head" "org:Role", .propAssertion "org:Head" "org:roleProperty" "org:headOf",
   .declProp "org:remuneration" .object, dom "org:remuneration" "org:Role",
   -- Location
   .declClass "org:Site",
   .declProp "org:siteAddress" .object, dom "org:siteAddress" "org:Site",
   .declProp "org:hasSite" .object, dom "org:hasSite" "org:Organization",
   rng "org:hasSite" "org:Site",
   .declProp "org:siteOf" .object, dom "org:siteOf" "org:Site", rng "org:siteOf" "org:Organization",
   inv "org:hasSite" "org:siteOf", inv "org:siteOf" "org:hasSite",
   .declProp "org:hasPrimarySite" .object, dom "org:hasPrimarySite" "org:Organization",
   rng "org:hasPrimarySite" "org:Site", subP "org:hasPrimarySite" "org:hasSite",
   .declProp "org:hasRegisteredSite" .object, dom "org:hasRegisteredSite" "org:FormalOrganization",
   rng "org:hasRegisteredSite" "org:Site", subP "org:hasRegisteredSite" "org:hasPrimarySite",
   .declProp "org:basedAt" .object, dom "org:basedAt" "foaf:Person", rng "org:basedAt" "org:Site",
   .declProp "org:location" .datatype, dom "org:location" "foaf:Person",
   rng "org:location" "xsd:string",
   -- Projects and other activities
   .declClass "org:OrganizationalCollaboration",
   sub "org:OrganizationalCollaboration" "org:Organization",
   .equivClass "org:OrganizationalCollaboration"
     (.inter (N "org:Organization") (.allValuesFrom "org:hasMember" (N "org:Organization"))),
   -- Historical information
   .declClass "org:ChangeEvent", sub "org:ChangeEvent" "prov:Activity",
   .declProp "org:originalOrganization" .object, dom "org:originalOrganization" "org:ChangeEvent",
   rng "org:originalOrganization" "org:Organization", subP "org:originalOrganization" "prov:used",
   .declProp "org:changedBy" .object, dom "org:changedBy" "org:Organization",
   rng "org:changedBy" "org:ChangeEvent",
   inv "org:originalOrganization" "org:changedBy", inv "org:changedBy" "org:originalOrganization",
   .declProp "org:resultedFrom" .object, dom "org:resultedFrom" "org:Organization",
   rng "org:resultedFrom" "org:ChangeEvent", subP "org:resultedFrom" "prov:wasGeneratedBy",
   .declProp "org:resultingOrganization" .object, dom "org:resultingOrganization" "org:ChangeEvent",
   rng "org:resultingOrganization" "org:Organization",
   inv "org:resultedFrom" "org:resultingOrganization",
   inv "org:resultingOrganization" "org:resultedFrom",
   orgChainAxiom,
   -- Posts
   .declClass "org:Post",
   .declProp "org:holds" .object, dom "org:holds" "foaf:Agent", rng "org:holds" "org:Post",
   .declProp "org:heldBy" .object, dom "org:heldBy" "org:Post", rng "org:heldBy" "foaf:Agent",
   inv "org:holds" "org:heldBy",
   .declProp "org:postIn" .object, dom "org:postIn" "org:Post", rng "org:postIn" "org:Organization",
   .declProp "org:hasPost" .object, dom "org:hasPost" "org:Organization", rng "org:hasPost" "org:Post",
   inv "org:postIn" "org:hasPost",
   -- Disjointness of backbone
   .disjointClasses "org:Organization" "org:Role", .disjointClasses "org:Organization" "org:Membership",
   .disjointClasses "org:Organization" "org:Site", .disjointClasses "org:Organization" "org:ChangeEvent",
   .disjointClasses "org:Role" "org:Membership", .disjointClasses "org:Role" "org:Site",
   .disjointClasses "org:Role" "org:ChangeEvent", .disjointClasses "org:Membership" "org:Site",
   .disjointClasses "org:Membership" "org:ChangeEvent", .disjointClasses "org:Site" "org:ChangeEvent"]

/-! ## Document versus file -/

/-- Axiom equality up to the symmetry of `owl:inverseOf` (the file states each inverse pair in
    both directions, the document in the usage note of both properties). -/
def axEquiv (a b : Axiom) : Bool :=
  a == b || (match a, b with
    | .inverseOf p q, .inverseOf p' q' => p == q' && q == p'
    | _, _ => false)

/-- Does the ontology state `ax` literally (up to inverse symmetry)? -/
def stated (o : Ontology) (ax : Axiom) : Bool := o.any (axEquiv ax)

/-- Non-declaration axioms of the corrected document that the file does not state literally. -/
def docNotInFile : Ontology :=
  orgDocCorrected.filter fun ax => !(stated orgFile ax) && (match ax with
    | .declClass _ => false | .declProp _ _ => false | _ => true)

/-- Non-declaration axioms of the file that the corrected document does not state. -/
def fileNotInDoc : Ontology :=
  orgFile.filter fun ax => !(stated orgDocCorrected ax) && (match ax with
    | .declClass _ => false | .declProp _ _ => false | _ => true)


/-- The three places where the document (§5.2.3 hasUnit "Domain: org:Organization", unitOf
    "Range: org:Organization"; §5.4 hasRegisteredSite "Domain: org:Organization") says
    `org:Organization` and the file says `org:FormalOrganization`. -/
theorem docNotInFile_eq : docNotInFile =
    [dom "org:hasUnit" "org:Organization", rng "org:unitOf" "org:Organization",
     dom "org:hasRegisteredSite" "org:Organization"] := by
  decide +kernel

/-- What the file states beyond the document: 18 axioms (key, `FormalOrganization ⊑
    foaf:Organization`, the three narrower domains/ranges, the inverse direction not noted,
    `org:Head`, the collaboration definition, ten disjointness axioms). -/
theorem fileNotInDoc_length : fileNotInDoc.length = 18 := by decide +kernel

/-- §2.2: "There are no disjointness constraints precluding an application of ORG from treating
    an entity as both a org:Post and an org:Organization": no disjointness axiom of the file
    mentions `org:Post`. -/
theorem post_not_disjoint : orgFile.all (fun ax => match ax with
    | .disjointClasses c d => c != "org:Post" && d != "org:Post"
    | _ => true) = true := by
  decide +kernel

/-- §5.1 index: every class and property of the index is declared in the file and in the
    document, and every declared term is in the index (plus `org:Head`, an individual). -/
theorem index_declared :
    orgClasses.all (fun c => orgFile.contains (.declClass c) && orgDoc.contains (.declClass c)) = true
    ∧ orgProperties.all (fun p => orgFile.any (fun ax => match ax with
        | .declProp q _ => q == p | _ => false)
        && orgDoc.any (fun ax => match ax with | .declProp q _ => q == p | _ => false)) = true := by
  decide +kernel

theorem index_complete :
    orgFile.all (fun ax => match ax with
      | .declClass c => orgClasses.contains c
      | .declProp p _ => orgProperties.contains p
      | _ => true) = true := by
  decide +kernel

theorem index_sizes : orgClasses.length = 9 ∧ orgProperties.length = 35 := by decide +kernel

/-! ## Semantic relation between file and document -/

private theorem inv_symm {α : Type} (I : Interp α) (p q : IRI) :
    (Axiom.inverseOf p q).Sat I → (Axiom.inverseOf q p).Sat I := by
  intro h x y
  exact (h y x).symm

/-- The file entails the three narrower-domain/range statements of the document. -/
theorem file_entails_doc_hasUnit_domain : OntEntails orgFile (dom "org:hasUnit" "org:Organization") := by
  intro α I hm x y h
  have h1 := hm (dom "org:hasUnit" "org:FormalOrganization") (by decide +kernel) x y h
  exact hm (sub "org:FormalOrganization" "org:Organization") (by decide +kernel) x h1

theorem file_entails_doc_unitOf_range : OntEntails orgFile (rng "org:unitOf" "org:Organization") := by
  intro α I hm x y h
  have h1 := hm (rng "org:unitOf" "org:FormalOrganization") (by decide +kernel) x y h
  exact hm (sub "org:FormalOrganization" "org:Organization") (by decide +kernel) y h1

/-- `hasRegisteredSite` has domain `FormalOrganization` in the file, `Organization` in the
    document.  The document's domain is NOT entailed by the file's narrower one (the entailment
    goes the other way): `file_entails_doc_hasRegisteredSite_domain` is the reverse inclusion:
    the file's domain, being narrower, implies the document's. -/
theorem file_entails_doc_hasRegisteredSite_domain :
    OntEntails orgFile (dom "org:hasRegisteredSite" "org:Organization") := by
  intro α I hm x y h
  have h1 := hm (dom "org:hasRegisteredSite" "org:FormalOrganization") (by decide +kernel) x y h
  exact hm (sub "org:FormalOrganization" "org:Organization") (by decide +kernel) x h1

/-- The three axioms of the corrected document that the file states only in a narrower form. -/
def docNarrowed : Ontology :=
  [dom "org:hasUnit" "org:Organization", rng "org:unitOf" "org:Organization",
   dom "org:hasRegisteredSite" "org:Organization"]

/-- Coverage of one document axiom by the file: a class declaration must be a file declaration;
    a property declaration `rdf:Property` (all the document says) is covered by any declaration of
    the property in the file; other axioms must be stated in the file (up to inverse symmetry) or
    be one of the three narrowed ones. -/
def coveredByFile (ax : Axiom) : Bool :=
  match ax with
  | .declClass c => orgFile.contains (.declClass c)
  | .declProp p .rdfProperty =>
      orgFile.any (fun b => match b with | .declProp q _ => q == p | _ => false)
  | .declProp p k => orgFile.contains (.declProp p k)
  | _ => stated orgFile ax || docNarrowed.contains ax

/-- Every axiom of the document after erratum 1 is covered by the file. -/
theorem doc_covered : orgDocCorrected.all coveredByFile = true := by
  decide +kernel

private theorem nonDecl_entails (ax : Axiom) (h1 : coveredByFile ax = true)
    (hc : ∀ c, ax ≠ .declClass c) (hp : ∀ p k, ax ≠ .declProp p k) : OntEntails orgFile ax := by
  have h2 : stated orgFile ax = true ∨ docNarrowed.contains ax = true := by
    cases ax <;> first
      | (exfalso; exact hc _ rfl)
      | (exfalso; exact hp _ _ rfl)
      | (simpa [coveredByFile] using h1)
  rcases h2 with h1 | h1
  · simp only [stated, List.any_eq_true, axEquiv, Bool.or_eq_true, beq_iff_eq] at h1
    obtain ⟨b, hb, hab⟩ := h1
    intro α I hm
    rcases hab with rfl | hab
    · exact hm _ hb
    · cases ax <;> cases b <;> simp at hab
      rename_i p q p' q'
      obtain ⟨rfl, rfl⟩ := hab
      exact inv_symm I _ _ (hm _ hb)
  · simp only [docNarrowed, List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with rfl | rfl | rfl
    · exact file_entails_doc_hasUnit_domain
    · exact file_entails_doc_unitOf_range
    · exact file_entails_doc_hasRegisteredSite_domain

/-- COMPLETE: the file entails every axiom of the corrected document (declarations included,
    in the RDF-based reading of `Axiom.Sat`). -/
theorem file_entails_orgDocCorrected : ∀ ax ∈ orgDocCorrected, OntEntails orgFile ax := by
  intro ax hax
  have h1 := List.all_eq_true.mp doc_covered ax hax
  cases ax with
  | declClass c =>
    intro α I hm
    exact hm _ (by simpa [coveredByFile, List.contains_eq_any_beq] using h1)
  | declProp p k =>
    intro α I hm
    cases k with
    | rdfProperty =>
      simp only [coveredByFile, List.any_eq_true] at h1
      obtain ⟨b, hb, hb2⟩ := h1
      cases b <;> simp at hb2
      rename_i q k'
      subst hb2
      exact ⟨(hm _ hb).1, trivial⟩
    | object => exact hm _ (by simpa [coveredByFile, List.contains_eq_any_beq] using h1)
    | datatype => exact hm _ (by simpa [coveredByFile, List.contains_eq_any_beq] using h1)
    | annotation => exact hm _ (by simpa [coveredByFile, List.contains_eq_any_beq] using h1)
  | _ => exact nonDecl_entails _ h1 (fun c h => nomatch h) (fun p k h => nomatch h)

/-- Erratum 1 is already applied in the file: the file does not state `holds ⊑ memberOf` nor
    `heldBy ⊑ hasMember` (and, being a property chain of the data, neither follows from other
    axioms of the file syntactically). -/
theorem file_applies_erratum1 : orgDocErrata.all (fun ax => !(orgFile.contains ax)) = true := by
  decide +kernel

/-- §2.5 "we provide inverses for most relations (omitting attribute-like relations)":
    the file states nine inverse pairs. -/
def inversePairs : List (IRI × IRI) :=
  dedup (orgFile.filterMap fun ax => match ax with
    | .inverseOf p q => some (if p < q then (p, q) else (q, p))
    | _ => none)

theorem inversePairs_count : inversePairs.length = 9 := by decide +kernel

/-! ## §2.2 Entailment rules (SPARQL CONSTRUCT) -/

/-- Enumerate a list. -/
def indexed {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | n, x :: xs => (n, x) :: indexed (n + 1) xs

/-- §2.2, first rule: `CONSTRUCT { ?agent org:memberOf ?org } WHERE { [] a org:Membership;
    org:member ?agent; org:organization ?org }`. -/
def ruleMembershipMemberOf (g : Graph) : Graph :=
  (g.subjs rdfType (.iri "org:Membership")).flatMap fun m =>
    (g.objs m "org:member").flatMap fun a =>
      (g.objs m "org:organization").map fun o => ⟨a, "org:memberOf", o⟩

/-- §2.2, second rule (semantics of org:roleProperty): `CONSTRUCT { ?agent ?roleprop ?org }
    WHERE { [] a org:Membership; org:member ?agent; org:organization ?org;
    org:role [ org:roleProperty ?roleprop ] }`.  (`?roleprop` must be an IRI to be a predicate.) -/
def ruleRoleProperty (g : Graph) : Graph :=
  (g.subjs rdfType (.iri "org:Membership")).flatMap fun m =>
    (g.objs m "org:member").flatMap fun a =>
      (g.objs m "org:organization").flatMap fun o =>
        (g.objs m "org:role").flatMap fun r =>
          (g.objs r "org:roleProperty").filterMap fun rp => match rp with
            | .iri q => some ⟨a, q, o⟩
            | _ => none

/-- §2.2, third rule: `CONSTRUCT { ?agent org:memberOf ?org } WHERE { ?agent org:holds ?post.
    ?post org:postIn ?org }`. -/
def ruleHoldsPostIn (g : Graph) : Graph :=
  (g.filter (·.p == "org:holds")).flatMap fun t =>
    (g.objs t.o "org:postIn").map fun o => ⟨t.s, "org:memberOf", o⟩

/-- Solutions (agent, organization, role) of the WHERE clause of the fourth rule. -/
def postSolutions (g : Graph) : List (Term × Term × Term) :=
  (g.filter (·.p == "org:holds")).flatMap fun t =>
    (g.objs t.o "org:postIn").flatMap fun o =>
      (g.objs t.o "org:role").map fun r => (t.s, o, r)

/-- §2.2, fourth rule: `CONSTRUCT { [] a org:Membership; org:member ?agent;
    org:organization ?org; org:role ?role } WHERE { ?agent org:holds ?post. ?post org:postIn
    ?org. ?post org:role ?role }`.  Modelling note: the blank node of the template is fresh per
    solution row; the fresh label is `post-m<i>` for the i-th row (the labels are assumed not to
    occur in the input graph). -/
def ruleHoldsPostMembership (g : Graph) : Graph :=
  (indexed 0 (postSolutions g)).flatMap fun ir =>
    let m := Term.bnode s!"post-m{ir.1}"
    [⟨m, rdfType, .iri "org:Membership"⟩, ⟨m, "org:member", ir.2.1⟩,
     ⟨m, "org:organization", ir.2.2.1⟩, ⟨m, "org:role", ir.2.2.2⟩]

/-- All four rules of §2.2 applied once. -/
def orgRules (g : Graph) : Graph :=
  addNew g (ruleMembershipMemberOf g ++ ruleRoleProperty g ++ ruleHoldsPostIn g ++
    ruleHoldsPostMembership g)

/-- `rdfs:subPropertyOf` statements between IRIs in the data (as in the §2.2 example
    `eg:ctoOf rdfs:subPropertyOf org:memberOf`), read as ontology axioms. -/
def graphSchema (g : Graph) : Ontology :=
  g.filterMap fun t => match t.s, t.o with
    | .iri a, .iri b => if t.p == "rdfs:subPropertyOf" then some (subP a b) else none
    | _, _ => none

/-- Entailment closure under ORG (file) plus subproperty statements in the data, after the
    rules of §2.2. -/
def orgClosure (g : Graph) : Graph :=
  let g1 := orgRules g
  closureS (orgFile ++ graphSchema g1) g1

/-! ## §3 Conformance and profiles -/

/-- §3: a data interchange is conformant with ORG if it uses ORG terms consistently with
    their declared semantics (clause 1; clause 2 -- not using other vocabularies' terms where
    ORG terms could reasonably be used -- is a judgement and is not formalised). -/
def OrgConformant (g : Graph) : Prop := Conformant orgFile g

/-- §3: an ORG profile "adds additional constraints to ORG"; conformance to a profile implies
    conformance to ORG. -/
theorem orgProfile_conforms_org (P : Profile) (g : Graph) :
    P.Conforms orgFile g → OrgConformant g := Profile.conforms_base P orgFile g

end Owl2Verify.SemWeb.Full.OrgDcat.Org
