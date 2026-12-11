import Owl2Verify.SemWeb.Full.OrgDcat.Org

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.OrgExData
  GENERATED (completion pass, December 2026) from the saved text of "The Organization Ontology"
  (src/org.txt) by the same Turtle-subset parser as `DcatExData`: the Turtle examples of the
  document as graphs.  Prefixed names are kept as written, `<...>` IRIs as their full string,
  blank nodes get the labels `<name>_<k>`, a literal without datatype or tag is `xsd:string`.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Org

open Owl2Verify.SemWeb.Full.OrgDcat

private def i : String → Term := Term.iri
private def b : String → Term := Term.bnode
private def tl : String → String → Term := lt
private def sl : String → String → Term := ls

/-- Section 1.1, transcribed from the saved text, lines 197-209. Patch applied to the printed text: 'Communications" . ' -> 'Communications" ; '. -/
def orgEx11 : Graph :=
  [⟨i "http://reference.data.gov.uk/id/department/co", "rdf:type", i "org:Organization"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co", "rdf:type", i "central-government:Department"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co", "skos:prefLabel", tl "Cabinet Office" "xsd:string"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co", "org:hasUnit", i "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications", "rdf:type", i "org:OrganizationalUnit"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications", "skos:prefLabel", tl "Cabinet Office Communications" "xsd:string"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications", "org:unitOf", i "http://reference.data.gov.uk/id/department/co"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications", "org:hasPost", i "http://reference.data.gov.uk/id/department/co/post/246"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/post/246", "skos:prefLabel", tl "Deputy Director, Deputy Prime Minister's Spokesperson/Head of Communications" "xsd:string"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/post/246", "org:postIn", i "http://reference.data.gov.uk/id/department/co/unit/cabinet-office-communications"⟩,
   ⟨i "http://reference.data.gov.uk/id/department/co/post/246", "org:heldBy", i "#person161"⟩]

/-- Section 2.2 Direct membership relation, transcribed from the saved text, lines 302-303. -/
def orgEx22Head : Graph :=
  [⟨i "http://example.com/people#ceo", "org:headOf", i "http://example.com/org#id"⟩]

/-- Section 2.2 Membership n-ary relationship, transcribed from the saved text, lines 313-322. -/
def orgEx22Membership : Graph :=
  [⟨i "http://example.com/org#id", "rdf:type", i "org:FormalOrganization"⟩,
   ⟨i "http://example.com/org#id", "skos:prefLabel", tl "Example Ltd" "xsd:string"⟩,
   ⟨i "eg:ctoRole", "rdf:type", i "org:Role"⟩,
   ⟨i "eg:ctoRole", "skos:prefLabel", tl "CTO" "xsd:string"⟩,
   ⟨b "orgEx22Membership_1", "rdf:type", i "org:Membership"⟩,
   ⟨b "orgEx22Membership_1", "org:member", i "http://example.com/people#jo"⟩,
   ⟨b "orgEx22Membership_1", "org:organization", i "http://example.com/org#id"⟩,
   ⟨b "orgEx22Membership_1", "org:role", i "eg:ctoRole"⟩,
   ⟨b "orgEx22Membership_2", "rdf:type", i "time:Interval"⟩,
   ⟨b "orgEx22Membership_3", "time:inXSDDateTime", tl "2009-11-01T09:00:00Z" "xsd:dateTime"⟩,
   ⟨b "orgEx22Membership_2", "time:hasBeginning", b "orgEx22Membership_3"⟩,
   ⟨b "orgEx22Membership_1", "org:memberDuring", b "orgEx22Membership_2"⟩]

/-- Section 2.2 (extension with org:roleProperty), transcribed from the saved text, lines 338-344. -/
def orgEx22RoleProperty : Graph :=
  [⟨i "eg:ctoRole", "rdf:type", i "org:Role"⟩,
   ⟨i "eg:ctoRole", "org:roleProperty", i "eg:ctoOf"⟩,
   ⟨i "eg:ctoOf", "rdf:type", i "owl:ObjectProperty"⟩,
   ⟨i "eg:ctoOf", "rdf:type", i "rdf:Property"⟩,
   ⟨i "eg:ctoOf", "skos:prefLabel", tl "CTO" "xsd:string"⟩,
   ⟨i "eg:ctoOf", "rdfs:subPropertyOf", i "org:memberOf"⟩,
   ⟨i "http://example.com/people#jo", "eg:ctoOf", i "http://example.com/org#id"⟩]

/-- Section 2.4 Organizational history, transcribed from the saved text, lines 439-446. -/
def orgEx24 : Graph :=
  [⟨i "http://example.com/DfE", "rdf:type", i "org:Organization"⟩,
   ⟨i "http://example.com/DfE", "skos:prefLabel", sl "Department for Education" "en"⟩,
   ⟨i "http://example.com/DCSF", "rdf:type", i "org:Organization"⟩,
   ⟨i "http://example.com/DCSF", "skos:prefLabel", sl "Department for Children Schools and Family" "en"⟩,
   ⟨i "http://example.com/regorgMay2010", "rdf:type", i "org:ChangeEvent"⟩,
   ⟨i "http://example.com/regorgMay2010", "rdfs:comment", sl "Post-election re-organization and rebranding" "en"⟩,
   ⟨i "http://example.com/regorgMay2010", "org:originalOrganization", i "http://example.com/DfE"⟩,
   ⟨i "http://example.com/regorgMay2010", "org:resultingOrganization", i "http://example.com/DCSF"⟩]

end Owl2Verify.SemWeb.Full.OrgDcat.Org
