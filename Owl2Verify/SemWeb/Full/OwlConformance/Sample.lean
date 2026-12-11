/-
  OWL 2 Conformance: validation.  (1) a sample of the approved OWL 2 test cases, modelled as data
  from the test repository export `all.rdf` (https://www.w3.org/2009/11/owl-test/all.rdf), checked
  against the test-case format of Section 3.2; (2) a concrete toy instance of the parameters that
  shows the definitions of Section 2 are satisfiable and exercises the theorems.
-/
import Owl2Verify.SemWeb.Full.OwlConformance.TestCases

namespace Owl2Verify.SemWeb.Full.OwlConformance

/-! ## Sample of test cases from the repository export

Each test below is one individual of the export (13 of the 489 test cases; 8 approved, 1 extra
credit, 4 proposed or otherwise not approved), with every property assertion and the premise/conclusion
text, transcribed by a script from `all.rdf`.  Negative property assertions (`owl:NegativePropertyAssertion`
in the export) are the `false` entries. -/

def t_bnode2somevaluesfrom : TestCase where
  iri := "http://owl.semanticweb.org/id/Bnode2somevaluesfrom"
  types := [.profileIdentification, .positiveEntailment, .consistency]
  identifier := ["bnode2somevaluesfrom"]
  creator := ["Bijan Parsia"]
  description := ["Shows that a BNode is an existential variable."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, false), (.RL, false)]
  inputs := [⟨⟨some .conclusion, some .RDFXML⟩, "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"  \n          xmlns:ex=\"http://example.org/\"\n          xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n          xml:base=\"http://example.org/\">\n  <owl:Ontology/>\n  <owl:ObjectProperty rdf:about=\"p\"/>\n  <owl:Thing rdf:about=\"a\">\n        <rdf:type>\n            <owl:Restriction>\n                <owl:onProperty rdf:resource=\"p\"/>\n                <owl:someValuesFrom rdf:resource=\"http://www.w3.org/2002/07/owl#Thing\"/>\n            </owl:Restriction>\n        </rdf:type>\n    </owl:Thing>\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\nxmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n  xmlns:ex=\"http://example.org/\"\n  xml:base=\"http://example.org/\">\n  <owl:Ontology/>\n  <owl:ObjectProperty rdf:about=\"p\"/>\n   \n  <owl:Thing rdf:about=\"a\">\n    <ex:p><rdf:Description rdf:nodeID=\"x\"/></ex:p> \n  </owl:Thing>\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_Nothing_001 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DNothing-2D001"
  types := [.profileIdentification, .inconsistency]
  identifier := ["WebOnt-Nothing-001"]
  creator := ["Jeremy J. Carroll"]
  description := ["The triple asserts something of type <code>owl:Nothing</code>, however\nthat is the empty class."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/Nothing/inconsistent001\" >\n\n  <owl:Ontology/>\n  <owl:Nothing/>\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_string_integer_clash : TestCase where
  iri := "http://owl.semanticweb.org/id/String-2Dinteger-2Dclash"
  types := [.profileIdentification, .inconsistency]
  identifier := ["string-integer-clash"]
  creator := ["Birte Glimm"]
  description := ["The range of hasAge is integer, but a has an asserted string hasAge filler."]
  normativeSyntax := [.FUNCTIONAL]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.RL, true), (.QL, false)]
  inputs := [⟨⟨some .premise, some .FUNCTIONAL⟩, "Prefix(:=<http://example.org/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n  Declaration(NamedIndividual(:a))\n  Declaration(DataProperty(:hasAge))\n  DataPropertyRange(:hasAge xsd:integer)\n  ClassAssertion(DataHasValue(:hasAge \"aString\"^^xsd:string) :a)\n)"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_I4_6_004 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI4.6-2D004"
  types := [.profileIdentification, .negativeEntailment, .consistency]
  identifier := ["WebOnt-I4.6-004"]
  creator := ["Jeremy J. Carroll"]
  description := ["<code>owl:sameAs</code> is stronger than <code>owl:equivalentClass</code>."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.RL, true), (.EL, false), (.QL, false)]
  inputs := [⟨⟨some .nonConclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I4.6/nonconclusions004\" >\n    <owl:Ontology/>\n    <owl:Class rdf:ID=\"C1\">\n       <owl:sameAs>\n           <owl:Class rdf:ID=\"C2\"/>\n       </owl:sameAs>\n    </owl:Class>\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I4.6/premises004\" >\n    <owl:Ontology/>\n    <owl:Class rdf:about=\"nonconclusions004#C1\">\n       <owl:equivalentClass>\n           <owl:Class rdf:about=\"nonconclusions004#C2\"/>\n       </owl:equivalentClass>\n    </owl:Class>\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_I5_8_007 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI5.8-2D007"
  types := [.profileIdentification, .negativeEntailment, .consistency]
  identifier := ["WebOnt-I5.8-007"]
  creator := ["Jeremy J. Carroll"]
  description := ["-1 is an <code>xsd:short</code>\nthat is not an\n <code>xsd:unsignedByte</code>."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.RL, true), (.EL, false), (.QL, false)]
  inputs := [⟨⟨some .nonConclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I5.8/nonconclusions007\" >\n  <owl:Ontology/>\n  <owl:DatatypeProperty rdf:about=\"premises007#p\">\n    <rdfs:range rdf:resource=\n  \"http://www.w3.org/2001/XMLSchema#unsignedByte\" />\n  </owl:DatatypeProperty>\n\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I5.8/premises007\" >\n  <owl:Ontology/>\n  <owl:DatatypeProperty rdf:ID=\"p\">\n    <rdfs:range rdf:resource=\n  \"http://www.w3.org/2001/XMLSchema#short\" />\n  </owl:DatatypeProperty>\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_I5_8_001 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI5.8-2D001"
  types := [.profileIdentification, .inconsistency]
  identifier := ["WebOnt-I5.8-001"]
  creator := ["Peter F. Patel-Schneider"]
  description := ["There are only 256 different values for <code>xsd:byte</code>."]
  normativeSyntax := [.RDFXML]
  status := [.Extracredit]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, false), (.QL, false), (.RL, false)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:first=\"http://www.w3.org/2002/03owlt/I5.8/inconsistent001#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I5.8/inconsistent001\" >\n   <owl:Ontology/>\n   <rdf:Description rdf:ID=\"john\">\n       <rdf:type>\n          <owl:Restriction>\n             <owl:onProperty>\n               <owl:DatatypeProperty rdf:ID=\"p\">\n                 <rdfs:range rdf:resource=\n  \"http://www.w3.org/2001/XMLSchema#byte\" />\n               </owl:DatatypeProperty>\n              </owl:onProperty>\n              <owl:cardinality\n  rdf:datatype=\"http://www.w3.org/2001/XMLSchema#nonNegativeInteger\"\n               >257</owl:cardinality>\n           </owl:Restriction>\n       </rdf:type>\n   </rdf:Description>\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_imports_011 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Dimports-2D011"
  types := [.profileIdentification, .positiveEntailment, .consistency]
  identifier := ["WebOnt-imports-011"]
  creator := ["Jeff Heflin"]
  description := ["A Lite version of test <a xmlns=\"http://www.w3.org/1999/xhtml\" href=\"#imports-001\">imports-001</a>."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨some .conclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf='http://www.w3.org/1999/02/22-rdf-syntax-ns#'\n    xmlns:rdfs='http://www.w3.org/2000/01/rdf-schema#'\n    xmlns:owl='http://www.w3.org/2002/07/owl#'\n    xml:base='http://www.w3.org/2002/03owlt/imports/conclusions011' >\n\n    <owl:Ontology/>\n    <rdf:Description rdf:about='http://example.org/data#Socrates'>\n        <rdf:type>\n           <owl:Class rdf:about='support011-A#Mortal'/>\n        </rdf:type>\n    </rdf:Description>\n\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf='http://www.w3.org/1999/02/22-rdf-syntax-ns#'\n    xmlns:rdfs='http://www.w3.org/2000/01/rdf-schema#'\n    xmlns:owl='http://www.w3.org/2002/07/owl#'\n    xmlns:ont='http://www.w3.org/2002/03owlt/imports/support011-A#'\n    xml:base='http://www.w3.org/2002/03owlt/imports/premises011' >\n\n    <owl:Ontology rdf:about=''>\n        <owl:imports \n     rdf:resource=\"http://www.w3.org/2002/03owlt/imports/support011-A\"/>\n    </owl:Ontology>\n\n    <ont:Man rdf:about='http://example.org/data#Socrates'/>\n\n</rdf:RDF>"⟩]
  imported := [{ iri := "http://owl.semanticweb.org/id/WebOnt-2Dimports-2D011-2Dimport-2Dsupport011-2DA", importedOntologyIRI := ["http://www.w3.org/2002/03owlt/imports/support011-A"], inputs := [⟨⟨none, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf='http://www.w3.org/1999/02/22-rdf-syntax-ns#'\n    xmlns:rdfs='http://www.w3.org/2000/01/rdf-schema#'\n    xmlns:owl='http://www.w3.org/2002/07/owl#'\n    xml:base='http://www.w3.org/2002/03owlt/imports/support011-A' >\n\n    <owl:Ontology rdf:about=''/>\n\n    <owl:Class rdf:ID='Man'>\n        <rdfs:subClassOf rdf:resource='#Mortal'/>\n    </owl:Class>\n\n    <owl:Class rdf:ID='Mortal'/>\n\n</rdf:RDF>"⟩], normativeSyntax := [.RDFXML] }]
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_Thing_004 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DThing-2D004"
  types := [.profileIdentification, .consistency]
  identifier := ["WebOnt-Thing-004"]
  creator := ["Jeremy J. Carroll"]
  description := ["The extension of OWL Thing may be a singleton in OWL DL."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, false), (.RL, false)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/Thing/consistent004\" >\n\n  <owl:Ontology/>\n  <owl:Class rdf:about=\"http://www.w3.org/2002/07/owl#Thing\">\n        <owl:oneOf rdf:parseType=\"Collection\">\n            <owl:Thing rdf:about=\"#s\"/>\n        </owl:oneOf>\n  </owl:Class>\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DThing-2D005"]
  specRef := []
  issue := []

def t_WebOnt_Thing_005 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DThing-2D005"
  types := [.profileIdentification, .inconsistency]
  identifier := ["WebOnt-Thing-005"]
  creator := ["Jeremy J. Carroll"]
  description := ["The extension of OWL Thing may not be a singleton in OWL Full."]
  normativeSyntax := [.RDFXML]
  status := [.Proposed]
  semantics := [(.rdfBased, true), (.direct, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, false), (.RL, false)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/Thing/inconsistent005\" >\n\n  <owl:Ontology/>\n  <rdf:Description rdf:about=\"http://www.w3.org/2002/07/owl#Thing\">\n        <owl:oneOf rdf:parseType=\"Collection\">\n            <rdf:Description rdf:about=\"#s\"/>\n        </owl:oneOf>\n  </rdf:Description>\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DThing-2D004"]
  specRef := []
  issue := []

def t_functionality_clash : TestCase where
  iri := "http://owl.semanticweb.org/id/Functionality-2Dclash"
  types := [.profileIdentification, .inconsistency]
  identifier := ["functionality-clash"]
  creator := ["Birte Glimm"]
  description := ["The property hasAge is functional, but the individual a has two distinct hasAge fillers."]
  normativeSyntax := [.FUNCTIONAL]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.RL, true), (.EL, false), (.QL, false)]
  inputs := [⟨⟨some .premise, some .FUNCTIONAL⟩, "Prefix(:=<http://example.org/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n  Declaration(NamedIndividual(:a))\n  Declaration(DataProperty(:hasAge))\n  FunctionalDataProperty(:hasAge) \n  ClassAssertion(DataHasValue(:hasAge \"18\"^^xsd:integer) :a) \n  ClassAssertion(DataHasValue(:hasAge \"19\"^^xsd:integer) :a)\n)"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_owl2_rl_anonymous_individual : TestCase where
  iri := "http://owl.semanticweb.org/id/Owl2-2Drl-2Danonymous-2Dindividual"
  types := [.profileIdentification, .consistency]
  identifier := ["owl2-rl-anonymous-individual"]
  creator := ["Zhe Wu"]
  description := ["OWL 2 RL allows anonymous individual."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.RL, true), (.EL, false), (.QL, false)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:j.0=\"http://owl2.test/rules#\">\n  <owl:Ontology />\n  <owl:ObjectProperty rdf:about=\"http://owl2.test/rules#op\"/>\n  <owl:NamedIndividual rdf:about=\"http://owl2.test/rules#I\"/>\n  <owl:NamedIndividual>\n    <j.0:op rdf:resource=\"http://owl2.test/rules#I\"/>\n  </owl:NamedIndividual>\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_I4_6_005_Direct : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI4.6-2D005-2DDirect"
  types := [.profileIdentification, .positiveEntailment, .consistency]
  identifier := ["WebOnt-I4.6-005-Direct"]
  creator := ["Jeremy J. Carroll", "Mike Smith"]
  description := ["Under the direct semantics, test WebOnt-I4.6-005 must be treated as a positive entailment test because the direct semantics ignore annotations in the conclusion ontology."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨some .conclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I4.6/nonconclusions005\" >\n    <owl:Ontology/>\n    <owl:Class rdf:ID=\"C2\">\n       <rdfs:comment>An example class.</rdfs:comment>\n    </owl:Class>\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I4.6/premises005\" >\n    <owl:Ontology/>\n    <owl:Class rdf:about=\"nonconclusions005#C1\">\n       <rdfs:comment>An example class.</rdfs:comment>\n       <owl:equivalentClass>\n           <owl:Class rdf:about=\"nonconclusions005#C2\"/>\n       </owl:equivalentClass>\n    </owl:Class>\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI4.6-2D005"]
  specRef := []
  issue := []

def t_WebOnt_I4_6_005 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI4.6-2D005"
  types := [.profileIdentification, .negativeEntailment, .consistency]
  identifier := ["WebOnt-I4.6-005"]
  creator := ["Jeremy J. Carroll"]
  description := ["<code>owl:equivalentClass</code> is not related to annotations on classes."]
  normativeSyntax := [.RDFXML]
  status := [.Proposed]
  semantics := [(.rdfBased, true), (.direct, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨some .nonConclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I4.6/nonconclusions005\" >\n    <owl:Ontology/>\n    <owl:Class rdf:ID=\"C2\">\n       <rdfs:comment>An example class.</rdfs:comment>\n    </owl:Class>\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/I4.6/premises005\" >\n    <owl:Ontology/>\n    <owl:Class rdf:about=\"nonconclusions005#C1\">\n       <rdfs:comment>An example class.</rdfs:comment>\n       <owl:equivalentClass>\n           <owl:Class rdf:about=\"nonconclusions005#C2\"/>\n       </owl:equivalentClass>\n    </owl:Class>\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DI4.6-2D005-2DDirect"]
  specRef := []
  issue := []

/-- the sample as a repository -/
def sampleRepo : List TestCase := [t_bnode2somevaluesfrom, t_WebOnt_Nothing_001, t_string_integer_clash, t_WebOnt_I4_6_004, t_WebOnt_I5_8_007, t_WebOnt_I5_8_001, t_WebOnt_imports_011, t_WebOnt_Thing_004, t_WebOnt_Thing_005, t_functionality_clash, t_owl2_rl_anonymous_individual, t_WebOnt_I4_6_005_Direct, t_WebOnt_I4_6_005]

/-! ## Checks against the test-case format (Section 3.2) -/

/-- Every sampled test satisfies the constraints of the test ontology (Section 3.2.14 read on data). -/
theorem sample_wf : sampleRepo.all TestCase.wfB = true := by decide

/-- Sections 3.2.4 - 3.2.6: each sampled approved test makes one assertion per semantics, species DL,
and profile. -/
theorem sample_approved_complete : (approvedRepository sampleRepo).all TestCase.completeB = true := by decide

/-- Section 3.2.5: every sampled test is a Full test ("This should be the case for all tests"). -/
theorem sample_full : sampleRepo.all TestCase.fullB = true := by decide

/-- Section 3.2.4: the alternative-semantics pairs in the sample are symmetric and each test has a
partner for the semantics it does not apply to. -/
theorem sample_alternatives_wf : alternativesWfB sampleRepo = true := by decide

/-- Section 3.2.4 vs 3.3: restricted to the approved tests (the repository), a test whose alternative is
only PROPOSED has no partner in the repository: the approved repository is not closed under the
requirement of Section 3.2.4. -/
theorem sample_approved_alternatives_dangling :
    alternativesWfB (approvedRepository sampleRepo) = false := by decide

theorem sample_repo_size :
    sampleRepo.length = 13 ∧ (approvedRepository sampleRepo).length = 11 := by decide

/-- Section 3.1.2.1: "In all entailment tests, the ontologies ... are consistent. Therefore, all
entailment tests are also consistency tests": the type closure makes this so. -/
theorem entailment_tests_are_consistency_tests :
    t_bnode2somevaluesfrom.hasType .consistency = true ∧
    t_bnode2somevaluesfrom.hasType .profileIdentification = true ∧
    t_WebOnt_I4_6_004.hasType .consistency = true ∧
    t_WebOnt_I4_6_004.hasType .negativeEntailment = true ∧
    t_WebOnt_I4_6_004.hasType .inconsistency = false := by decide

/-- Section 3.1.1.1: a test that is only typed as an inconsistency test is also a profile
identification test (and not a consistency test). -/
theorem inconsistency_is_profile_identification :
    t_WebOnt_Nothing_001.hasType .profileIdentification = true ∧
    t_WebOnt_Nothing_001.hasType .consistency = false := by decide

/-- Section 3.2.6: the positive EL assertion of `bnode2somevaluesfrom` forces species DL; the two negative
assertions are about QL and RL. -/
theorem bnode_profiles :
    t_bnode2somevaluesfrom.profile.lookup .EL = some true ∧
    t_bnode2somevaluesfrom.profile.lookup .QL = some false ∧
    t_bnode2somevaluesfrom.species.lookup .DL = some true := by decide

/-- Section 3.2.4: the Direct-only test `Thing-004` is not applicable under the RDF-Based Semantics,
and names `Thing-005` as its alternative. -/
theorem thing004_direct_only :
    t_WebOnt_Thing_004.applies .direct = true ∧ t_WebOnt_Thing_004.applies .rdfBased = false ∧
    t_WebOnt_Thing_004.alternative = [t_WebOnt_Thing_005.iri] ∧
    t_WebOnt_Thing_005.alternative = [t_WebOnt_Thing_004.iri] ∧
    t_WebOnt_Thing_005.applies .rdfBased = true := by decide

/-- Section 3.2.7: the sampled test with an imported ontology satisfies the import constraints. -/
theorem imports011_wf :
    t_WebOnt_imports_011.imported.length = 1 ∧ t_WebOnt_imports_011.imported.all ImportedOntology.wfB = true ∧
    t_WebOnt_imports_011.wfB = true := by decide

/-- Section 3.4: the EXTRACREDIT sample is in the repository but implementors are not expected to
pass it; the PROPOSED ones are not in the repository. -/
theorem status_checks :
    t_WebOnt_I5_8_001.status = [.Extracredit] ∧
    (t_WebOnt_I5_8_001.status.any Status.inRepository) = true ∧
    (t_WebOnt_I5_8_001.status.any Status.expectedToPass) = false ∧
    (t_WebOnt_Thing_005.status.any Status.inRepository) = false := by decide

/-- Section 3.2.1: each purpose-and-syntax property of the sample is below `:inputOntology` and its
two parents (`rdfXmlPremiseOntology ⊑ premiseOntology`, `rdfXmlPremiseOntology ⊑ rdfXmlInputOntology`). -/
theorem rdfXmlPremise_hierarchy :
    (InputProp.le ⟨some .premise, some .RDFXML⟩ ⟨some .premise, none⟩ &&
     InputProp.le ⟨some .premise, some .RDFXML⟩ ⟨none, some .RDFXML⟩ &&
     InputProp.le ⟨some .premise, some .RDFXML⟩ ⟨none, none⟩) = true ∧
    InputProp.le ⟨some .premise, some .RDFXML⟩ ⟨some .conclusion, none⟩ = false := by decide

/-- Section 3.2.1: `Disjoint` input syntaxes: the same text given as a functional-style and an RDF/XML
input of one test violates the disjointness axiom. -/
theorem disjointness_violation :
    inputsDisjoint [⟨⟨some .premise, some .FUNCTIONAL⟩, "x"⟩, ⟨⟨some .premise, some .RDFXML⟩, "x"⟩] = false ∧
    inputsDisjoint [⟨⟨some .premise, some .FUNCTIONAL⟩, "x"⟩, ⟨⟨some .premise, some .RDFXML⟩, "y"⟩] = true := by decide

/-- A test with a profile assertion but no DL species violates the profile axiom (3.2.6). -/
theorem profile_requires_dl :
    ({ t_bnode2somevaluesfrom with species := [(.FULL, true)] } : TestCase).wfB = false := by decide

/-- A test typed both as consistency and inconsistency test violates `DisjointClasses`. -/
theorem cons_incons_disjoint :
    ({ t_WebOnt_Nothing_001 with types := [.consistency, .inconsistency] } : TestCase).wfB = false := by decide

/-- A positive entailment test without a conclusion violates the min-cardinality axiom. -/
theorem entailment_needs_conclusion :
    ({ t_bnode2somevaluesfrom with inputs := [] } : TestCase).wfB = false := by decide

/-- Section 4: the inconsistent ontology document. -/
theorem oin_document :
    inconsistentOntologyFS.subClassOfAxioms = [("owl:Thing", "owl:Nothing")] ∧
    inconsistentOntologyFS.ontologyIRI = "http://example.com/inconsistentOntology" := ⟨rfl, rfl⟩

/-! ## A concrete instance of the parameters

Three documents: `oin` (functional-style, parses to the inconsistent structure), `top` (RDF/XML,
consistent), `other` (OWL/XML, consistent).  This is not a model of OWL 2: it only shows that the
parameter structure and the hypotheses `Hyp` are satisfiable, so the theorems are not vacuous. -/

inductive ToyDoc | oin | top | other
  deriving DecidableEq, Repr

def toyWorld : World where
  Doc := ToyDoc
  Struct := Bool
  Graph := Bool
  Term := Nat
  Dt := Unit
  Interp := fun _ => Unit
  ser := fun | .oin => .functional | .top => .rdfXml | .other => .owlXml
  isRdfDoc := fun d => d = .top
  xsdValid := fun d => d = .other
  fullNonRdf := fun _ => True
  rdfGraph := fun | .top => some true | _ => none
  canonicalParse := fun | .oin => some false | _ => some true
  restrictions := fun _ => True
  inProfile := fun _ _ => True
  structToGraph := id
  models := fun s _ o => match s, o with | .direct, o => o = true | .rdfBased, o => o = true
  structEquiv := (· = ·)
  serializableRdfXml := fun _ => True
  owl2Dt := fun _ => True
  profileDt := fun _ _ => True
  dtUsed := fun _ _ => False
  docTerms := fun _ => [0, 1]
  substitute := fun d _ => d
  foDerives := fun g₁ g₂ => g₁ = true → g₂ = true
  pr1Constraints := fun _ _ => True
  docOf := fun _ _ => .top
  oinDoc := .oin

theorem toy_hyp : Hyp toyWorld where
  oin_inconsistent := by
    intro s
    cases s
    · exact ⟨false, rfl, by rintro ⟨_, h⟩; cases h⟩
    · exact ⟨false, rfl, by rintro ⟨_, h⟩; cases h⟩
  oin_conforms := by
    intro c
    cases c with
    | full => exact trivial
    | dl => exact ⟨(by intro h; cases h), false, rfl, trivial⟩
    | prof p => exact ⟨false, rfl, trivial⟩
  oin_valid := by
    intro s
    cases s
    · exact ⟨false, rfl, trivial⟩
    · exact ⟨false, rfl⟩
  structEquiv_equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  profileDt_sub := fun _ _ _ => trivial
  profile_dt := fun _ _ _ _ _ _ h => h.elim
  pr1 := by
    intro o₁ o₂ _ _ _
    constructor
    · intro h; exact fun a => h () a
    · intro h _ a; exact h a

theorem toy_compat : Compat toyWorld where
  nonRdfFull := fun _ _ _ => trivial
  nonRdfProfileDL := by
    intro p d hr h
    cases d
    · exact ⟨(by intro h; cases h), false, rfl, trivial⟩
    · cases hr
    · exact ⟨fun _ => rfl, true, rfl, trivial⟩

/-- Section 3.1.2.3 on the toy instance: the consistent document `top` does not entail `Oin`. -/
theorem toy_top_nonEntails_oin : toyWorld.nonEntailsDocs .direct .top .oin :=
  consistent_nonEntails_oin toy_hyp .direct ⟨true, rfl, ⟨(), rfl⟩⟩

/-- Section 3.1.2.4 on the toy instance: `oin` entails itself and is inconsistent. -/
theorem toy_oin_entails_oin : toyWorld.entailsDocs .direct .oin .oin :=
  inconsistent_entails_oin toy_hyp .direct (toy_hyp.oin_inconsistent .direct)

/-- Section 2.1.1 relations on the toy instance: the RDF/XML document `top` is a Full and a DL and
an EL document, and `top` is a DL document via the generic monotonicity theorem. -/
theorem toy_top_classes :
    toyWorld.Conforms (.prof .EL) .top ∧ toyWorld.Conforms .dl .top ∧ toyWorld.Conforms .full .top :=
  ⟨⟨⟨rfl, true, rfl, trivial⟩, true, rfl, trivial⟩, ⟨rfl, true, rfl, trivial⟩, rfl⟩

theorem toy_top_el_dl : toyWorld.Conforms .dl .top :=
  conforms_mono toy_compat (c := .prof .EL) (c' := .dl) rfl toy_top_classes.1

/-- A checker on the toy instance and its conformance. -/
def toyRun : ToyDoc → ToyDoc → Result
  | .oin, _ => .True
  | _, .oin => .False
  | _, _ => .True

def toyChecker : Checker toyWorld where
  tool := { docClass := .dl, sem := .direct, accepts := fun _ => True, publishes := fun _ => False,
            publish := fun _ _ => none }
  run := toyRun
  limitExceeded := fun _ => False
  supportsDt := fun _ => True
  parseFails := fun _ => False
  sufficientResources := fun _ _ => True

theorem toyChecker_must : toyChecker.MustConformant DocClass.checkerInput .dl := by
  refine ⟨⟨trivial, fun ⟨_, h⟩ => h.elim⟩, ?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ h; rcases h with h | h <;> exact h.elim
  · intro d₁ d₂ h
    rcases h with ⟨_, a, _⟩ | ⟨_, a, _⟩ | h | h
    · exact a.elim
    · exact a.elim
    · exact h.elim
    · exact h.elim
  · intro d₁ d₂ h; exact absurd trivial h
  · intro d₁ d₂ ⟨_, _, _, _⟩
    cases d₁ <;> cases d₂ <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      first
      | (cases h; done)
      | exact ⟨_, _, rfl, rfl, fun _ h => by first | exact h | cases h⟩
      | exact ⟨_, _, rfl, rfl, fun hh => by have := hh () rfl; cases this⟩

end Owl2Verify.SemWeb.Full.OwlConformance
