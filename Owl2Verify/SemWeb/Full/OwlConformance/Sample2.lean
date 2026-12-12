/-
  OWL 2 Conformance: second sample of test cases (completion pass, December 2026), transcribed by a
  script from the repository export `all.rdf` (https://www.w3.org/2009/11/owl-test/all.rdf), with the
  same conventions as `Sample.lean` (negative property assertions are the `false` entries).

  Chosen to cover what the first sample does not: a test with two normative syntaxes
  (`FS2RDF-same-individual-2-ar`), an approved test asserted not to be OWL 2 DL but applicable under
  the Direct Semantics (`rdfbased-sem-class-nothing-ext`), a test without status whose input uses
  the syntax-only property `:rdfXmlInputOntology` and an imported ontology (`WebOnt-imports-013`),
  and the two further approved tests whose alternative-semantics partner is only proposed (review
  NOWLS-45: `WebOnt-equivalentClass-008-Direct`, `WebOnt-miscellaneous-302-Direct`, with partners).
-/
import Owl2Verify.SemWeb.Full.OwlConformance.TestCases

namespace Owl2Verify.SemWeb.Full.OwlConformance

def t_FS2RDF_same_individual_2_ar : TestCase where
  iri := "http://owl.semanticweb.org/id/FS2RDF-2Dsame-2Dindividual-2D2-2Dar"
  types := [.profileIdentification, .consistency]
  identifier := ["FS2RDF-same-individual-2-ar"]
  creator := ["Alan Ruttenberg"]
  description := ["Functional syntax to RDFXML translation of ontology consisting of a 2 argument SameIndividual"]
  normativeSyntax := [.FUNCTIONAL, .RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.RL, true), (.QL, false)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:xsd=\"http://www.w3.org/2001/XMLSchema#\"\n    xmlns=\"http://example.org/\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\">\n  <owl:Ontology/>\n  <rdf:Description rdf:about=\"http://example.org/a\">\n    <owl:sameAs rdf:resource=\"http://example.org/b\"/>\n  </rdf:Description>\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .FUNCTIONAL⟩, "Prefix(: = <http://example.org/>)\n Ontology(\n SameIndividual( :a :b ))"⟩]
  imported := []
  alternative := []
  specRef := ["http://www.w3.org/TR/owl2-mapping-to-rdf/"]
  issue := []

def t_rdfbased_sem_class_nothing_ext : TestCase where
  iri := "http://owl.semanticweb.org/id/Rdfbased-2Dsem-2Dclass-2Dnothing-2Dext"
  types := [.profileIdentification, .inconsistency]
  identifier := ["rdfbased-sem-class-nothing-ext"]
  creator := ["Michael Schneider", "Kai Mainzer"]
  description := ["The extension of the vocabulary class owl:Nothing is empty."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, false)]
  profile := [(.EL, false), (.QL, false), (.RL, false)]
  inputs := [⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:xsd=\"http://www.w3.org/2001/XMLSchema#\"\n    xmlns:ex=\"http://www.example.org#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\">\n  <owl:Nothing rdf:about=\"http://www.example.org#x\"/>\n</rdf:RDF>"⟩]
  imported := []
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_imports_013 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Dimports-2D013"
  types := [.profileIdentification]
  identifier := ["WebOnt-imports-013"]
  creator := ["Jeremy J. Carroll"]
  description := ["In OWL DL, an imported ontology must have type owl:Ontology to be in DL.  In OWL 2 it is treated as an include."]
  normativeSyntax := [.RDFXML]
  status := []
  semantics := [(.direct, true), (.rdfBased, true)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨none, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/imports/main013\" >\n\n   <owl:Ontology>\n     <owl:imports rdf:resource=\"imports013\"/>\n   </owl:Ontology>\n\n</rdf:RDF>"⟩]
  imported := [{ iri := "http://owl.semanticweb.org/id/WebOnt-2Dimports-2D013-2Dimport-2Dimports013", importedOntologyIRI := ["http://www.w3.org/2002/03owlt/imports/imports013"], inputs := [⟨⟨none, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/imports/imports013\" >\n   \n   <owl:Class rdf:ID=\"c\" />\n\n</rdf:RDF>"⟩], normativeSyntax := [.RDFXML] }]
  alternative := []
  specRef := []
  issue := []

def t_WebOnt_equivalentClass_008_Direct : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DequivalentClass-2D008-2DDirect"
  types := [.profileIdentification, .positiveEntailment, .consistency]
  identifier := ["WebOnt-equivalentClass-008-Direct"]
  creator := ["Jeremy J. Carroll", "Mike Smith"]
  description := ["A version of WebOnt-equivalentClass-008 modified for the Direct Semantics, under which annotations in the entailed ontology are ignored."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨some .conclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n xmlns:first=\"http://www.w3.org/2002/03owlt/equivalentClass/premises008#\"\n xml:base=\"http://www.w3.org/2002/03owlt/equivalentClass/nonconclusions008\" >\n   <owl:Ontology/>\n   <owl:Class rdf:about=\"premises008#c2\">\n     <first:annotate>description of c1</first:annotate>\n   </owl:Class>\n   <owl:AnnotationProperty rdf:about=\"premises008#annotate\" />\n\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n  xmlns:first=\"http://www.w3.org/2002/03owlt/equivalentClass/premises008#\" \n    xml:base=\"http://www.w3.org/2002/03owlt/equivalentClass/premises008\" >\n\n   <owl:Ontology/>\n   <owl:Class rdf:ID=\"c1\">\n     <owl:equivalentClass>\n       <owl:Class rdf:ID=\"c2\"/>\n     </owl:equivalentClass>\n     <first:annotate>description of c1</first:annotate>\n   </owl:Class>\n\n   <owl:AnnotationProperty rdf:ID=\"annotate\" />\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DequivalentClass-2D008"]
  specRef := []
  issue := []

def t_WebOnt_equivalentClass_008 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DequivalentClass-2D008"
  types := [.profileIdentification, .negativeEntailment, .consistency]
  identifier := ["WebOnt-equivalentClass-008"]
  creator := ["Jeremy J. Carroll"]
  description := ["Annotation properties refer to a class instance. equivalentClass refers to the class extension."]
  normativeSyntax := [.RDFXML]
  status := [.Proposed]
  semantics := [(.rdfBased, true), (.direct, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, true)]
  inputs := [⟨⟨some .nonConclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n xmlns:first=\"http://www.w3.org/2002/03owlt/equivalentClass/premises008#\"\n xml:base=\"http://www.w3.org/2002/03owlt/equivalentClass/nonconclusions008\" >\n   <owl:Ontology/>\n   <owl:Class rdf:about=\"premises008#c2\">\n     <first:annotate>description of c1</first:annotate>\n   </owl:Class>\n   <owl:AnnotationProperty rdf:about=\"premises008#annotate\" />\n\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n  xmlns:first=\"http://www.w3.org/2002/03owlt/equivalentClass/premises008#\" \n    xml:base=\"http://www.w3.org/2002/03owlt/equivalentClass/premises008\" >\n\n   <owl:Ontology/>\n   <owl:Class rdf:ID=\"c1\">\n     <owl:equivalentClass>\n       <owl:Class rdf:ID=\"c2\"/>\n     </owl:equivalentClass>\n     <first:annotate>description of c1</first:annotate>\n   </owl:Class>\n\n   <owl:AnnotationProperty rdf:ID=\"annotate\" />\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2DequivalentClass-2D008-2DDirect"]
  specRef := []
  issue := []

def t_WebOnt_miscellaneous_302_Direct : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Dmiscellaneous-2D302-2DDirect"
  types := [.profileIdentification, .positiveEntailment, .consistency]
  identifier := ["WebOnt-miscellaneous-302-Direct"]
  creator := ["Jeremy J. Carroll", "Mike Smith"]
  description := ["A version of WebOnt-miscellaneous-302 applicable under the Direct Semantics, in which the annotation in the entailed ontology is not considered."]
  normativeSyntax := [.RDFXML]
  status := [.Approved]
  semantics := [(.direct, true), (.rdfBased, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, false)]
  inputs := [⟨⟨some .conclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:first=\"http://www.w3.org/2002/03owlt/miscellaneous/premises302#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/miscellaneous/nonconclusions302\" >\n\n<owl:Ontology/>\n\n<owl:AnnotationProperty rdf:about=\"premises302#prop\" />\n\n<owl:Thing rdf:about=\"premises302#a\">\n   <first:prop>bar</first:prop>\n</owl:Thing>\n\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:first=\"http://www.w3.org/2002/03owlt/miscellaneous/premises302#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/miscellaneous/premises302\" >\n\n<owl:Ontology/>\n<owl:AnnotationProperty rdf:ID=\"prop\" />\n<owl:Thing rdf:about=\"#a\">\n   <first:prop>foo</first:prop>\n</owl:Thing>\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Dmiscellaneous-2D302"]
  specRef := []
  issue := []

def t_WebOnt_miscellaneous_302 : TestCase where
  iri := "http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Dmiscellaneous-2D302"
  types := [.profileIdentification, .negativeEntailment, .consistency]
  identifier := ["WebOnt-miscellaneous-302"]
  creator := ["Jeremy J. Carroll"]
  description := ["Annotations participate a little in the semantics."]
  normativeSyntax := [.RDFXML]
  status := [.Proposed]
  semantics := [(.rdfBased, true), (.direct, false)]
  species := [(.FULL, true), (.DL, true)]
  profile := [(.EL, true), (.QL, true), (.RL, false)]
  inputs := [⟨⟨some .nonConclusion, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:first=\"http://www.w3.org/2002/03owlt/miscellaneous/premises302#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/miscellaneous/nonconclusions302\" >\n\n<owl:Ontology/>\n\n<owl:AnnotationProperty rdf:about=\"premises302#prop\" />\n\n<owl:Thing rdf:about=\"premises302#a\">\n   <first:prop>bar</first:prop>\n</owl:Thing>\n\n</rdf:RDF>"⟩, ⟨⟨some .premise, some .RDFXML⟩, "<rdf:RDF\n    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n    xmlns:first=\"http://www.w3.org/2002/03owlt/miscellaneous/premises302#\"\n    xml:base=\"http://www.w3.org/2002/03owlt/miscellaneous/premises302\" >\n\n<owl:Ontology/>\n<owl:AnnotationProperty rdf:ID=\"prop\" />\n<owl:Thing rdf:about=\"#a\">\n   <first:prop>foo</first:prop>\n</owl:Thing>\n\n</rdf:RDF>"⟩]
  imported := []
  alternative := ["http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Dmiscellaneous-2D302-2DDirect"]
  specRef := []
  issue := []

/-- the second sample as a repository -/
def sampleRepo2 : List TestCase := [t_FS2RDF_same_individual_2_ar, t_rdfbased_sem_class_nothing_ext, t_WebOnt_imports_013, t_WebOnt_equivalentClass_008_Direct, t_WebOnt_equivalentClass_008, t_WebOnt_miscellaneous_302_Direct, t_WebOnt_miscellaneous_302]

/-! ## Checks on the second sample -/

/-- Every test of the second sample satisfies the constraints of the test ontology (Section 3.2). -/
theorem sample2_wf : sampleRepo2.all TestCase.wfB = true := by decide +kernel

/-- Section 3.2.4 within the second sample (each Direct-only test has its RDF-Based partner and
conversely; the pairs are symmetric). -/
theorem sample2_alternatives_wf : alternativesWfB sampleRepo2 = true := by decide

/-- Sections 3.2.4 - 3.2.6: the approved tests of the second sample make one assertion per semantics,
for species DL, and per profile. -/
theorem sample2_approved_complete :
    (approvedRepository sampleRepo2).all TestCase.completeB = true := by decide

/-- Section 3.2.3: `FS2RDF-same-individual-2-ar` has two normative syntaxes, and both of its premise
inputs (functional-style and RDF/XML) are normative. -/
theorem fs2rdf_two_normative :
    t_FS2RDF_same_individual_2_ar.normativeSyntax = [.FUNCTIONAL, .RDFXML] ∧
    (t_FS2RDF_same_individual_2_ar.normativeWith .premise).length = 2 ∧
    t_FS2RDF_same_individual_2_ar.specRef = ["http://www.w3.org/TR/owl2-mapping-to-rdf/"] := by decide

/-- Observation 17: an approved test whose input is asserted NOT to be an OWL 2 DL document, and
which is nevertheless asserted applicable under the Direct Semantics (89 approved tests of the export
are like this). -/
theorem nothing_ext_direct_nonDL :
    t_rdfbased_sem_class_nothing_ext.status = [.Approved] ∧
    t_rdfbased_sem_class_nothing_ext.applies .direct = true ∧
    t_rdfbased_sem_class_nothing_ext.species.contains (.DL, false) = true ∧
    t_rdfbased_sem_class_nothing_ext.hasType .inconsistency = true := by decide

/-- Section 3.2.1: a test whose only input uses the syntax-only property `:rdfXmlInputOntology`
(purpose unspecified, "pure syntactic tests"); it has no status, so it is not in the approved
repository, and it is only a profile identification test. -/
theorem imports013_shape :
    t_WebOnt_imports_013.inputs.map (·.prop) = [⟨none, some .RDFXML⟩] ∧
    t_WebOnt_imports_013.status = [] ∧
    approvedRepository [t_WebOnt_imports_013] = [] ∧
    t_WebOnt_imports_013.hasType .consistency = false ∧
    t_WebOnt_imports_013.imported.all ImportedOntology.wfB = true := by decide

end Owl2Verify.SemWeb.Full.OwlConformance
