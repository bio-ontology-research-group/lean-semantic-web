/-
  OWL 2 Conformance, Section 3 (test cases): test types, the test case format (the test ontology
  of Section 3.2.14 as data and as checkable constraints), repositories, the approval process
  (Sections 3.3 - 3.5), and what each test type asserts of a conformant entailment checker
  (Sections 3.1.1, 3.1.2).
-/
import Owl2Verify.SemWeb.Full.OwlConformance.Conformance

namespace Owl2Verify.SemWeb.Full.OwlConformance

/-! ## Vocabulary of the test ontology -/

/-- Purpose of an input ontology: the subproperties `:premiseOntology`, `:conclusionOntology`,
`:nonConclusionOntology` of `:inputOntology` (Section 3.2.1). -/
inductive Purpose | premise | conclusion | nonConclusion
  deriving DecidableEq, Repr, BEq

/-- Section 3.2.5: the individuals `:FULL` and `:DL` of the `:species` property. -/
inductive Species | DL | FULL
  deriving DecidableEq, Repr, BEq

/-- Section 3.2.8: "The status might thus be PROPOSED, APPROVED, REJECTED, or EXTRACREDIT." -/
inductive Status | Proposed | Approved | Rejected | Extracredit
  deriving DecidableEq, Repr, BEq

/-- Section 3.2.2: the subclasses of `:TestCase` (`:TestCase` itself is every test). -/
inductive TestType
  | profileIdentification | syntaxTranslation | consistency | inconsistency
  | positiveEntailment | negativeEntailment
  deriving DecidableEq, Repr, BEq

/-- Section 3.2.2: the asserted `SubClassOf` axioms among test types, as the list of every type a
type is a subclass of (reflexive-transitive).  `ConsistencyTest ⊑ ProfileIdentificationTest`,
`InconsistencyTest ⊑ ProfileIdentificationTest`, `PositiveEntailmentTest ⊑ ConsistencyTest`,
`NegativeEntailmentTest ⊑ ConsistencyTest`, `SyntaxTranslationTest ⊑ TestCase`. -/
def TestType.supers : TestType → List TestType
  | .profileIdentification => [.profileIdentification]
  | .syntaxTranslation => [.syntaxTranslation]
  | .consistency => [.consistency, .profileIdentification]
  | .inconsistency => [.inconsistency, .profileIdentification]
  | .positiveEntailment => [.positiveEntailment, .consistency, .profileIdentification]
  | .negativeEntailment => [.negativeEntailment, .consistency, .profileIdentification]

/-! ## The test ontology as data (Sections 3.2.1 - 3.2.14) -/

/-- Property expressions of the test ontology (`:p` and `ObjectInverseOf(:p)`). -/
inductive OPE | name (n : String) | inv (n : String)
  deriving DecidableEq, Repr

/-- Class expressions used in the test ontology. -/
inductive CE
  | cls (n : String)
  | dataMin (k : Nat) (p : String)
  | objMin (k : Nat) (p : String)
  | objExact (k : Nat) (p : String)
  | hasValue (p : String) (i : String)
  | someValuesFrom (p : OPE) (c : CE)
  | inter (a b : CE)
  | compl (c : CE)
  | oneOf (is : List String)
  deriving DecidableEq, Repr

/-- Axioms occurring in the test ontology, in the functional-style syntax of Section 3.2. -/
inductive Ax
  | declClass (n : String)
  | declObjProp (n : String)
  | declDataProp (n : String)
  | subClassOf (a b : CE)
  | subDataProp (a b : String)
  | disjointClasses (l : List String)
  | disjointDataProps (l : List String)
  | dataPropRange (p r : String)
  | objPropRange (p : String) (c : CE)
  | functionalObjProp (p : String)
  | symmetricObjProp (p : String)
  | differentInds (l : List String)
  | classAssertion (c i : String)
  deriving DecidableEq, Repr

open Ax CE in
/-- Section 3.2.1 (Input Ontologies). -/
def ax321 : List Ax := [
  declDataProp "inputOntology", dataPropRange "inputOntology" "xsd:string",
  declDataProp "premiseOntology", declDataProp "conclusionOntology", declDataProp "nonConclusionOntology",
  subDataProp "premiseOntology" "inputOntology", subDataProp "conclusionOntology" "inputOntology",
  subDataProp "nonConclusionOntology" "inputOntology",
  declDataProp "fsInputOntology", declDataProp "owlXmlInputOntology", declDataProp "rdfXmlInputOntology",
  subDataProp "fsInputOntology" "inputOntology", subDataProp "owlXmlInputOntology" "inputOntology",
  subDataProp "rdfXmlInputOntology" "inputOntology",
  disjointDataProps ["fsInputOntology", "owlXmlInputOntology", "rdfXmlInputOntology"]]

open Ax CE in
/-- Section 3.2.2 (Type). -/
def ax322 : List Ax := [
  declClass "TestCase", declClass "ProfileIdentificationTest", declClass "SyntaxTranslationTest",
  declClass "ConsistencyTest", declClass "InconsistencyTest", declClass "PositiveEntailmentTest",
  declClass "NegativeEntailmentTest",
  subClassOf (cls "ProfileIdentificationTest") (cls "TestCase"),
  subClassOf (cls "SyntaxTranslationTest") (cls "TestCase"),
  subClassOf (cls "ConsistencyTest") (cls "ProfileIdentificationTest"),
  subClassOf (cls "InconsistencyTest") (cls "ProfileIdentificationTest"),
  subClassOf (cls "PositiveEntailmentTest") (cls "ConsistencyTest"),
  subClassOf (cls "NegativeEntailmentTest") (cls "ConsistencyTest"),
  subClassOf (cls "ConsistencyTest") (dataMin 1 "premiseOntology"),
  subClassOf (cls "InconsistencyTest") (dataMin 1 "premiseOntology"),
  subClassOf (cls "PositiveEntailmentTest") (dataMin 1 "conclusionOntology"),
  subClassOf (cls "NegativeEntailmentTest") (dataMin 1 "nonConclusionOntology"),
  disjointClasses ["ConsistencyTest", "InconsistencyTest"]]

open Ax CE in
/-- Section 3.2.3 (Normative Syntax). -/
def ax323 : List Ax := [
  declClass "Syntax", classAssertion "Syntax" "RDFXML", classAssertion "Syntax" "FUNCTIONAL",
  classAssertion "Syntax" "OWLXML", differentInds ["RDFXML", "FUNCTIONAL", "OWLXML"],
  declObjProp "normativeSyntax", objPropRange "normativeSyntax" (cls "Syntax"),
  subClassOf (cls "TestCase") (objMin 1 "normativeSyntax")]

open Ax CE in
/-- Section 3.2.4 (Applicable Semantics). -/
def ax324 : List Ax := [
  declObjProp "semantics", differentInds ["DIRECT", "RDF-BASED"],
  objPropRange "semantics" (oneOf ["DIRECT", "RDF-BASED"]),
  declObjProp "alternativeSemanticsTest", functionalObjProp "alternativeSemanticsTest",
  symmetricObjProp "alternativeSemanticsTest",
  subClassOf (inter (cls "TestCase") (compl (hasValue "semantics" "RDF-BASED")))
    (someValuesFrom (.name "alternativeSemanticsTest") (hasValue "semantics" "RDF-BASED")),
  subClassOf (inter (cls "TestCase") (compl (hasValue "semantics" "DIRECT")))
    (someValuesFrom (.name "alternativeSemanticsTest") (hasValue "semantics" "DIRECT"))]

open Ax CE in
/-- Section 3.2.5 (Species), exactly as printed there: every test has species `:FULL`. -/
def ax325 : List Ax := [
  declObjProp "species", objPropRange "species" (oneOf ["DL", "FULL"]),
  differentInds ["DL", "FULL"], subClassOf (cls "TestCase") (hasValue "species" "FULL")]

open Ax CE in
/-- Section 3.2.6 (Profiles). -/
def ax326 : List Ax := [
  declObjProp "profile", objPropRange "profile" (oneOf ["EL", "QL", "RL"]),
  differentInds ["EL", "QL", "RL"],
  subClassOf (someValuesFrom (.name "profile") (oneOf ["EL", "QL", "RL"])) (hasValue "species" "DL")]

open Ax CE in
/-- Section 3.2.7 (Imported Ontologies). -/
def ax327 : List Ax := [
  declObjProp "importedOntology", declObjProp "importedOntologyIRI",
  subClassOf (someValuesFrom (.inv "importedOntology") (cls "TestCase"))
    (inter (objExact 1 "importedOntologyIRI") (inter (dataMin 1 "inputOntology") (objMin 1 "normativeSyntax")))]

open Ax CE in
/-- Section 3.2.8 (Status). -/
def ax328 : List Ax := [
  declObjProp "status", functionalObjProp "status",
  objPropRange "status" (oneOf ["Proposed", "Approved", "Rejected", "Extracredit"]),
  differentInds ["Proposed", "Approved", "Rejected", "Extracredit"]]

open Ax CE in
/-- Sections 3.2.9 - 3.2.13: identifier, creator, description, specRef, issue. -/
def ax3299 : List Ax := [
  declDataProp "identifier", declDataProp "creator", declDataProp "description",
  declObjProp "specRef", declObjProp "issue"]

open Ax CE in
/-- Section 3.2.14 (Complete Test Ontology), in the order printed there (the three
`rdfs:label`/`rdfs:isDefinedBy` annotations are not axioms in this fragment). -/
def testOntology : List Ax := [
  declClass "TestCase",
  declDataProp "identifier", declDataProp "description", declDataProp "creator",
  declObjProp "specRef", declObjProp "issue",
  declDataProp "inputOntology", dataPropRange "inputOntology" "xsd:string",
  declDataProp "premiseOntology", declDataProp "conclusionOntology", declDataProp "nonConclusionOntology",
  subDataProp "premiseOntology" "inputOntology", subDataProp "conclusionOntology" "inputOntology",
  subDataProp "nonConclusionOntology" "inputOntology",
  declClass "ProfileIdentificationTest",
  subClassOf (cls "ProfileIdentificationTest") (cls "TestCase"),
  subClassOf (cls "ProfileIdentificationTest") (dataMin 1 "inputOntology"),
  declClass "SyntaxTranslationTest",
  subClassOf (cls "SyntaxTranslationTest") (cls "TestCase"),
  declClass "ConsistencyTest", declClass "InconsistencyTest",
  subClassOf (cls "ConsistencyTest") (cls "ProfileIdentificationTest"),
  subClassOf (cls "InconsistencyTest") (cls "ProfileIdentificationTest"),
  subClassOf (cls "ConsistencyTest") (dataMin 1 "premiseOntology"),
  subClassOf (cls "InconsistencyTest") (dataMin 1 "premiseOntology"),
  disjointClasses ["ConsistencyTest", "InconsistencyTest"],
  declClass "PositiveEntailmentTest",
  subClassOf (cls "PositiveEntailmentTest") (cls "ConsistencyTest"),
  subClassOf (cls "PositiveEntailmentTest") (dataMin 1 "conclusionOntology"),
  declClass "NegativeEntailmentTest",
  subClassOf (cls "NegativeEntailmentTest") (cls "ConsistencyTest"),
  subClassOf (cls "NegativeEntailmentTest") (dataMin 1 "nonConclusionOntology"),
  declObjProp "status", functionalObjProp "status",
  objPropRange "status" (oneOf ["Proposed", "Approved", "Rejected", "Extracredit"]),
  differentInds ["Proposed", "Approved", "Rejected", "Extracredit"],
  declObjProp "species", objPropRange "species" (oneOf ["DL", "FULL"]),
  differentInds ["DL", "FULL"],
  subClassOf (hasValue "species" "DL") (hasValue "species" "FULL"),
  declObjProp "profile", objPropRange "profile" (oneOf ["EL", "QL", "RL"]),
  differentInds ["EL", "QL", "RL"],
  subClassOf (someValuesFrom (.name "profile") (oneOf ["EL", "QL", "RL"])) (hasValue "species" "DL"),
  declClass "Syntax", classAssertion "Syntax" "RDFXML", classAssertion "Syntax" "FUNCTIONAL",
  classAssertion "Syntax" "OWLXML", differentInds ["RDFXML", "FUNCTIONAL", "OWLXML"],
  declObjProp "normativeSyntax", objPropRange "normativeSyntax" (cls "Syntax"),
  subClassOf (cls "TestCase") (objMin 1 "normativeSyntax"),
  declObjProp "semantics", declObjProp "alternativeSemanticsTest",
  objPropRange "semantics" (oneOf ["DIRECT", "RDF-BASED"]),
  differentInds ["DIRECT", "RDF-BASED"],
  functionalObjProp "alternativeSemanticsTest", symmetricObjProp "alternativeSemanticsTest",
  subClassOf (inter (cls "TestCase") (compl (hasValue "semantics" "RDF-BASED")))
    (someValuesFrom (.name "alternativeSemanticsTest") (hasValue "semantics" "RDF-BASED")),
  subClassOf (inter (cls "TestCase") (compl (hasValue "semantics" "DIRECT")))
    (someValuesFrom (.name "alternativeSemanticsTest") (hasValue "semantics" "DIRECT")),
  declDataProp "fsInputOntology", subDataProp "fsInputOntology" "inputOntology",
  declDataProp "owlXmlInputOntology", subDataProp "owlXmlInputOntology" "inputOntology",
  declDataProp "rdfXmlInputOntology", subDataProp "rdfXmlInputOntology" "inputOntology",
  disjointDataProps ["fsInputOntology", "owlXmlInputOntology", "rdfXmlInputOntology"],
  declObjProp "importedOntology", declObjProp "importedOntologyIRI",
  subClassOf (someValuesFrom (.inv "importedOntology") (cls "TestCase"))
    (inter (objExact 1 "importedOntologyIRI") (inter (dataMin 1 "inputOntology") (objMin 1 "normativeSyntax"))),
  declDataProp "fsPremiseOntology", declDataProp "fsConclusionOntology", declDataProp "fsNonConclusionOntology",
  subDataProp "fsPremiseOntology" "premiseOntology", subDataProp "fsPremiseOntology" "fsInputOntology",
  subDataProp "fsConclusionOntology" "conclusionOntology", subDataProp "fsConclusionOntology" "fsInputOntology",
  subDataProp "fsNonConclusionOntology" "nonConclusionOntology",
  subDataProp "fsNonConclusionOntology" "fsInputOntology",
  declDataProp "owlXmlPremiseOntology", declDataProp "owlXmlConclusionOntology",
  declDataProp "owlXmlNonConclusionOntology",
  subDataProp "owlXmlPremiseOntology" "premiseOntology", subDataProp "owlXmlPremiseOntology" "owlXmlInputOntology",
  subDataProp "owlXmlConclusionOntology" "conclusionOntology",
  subDataProp "owlXmlConclusionOntology" "owlXmlInputOntology",
  subDataProp "owlXmlNonConclusionOntology" "nonConclusionOntology",
  subDataProp "owlXmlNonConclusionOntology" "owlXmlInputOntology",
  declDataProp "rdfXmlPremiseOntology", declDataProp "rdfXmlConclusionOntology",
  declDataProp "rdfXmlNonConclusionOntology",
  subDataProp "rdfXmlPremiseOntology" "premiseOntology", subDataProp "rdfXmlPremiseOntology" "rdfXmlInputOntology",
  subDataProp "rdfXmlConclusionOntology" "conclusionOntology",
  subDataProp "rdfXmlConclusionOntology" "rdfXmlInputOntology",
  subDataProp "rdfXmlNonConclusionOntology" "nonConclusionOntology",
  subDataProp "rdfXmlNonConclusionOntology" "rdfXmlInputOntology"]

/-- the axioms of the complete ontology that are `SubClassOf`/`SubDataPropertyOf`/... counts. -/
def Ax.isSubDataProp : Ax → Bool | .subDataProp _ _ => true | _ => false

/-- Every axiom printed in Sections 3.2.1 - 3.2.4, 3.2.6 - 3.2.8 occurs in the complete ontology of
Section 3.2.14. -/
theorem excerpts_in_complete :
    (ax321 ++ ax322 ++ ax323 ++ ax324 ++ ax326 ++ ax327 ++ ax328 ++ ax3299).all
      (fun a => decide (a ∈ testOntology)) = true := by decide

/-- The complete ontology (3.2.14) restates the species axiom of Section 3.2.5 differently:
3.2.5 prints `SubClassOf(:TestCase ObjectHasValue(:species :FULL))`, 3.2.14 prints
`SubClassOf(ObjectHasValue(:species :DL) ObjectHasValue(:species :FULL))`.  Recorded as an
observation: the two axioms are not equivalent (the second does not give every test the species FULL). -/
theorem species_axiom_differs :
    (CE.cls "TestCase" |> fun c => Ax.subClassOf c (CE.hasValue "species" "FULL")) ∈ ax325 ∧
    (CE.cls "TestCase" |> fun c => Ax.subClassOf c (CE.hasValue "species" "FULL")) ∉ testOntology := by
  decide

/-- The complete ontology has 24 `SubDataPropertyOf` axioms: 3 + 3 + 18 (Sections 3.2.1, 3.2.14). -/
theorem testOntology_subDataProps :
    (testOntology.filter Ax.isSubDataProp).length = 24 := by decide

/-! ## Input ontology properties and their hierarchy (Section 3.2.1) -/

/-- The 16 data properties below `:inputOntology`: `:inputOntology` itself (no purpose, no syntax),
the three purposes, the three syntaxes, and the nine "intersection properties". -/
structure InputProp where
  purpose : Option Purpose
  form : Option Syntax
  deriving DecidableEq, Repr, BEq

/-- The property hierarchy: `p ⊑ q` iff `q` is `p` with the purpose and/or the syntax forgotten. -/
def InputProp.le (p q : InputProp) : Bool :=
  (q.purpose.isNone || q.purpose == p.purpose) && (q.form.isNone || q.form == p.form)

def Purpose.stem : Purpose → String
  | .premise => "Premise" | .conclusion => "Conclusion" | .nonConclusion => "NonConclusion"

def Syntax.stem : Syntax → String
  | .FUNCTIONAL => "fs" | .OWLXML => "owlXml" | .RDFXML => "rdfXml"

/-- The IRI fragment of the property, as in the test ontology. -/
def InputProp.name (p : InputProp) : String :=
  match p.form, p.purpose with
  | none, none => "inputOntology"
  | none, some .premise => "premiseOntology"
  | none, some .conclusion => "conclusionOntology"
  | none, some .nonConclusion => "nonConclusionOntology"
  | some f, none => f.stem ++ "InputOntology"
  | some f, some u => f.stem ++ u.stem ++ "Ontology"

/-- all sixteen properties -/
def allInputProps : List InputProp :=
  [none, some .premise, some .conclusion, some .nonConclusion].flatMap fun u =>
    [none, some .FUNCTIONAL, some .OWLXML, some .RDFXML].map fun f => ⟨u, f⟩

/-- The `SubDataPropertyOf` axioms of the test ontology (Section 3.2.14), as name pairs. -/
def declaredSub : List (String × String) :=
  testOntology.filterMap fun
    | .subDataProp a b => some (a, b)
    | _ => none

/-- reachability along `declaredSub` in at most `n` steps (fuel; the hierarchy has depth 2). -/
def reach (E : List (String × String)) : Nat → String → String → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || E.any fun e => e.1 == a && reach E n e.2 b

/-- The hierarchy `InputProp.le` is exactly the reflexive-transitive closure of the printed
`SubDataPropertyOf` axioms: validates the intersection-property reading of Section 3.2.1. -/
theorem inputProp_le_is_closure :
    allInputProps.all (fun p => allInputProps.all fun q =>
      p.le q == reach declaredSub 3 p.name q.name) = true := by decide

theorem allInputProps_length : allInputProps.length = 16 := by decide

/-! ## Test cases (Section 3.2) -/

/-- One input ontology of a test: the data property used (purpose, syntax) and its string value
(Section 3.2.1: values "are of type xsd:string"). -/
structure InputOntology where
  prop : InputProp
  text : String
  deriving DecidableEq, Repr

/-- Section 3.2.7: the auxiliary individual describing an imported ontology: `:importedOntologyIRI`,
inputs, and `:normativeSyntax`. -/
structure ImportedOntology where
  iri : String
  importedOntologyIRI : List String
  inputs : List InputOntology
  normativeSyntax : List Syntax
  deriving DecidableEq, Repr

/-- A test case description (an individual of `:TestCase` with its property assertions).
`semantics`, `species` and `profile` hold the positive (`true`) and negative (`false`) property
assertions of Sections 3.2.4 - 3.2.6. -/
structure TestCase where
  iri : String
  types : List TestType
  identifier : List String
  creator : List String
  description : List String
  normativeSyntax : List Syntax
  status : List Status
  semantics : List (Semantics × Bool)
  species : List (Species × Bool)
  profile : List (Profile × Bool)
  inputs : List InputOntology
  imported : List ImportedOntology
  alternative : List String
  specRef : List String
  issue : List String
  deriving DecidableEq, Repr

namespace TestCase

/-- membership in a test type, via the asserted subclass axioms (Section 3.2.2). -/
def hasType (tc : TestCase) (t : TestType) : Bool := tc.types.any fun u => u.supers.contains t

/-- the number of input values under data property `p` (counting subproperties). -/
def count (tc : TestCase) (p : InputProp) : Nat := (tc.inputs.filter fun i => i.prop.le p).length

/-- Section 3.2.4: a test applies under semantics `s` if it has the positive assertion. -/
def applies (tc : TestCase) (s : Semantics) : Bool := tc.semantics.contains (s, true)

/-- the syntax in which an input is read: its own, or (for the generic `:inputOntology`) the
first normative syntax. -/
def formOf (tc : TestCase) (i : InputOntology) : Syntax := i.prop.form.getD (tc.normativeSyntax.headD .RDFXML)

/-- Section 3.2.3: an input is normative when its syntax is one of the test's normative syntaxes. -/
def isNormative (tc : TestCase) (i : InputOntology) : Bool := tc.normativeSyntax.contains (tc.formOf i)

/-- normative inputs with a given purpose. -/
def normativeWith (tc : TestCase) (u : Purpose) : List InputOntology :=
  tc.inputs.filter fun i => tc.isNormative i && i.prop.le ⟨some u, none⟩

def normativeInputs (tc : TestCase) : List InputOntology := tc.inputs.filter tc.isNormative

end TestCase

/-- no contradictory positive/negative assertion pair -/
def assertionsConsistent {α : Type} [BEq α] (l : List (α × Bool)) : Bool :=
  l.all fun p => l.all fun q => !(p.1 == q.1) || p.2 == q.2

/-- Section 3.2.1: `DisjointDataProperties(:fsInputOntology :owlXmlInputOntology :rdfXmlInputOntology)`:
one value is not given under two different syntax properties. -/
def inputsDisjoint (l : List InputOntology) : Bool :=
  l.all fun i => l.all fun j =>
    i.prop.form.isNone || j.prop.form.isNone || i.prop.form == j.prop.form || !(i.text == j.text)

/-- Section 3.2.7: constraint on the auxiliary individual of an imported ontology: "ObjectExactCardinality(1
:importedOntologyIRI) DataMinCardinality(1 :inputOntology) ObjectMinCardinality(1 :normativeSyntax)". -/
def ImportedOntology.wfB (m : ImportedOntology) : Bool :=
  m.importedOntologyIRI.length == 1 && decide (1 ≤ m.inputs.length) && decide (1 ≤ m.normativeSyntax.length)

/-- The axioms of the test ontology, read as constraints on the description of one test case.
Each conjunct is one axiom of Sections 3.2.1 - 3.2.8 (the Section 3.2.14 form where the two
differ). -/
def TestCase.wfB (tc : TestCase) : Bool :=
  -- ProfileIdentificationTest ⊑ DataMinCardinality(1 :inputOntology)
  (!tc.hasType .profileIdentification || decide (1 ≤ tc.count ⟨none, none⟩)) &&
  -- Consistency/InconsistencyTest ⊑ DataMinCardinality(1 :premiseOntology)
  (!(tc.hasType .consistency || tc.hasType .inconsistency) ||
      decide (1 ≤ tc.count ⟨some .premise, none⟩)) &&
  -- PositiveEntailmentTest ⊑ DataMinCardinality(1 :conclusionOntology)
  (!tc.hasType .positiveEntailment || decide (1 ≤ tc.count ⟨some .conclusion, none⟩)) &&
  -- NegativeEntailmentTest ⊑ DataMinCardinality(1 :nonConclusionOntology)
  (!tc.hasType .negativeEntailment || decide (1 ≤ tc.count ⟨some .nonConclusion, none⟩)) &&
  -- DisjointClasses(:ConsistencyTest :InconsistencyTest)
  !(tc.hasType .consistency && tc.hasType .inconsistency) &&
  -- TestCase ⊑ ObjectMinCardinality(1 :normativeSyntax)
  decide (1 ≤ tc.normativeSyntax.length) &&
  -- ObjectSomeValuesFrom(:profile ObjectOneOf(:EL :QL :RL)) ⊑ ObjectHasValue(:species :DL)
  (!(tc.profile.any (·.2)) || tc.species.contains (.DL, true)) &&
  -- ObjectHasValue(:species :DL) ⊑ ObjectHasValue(:species :FULL)   (Section 3.2.14)
  (!tc.species.contains (.DL, true) || tc.species.contains (.FULL, true)) &&
  -- FunctionalObjectProperty(:status), FunctionalObjectProperty(:alternativeSemanticsTest)
  decide (tc.status.length ≤ 1) && decide (tc.alternative.length ≤ 1) &&
  -- a property assertion is not both positive and negative
  assertionsConsistent tc.semantics && assertionsConsistent tc.species &&
  assertionsConsistent tc.profile &&
  -- DisjointDataProperties(:fsInputOntology :owlXmlInputOntology :rdfXmlInputOntology)
  inputsDisjoint tc.inputs &&
  -- imported ontologies (Section 3.2.7)
  tc.imported.all ImportedOntology.wfB

/-- Sections 3.2.4 - 3.2.6, "Each test should have one property assertion for each of the possible
semantics", "Each test should either have a property assertion indicating the input ontology is an
OWL 2 DL ontology, or a negative property assertion", "Each test should have one property assertion
for each of the profiles": the SHOULD-completeness of the assertions. -/
def TestCase.completeB (tc : TestCase) : Bool :=
  (tc.semantics.lookup .direct).isSome && (tc.semantics.lookup .rdfBased).isSome &&
  (tc.species.lookup .DL).isSome &&
  (tc.profile.lookup .EL).isSome && (tc.profile.lookup .QL).isSome && (tc.profile.lookup .RL).isSome

/-- Section 3.2.5: "The individual :FULL indicates that all input ontologies are OWL 2 Full
ontology documents. This should be the case for all tests." -/
def TestCase.fullB (tc : TestCase) : Bool := tc.species.contains (.FULL, true)

/-- Section 3.2.8 / 3.4: statuses of tests that the approved repository contains: "All approved
and only approved tests are included"; EXTRACREDIT tests are "approved test cases". -/
def Status.inRepository : Status → Bool
  | .Approved | .Extracredit => true
  | _ => false

/-- Section 3.4: "implementors are not expected to implement the required functionality" for
EXTRACREDIT tests: tests a conformant tool is expected to pass. -/
def Status.expectedToPass : Status → Bool
  | .Approved => true
  | _ => false

/-- Section 3.4: "The Working Group may approve, reject, or defer decision on a test", and the
extra-credit variant of approving. -/
inductive Decision | approve | approveExtraCredit | reject | defer
  deriving DecidableEq, Repr

/-- Section 3.4: the effect of a decision on the status (defer: "its status remains PROPOSED";
"the Working Group may review any previous decision": a decision applies from every status). -/
def Decision.apply : Decision → Status → Status
  | .approve, _ => .Approved
  | .approveExtraCredit, _ => .Extracredit
  | .reject, _ => .Rejected
  | .defer, st => st

theorem defer_keeps_proposed : Decision.apply .defer .Proposed = .Proposed := rfl
theorem rejected_not_in_repository : Status.inRepository (Decision.apply .reject st) = false := rfl
theorem approved_in_repository : Status.inRepository (Decision.apply .approve st) = true := rfl
theorem extracredit_not_expected :
    Status.inRepository (Decision.apply .approveExtraCredit st) = true ∧
    Status.expectedToPass (Decision.apply .approveExtraCredit st) = false := ⟨rfl, rfl⟩

/-- The tests of a repository with a status that Section 3.3 puts in the approved repository. -/
def approvedRepository (repo : List TestCase) : List TestCase :=
  repo.filter fun tc => tc.status.any Status.inRepository

/-- Section 3.2.4: symmetry, existence of the complementary test, within a repository: "If a test
case is not applicable under one of the two semantics, then it is required that another test case
is provided ... The symmetric property :alternativeSemanticsTest". -/
def alternativesWfB (repo : List TestCase) : Bool :=
  repo.all fun tc =>
    -- symmetric
    tc.alternative.all (fun a => repo.any fun t' => t'.iri == a && t'.alternative.contains tc.iri) &&
    -- not applicable under s  ⟹  an alternative applicable under s
    [Semantics.direct, Semantics.rdfBased].all fun s =>
      tc.applies s || tc.alternative.any fun a => repo.any fun t' => t'.iri == a && t'.applies s

/-- A repository is well formed when every test is and the alternatives are. -/
def repositoryWfB (repo : List TestCase) : Bool := repo.all TestCase.wfB && alternativesWfB repo

/-! ## Section 3.1: what a test asserts -/

section Truth
variable (W : World)

/-- Section 3.2.1 / 3.2.3: the document a normative input of the test denotes. -/
def TestCase.docOfInput (tc : TestCase) (i : InputOntology) : W.Doc := W.docOf (tc.formOf i) i.text

/-- The documents of the normative inputs with purpose `u`. -/
def TestCase.docs (tc : TestCase) (u : Purpose) : List W.Doc :=
  (tc.normativeWith u).map (tc.docOfInput W)

/-- All documents of the normative inputs. -/
def TestCase.allDocs (tc : TestCase) : List W.Doc := tc.normativeInputs.map (tc.docOfInput W)

/-- Section 3.2.5: the document class a species stands for. -/
def Species.docClass : Species → DocClass | .DL => .dl | .FULL => .full

/-- Sections 3.1.1.1, 3.2.5, 3.2.6: the syntactic assertions of a test.  A positive assertion says
all input ontologies are documents of the class; a negative one says that not all are. -/
def TestCase.syntacticTruth (tc : TestCase) : Prop :=
  (∀ sp b, (sp, b) ∈ tc.species →
      (b = true → ∀ d ∈ tc.allDocs W, W.Conforms sp.docClass d) ∧
      (b = false → ¬ ∀ d ∈ tc.allDocs W, W.Conforms sp.docClass d)) ∧
  (∀ p b, (p, b) ∈ tc.profile →
      (b = true → ∀ d ∈ tc.allDocs W, W.Conforms (.prof p) d) ∧
      (b = false → ¬ ∀ d ∈ tc.allDocs W, W.Conforms (.prof p) d))

/-- Section 3.1.1.2: "input ontology documents in multiple syntactic forms which describe
structurally equivalent ontologies". -/
def TestCase.translationTruth (tc : TestCase) : Prop :=
  ∀ d ∈ tc.allDocs W, ∀ d' ∈ tc.allDocs W, ∃ o o', W.canonicalParse d = some o ∧
    W.canonicalParse d' = some o' ∧ W.structEquiv o o'

/-- Sections 3.1.2.1 - 3.1.2.4: the semantic facts a test asserts under semantics `s`. -/
def TestCase.semanticTruth (tc : TestCase) (s : Semantics) : Prop :=
  (tc.hasType .consistency = true → ∀ d ∈ tc.docs W .premise, W.consistentDoc s d) ∧
  (tc.hasType .inconsistency = true → ∀ d ∈ tc.docs W .premise, W.inconsistentDoc s d) ∧
  (tc.hasType .positiveEntailment = true → ∀ d₁ ∈ tc.docs W .premise, ∀ d₂ ∈ tc.docs W .conclusion,
      W.entailsDocs s d₁ d₂ ∧ W.consistentDoc s d₂) ∧
  (tc.hasType .negativeEntailment = true → ∀ d₁ ∈ tc.docs W .premise, ∀ d₂ ∈ tc.docs W .nonConclusion,
      W.nonEntailsDocs s d₁ d₂ ∧ W.consistentDoc s d₂)

/-- What the test case asserts of the world: its syntactic assertions, the translation property
for syntax translation tests, and, for each semantics it applies to, its semantic facts. -/
def TestCase.Truth (tc : TestCase) : Prop :=
  tc.syntacticTruth W ∧ (tc.hasType .syntaxTranslation = true → tc.translationTruth W) ∧
  ∀ s, tc.applies s = true → tc.semanticTruth W s

end Truth

/-- Section 3.1.2.1 / 3.1.2.2: "all entailment tests are also consistency tests": the type closure
puts positive and negative entailment tests in `:ConsistencyTest`. -/
theorem hasType_consistency_of_entailment (tc : TestCase)
    (h : tc.hasType .positiveEntailment = true ∨ tc.hasType .negativeEntailment = true) :
    tc.hasType .consistency = true := by
  unfold TestCase.hasType at *
  rcases h with h | h <;> rw [List.any_eq_true] at h ⊢ <;> obtain ⟨u, hu, hc⟩ := h <;>
    refine ⟨u, hu, ?_⟩ <;> revert hc <;> cases u <;> decide

/-- Section 3.2.6: "if an ontology conforms to the restrictions of OWL 2 EL, OWL 2 QL, or OWL 2 RL
it also conforms to the restrictions of OWL 2 DL".  On the semantic side: when a test positively
asserts a profile, all its input documents are DL documents (so the species axiom is consistent
with the truth of the test). -/
theorem profile_truth_implies_dl (W : World) (hc : Compat W) (tc : TestCase)
    (ht : tc.syntacticTruth W) {p : Profile} (hp : (p, true) ∈ tc.profile) :
    ∀ d ∈ tc.allDocs W, W.Conforms .dl d := by
  intro d hd
  exact conforms_mono hc (c := .prof p) (c' := .dl) (by cases p <;> rfl) ((ht.2 p true hp).1 rfl d hd)

/-- Section 3.1.1.2: a syntax translation tool is correct for a document when its output document is
structurally equivalent to the input ("Different serializations are correct as long as they describe
the same ontological structure").  No conformance requirement attaches to it. -/
def TranslationCorrect (W : World) (tr : W.Doc → Syntax → Option W.Doc) : Prop :=
  ∀ d f d', tr d f = some d' → ∃ o o', W.canonicalParse d = some o ∧ W.canonicalParse d' = some o' ∧
    W.structEquiv o o'

/-- Section 3.1.2: the obligations a test places on an entailment checker, for tests applicable to
its semantics.  Entailment tests run the checker on (premise, conclusion), non-entailment tests on
(premise, non-conclusion); consistency and inconsistency tests are run as entailment checks against
`Oin` (Section 3.1.2.3 and 3.1.2.4), the checker having no direct consistency operation. -/
def TestType.mustNot : TestType → Option Result
  | .positiveEntailment => some .False
  | .negativeEntailment => some .True
  | .consistency => some .True
  | .inconsistency => some .False
  | _ => none

/-- Section 3.1.2: the "SHOULD return" outcome. -/
def TestType.shouldBe : TestType → Option Result
  | .positiveEntailment => some .True
  | .negativeEntailment => some .False
  | .consistency => some .False
  | .inconsistency => some .True
  | _ => none

section Obligations
variable {W : World}

/-- The runs a test requires of a checker: pairs of documents on which the verdict is read. -/
def TestCase.runs (W : World) (tc : TestCase) (t : TestType) : List (W.Doc × W.Doc) :=
  match t with
  | .positiveEntailment => (tc.docs W .premise).flatMap fun d₁ => (tc.docs W .conclusion).map fun d₂ => (d₁, d₂)
  | .negativeEntailment => (tc.docs W .premise).flatMap fun d₁ => (tc.docs W .nonConclusion).map fun d₂ => (d₁, d₂)
  | .consistency | .inconsistency => (tc.docs W .premise).map fun d => (d, W.oinDoc)
  | _ => []

/-- The MUST (NOT) obligations of test `tc` on checker `ch`, if the test applies to its semantics:
"it MUST NOT return False" (entailment, inconsistency), "it MUST NOT return True" (non-entailment,
consistency). -/
def Checker.MustPass (ch : Checker W) (tc : TestCase) : Prop :=
  tc.applies ch.tool.sem = true → ∀ t, tc.hasType t = true → ∀ r, t.mustNot = some r →
    ∀ p ∈ tc.runs W t, ch.run p.1 p.2 ≠ r

/-- The SHOULD obligations: "SHOULD return True/False, and SHOULD NOT return Unknown". -/
def Checker.ShouldPass (ch : Checker W) (tc : TestCase) : Prop :=
  tc.applies ch.tool.sem = true → ∀ t, tc.hasType t = true → ∀ r, t.shouldBe = some r →
    ∀ p ∈ tc.runs W t, ch.run p.1 p.2 = r

theorem consistentDoc_not_inconsistentDoc {s : Semantics} {d : W.Doc}
    (h : W.consistentDoc s d) (h' : W.inconsistentDoc s d) : False := by
  obtain ⟨o, ho, hc⟩ := h
  obtain ⟨o', ho', hi⟩ := h'
  rw [ho] at ho'; cases ho'
  exact hi hc

/-- What a test asserts of a conformant tool: a checker that satisfies the MUST soundness
conditions on a document class `D` passes the MUST obligations of every test that is true, as long
as the documents of the test lie in `D` and are valid inputs. -/
theorem mustSound_passes_must (hy : Hyp W) (ch : Checker W) {c : DocClass}
    (hs : ch.MustSound (W.Conforms c)) (tc : TestCase) (ht : tc.Truth W)
    (hD : ∀ d ∈ tc.allDocs W, W.Conforms c d ∧ W.validInput ch.tool.sem d) : ch.MustPass tc := by
  intro happ t hty r hr p hp heq
  have hsem := ht.2.2 ch.tool.sem happ
  have mem_all : ∀ u, ∀ d ∈ tc.docs W u, d ∈ tc.allDocs W := by
    intro u d hd
    unfold TestCase.docs TestCase.normativeWith at hd
    unfold TestCase.allDocs TestCase.normativeInputs
    rw [List.mem_map] at hd ⊢
    obtain ⟨i, hi, rfl⟩ := hd
    refine ⟨i, ?_, rfl⟩
    rw [List.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    simpa [Bool.and_eq_true] using (by simpa [Bool.and_eq_true] using hi.2 : _ ∧ _).1
  have oinD : W.Conforms c W.oinDoc := hy.oin_conforms c
  have oinV := hy.oin_valid ch.tool.sem
  cases t <;> simp [TestType.mustNot] at hr
  · -- consistency: Ont(d) consistent, so the run against Oin must not be True
    subst hr
    simp only [TestCase.runs, List.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    have hdv := hD d (mem_all _ d hd)
    have h1 := (hs d W.oinDoc ⟨hdv.1, oinD, hdv.2, oinV⟩).1 heq
    have h2 := entails_oin_inconsistent hy ch.tool.sem h1
    exact consistentDoc_not_inconsistentDoc (hsem.1 hty d hd) h2
  · subst hr
    simp only [TestCase.runs, List.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    have hdv := hD d (mem_all _ d hd)
    have h1 := (hs d W.oinDoc ⟨hdv.1, oinD, hdv.2, oinV⟩).2 heq
    have h2 := inconsistent_entails_oin hy ch.tool.sem (hsem.2.1 hty d hd)
    exact entailsDocs_not_nonEntails h2 h1
  · subst hr
    simp only [TestCase.runs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := hp
    have a := hD d₁ (mem_all _ d₁ hd₁)
    have b := hD d₂ (mem_all _ d₂ hd₂)
    have h1 := (hs d₁ d₂ ⟨a.1, b.1, a.2, b.2⟩).2 heq
    exact entailsDocs_not_nonEntails (hsem.2.2.1 hty d₁ hd₁ d₂ hd₂).1 h1
  · subst hr
    simp only [TestCase.runs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := hp
    have a := hD d₁ (mem_all _ d₁ hd₁)
    have b := hD d₂ (mem_all _ d₂ hd₂)
    have h1 := (hs d₁ d₂ ⟨a.1, b.1, a.2, b.2⟩).1 heq
    exact entailsDocs_not_nonEntails h1 (hsem.2.2.2 hty d₁ hd₁ d₂ hd₂).1

end Obligations

end Owl2Verify.SemWeb.Full.OwlConformance
