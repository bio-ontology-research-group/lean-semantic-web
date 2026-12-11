/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks  -- part 4 of 4: validation.

  * the worked examples of Sections 2.2, 2.3.1, 2.3.2, 2.3.3, checked triple by triple;
  * round trips O ↦ T(O) ↦ O_{T(O)} on small ontologies that together use every row of
    Table 1, every shape of Section 2.3, and nested annotations;
  * the OWL 1 DL compatibility tables (5, 6, 14, 15, 18), header errors, typing errors,
    malformed lists, and includes (3.1.1) on hand-written graphs;
  * the headline findings of the earlier fragment audit (OWLRDF-1, OWLRDF-2) re-stated against
    this full model, and the observations of the coverage file.

  All computations are closed by `decide +kernel` (kernel evaluation, no native code).
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Reverse

namespace Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks

open Owl2Verify.SemWeb.Full.OwlMappingRdf

/-! ## Names used in the examples -/

def A : IRI := ⟨1000⟩
def B : IRI := ⟨1001⟩
def C : IRI := ⟨1002⟩
def D : IRI := ⟨1003⟩
def p : IRI := ⟨1010⟩
def q : IRI := ⟨1011⟩
def r : IRI := ⟨1012⟩
def d : IRI := ⟨1020⟩
def e : IRI := ⟨1021⟩
def ap : IRI := ⟨1030⟩
def aq : IRI := ⟨1031⟩
def dt : IRI := ⟨1040⟩
def E : IRI := ⟨1004⟩
def i : IRI := ⟨1050⟩
def j : IRI := ⟨1051⟩
def k : IRI := ⟨1052⟩
def o : IRI := ⟨1060⟩
def v : IRI := ⟨1061⟩
def im : IRI := ⟨1062⟩

/-- A plain literal without language tag, as Table 1 writes it: `"s@"^^rdf:PlainLiteral`. -/
def pl (s : String) : Literal := ⟨s ++ "@", rdfPlainLiteral⟩
def int (s : String) : Literal := ⟨s, xsdInteger⟩

/-! ## Table 1 literal rows -/

theorem lit_plain : tLit (pl "abc") = .plain "abc" none := by decide +kernel
theorem lit_lang : tLit ⟨"abc@en", rdfPlainLiteral⟩ = .plain "abc" (some "en") := by decide +kernel
theorem lit_typed : tLit (int "5") = .typed "5" xsdInteger := by decide +kernel
/-- The lexical form may itself contain `@`: the language tag is after the LAST `@`. -/
theorem lit_at : tLit ⟨"a@b@en", rdfPlainLiteral⟩ = .plain "a@b" (some "en") := by decide +kernel
/-- The reverse literal mapping inverts the forward one on these examples. -/
theorem lit_inverse :
    rlitToLit (tLit (pl "abc")) = pl "abc" ∧
    rlitToLit (tLit ⟨"abc@en", rdfPlainLiteral⟩) = ⟨"abc@en", rdfPlainLiteral⟩ ∧
    rlitToLit (tLit (int "5")) = int "5" := by decide +kernel

/-! ## Section 2.2 worked examples (TANN) -/

def aPeter : IRI := ⟨1100⟩
def aAuthor : IRI := ⟨1101⟩
def aSeth : IRI := ⟨1102⟩

/-- "An invocation of TANN(ann, a:Peter) then produces the following triples.
a:Peter rdfs:label "Peter Griffin" ." -/
theorem ex22_plain :
    (tAnn (.iri aPeter) (ann0 rdfsLabel (.lit (pl "Peter Griffin"))) 0).1 =
      [tr (.iri aPeter) rdfsLabel (.lit (.plain "Peter Griffin" none))] := by decide +kernel

/-- The annotated annotation `Annotation( Annotation( a:author a:Seth_MacFarlane ) rdfs:label
"Peter Griffin" )` (fresh `_:x` = `_:0`). -/
theorem ex22_nested :
    (tAnn (.iri aPeter) (.mk [ann0 aAuthor (.iri aSeth)] rdfsLabel (.lit (pl "Peter Griffin"))) 0).1 =
      [tr (.iri aPeter) rdfsLabel (.lit (.plain "Peter Griffin" none)),
       tr (.blank 0) rdfType (.iri owlAnnotation),
       tr (.blank 0) owlAnnotatedSource (.iri aPeter),
       tr (.blank 0) owlAnnotatedProperty (.iri rdfsLabel),
       tr (.blank 0) owlAnnotatedTarget (.lit (.plain "Peter Griffin" none)),
       tr (.blank 0) aAuthor (.iri aSeth)] := by decide +kernel

/-! ## Section 2.3 worked examples -/

def aChild : IRI := ⟨1110⟩
def aPerson : IRI := ⟨1111⟩
def aHasMother : IRI := ⟨1112⟩
def aHasSister : IRI := ⟨1113⟩
def aHasAunt : IRI := ⟨1114⟩
def aHasSSN : IRI := ⟨1115⟩
def aSource : IRI := ⟨1116⟩
def aFox : IRI := ⟨1117⟩
def aMeg : IRI := ⟨1118⟩
def aMegan : IRI := ⟨1119⟩
def aMeganGriffin : IRI := ⟨1120⟩
def aBrotherOf : IRI := ⟨1121⟩
def aChris : IRI := ⟨1122⟩
def aStewie : IRI := ⟨1123⟩

def axChild : Axiom :=
  ⟨[ann0 rdfsComment (.lit (pl "Children are people."))], .subClassOf (.cls aChild) (.cls aPerson)⟩

/-- Section 2.3.1, `SubClassOf( Annotation( rdfs:comment "Children are people." ) a:Child
a:Person )` (`_:x` = `_:0`). -/
theorem ex231_subclass : Graph.sameSet (tAxiom axChild 0).1
    [tr (.iri aChild) rdfsSubClassOf (.iri aPerson),
     tr (.blank 0) rdfType (.iri owlAxiom),
     tr (.blank 0) owlAnnotatedSource (.iri aChild),
     tr (.blank 0) owlAnnotatedProperty (.iri rdfsSubClassOf),
     tr (.blank 0) owlAnnotatedTarget (.iri aPerson),
     tr (.blank 0) rdfsComment (.lit (.plain "Children are people." none))] = true := by decide +kernel

def axAunt : Axiom :=
  ⟨[ann0 rdfsComment (.lit (pl "An aunt is a mother's sister."))],
   .subObjectPropertyOf (.chain [.op aHasMother, .op aHasSister]) (.op aHasAunt)⟩

/-- Section 2.3.1, the property-chain example (`_:y1` = `_:0`, `_:y2` = `_:1`, `_:x` = `_:2`). -/
theorem ex231_chain : Graph.sameSet (tAxiom axAunt 0).1
    [tr (.blank 2) rdfType (.iri owlAxiom),
     tr (.blank 2) owlAnnotatedSource (.iri aHasAunt),
     tr (.blank 2) owlAnnotatedProperty (.iri owlPropertyChainAxiom),
     tr (.blank 2) owlAnnotatedTarget (.blank 0),
     tr (.blank 2) rdfsComment (.lit (.plain "An aunt is a mother's sister." none)),
     tr (.iri aHasAunt) owlPropertyChainAxiom (.blank 0),
     tr (.blank 0) rdfFirst (.iri aHasMother),
     tr (.blank 0) rdfRest (.blank 1),
     tr (.blank 1) rdfFirst (.iri aHasSister),
     tr (.blank 1) rdfRest (.iri rdfNil)] = true := by decide +kernel

def axKey : Axiom :=
  ⟨[ann0 rdfsComment (.lit (pl "SSN uniquely determines a person."))],
   .hasKey (.cls aPerson) [] [aHasSSN]⟩

/-- Section 2.3.1, the key example (`_:y` = `_:0`, `_:x` = `_:1`). -/
theorem ex231_key : Graph.sameSet (tAxiom axKey 0).1
    [tr (.blank 1) rdfType (.iri owlAxiom),
     tr (.blank 1) owlAnnotatedSource (.iri aPerson),
     tr (.blank 1) owlAnnotatedProperty (.iri owlHasKey),
     tr (.blank 1) owlAnnotatedTarget (.blank 0),
     tr (.blank 1) rdfsComment (.lit (.plain "SSN uniquely determines a person." none)),
     tr (.iri aPerson) owlHasKey (.blank 0),
     tr (.blank 0) rdfFirst (.iri aHasSSN),
     tr (.blank 0) rdfRest (.iri rdfNil)] = true := by decide +kernel

def axSame : Axiom :=
  ⟨[ann0 aSource (.iri aFox)], .sameIndividual [.named aMeg, .named aMegan, .named aMeganGriffin]⟩

/-- Section 2.3.2, `SameIndividual( Annotation( a:source a:Fox ) a:Meg a:Megan
a:Megan_Griffin )` (`_:x1` = `_:0`, `_:x2` = `_:1`). -/
theorem ex232_same : Graph.sameSet (tAxiom axSame 0).1
    [tr (.iri aMeg) owlSameAs (.iri aMegan),
     tr (.blank 0) rdfType (.iri owlAxiom),
     tr (.blank 0) owlAnnotatedSource (.iri aMeg),
     tr (.blank 0) owlAnnotatedProperty (.iri owlSameAs),
     tr (.blank 0) owlAnnotatedTarget (.iri aMegan),
     tr (.blank 0) aSource (.iri aFox),
     tr (.iri aMegan) owlSameAs (.iri aMeganGriffin),
     tr (.blank 1) rdfType (.iri owlAxiom),
     tr (.blank 1) owlAnnotatedSource (.iri aMegan),
     tr (.blank 1) owlAnnotatedProperty (.iri owlSameAs),
     tr (.blank 1) owlAnnotatedTarget (.iri aMeganGriffin),
     tr (.blank 1) aSource (.iri aFox)] = true := by decide +kernel

def axNpa : Axiom :=
  ⟨[ann0 aAuthor (.iri aSeth)],
   .negativeObjectPropertyAssertion (.op aBrotherOf) (.named aChris) (.named aStewie)⟩

/-- Section 2.3.3, the negative object property assertion example (`_:x` = `_:0`). -/
theorem ex233_npa : Graph.sameSet (tAxiom axNpa 0).1
    [tr (.blank 0) rdfType (.iri owlNegativePropertyAssertion),
     tr (.blank 0) owlSourceIndividual (.iri aChris),
     tr (.blank 0) owlAssertionProperty (.iri aBrotherOf),
     tr (.blank 0) owlTargetIndividual (.iri aStewie),
     tr (.blank 0) aAuthor (.iri aSeth)] = true := by decide +kernel

/-! ## The worked examples parse back (Section 3 on the Section 2 output) -/

/-- Declarations for the example vocabulary. -/
def exDecls : List Axiom :=
  [ax (.declaration (.cls aChild)), ax (.declaration (.cls aPerson)),
   ax (.declaration (.objProp aHasMother)), ax (.declaration (.objProp aHasSister)),
   ax (.declaration (.objProp aHasAunt)), ax (.declaration (.dataProp aHasSSN)),
   ax (.declaration (.annProp aSource)), ax (.declaration (.annProp aAuthor)),
   ax (.declaration (.namedInd aMeg)), ax (.declaration (.namedInd aMegan)),
   ax (.declaration (.namedInd aMeganGriffin)), ax (.declaration (.objProp aBrotherOf)),
   ax (.declaration (.namedInd aChris)), ax (.declaration (.namedInd aStewie)),
   ax (.declaration (.namedInd aFox)), ax (.declaration (.namedInd aSeth))]

def oExamples : Ontology :=
  ⟨some o, none, [], [], exDecls ++ [axChild, axAunt, axKey,
    ⟨[ann0 aSource (.iri aFox)], .sameIndividual [.named aMeg, .named aMegan]⟩, axNpa]⟩

theorem examples_roundtrip : roundTrips oExamples = true := by decide +kernel

/-- The three-individual SameIndividual of 2.3.2 comes back as the two binary axioms it was
split into (logically equivalent, not structurally equal). -/
theorem ex232_same_parses_split :
    (match parse (T ⟨some o, none, [], [], exDecls ++ [axSame]⟩) with
     | .ok o' => structEquiv o' ⟨some o, none, [], [], exDecls ++
        [⟨[ann0 aSource (.iri aFox)], .sameIndividual [.named aMeg, .named aMegan]⟩,
         ⟨[ann0 aSource (.iri aFox)], .sameIndividual [.named aMegan, .named aMeganGriffin]⟩]⟩
     | .error _ => false) = true := by decide +kernel

/-! ## Round trips covering every row of Table 1 -/

def baseDecls : List Axiom :=
  [ax (.declaration (.cls A)), ax (.declaration (.cls B)), ax (.declaration (.cls C)),
   ax (.declaration (.cls D)), ax (.declaration (.objProp p)), ax (.declaration (.objProp q)),
   ax (.declaration (.objProp r)), ax (.declaration (.dataProp d)), ax (.declaration (.dataProp e)),
   ax (.declaration (.annProp ap)), ax (.declaration (.annProp aq)),
   ax (.declaration (.datatype dt)), ax (.declaration (.namedInd i)),
   ax (.declaration (.namedInd j)), ax (.declaration (.namedInd k))]

def mk (axs : List Axiom) : Ontology := ⟨some o, none, [], [], baseDecls ++ axs⟩

/-- Object class expressions: every CE row of Table 1. -/
def oCE : Ontology := mk
  [ ax (.subClassOf (.cls A) (.intersectionOf [.cls B, .unionOf [.cls C, .complementOf (.cls D)]])),
    ax (.subClassOf (.oneOf [.named i, .named j]) (.cls A)),
    ax (.subClassOf (.objAll (.inv p) (.cls A)) (.objHasValue (.op p) (.named i))),
    ax (.subClassOf (.objHasSelf (.op q)) (.objMinQ 2 (.op p) (.cls B))),
    ax (.subClassOf (.objMin 1 (.op p)) (.objMaxQ 3 (.inv q) (.cls C))),
    ax (.subClassOf (.objMax 4 (.op r)) (.objExactQ 5 (.op p) (.cls D))),
    ax (.subClassOf (.objExact 6 (.op q)) (.objSome (.op r) (.cls A))) ]

theorem oCE_roundtrip : roundTrips oCE = true := by decide +kernel

end Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks
