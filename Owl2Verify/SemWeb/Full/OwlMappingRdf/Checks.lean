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

/-- Data ranges and data class expressions: every DR row and data CE row of Table 1. -/
def oData : Ontology := mk
  [ ax (.subClassOf (.dataSome [d] (.datatype xsdInteger))
        (.dataAll [d, e] (.intersectionOf [.datatype xsdInteger, .complementOf (.datatype xsdString)]))),
    ax (.subClassOf (.dataHasValue d (int "5")) (.dataMinQ 1 d (.oneOf [pl "a", ⟨"b@en", rdfPlainLiteral⟩]))),
    ax (.subClassOf (.dataMin 1 e)
        (.dataMaxQ 2 e (.restriction xsdInteger [(xsdMinInclusive, int "0"), (xsdMaxInclusive, int "9")]))),
    ax (.subClassOf (.dataMax 3 d) (.dataExactQ 1 e (.unionOf [.datatype xsdString, .datatype xsdInteger]))),
    ax (.subClassOf (.dataExact 2 d) (.dataSome [d, e] (.datatype xsdInteger))),
    ax (.subClassOf (.dataAll [e] (.datatype dt)) (.cls A)),
    ax (.datatypeDefinition dt (.restriction xsdInteger [(xsdMinInclusive, int "1")])) ]

theorem oData_roundtrip : roundTrips oData = true := by decide +kernel

/-- Class and property axioms: every class-axiom and property-axiom row of Table 1. -/
def oProps : Ontology := mk
  [ ax (.equivalentClasses [.cls A, .objSome (.op p) (.cls B)]),
    ax (.disjointClasses [.cls A, .cls B]),
    ax (.disjointClasses [.cls A, .cls B, .cls C]),
    ax (.disjointUnion A [.cls B, .cls C]),
    ax (.subObjectPropertyOf (.ope (.op p)) (.op q)),
    ax (.subObjectPropertyOf (.chain [.op p, .inv q]) (.op r)),
    ax (.equivalentObjectProperties [.op p, .op q]),
    ax (.disjointObjectProperties [.op p, .op r]),
    ax (.disjointObjectProperties [.op p, .op q, .op r]),
    ax (.objectPropertyDomain (.op p) (.cls A)),
    ax (.objectPropertyRange (.inv p) (.cls B)),
    ax (.inverseObjectProperties (.op p) (.op q)),
    ax (.functionalObjectProperty (.op p)),
    ax (.inverseFunctionalObjectProperty (.op q)),
    ax (.reflexiveObjectProperty (.op r)),
    ax (.irreflexiveObjectProperty (.op p)),
    ax (.symmetricObjectProperty (.op q)),
    ax (.asymmetricObjectProperty (.op r)),
    ax (.transitiveObjectProperty (.op p)),
    ax (.subDataPropertyOf d e),
    ax (.equivalentDataProperties [d, e]),
    ax (.disjointDataProperties [d, e]),
    ax (.dataPropertyDomain d (.cls A)),
    ax (.dataPropertyRange d (.datatype xsdInteger)),
    ax (.functionalDataProperty e),
    ax (.hasKey (.cls A) [.op p, .inv q] [d]) ]

theorem oProps_roundtrip : roundTrips oProps = true := by decide +kernel

/-- Assertions and annotation axioms: every assertion and annotation-axiom row of Table 1,
with an anonymous individual `_:0`. -/
def oAssert : Ontology := mk
  [ ax (.sameIndividual [.named i, .named j]),
    ax (.differentIndividuals [.named i, .named k]),
    ax (.differentIndividuals [.named i, .named j, .named k]),
    ax (.classAssertion (.cls A) (.named i)),
    ax (.classAssertion (.objSome (.op p) (.cls B)) (.anon 0)),
    ax (.objectPropertyAssertion (.op p) (.named i) (.anon 0)),
    ax (.negativeObjectPropertyAssertion (.op p) (.named i) (.named k)),
    ax (.dataPropertyAssertion d (.named i) (int "5")),
    ax (.dataPropertyAssertion e (.anon 0) (pl "x")),
    ax (.negativeDataPropertyAssertion d (.named j) (int "6")),
    ax (.annotationAssertion ap (.iri i) (.lit (pl "x"))),
    ax (.annotationAssertion ap (.anon 0) (.iri A)),
    ax (.subAnnotationPropertyOf ap aq),
    ax (.annotationPropertyDomain ap A),
    ax (.annotationPropertyRange ap B) ]

theorem oAssert_roundtrip : roundTrips oAssert = true := by decide +kernel

/-- Annotated axioms of every shape: one main triple (2.3.1, including declarations and the
four axiom types missing from the 2.3.1 list), main + side triples (DisjointUnion, chain,
HasKey), split axioms (2.3.2), blank-node axioms (2.3.3), and nested annotations. -/
def a1 : Annotation := ann0 ap (.lit (pl "c"))
def a2 : Annotation := .mk [ann0 aq (.lit (pl "n"))] ap (.lit (pl "c2"))

def oAnn : Ontology := mk
  [ ⟨[a1], .declaration (.cls E)⟩,
    ⟨[a1, a2], .subClassOf (.cls A) (.objSome (.op p) (.cls B))⟩,
    ⟨[a1], .disjointUnion D [.cls B, .cls C]⟩,
    ⟨[a2], .subObjectPropertyOf (.chain [.op p, .op q]) (.op r)⟩,
    ⟨[a1], .hasKey (.cls A) [.op p] [d]⟩,
    ⟨[a1], .equivalentClasses [.cls A, .cls B]⟩,
    ⟨[a2], .sameIndividual [.named i, .named j]⟩,
    ⟨[a1], .negativeObjectPropertyAssertion (.op p) (.named i) (.named k)⟩,
    ⟨[a1], .negativeDataPropertyAssertion d (.named i) (int "3")⟩,
    ⟨[a2], .disjointClasses [.cls A, .cls B, .cls C]⟩,
    ⟨[a1], .disjointObjectProperties [.op p, .op q, .op r]⟩,
    ⟨[a1], .differentIndividuals [.named i, .named j, .named k]⟩,
    ⟨[a1], .classAssertion (.cls A) (.named i)⟩,
    ⟨[a1], .dataPropertyAssertion d (.named i) (int "5")⟩,
    ⟨[a1], .inverseObjectProperties (.op p) (.op q)⟩,
    ⟨[a1], .subAnnotationPropertyOf ap aq⟩,
    ⟨[a1], .annotationPropertyDomain ap A⟩,
    ⟨[a1], .annotationPropertyRange aq B⟩,
    ⟨[a1], .datatypeDefinition dt (.datatype xsdInteger)⟩ ]

theorem oAnn_roundtrip : roundTrips oAnn = true := by decide +kernel

/-- An ontology without ontology IRI (second `Ontology(...)` row of Table 1; Table 4 row 2). -/
def oAnon : Ontology := ⟨none, none, [im], [], baseDecls ++ [ax (.subClassOf (.cls A) (.cls B))]⟩

theorem oAnon_roundtrip : roundTrips oAnon = true := by decide +kernel

/-- Version IRI and imports (Table 4 row 1 with `owl:versionIRI` and `owl:imports`). -/
def oHeader : Ontology := ⟨some o, some v, [im], [], baseDecls⟩

theorem oHeader_roundtrip : roundTrips oHeader = true := by decide +kernel

/-! ## Observation: ontology annotations also become annotation assertions

Section 3.2.3 makes ANN(x) of the header node x the ontology annotations; the last step of
3.2.5 adds `AnnotationAssertion(... AP x y)` for EVERY x ∉ RIND, and the header node is not in
RIND. So, read literally, every ontology annotation is returned twice. -/

def oOntAnn : Ontology := ⟨some o, none, [], [ann0 rdfsLabel (.lit (pl "Onto"))], baseDecls⟩

theorem ontAnn_literal_adds_assertion :
    (match parse (T oOntAnn) with
     | .ok o' => structEquiv o' { oOntAnn with axioms := oOntAnn.axioms ++
         [ax (.annotationAssertion rdfsLabel (.iri o) (.lit (pl "Onto")))] }
     | .error _ => false) = true := by decide +kernel

theorem ontAnn_literal_not_roundtrip : roundTrips oOntAnn = false := by decide +kernel

theorem ontAnn_skip_header_roundtrip : roundTripsSkipHeader oOntAnn = true := by decide +kernel

/-- The Section 2.2 Peter Griffin annotation as an ontology annotation of `a:Peter`. -/
def oPeter : Ontology :=
  ⟨some aPeter, none, [], [.mk [ann0 aAuthor (.iri aSeth)] rdfsLabel (.lit (pl "Peter Griffin"))],
   [ax (.declaration (.annProp aAuthor)), ax (.declaration (.namedInd aSeth))]⟩

theorem peter_skip_header_roundtrip : roundTripsSkipHeader oPeter = true := by decide +kernel
theorem peter_literal_not_roundtrip : roundTrips oPeter = false := by decide +kernel

/-! ## OWLRDF-1 of the earlier audit, against the full model

An annotated AnnotationAssertion: Table 10 row 1 consumes the main triple (only an
owl:Annotation node blocks it), so the owl:Axiom reification is never consumed. -/

def oRdf1 : Ontology :=
  ⟨some o, none, [], [], [ax (.declaration (.annProp ap)), ax (.declaration (.annProp aq)),
    ax (.declaration (.cls A)),
    ⟨[ann0 aq (.lit (pl "1"))], .annotationAssertion ap (.iri A) (.lit (pl "a"))⟩]⟩

/-- The four owl:Axiom triples are left over; the parse fails ("G MUST be empty"). -/
theorem owlrdf1_leftover :
    Graph.sameSet ((leftover defaultParams (T oRdf1)).getD [])
      (reifTriples (.blank 0) owlAxiom (tr (.iri A) ap (.lit (.plain "a" none)))) = true := by
  decide +kernel

theorem owlrdf1_not_roundtrip : roundTrips oRdf1 = false := by decide +kernel

/-- Without the axiom annotation the same ontology round-trips. -/
theorem owlrdf1_plain_roundtrip :
    roundTrips ⟨some o, none, [], [], [ax (.declaration (.annProp ap)), ax (.declaration (.annProp aq)),
      ax (.declaration (.cls A)), ax (.annotationAssertion ap (.iri A) (.lit (pl "a")))]⟩ = true := by
  decide +kernel

/-! ## OWLRDF-2 of the earlier audit, against the full model (one-match reading)

Two axioms that differ only in their annotations share one main triple; the first owl:Axiom
node consumed removes it, and the second reification is stranded. -/

def oRdf2 : Ontology := mk
  [ ⟨[ann0 ap (.lit (pl "1"))], .subClassOf (.cls A) (.cls B)⟩,
    ⟨[ann0 ap (.lit (pl "2"))], .subClassOf (.cls A) (.cls B)⟩ ]

theorem owlrdf2_leftover_four :
    ((leftover defaultParams (T oRdf2)).map List.length) = some 4 := by decide +kernel

theorem owlrdf2_not_roundtrip : roundTrips oRdf2 = false := by decide +kernel

/-! ## Other observations, as executable facts -/

/-- EquivalentClasses with three operands comes back as two binary axioms (Table 1 emits
`T(CE1) owl:equivalentClass T(CE2) . T(CE2) owl:equivalentClass T(CE3) .`; Table 16 reads one
binary axiom per triple). Logically equivalent; not structurally equal. -/
theorem equiv3_parses_binary :
    (match parse (T (mk [ax (.equivalentClasses [.cls A, .cls B, .cls C])])) with
     | .ok o' => structEquiv o' (mk [ax (.equivalentClasses [.cls A, .cls B]),
                                     ax (.equivalentClasses [.cls B, .cls C])])
     | .error _ => false) = true := by decide +kernel

/-- `ObjectPropertyAssertion( ObjectInverseOf( OP ) a1 a2 )` comes back with the arguments
swapped and the plain property (logically equivalent; not structurally equal). -/
theorem opa_inverse_parses_swapped :
    (match parse (T (mk [ax (.objectPropertyAssertion (.inv p) (.named i) (.named j))])) with
     | .ok o' => structEquiv o' (mk [ax (.objectPropertyAssertion (.op p) (.named j) (.named i))])
     | .error _ => false) = true := by decide +kernel

/-- `InverseObjectProperties( ObjectInverseOf( P ) Q )`: both `_:b owl:inverseOf P` (the
subexpression) and `_:b owl:inverseOf Q` (the main triple) match Table 11, so which one
becomes OPE(_:b) depends on the match order; here Table 11 takes the first and the result is
the original axiom. -/
theorem invprops_inverse_first :
    roundTrips (mk [ax (.inverseObjectProperties (.inv p) (.op q))]) = true := by decide +kernel

/-- An anonymous individual in ObjectOneOf or ObjectHasValue is not parsed back (Table 13 uses
`*:y` / `*:z`). Such ontologies are outside OWL 2 DL (Structural Specification Section 11.2), so
this does not contradict Section 1. -/
theorem oneOf_anon_not_parsed :
    roundTrips (mk [ax (.subClassOf (.oneOf [.anon 0]) (.cls A))]) = false := by decide +kernel

/-! ## OWL 1 DL compatibility (Tables 5, 6, 14, 15, 18) on a hand-written graph -/

def g1 : Graph :=
  [ tr (.iri o) rdfType (.iri owlOntology),
    -- Table 5: rdfs:Class removed next to owl:Class; rdf:Property next to TransitiveProperty
    tr (.iri A) rdfType (.iri owlClass), tr (.iri A) rdfType (.iri rdfsClass),
    tr (.iri B) rdfType (.iri owlClass),
    -- Table 6: TransitiveProperty adds ObjectProperty; OntologyProperty becomes AnnotationProperty
    tr (.iri p) rdfType (.iri rdfProperty), tr (.iri p) rdfType (.iri owlTransitiveProperty),
    tr (.iri ap) rdfType (.iri owlOntologyProperty),
    tr (.iri d) rdfType (.iri owlDatatypeProperty),
    -- Table 15: owl:unionOf () is owl:Nothing
    tr (.blank 0) rdfType (.iri owlClass), tr (.blank 0) owlUnionOf (.iri rdfNil),
    tr (.iri A) rdfsSubClassOf (.blank 0),
    -- Table 14: owl:DataRange + owl:oneOf
    tr (.blank 1) rdfType (.iri owlDataRange), tr (.blank 1) owlOneOf (.blank 2),
    tr (.blank 2) rdfFirst (.lit (.typed "1" xsdInteger)), tr (.blank 2) rdfRest (.iri rdfNil),
    tr (.blank 2) rdfType (.iri rdfList),
    tr (.iri d) rdfsRange (.blank 1),
    -- Table 18: *:x owl:unionOf T(SEQ y)
    tr (.iri B) owlUnionOf (.blank 3), tr (.blank 3) rdfFirst (.iri A), tr (.blank 3) rdfRest (.iri rdfNil),
    -- annotation with the converted annotation property
    tr (.iri A) ap (.lit (.plain "x" none)) ]

/-- The full OWL 1 DL graph parses to the expected ontology. -/
theorem owl1_parses :
    (match parse g1 with
     | .ok o' => structEquiv o' ⟨some o, none, [], [],
         [ ax (.declaration (.cls A)), ax (.declaration (.cls B)), ax (.declaration (.objProp p)),
           ax (.declaration (.dataProp d)), ax (.declaration (.annProp ap)),
           ax (.transitiveObjectProperty (.op p)),
           ax (.subClassOf (.cls A) (.cls owlNothing)),
           ax (.dataPropertyRange d (.oneOf [int "1"])),
           ax (.annotationAssertion ap (.iri A) (.lit (pl "x"))),
           ax (.equivalentClasses [.cls B, .cls A]) ]⟩
     | .error _ => false) = true := by decide +kernel

/-! ## Errors -/

/-- Table 4: two ontology headers ("exactly one such pattern"). -/
theorem two_headers :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri v) rdfType (.iri owlOntology)] with
     | .error (.header 2) => true | _ => false) = true := by decide +kernel

/-- Table 4: no header. -/
theorem no_header :
    (match parse [tr (.iri A) rdfType (.iri owlClass)] with
     | .error (.header 0) => true | _ => false) = true := by decide +kernel

/-- Table 4: an ontology referenced through an ontology property is not a header candidate. -/
theorem header_ontology_property :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri v) rdfType (.iri owlOntology),
                  tr (.iri ap) rdfType (.iri owlOntologyProperty), tr (.iri o) ap (.iri v)] with
     | .error (.header 1) => true | .error _ => false | .ok _ => true) = true := by decide +kernel

/-- Table 4: two version IRIs (two ways to match). -/
theorem two_versions :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri o) owlVersionIRI (.iri v),
                  tr (.iri o) owlVersionIRI (.iri im)] with
     | .error .headerVersion => true | _ => false) = true := by decide +kernel

/-- 3.2.1: declared both as class and as datatype. -/
theorem typing_conflict :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri A) rdfType (.iri owlClass),
                  tr (.iri A) rdfType (.iri rdfsDatatype)] with
     | .error (.typing _) => true | _ => false) = true := by decide +kernel

/-- Lists that share a tail are rejected (Section 3 list condition): both DisjointUnion
triples stay in G. -/
theorem shared_tail_rejected :
    (match parse ([tr (.iri o) rdfType (.iri owlOntology)] ++
        [A, B, C, D].map (fun c => tr (.iri c) rdfType (.iri owlClass)) ++
        [tr (.iri C) owlDisjointUnionOf (.blank 0), tr (.iri D) owlDisjointUnionOf (.blank 1),
         tr (.blank 1) rdfFirst (.iri A), tr (.blank 1) rdfRest (.blank 0),
         tr (.blank 0) rdfFirst (.iri B), tr (.blank 0) rdfRest (.blank 2),
         tr (.blank 2) rdfFirst (.iri A), tr (.blank 2) rdfRest (.iri rdfNil)]) with
     | .error (.nonEmpty g) => g.length == 8 | _ => false) = true := by decide +kernel

/-! ## Section 3.1.1: includes -/

/-- A retrieval function: `im` holds a graph without header (an OWL 1 include),
`v` holds a graph with a header (a real import). -/
def incParams : Params :=
  { retrieve := fun x =>
      if x = im then some [tr (.iri C) rdfType (.iri owlClass), tr (.blank 0) rdfType (.iri owlClass),
                           tr (.blank 0) owlComplementOf (.iri C), tr (.iri D) rdfsSubClassOf (.blank 0)]
      else if x = v then some [tr (.iri v) rdfType (.iri owlOntology)]
      else none }

theorem include_merged :
    (match parseWith incParams false
        [tr (.iri o) rdfType (.iri owlOntology), tr (.iri o) owlImports (.iri im),
         tr (.iri o) owlImports (.iri v), tr (.iri D) rdfType (.iri owlClass),
         tr (.blank 0) rdfType (.iri owlClass), tr (.blank 0) owlComplementOf (.iri D),
         tr (.iri C) rdfsSubClassOf (.blank 0)] with
     | .ok o' => structEquiv o' ⟨some o, none, [v], [],
         [ ax (.declaration (.cls D)), ax (.declaration (.cls C)),
           ax (.subClassOf (.cls C) (.complementOf (.cls D))),
           ax (.subClassOf (.cls D) (.complementOf (.cls C))) ]⟩
     | .error _ => false) = true := by decide +kernel

/-! ## Every row of every table is present -/

theorem table5_rows : table5Rows.length = 14 := by decide
theorem expr_rows : exprRows.length = 1 + 5 + 25 + 2 + 5 := by decide
theorem table16_rows : table16.length = 49 := by decide
theorem table16_blank_rows : (table16.filter (!·.main)).length = 7 := by decide +kernel
theorem table18_rows : table18.length = 9 := by decide

/-! ## Small structural facts -/

/-- `T(SEQ y1 ... yn)` produces exactly 2n triples and n fresh blank nodes. -/
theorem tSeq_length : ∀ (ns : List Node) (k : Nat),
    (tSeq ns k).2.1.length = 2 * ns.length ∧ (tSeq ns k).2.2 = k + ns.length
  | [], _ => by simp [tSeq]
  | y :: ys, k => by
    have ih := tSeq_length ys (k + 1)
    rcases h : tSeq ys (k + 1) with ⟨r, g, k'⟩
    rw [h] at ih
    simp only [tSeq, h, List.length_cons]
    simp only at ih
    omega

/-- Removing triples never adds triples. -/
theorem removeAll_sub (g r : Graph) (t : Triple) (h : t ∈ removeAll g r) : t ∈ g := by
  unfold removeAll at h
  exact (List.mem_filter.mp h).1

/-- Removed triples are gone. -/
theorem removeAll_gone (g r : Graph) (t : Triple) (h : t ∈ r) : t ∉ removeAll g r := by
  unfold removeAll
  intro hm
  have := (List.mem_filter.mp hm).2
  simp [h] at this

/-- The leftover graph is always a subset of the input (after header/Table 5/6 processing,
which only remove or add declaration triples): every rule only removes triples. -/
theorem table5Row_sub (g : Graph) (rw : T5Row) (t : Triple) (h : t ∈ table5Row g rw) : t ∈ g :=
  removeAll_sub _ _ _ h

end Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks
