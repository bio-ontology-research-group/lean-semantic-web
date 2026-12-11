/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Appendix

  OWL 2 RDF-Based Semantics (Second Edition), Part 5: Section 7 (Relationship to the Direct
  Semantics, informative: corresponding datatype maps, Theorem 7.1 as a STATED claim, the
  definition of balanced graph pairs and the Balancing Lemma as stated) and Section 8
  (Comprehension Conditions, informative: Tables 8.1 - 8.6), plus the Section 8 / 9 claim that
  the comprehension conditions together with Section 5 are inconsistent (proved).

  What is delegated: the OWL 2 Direct Semantics, the reverse RDF mapping and the OWL 2 DL
  restrictions of the Structural Specification are parameters (`DirectSide`, `CPView`).
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Axiomatic

namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

/-! ## Section 7.2: Technical Note on Corresponding Datatype Maps -/

/-- An OWL 2 Direct datatype map "F(D) := ( NDT , NLS , NFS , ⋅DT , ⋅LS , ⋅FS )" (Direct
Semantics Section 2.1), over the same data values. `LS a u` is "( a , u )^LS" (defined for
a ∈ NLS(u)); `FS u F v x` reads "x ∈ ( F , v )^FS" for the datatype u (the note writes
"( F , v ) FS" without the datatype index, see Observation 8). -/
structure DirectDatatypeMap (DV : Type) where
  NDT : IRI → Prop
  NLS : IRI → String → Prop
  NFS : IRI → IRI → DV → Prop
  DT : IRI → DV → Prop
  LS : String → IRI → Option DV
  FS : IRI → IRI → DV → DV → Prop

/-- Section 7.2, technical note: "For an OWL 2 RDF-Based datatype map D, the corresponding
OWL 2 Direct datatype map F(D) ... is given by Datatype Names: NDT is defined as the set of
all IRIs u, for which there is a datatype d, such that ( u , d ) ∈ D. Lexical Space: ...
NLS(u) := LS(d) ... Facet Space: ... NFS(u) := FS(d) ... Value Space: ... (u)^DT := VS(d)
... Lexical-to-Value Mapping: ... ( a , u )^LS := L2V(d)(a) ... Facet-to-Value Mapping: ...
( F , v )^FS := F2V(d)(( F , v ))". -/
def translateDM {DV : Type} (D : DatatypeMap DV) : DirectDatatypeMap DV where
  NDT u := (D u).isSome = true
  NLS u s := ∃ d, D u = some d ∧ d.LS s
  NFS u F v := ∃ d, D u = some d ∧ d.FS F v
  DT u x := ∃ d, D u = some d ∧ d.VS x
  LS a u := (D u).map (fun d => d.L2V a)
  FS u F v x := ∃ d, D u = some d ∧ d.FS F v ∧ d.F2V F v x

/-- Check: the datatype names of F(D) for an OWL 2 RDF-Based datatype map include all of
Table 3.3, with the value spaces of the specification. -/
theorem translateDM_table33 {DS : DatatypeSpec} {D : DatatypeMap DS.DV}
    (hD : IsOwl2DatatypeMap DS D) (u : DtName) :
    (translateDM D).NDT (.dt u) ∧ ∀ x, (translateDM D).DT (.dt u) x ↔ (DS.spec u).VS x := by
  refine ⟨by simp [translateDM, hD.2 u], fun x => ?_⟩
  simp only [translateDM, hD.2 u]
  constructor
  · rintro ⟨d, hd, hx⟩
    cases hd
    exact hx
  · intro hx
    exact ⟨_, rfl, hx⟩

/-! ## Section 7.2: Theorem 7.1 (OWL 2 Correspondence Theorem), as stated -/

/-- PARAMETERS for Section 7 (other specifications):
* `Ont`: OWL 2 DL ontologies in Functional Syntax form (Structural Specification);
* `F G`: the result of "applying the reverse RDF mapping" (Mapping to RDF Graphs, Section 3);
  `some` exactly for "RDF graphs that are OWL 2 DL ontologies in RDF graph form";
* `MutuallyDL O1 O2`: "F(G1*) and F(G2*) mutually meet the restrictions on OWL 2 DL
  ontologies as specified in Section 3 of the OWL 2 Structural Specification";
* `DirectEntails FD O1 O2`: "O1 OWL 2 Direct entails O2 with respect to FD" (Direct
  Semantics, Section 2.5). -/
structure DirectSide (DS : DatatypeSpec) where
  Ont : Type
  F : Graph → Option Ont
  MutuallyDL : Ont → Ont → Prop
  DirectEntails : DirectDatatypeMap DS.DV → Ont → Ont → Prop

/-- STATED CLAIM, not proved. Theorem 7.1 (OWL 2 Correspondence Theorem): "Let D be an OWL 2
RDF-Based datatype map ... with F(D) being the OWL 2 Direct datatype map ... Let G1* and G2*
be RDF graphs that are OWL 2 DL ontologies in RDF graph form ... Let F(G1*) and F(G2*)
mutually meet the restrictions on OWL 2 DL ontologies ... Then, there exist RDF graphs G1 and
G2 that are OWL 2 DL ontologies in RDF graph form, such that all the following relationships
hold ...: F(G1) and F(G2) mutually meet the restrictions on OWL 2 DL ontologies. F(G1) OWL 2
Direct entails F(G1*) ... and F(G1*) OWL 2 Direct entails F(G1) ... F(G2) OWL 2 Direct
entails F(G2*) ... and F(G2*) OWL 2 Direct entails F(G2) ... If F(G1) OWL 2 Direct entails
F(G2) with respect to F(D), then G1 OWL 2 RDF-Based entails G2 with respect to D." -/
def Theorem71 (DS : DatatypeSpec) (P : DirectSide DS) : Prop :=
  ∀ D : DatatypeMap DS.DV, IsOwl2DatatypeMap DS D →
  ∀ G1s G2s O1s O2s, P.F G1s = some O1s → P.F G2s = some O2s → P.MutuallyDL O1s O2s →
    ∃ G1 G2 O1 O2, P.F G1 = some O1 ∧ P.F G2 = some O2 ∧ P.MutuallyDL O1 O2 ∧
      (P.DirectEntails (translateDM D) O1 O1s ∧ P.DirectEntails (translateDM D) O1s O1) ∧
      (P.DirectEntails (translateDM D) O2 O2s ∧ P.DirectEntails (translateDM D) O2s O2) ∧
      (P.DirectEntails (translateDM D) O1 O2 → Owl2EntailsG D G1 G2)

/-! ## Section 7.3: Definition (Balanced) and the Balancing Lemma, as stated -/

/-- The entity types of the OWL 2 Structural Specification (Section 5.8 there), as used in
Condition 2.1 of the definition of balanced pairs: "for every entity type T of u". -/
inductive EntityType where
  | Class | Datatype | ObjectProperty | DataProperty | AnnotationProperty | NamedIndividual
  deriving DecidableEq, Repr

/-- Condition 2.1: "t is the vocabulary class IRI corresponding to T (see Table 7 in the OWL 2
RDF Mapping ...)". Table 7 of the Mapping to RDF Graphs: Declaration( Class( C ) ) ↦ "C rdf:type
owl:Class", Datatype ↦ rdfs:Datatype, ObjectProperty ↦ owl:ObjectProperty, DataProperty ↦
owl:DatatypeProperty, AnnotationProperty ↦ owl:AnnotationProperty, NamedIndividual ↦
owl:NamedIndividual. -/
def EntityType.vocabClass : EntityType → IRI
  | .Class => owl .Class
  | .Datatype => rdfs .Datatype
  | .ObjectProperty => owl .ObjectProperty
  | .DataProperty => owl .DatatypeProperty
  | .AnnotationProperty => owl .AnnotationProperty
  | .NamedIndividual => owl .NamedIndividual

/-- PARAMETERS for the definition of balanced pairs: the outputs of the canonical parsing
process (CP) of the Mapping to RDF Graphs, which "identif[ies] within these graphs all entity
types for every non-built-in IRI ... and all sub graphs that correspond to OWL 2 language
constructs".
* `entityType G u T`: CP finds in G that the non-built-in IRI u has entity type T
  (Condition 2.1);
* the remaining fields say that a sub graph g of G is the RDF encoding of the named kind. -/
structure CPView (DS : DatatypeSpec) extends DirectSide DS where
  entityType : Graph → IRI → EntityType → Prop
  annotationEnc : Graph → Graph → Prop
  ontologyPropStmt : Graph → Graph → Prop
  deprecationStmt : Graph → Graph → Prop
  annPropAxiom : Graph → Graph → Prop
  declEnc : Graph → Graph → Prop
  propExprEnc : Graph → Graph → Prop
  classExprEnc : Graph → Graph → Prop
  dataRangeEnc : Graph → Graph → Prop
  seqEnc : Graph → Graph → Prop

/-- Condition 2.1: the typing triples required for G, "a declaration statement of the form
"u rdf:type t", where t is the vocabulary class IRI corresponding to T", for every non-built-in
IRI u and entity type T of u found by CP. (A field of `CPView` before the completion pass;
now defined from `CPView.entityType` and Table 7 of the Mapping.) -/
def CPView.typing {DS : DatatypeSpec} (P : CPView DS) (G : Graph) (t : Triple) : Prop :=
  ∃ u T, P.entityType G u T ∧ t = tr u (rdf .type) T.vocabClass

/-- A literal occurs in a graph. -/
def LitOcc (G : Graph) (l : Literal) : Prop :=
  ∃ t, G t ∧ (t.s = .lit l ∨ t.p = .lit l ∨ t.o = .lit l)

/-- g is a sub graph of G. -/
def SubGraph (g G : Graph) : Prop := ∀ t, g t → G t

/-- The ontology header triple "x rdf:type owl:Ontology". -/
def headerTriple (x : Term) : Triple := ⟨x, .iri (rdf .type), .iri (owl .Ontology)⟩

/-- Condition 3: "G2 contains exactly one ontology header consisting of a single RDF triple
of the form "x rdf:type owl:Ontology", where x is either a blank node or, if an ontology IRI
is used in G1, may alternatively equal that ontology IRI". -/
def HeaderCond (G1 G2 : Graph) : Prop :=
  ∃ x, G2 (headerTriple x) ∧ (∀ y, G2 (headerTriple y) → y = x) ∧
    (∀ t, G2 t → t.s = x → t = headerTriple x) ∧
    ((∃ b, x = .blank b) ∨ (∃ u, x = .iri u ∧ G1 (headerTriple (.iri u))))

/-- Section 7.3, Definition (Balanced): "A pair of RDF graphs ( G1 , G2 ) is called balanced,
if and only if G1 and G2 are OWL 2 DL ontologies in RDF graph form, such that all the
following conditions hold": (1) mutual OWL 2 DL restrictions; (2.1) typing triples for every
entity type of every non-built-in IRI; (2.2) "every plain or typed literal occurring in G2
also occurs in G1"; (3) the header condition; (4.1 - 4.4) "G2 does not contain" annotations,
ontology-property statements, deprecation statements, annotation property axioms; (5.1 -
5.5) entity declarations, property / class / data range expressions and sequences of G2 are
sub graphs of G1. SIMPLIFIED: the CP outputs are parameters (`CPView`). -/
def Balanced {DS : DatatypeSpec} (P : CPView DS) (G1 G2 : Graph) : Prop :=
  (∃ O1 O2, P.F G1 = some O1 ∧ P.F G2 = some O2 ∧ P.MutuallyDL O1 O2) ∧
  (∀ t, P.typing G1 t → G1 t) ∧ (∀ t, P.typing G2 t → G2 t) ∧
  (∀ l, LitOcc G2 l → LitOcc G1 l) ∧
  HeaderCond G1 G2 ∧
  (∀ g, ¬ P.annotationEnc G2 g) ∧ (∀ g, ¬ P.ontologyPropStmt G2 g) ∧
  (∀ g, ¬ P.deprecationStmt G2 g) ∧ (∀ g, ¬ P.annPropAxiom G2 g) ∧
  (∀ g, P.declEnc G2 g → SubGraph g G1) ∧ (∀ g, P.propExprEnc G2 g → SubGraph g G1) ∧
  (∀ g, P.classExprEnc G2 g → SubGraph g G1) ∧ (∀ g, P.dataRangeEnc G2 g → SubGraph g G1) ∧
  (∀ g, P.seqEnc G2 g → SubGraph g G1)

/-- Balancing Lemma, valid inputs: "all the pairs of RDF graphs ( G1* , G2* ), where G1* and
G2* are OWL 2 DL ontologies in RDF graph form, with F(G1*) and F(G2*) being the OWL 2 DL
ontologies in Functional Syntax form ... Further, F(G1*) and F(G2*) have to mutually meet the
restrictions on OWL 2 DL ontologies". The same premises as Theorem 7.1. -/
def ValidInput {DS : DatatypeSpec} (P : DirectSide DS) (G1s G2s : Graph) : Prop :=
  ∃ O1s O2s, P.F G1s = some O1s ∧ P.F G2s = some O2s ∧ P.MutuallyDL O1s O2s

/-- STATED CLAIM, not proved. Balancing Lemma: "An algorithm exists that terminates on every
valid input and that has the following input/output behavior: ... For a valid input, the
output of the algorithm is a pair of RDF graphs ( G1 , G2 ), where G1 and G2 are OWL 2 DL
ontologies in RDF graph form, such that for any OWL 2 RDF-Based datatype map D ... all the
following relationships hold ...: The pair ( G1 , G2 ) is balanced. F(G1) OWL 2 Direct entails
F(G1*) with respect to F(D), and F(G1*) OWL 2 Direct entails F(G1) with respect to F(D). F(G2)
OWL 2 Direct entails F(G2*) ..., and F(G2*) OWL 2 Direct entails F(G2) ...". The algorithm is
a total function `alg` on graph pairs (totality = termination; the output does not depend on
D, as in the text). SIMPLIFIED: graphs are predicates, so computability of `alg` is not
expressed. -/
def BalancingLemma {DS : DatatypeSpec} (P : CPView DS) : Prop :=
  ∃ alg : Graph → Graph → Graph × Graph,
  ∀ G1s G2s O1s O2s, P.F G1s = some O1s → P.F G2s = some O2s → P.MutuallyDL O1s O2s →
    ∃ O1 O2, P.F (alg G1s G2s).1 = some O1 ∧ P.F (alg G1s G2s).2 = some O2 ∧
      Balanced P (alg G1s G2s).1 (alg G1s G2s).2 ∧
      ∀ D : DatatypeMap DS.DV, IsOwl2DatatypeMap DS D →
        (P.DirectEntails (translateDM D) O1 O1s ∧ P.DirectEntails (translateDM D) O1s O1) ∧
        (P.DirectEntails (translateDM D) O2 O2s ∧ P.DirectEntails (translateDM D) O2s O2)

/-- The proof sketch's "relationship 4" for balanced pairs (STATED CLAIM, not proved): "if
F(G1) OWL 2 Direct entails F(G2) with respect to F(D), then G1 OWL 2 RDF-Based entails G2 with
respect to D". Together with `BalancingLemma` it gives `Theorem71` (`theorem71_of_parts`). -/
def BalancedEntailment {DS : DatatypeSpec} (P : CPView DS) : Prop :=
  ∀ D : DatatypeMap DS.DV, IsOwl2DatatypeMap DS D →
  ∀ G1 G2 O1 O2, P.F G1 = some O1 → P.F G2 = some O2 → Balanced P G1 G2 →
    P.DirectEntails (translateDM D) O1 O2 → Owl2EntailsG D G1 G2

/-- The structure of the proof in Section 7.3 is valid: the Balancing Lemma and the
balanced-entailment step imply Theorem 7.1 ("the claimed relationship 1 ... follows directly
from relationship 1 of the balancing lemma and from condition 1 of the definition of balanced
graph pairs. Further, the claimed relationships 2 and 3 ... follow directly ..."). -/
theorem theorem71_of_parts {DS : DatatypeSpec} (P : CPView DS)
    (hB : BalancingLemma P) (hE : BalancedEntailment P) : Theorem71 DS P.toDirectSide := by
  intro D hD G1s G2s O1s O2s h1 h2 hm
  obtain ⟨alg, hB⟩ := hB
  obtain ⟨O1, O2, hF1, hF2, hbal, hrel⟩ := hB G1s G2s O1s O2s h1 h2 hm
  generalize (alg G1s G2s).1 = G1 at hF1 hbal
  generalize (alg G1s G2s).2 = G2 at hF2 hbal
  obtain ⟨O1', O2', hF1', hF2', hmut⟩ := hbal.1
  rw [hF1] at hF1'
  rw [hF2] at hF2'
  cases hF1'
  cases hF2'
  exact ⟨G1, G2, O1, O2, hF1, hF2, hmut, (hrel D hD).1, (hrel D hD).2,
    fun hd => hE D hD G1 G2 O1 O2 hF1 hF2 hbal hd⟩

/-! ## Section 8: Comprehension Conditions (Tables 8.1 - 8.6) -/

section Comprehension
variable {DS : DatatypeSpec} (D : DatatypeMap DS.DV) (I : Interp DS)

/-- Table 8.1: "if a1 , … , an ∈ IR then exists z1 , … , zn ∈ IR : ( z1 , a1 ) ∈
IEXT(I(rdf:first)) , ( z1 , z2 ) ∈ IEXT(I(rdf:rest)) , … , ( zn , an ) ∈ IEXT(I(rdf:first)) ,
( zn , I(rdf:nil) ) ∈ IEXT(I(rdf:rest))". -/
def Table81 : Prop := ∀ as : List I.U, as ≠ [] → ∃ s, I.IsSeq s as

/-- Table 8.2: Comprehension Conditions for Boolean Connectives. -/
structure Table82 : Prop where
  /-- "s sequence of c1 , … , cn ∈ IC | exists z : ( z , s ) ∈ IEXT(I(owl:intersectionOf))" -/
  intersectionOf : ∀ s cs, I.IsSeq s cs → (∀ c ∈ cs, I.IC c) →
    ∃ z, I.ext (owl .intersectionOf) z s
  /-- "s sequence of c1 , … , cn ∈ IC | exists z : ( z , s ) ∈ IEXT(I(owl:unionOf))" -/
  unionOf : ∀ s cs, I.IsSeq s cs → (∀ c ∈ cs, I.IC c) → ∃ z, I.ext (owl .unionOf) z s
  /-- "c ∈ IC | exists z : ( z , c ) ∈ IEXT(I(owl:complementOf))" -/
  complementOf : ∀ c, I.IC c → ∃ z, I.ext (owl .complementOf) z c
  /-- "d ∈ IDC | exists z : ( z , d ) ∈ IEXT(I(owl:datatypeComplementOf))" -/
  datatypeComplementOf : ∀ d, I.IDC d → ∃ z, I.ext (owl .datatypeComplementOf) z d

/-- Table 8.3: "s sequence of a1 , … , an ∈ IR | exists z : ( z , s ) ∈ IEXT(I(owl:oneOf))". -/
def Table83 : Prop := ∀ s as, I.IsSeq s as → ∃ z, I.ext (owl .oneOf) z s

/-- Table 8.4: Comprehension Conditions for Property Restrictions. -/
structure Table84 : Prop where
  someValuesFrom : ∀ c p, I.IC c → I.IP p →
    ∃ z, I.ext (owl .someValuesFrom) z c ∧ I.ext (owl .onProperty) z p
  someValuesFrom_n : ∀ c s ps, I.IC c → I.IsSeq s ps → (∀ p ∈ ps, I.IP p) → ps ≠ [] →
    ∃ z, I.ext (owl .someValuesFrom) z c ∧ I.ext (owl .onProperties) z s
  allValuesFrom : ∀ c p, I.IC c → I.IP p →
    ∃ z, I.ext (owl .allValuesFrom) z c ∧ I.ext (owl .onProperty) z p
  allValuesFrom_n : ∀ c s ps, I.IC c → I.IsSeq s ps → (∀ p ∈ ps, I.IP p) → ps ≠ [] →
    ∃ z, I.ext (owl .allValuesFrom) z c ∧ I.ext (owl .onProperties) z s
  hasValue : ∀ a p, I.IP p → ∃ z, I.ext (owl .hasValue) z a ∧ I.ext (owl .onProperty) z p
  /-- "p ∈ IP | ( z , I("true"^^xsd:boolean) ) ∈ IEXT(I(owl:hasSelf)) , ( z , p ) ∈
  IEXT(I(owl:onProperty))" -/
  hasSelf : ∀ p, I.IP p →
    ∃ z, I.ext (owl .hasSelf) z (I.IL "true" (xsd .boolean)) ∧ I.ext (owl .onProperty) z p
  minCardinality : ∀ n p, I.INNI n → I.IP p →
    ∃ z, I.ext (owl .minCardinality) z n ∧ I.ext (owl .onProperty) z p
  maxCardinality : ∀ n p, I.INNI n → I.IP p →
    ∃ z, I.ext (owl .maxCardinality) z n ∧ I.ext (owl .onProperty) z p
  cardinality : ∀ n p, I.INNI n → I.IP p →
    ∃ z, I.ext (owl .cardinality) z n ∧ I.ext (owl .onProperty) z p
  minQC_class : ∀ n c p, I.INNI n → I.IC c → I.IP p →
    ∃ z, I.ext (owl .minQualifiedCardinality) z n ∧ I.ext (owl .onClass) z c ∧
      I.ext (owl .onProperty) z p
  minQC_data : ∀ n d p, I.INNI n → I.IDC d → I.IODP p →
    ∃ z, I.ext (owl .minQualifiedCardinality) z n ∧ I.ext (owl .onDataRange) z d ∧
      I.ext (owl .onProperty) z p
  maxQC_class : ∀ n c p, I.INNI n → I.IC c → I.IP p →
    ∃ z, I.ext (owl .maxQualifiedCardinality) z n ∧ I.ext (owl .onClass) z c ∧
      I.ext (owl .onProperty) z p
  maxQC_data : ∀ n d p, I.INNI n → I.IDC d → I.IODP p →
    ∃ z, I.ext (owl .maxQualifiedCardinality) z n ∧ I.ext (owl .onDataRange) z d ∧
      I.ext (owl .onProperty) z p
  QC_class : ∀ n c p, I.INNI n → I.IC c → I.IP p →
    ∃ z, I.ext (owl .qualifiedCardinality) z n ∧ I.ext (owl .onClass) z c ∧
      I.ext (owl .onProperty) z p
  QC_data : ∀ n d p, I.INNI n → I.IDC d → I.IODP p →
    ∃ z, I.ext (owl .qualifiedCardinality) z n ∧ I.ext (owl .onDataRange) z d ∧
      I.ext (owl .onProperty) z p

/-- Table 8.5: "d ∈ IDC , f1 , … , fn ∈ IODP , v1 , … , vn ∈ LV , ( f1 , v1 ) , … , ( fn , vn )
∈ IFS(d) | exists z ∈ IR , s sequence of z1 , … , zn ∈ IR : ( z , d ) ∈
IEXT(I(owl:onDatatype)) , ( z , s ) ∈ IEXT(I(owl:withRestrictions)) , ( z1 , v1 ) ∈ IEXT(f1)
, … , ( zn , vn ) ∈ IEXT(fn)". The pairs (fk, vk) are the list `fvs`. -/
def Table85 : Prop :=
  ∀ d (fvs : List (I.U × I.U)), I.IDC d →
    (∀ fv ∈ fvs, I.IODP fv.1 ∧ I.LV fv.2 ∧ IFS D I d fv.1 fv.2) →
    ∃ z s zs, I.IsSeq s zs ∧ I.ext (owl .onDatatype) z d ∧ I.ext (owl .withRestrictions) z s ∧
      All2 (fun zk fv => I.IEXT fv.1 zk fv.2) zs fvs

/-- Table 8.6: "p ∈ IP | exists z ∈ IR : ( z , p ) ∈ IEXT(I(owl:inverseOf))". -/
def Table86 : Prop := ∀ p, I.IP p → ∃ z, I.ext (owl .inverseOf) z p

/-- Section 8: all comprehension conditions. -/
structure Comprehension : Prop where
  t81 : Table81 I
  t82 : Table82 I
  t83 : Table83 I
  t84 : Table84 I
  t85 : Table85 D I
  t86 : Table86 I

end Comprehension

/-! ## Section 8 / 9 claim: comprehension + Section 5 is inconsistent

Section 8: "The comprehension conditions ... have proven to lead to formal inconsistency";
Section 9: "combining the comprehension conditions with the normative set of semantic
conditions in Section 5 would lead to formal inconsistency of the resulting semantics (Issue
119)". Proved here with two comprehension rows only (Russell's paradox): the self restriction
on rdf:type has the extension { x | x ∈ ICEXT(x) }, its complement { x | x ∉ ICEXT(x) }. -/

/-- A row of Table 5.3 holds. -/
theorem row53 {DS : DatatypeSpec} {I : Interp DS} (h53 : Table53 I) (r : PropRow)
    (hr : r ∈ table53) : r.holds I := h53 r (List.mem_append_left _ hr)

/-- Two comprehension rows (Table 8.4 owl:hasSelf, Table 8.2 owl:complementOf) are already
incompatible with Section 5 and the RDF axioms. -/
theorem comprehension_inconsistent {DS : DatatypeSpec} {D : DatatypeMap DS.DV}
    (I : DInterp DS D) (hI : IsOwl2Interp I)
    (hS : ∀ p, I.IP p →
      ∃ z, I.ext (owl .hasSelf) z (I.IL "true" (xsd .boolean)) ∧ I.ext (owl .onProperty) z p)
    (hC : ∀ c, I.IC c → ∃ z, I.ext (owl .complementOf) z c) : False := by
  obtain ⟨_, te, _, sec⟩ := hI
  -- I(rdf:type) ∈ IP (RDF axiomatic triple "rdf:type rdf:type rdf:Property")
  have htype : I.IP (I.IS (rdf .type)) :=
    I.IEXT_dom _ _ _ (ext_of_holdsG I (I.rdfC.axioms (tr (rdf .type) (rdf .type) (rdf .Property))
      (by decide)))
  obtain ⟨z, hz1, hz2⟩ := hS _ htype
  -- z is a restriction (Table 5.3, owl:hasSelf), hence a class (Table 5.2, owl:Restriction)
  have hzR : I.cext (owl .Restriction) z :=
    ((row53 sec.t53 ⟨owl .hasSelf, [.IP], .subProd RR .IR⟩ (by decide)).2 _ _ hz1).1
  have hzC : I.IC z := (row52 I sec.t52 ⟨owl .Restriction, .IC, .sub, .IC⟩ (by decide)).2 z hzR
  -- ICEXT(z) = { x | ( x , x ) ∈ IEXT(I(rdf:type)) } (Table 5.6, owl:hasSelf)
  have hzext := sec.t56.hasSelf z _ _ hz1 hz2
  obtain ⟨w, hw⟩ := hC z hzC
  -- ICEXT(w) = IR \ ICEXT(z) (Table 5.4, owl:complementOf)
  have hwext := ((sec.t54.complementOf w z).1 hw).2.2
  have key : I.ICEXT w w ↔ ¬ I.ICEXT w w := by
    constructor
    · intro h h'
      exact (hwext w).1 h ((hzext w).2 h')
    · intro h
      exact (hwext w).2 (fun hz => h ((hzext w).1 hz))
  by_cases h : I.ICEXT w w
  · exact (key.1 h) h
  · exact h (key.2 h)

/-- Section 8 / 9 claim: no OWL 2 RDF-Based interpretation satisfies the comprehension
conditions. -/
theorem no_owl2_interp_with_comprehension {DS : DatatypeSpec} {D : DatatypeMap DS.DV}
    (I : DInterp DS D) (hI : IsOwl2Interp I) (hc : Comprehension D I.toInterp) : False :=
  comprehension_inconsistent I hI hc.t84.hasSelf hc.t82.complementOf

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
