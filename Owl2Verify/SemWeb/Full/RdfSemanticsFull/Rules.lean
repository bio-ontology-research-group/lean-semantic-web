import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Models

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Rules

  RDF 1.1 Semantics, part 6 of 6: Section 10 (RDF datasets), Appendix A (entailment rules:
  the rule tables, the two closure procedures, an executable closure, soundness, and the
  completeness statement as a stated claim, refuted on the earlier audit's witness RS-1),
  Appendix B (pre-interpretations, stated claims), Appendix D (the non-entailment examples
  for reification, containers and collections).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Section 10: RDF datasets -/

/-- Section 10: "RDF datasets, defined in RDF Concepts [RDF11-CONCEPTS], package up zero or
    more named RDF graphs along with a single unnamed, default RDF graph.  The graphs in a
    single dataset may share blank nodes."  Graph names are IRIs or blank nodes (RDF
    Concepts 4); a finite list of named graphs. -/
structure Dataset where
  default : Graph
  named : List (Term × Graph)

/-- Graph names are IRIs or blank nodes, and distinct (RDF Concepts 4). -/
def Dataset.WF (ds : Dataset) : Prop :=
  (∀ p ∈ ds.named, p.1.isName = false ∨ ∃ i, p.1 = .iri i) ∧ (ds.named.map Prod.fst).Nodup

/-- Section 10: "When used in this way, a dataset SHOULD be understood to have at least the
    same content as its default graph": any notion of dataset satisfaction `satDS` that
    respects this makes the default graph true whenever the dataset is. -/
def DatasetContentAtLeastDefault (satDS : SimpleInterp → Dataset → Prop) : Prop :=
  ∀ I ds, satDS I ds → I.Sat ds.default

/-- Section 10: the example extension "could set up a modal-like interpretation structure so
    that entailment between datasets would require RDF graph entailments between the graphs
    with the same name (adding in empty graphs as required)".  Not normative; one reading. -/
def Dataset.graphOf (ds : Dataset) (n : Term) : Graph :=
  match ds.named.find? (·.1 == n) with
  | some p => p.2
  | none => emptyGraph

def ModalDatasetEntails (d1 d2 : Dataset) : Prop :=
  SimpleEntails d1.default d2.default ∧
    ∀ n, (∃ g, (n, g) ∈ d1.named ∨ (n, g) ∈ d2.named) →
      SimpleEntails (d1.graphOf n) (d2.graphOf n)

/-! ## Appendix A: entailment rules -/

/-- Container membership property IRIs occurring in a graph (as an IRI or as a datatype
    IRI). -/
def cmpOccurs (E : Graph) (n : Nat) : Prop := 1 ≤ n ∧ E.hasIri (.cmp n)

/-- The generalized RDF (`rdfs = false`) or RDFS (`rdfs = true`) closure of S towards E,
    Appendix A:
    1. "Add to S all the RDF (and RDFS) axiomatic triples which do not contain any container
       membership property IRI.
    2. For each container membership property IRI which occurs in E, add the RDF (and RDFS)
       axiomatic triples which contain that IRI.
    3. If no triples were added in step 2., add the RDF (and RDFS) axiomatic triples which
       contain rdf:_1.
    4. Apply the rules GrdfD1 and rdfD2 (and the rules rdfs1 through rdfs13), with
       D={rdf:langString, xsd:string), to the set in all possible ways, to exhaustion."
    GrdfD1 is read as applying to every well-formed literal whose datatype IRI is in D,
    language-tagged strings included (earlier audit RS-4 discusses the other reading). -/
inductive GClosure (rdfs : Bool) (S E : Graph) : Triple → Prop where
  | src {t} : S t → GClosure rdfs S E t
  | axRdf {t} : t ∈ rdfAxiomsBase → GClosure rdfs S E t
  | axRdfs {t} : rdfs = true → t ∈ rdfsAxiomsBase → GClosure rdfs S E t
  | cmpE {n t} : cmpOccurs E n → t ∈ rdfAxiomsCmp n → GClosure rdfs S E t
  | cmpEs {n t} : rdfs = true → cmpOccurs E n → t ∈ rdfsAxiomsCmp n → GClosure rdfs S E t
  | cmp1 {t} : (¬ ∃ n, cmpOccurs E n) → t ∈ rdfAxiomsCmp 1 → GClosure rdfs S E t
  | cmp1s {t} : rdfs = true → (¬ ∃ n, cmpOccurs E n) → t ∈ rdfsAxiomsCmp 1 → GClosure rdfs S E t
  /-- GrdfD1: "xxx aaa "sss"^^ddd . for ddd in D" ⇒ ""sss"^^ddd rdf:type ddd ." -/
  | grdfD1 {x a l} : GClosure rdfs S E ⟨x, a, .lit l⟩ → l.WF → D_rdf l.dt →
      GClosure rdfs S E ⟨.lit l, .iri .type, .iri l.dt⟩
  /-- rdfD2: "xxx aaa yyy ." ⇒ "aaa rdf:type rdf:Property ." -/
  | rdfD2 {x a y} : GClosure rdfs S E ⟨x, a, y⟩ → GClosure rdfs S E ⟨a, .iri .type, .iri .Property⟩
  | rdfs1 {a} : rdfs = true → D_rdf a → GClosure rdfs S E ⟨.iri a, .iri .type, .iri .Datatype⟩
  | rdfs2 {a x y z} : rdfs = true → GClosure rdfs S E ⟨a, .iri .domain, x⟩ →
      GClosure rdfs S E ⟨y, a, z⟩ → GClosure rdfs S E ⟨y, .iri .type, x⟩
  | rdfs3 {a x y z} : rdfs = true → GClosure rdfs S E ⟨a, .iri .range, x⟩ →
      GClosure rdfs S E ⟨y, a, z⟩ → GClosure rdfs S E ⟨z, .iri .type, x⟩
  | rdfs4a {x a y} : rdfs = true → GClosure rdfs S E ⟨x, a, y⟩ →
      GClosure rdfs S E ⟨x, .iri .type, .iri .Resource⟩
  | rdfs4b {x a y} : rdfs = true → GClosure rdfs S E ⟨x, a, y⟩ →
      GClosure rdfs S E ⟨y, .iri .type, .iri .Resource⟩
  | rdfs5 {x y z} : rdfs = true → GClosure rdfs S E ⟨x, .iri .subPropertyOf, y⟩ →
      GClosure rdfs S E ⟨y, .iri .subPropertyOf, z⟩ → GClosure rdfs S E ⟨x, .iri .subPropertyOf, z⟩
  | rdfs6 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri .type, .iri .Property⟩ →
      GClosure rdfs S E ⟨x, .iri .subPropertyOf, x⟩
  | rdfs7 {a b x y} : rdfs = true → GClosure rdfs S E ⟨a, .iri .subPropertyOf, b⟩ →
      GClosure rdfs S E ⟨x, a, y⟩ → GClosure rdfs S E ⟨x, b, y⟩
  | rdfs8 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri .type, .iri .Class⟩ →
      GClosure rdfs S E ⟨x, .iri .subClassOf, .iri .Resource⟩
  | rdfs9 {x y z} : rdfs = true → GClosure rdfs S E ⟨x, .iri .subClassOf, y⟩ →
      GClosure rdfs S E ⟨z, .iri .type, x⟩ → GClosure rdfs S E ⟨z, .iri .type, y⟩
  | rdfs10 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri .type, .iri .Class⟩ →
      GClosure rdfs S E ⟨x, .iri .subClassOf, x⟩
  | rdfs11 {x y z} : rdfs = true → GClosure rdfs S E ⟨x, .iri .subClassOf, y⟩ →
      GClosure rdfs S E ⟨y, .iri .subClassOf, z⟩ → GClosure rdfs S E ⟨x, .iri .subClassOf, z⟩
  | rdfs12 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri .type, .iri .ContainerMembershipProperty⟩ →
      GClosure rdfs S E ⟨x, .iri .subPropertyOf, .iri .member⟩
  | rdfs13 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri .type, .iri .Datatype⟩ →
      GClosure rdfs S E ⟨x, .iri .subClassOf, .iri .Literal⟩

/-- The first procedure of Appendix A (legal RDF, rule rdfD1 instead of GrdfD1):
    "1. Add to S all the RDF (or RDF and RDFS) axiomatic triples except those containing the
    container membership property IRIs rdf:_1, rdf:_2, ....
    2. For every container membership property IRI which occurs in E, add the RDF (or RDF
    and RDFS) axiomatic triples which contain that IRI.
    3. Apply the RDF (or RDF and RDFS) inference patterns as rules, adding each conclusion to
    the graph, to exhaustion".  rdfD1's blank node "_:nnn" is allocated by an injective
    `bn : Literal → Nat` (the same blank node is reused for the same literal, as the closing
    remark of Appendix A suggests: "the introduced blank node can be used as a substitute for
    the literal in subsequent derivations"); its freshness is a hypothesis of the users. -/
inductive RClosure (rdfs : Bool) (bn : Literal → Nat) (S E : Graph) : Triple → Prop where
  | src {t} : S t → RClosure rdfs bn S E t
  | axRdf {t} : t ∈ rdfAxiomsBase → RClosure rdfs bn S E t
  | axRdfs {t} : rdfs = true → t ∈ rdfsAxiomsBase → RClosure rdfs bn S E t
  | cmpE {n t} : cmpOccurs E n → t ∈ rdfAxiomsCmp n → RClosure rdfs bn S E t
  | cmpEs {n t} : rdfs = true → cmpOccurs E n → t ∈ rdfsAxiomsCmp n → RClosure rdfs bn S E t
  /-- rdfD1: "xxx aaa "sss"^^ddd . for ddd in D" ⇒ "xxx aaa _:nnn . _:nnn rdf:type ddd ." -/
  | rdfD1a {x a l} : RClosure rdfs bn S E ⟨x, a, .lit l⟩ → l.WF → D_rdf l.dt →
      RClosure rdfs bn S E ⟨x, a, .bnode (bn l)⟩
  | rdfD1b {x a l} : RClosure rdfs bn S E ⟨x, a, .lit l⟩ → l.WF → D_rdf l.dt →
      RClosure rdfs bn S E ⟨.bnode (bn l), .iri .type, .iri l.dt⟩
  | rdfD2 {x a y} : RClosure rdfs bn S E ⟨x, a, y⟩ →
      RClosure rdfs bn S E ⟨a, .iri .type, .iri .Property⟩
  | rdfs1 {a} : rdfs = true → D_rdf a → RClosure rdfs bn S E ⟨.iri a, .iri .type, .iri .Datatype⟩
  | rdfs2 {a x y z} : rdfs = true → RClosure rdfs bn S E ⟨a, .iri .domain, x⟩ →
      RClosure rdfs bn S E ⟨y, a, z⟩ → RClosure rdfs bn S E ⟨y, .iri .type, x⟩
  | rdfs3 {a x y z} : rdfs = true → RClosure rdfs bn S E ⟨a, .iri .range, x⟩ →
      RClosure rdfs bn S E ⟨y, a, z⟩ → RClosure rdfs bn S E ⟨z, .iri .type, x⟩
  | rdfs4a {x a y} : rdfs = true → RClosure rdfs bn S E ⟨x, a, y⟩ →
      RClosure rdfs bn S E ⟨x, .iri .type, .iri .Resource⟩
  | rdfs4b {x a y} : rdfs = true → RClosure rdfs bn S E ⟨x, a, y⟩ →
      RClosure rdfs bn S E ⟨y, .iri .type, .iri .Resource⟩
  | rdfs5 {x y z} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .subPropertyOf, y⟩ →
      RClosure rdfs bn S E ⟨y, .iri .subPropertyOf, z⟩ →
      RClosure rdfs bn S E ⟨x, .iri .subPropertyOf, z⟩
  | rdfs6 {x} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .type, .iri .Property⟩ →
      RClosure rdfs bn S E ⟨x, .iri .subPropertyOf, x⟩
  | rdfs7 {a b x y} : rdfs = true → RClosure rdfs bn S E ⟨a, .iri .subPropertyOf, b⟩ →
      RClosure rdfs bn S E ⟨x, a, y⟩ → RClosure rdfs bn S E ⟨x, b, y⟩
  | rdfs8 {x} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .type, .iri .Class⟩ →
      RClosure rdfs bn S E ⟨x, .iri .subClassOf, .iri .Resource⟩
  | rdfs9 {x y z} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .subClassOf, y⟩ →
      RClosure rdfs bn S E ⟨z, .iri .type, x⟩ → RClosure rdfs bn S E ⟨z, .iri .type, y⟩
  | rdfs10 {x} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .type, .iri .Class⟩ →
      RClosure rdfs bn S E ⟨x, .iri .subClassOf, x⟩
  | rdfs11 {x y z} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .subClassOf, y⟩ →
      RClosure rdfs bn S E ⟨y, .iri .subClassOf, z⟩ → RClosure rdfs bn S E ⟨x, .iri .subClassOf, z⟩
  | rdfs12 {x} : rdfs = true →
      RClosure rdfs bn S E ⟨x, .iri .type, .iri .ContainerMembershipProperty⟩ →
      RClosure rdfs bn S E ⟨x, .iri .subPropertyOf, .iri .member⟩
  | rdfs13 {x} : rdfs = true → RClosure rdfs bn S E ⟨x, .iri .type, .iri .Datatype⟩ →
      RClosure rdfs bn S E ⟨x, .iri .subClassOf, .iri .Literal⟩

/-- First procedure, step 4: "Determine if E has an instance which is a subset of the set,
    i.e. whether the enlarged set simply entails E." -/
def RProcedureAccepts (rdfs : Bool) (bn : Literal → Nat) (S E : Graph) : Prop :=
  SimpleEntails (RClosure rdfs bn S E) E

/-- Appendix A completeness statement for RDF, as stated: "If S is RDF (RDFS) consistent,
    then S RDF entails (RDFS entails) E just when the generalized RDF (RDFS) closure of S
    towards E simply entails E." (stated claim, for a datatype theory T). -/
def CompletenessClaimRdf (T : DatatypeTheory) : Prop :=
  ∀ S E : Graph, S.IsRdf → E.IsRdf → RdfSatisfiable T D_rdf S →
    (RdfEntails T D_rdf S E ↔ SimpleEntails (GClosure false S E) E)

def CompletenessClaimRdfs (T : DatatypeTheory) : Prop :=
  ∀ S E : Graph, S.IsRdf → E.IsRdf → RdfsSatisfiable T D_rdf S →
    (RdfsEntails T D_rdf S E ↔ SimpleEntails (GClosure true S E) E)

/-- Appendix A: "The closures are finite. The generation process is decidable and of
    polynomial complexity." (stated claim; for finite S and E). -/
def ClosureFiniteClaim : Prop :=
  ∀ (rdfs : Bool) (S E : List Triple), ∃ L : List Triple,
    ∀ t, GClosure rdfs (ofList S) (ofList E) t ↔ t ∈ L

/-! ### Soundness of the closures ("This process is clearly correct") -/

section soundness

variable {T : DatatypeTheory}

theorem ground_true_plus (I : SimpleInterp) (A : Nat → I.U) {t : Triple} (hg : t.Ground)
    (h : I.TrueUnder I.den t) : I.TrueUnder (I.plus A) t := (I.trueUnder_ground A hg).2 h

theorem rdfAxiomsBase_ground {t : Triple} (h : t ∈ rdfAxiomsBase) : t.Ground := by
  intro b hb; exact rdfAxioms_ground b ⟨t, Or.inl h, hb⟩

theorem list_tri_ground (L : List Triple) (hL : ∀ t ∈ L, ∃ a b c, t = tri a b c) {t : Triple}
    (h : t ∈ L) : t.Ground := by
  obtain ⟨a, b, c, rfl⟩ := hL t h; exact tri_ground a b c

theorem rdfsAxiomsBase_tri : ∀ t ∈ rdfsAxiomsBase, ∃ a b c, t = tri a b c := by
  intro t ht
  simp only [rdfsAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    exact ⟨_, _, _, h⟩

theorem rdfsAxiomsCmp_tri (n : Nat) : ∀ t ∈ rdfsAxiomsCmp n, ∃ a b c, t = tri a b c := by
  intro t ht
  simp only [rdfsAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h <;> exact ⟨_, _, _, h⟩

theorem rdfAxiomsCmp_tri (n : Nat) : ∀ t ∈ rdfAxiomsCmp n, ∃ a b c, t = tri a b c := by
  intro t ht
  simp only [rdfAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
  exact ⟨_, _, _, ht⟩

/-- Every triple of the generalized RDF closure is true under every [I+A] that makes S true,
    in every RDF interpretation recognizing {rdf:langString, xsd:string}. -/
theorem gclosure_rdf_sound (I : RdfInterp T D_rdf) (A : Nat → I.U) (S E : Graph)
    (hS : ∀ t, S t → I.TrueUnder (I.plus A) t) :
    ∀ t, GClosure false S E t → I.TrueUnder (I.plus A) t := by
  have hvi : ∀ i, I.plus A (.iri i) = some (I.IS i) := fun _ => rfl
  intro t h
  induction h with
  | src h => exact hS _ h
  | axRdf h => exact ground_true_plus _ A (rdfAxiomsBase_ground h) (I.axioms _ (Or.inl h))
  | axRdfs h => cases h
  | cmpE hn h =>
    exact ground_true_plus _ A (list_tri_ground _ (rdfAxiomsCmp_tri _) h)
      (I.axioms _ (Or.inr ⟨_, hn.1, h⟩))
  | cmpEs h => cases h
  | cmp1 _ h =>
    exact ground_true_plus _ A (list_tri_ground _ (rdfAxiomsCmp_tri _) h)
      (I.axioms _ (Or.inr ⟨1, Nat.le_refl 1, h⟩))
  | cmp1s h => cases h
  | grdfD1 _ hwf hD ih => exact grdfD1_sound I _ _ _ _ rfl hwf hD hvi ih
  | rdfD2 _ ih => exact rdfD2_sound I _ hvi _ _ _ ih
  | rdfs1 h => cases h
  | rdfs2 h => cases h
  | rdfs3 h => cases h
  | rdfs4a h => cases h
  | rdfs4b h => cases h
  | rdfs5 h => cases h
  | rdfs6 h => cases h
  | rdfs7 h => cases h
  | rdfs8 h => cases h
  | rdfs9 h => cases h
  | rdfs10 h => cases h
  | rdfs11 h => cases h
  | rdfs12 h => cases h
  | rdfs13 h => cases h

/-- The same for the generalized RDFS closure and RDFS interpretations. -/
theorem gclosure_rdfs_sound (I : RdfsInterp T D_rdf) (A : Nat → I.U) (S E : Graph)
    (hS : ∀ t, S t → I.TrueUnder (I.plus A) t) :
    ∀ t, GClosure true S E t → I.TrueUnder (I.plus A) t := by
  have hvi : ∀ i, I.plus A (.iri i) = some (I.IS i) := fun _ => rfl
  intro t h
  induction h with
  | src h => exact hS _ h
  | axRdf h => exact ground_true_plus _ A (rdfAxiomsBase_ground h) (I.axioms _ (Or.inl h))
  | axRdfs _ h =>
    exact ground_true_plus _ A (list_tri_ground _ rdfsAxiomsBase_tri h) (I.axiomsS _ (Or.inl h))
  | cmpE hn h =>
    exact ground_true_plus _ A (list_tri_ground _ (rdfAxiomsCmp_tri _) h)
      (I.axioms _ (Or.inr ⟨_, hn.1, h⟩))
  | cmpEs _ hn h =>
    exact ground_true_plus _ A (list_tri_ground _ (rdfsAxiomsCmp_tri _) h)
      (I.axiomsS _ (Or.inr ⟨_, hn.1, h⟩))
  | cmp1 _ h =>
    exact ground_true_plus _ A (list_tri_ground _ (rdfAxiomsCmp_tri _) h)
      (I.axioms _ (Or.inr ⟨1, Nat.le_refl 1, h⟩))
  | cmp1s _ _ h =>
    exact ground_true_plus _ A (list_tri_ground _ (rdfsAxiomsCmp_tri _) h)
      (I.axiomsS _ (Or.inr ⟨1, Nat.le_refl 1, h⟩))
  | grdfD1 _ hwf hD ih => exact grdfD1_sound I.toRdfInterp _ _ _ _ rfl hwf hD hvi ih
  | rdfD2 _ ih => exact rdfD2_sound I.toRdfInterp _ hvi _ _ _ ih
  | rdfs1 _ hD => exact rdfs1_sound I _ hvi _ hD
  | rdfs2 _ _ _ ih1 ih2 => exact rdfs2_sound I _ hvi _ _ _ _ ih1 ih2
  | rdfs3 _ _ _ ih1 ih2 => exact rdfs3_sound I _ hvi _ _ _ _ ih1 ih2
  | rdfs4a _ _ ih => exact rdfs4a_sound I _ hvi _ _ _ ih
  | rdfs4b _ _ ih => exact rdfs4b_sound I _ hvi _ _ _ ih
  | rdfs5 _ _ _ ih1 ih2 => exact rdfs5_sound I _ hvi _ _ _ ih1 ih2
  | rdfs6 _ _ ih => exact rdfs6_sound I _ hvi _ ih
  | rdfs7 _ _ _ ih1 ih2 => exact rdfs7_sound I _ hvi _ _ _ _ ih1 ih2
  | rdfs8 _ _ ih => exact rdfs8_sound I _ hvi _ ih
  | rdfs9 _ _ _ ih1 ih2 => exact rdfs9_sound I _ hvi _ _ _ ih1 ih2
  | rdfs10 _ _ ih => exact rdfs10_sound I _ hvi _ ih
  | rdfs11 _ _ _ ih1 ih2 => exact rdfs11_sound I _ hvi _ _ _ ih1 ih2
  | rdfs12 _ _ ih => exact rdfs12_sound I _ hvi _ ih
  | rdfs13 _ _ ih => exact rdfs13_sound I _ hvi _ ih

/-- Appendix A, the "if" half of completeness: "if it gives a positive result then indeed S
    does RDF (RDFS) entail E" (for the generalized closures). -/
theorem gclosure_rdf_correct (S E : Graph) (h : SimpleEntails (GClosure false S E) E) :
    RdfEntails T D_rdf S E := by
  rintro I ⟨A, hA, hS⟩
  exact h I.toSimpleInterp ⟨A, hA, gclosure_rdf_sound I A S E hS⟩

theorem gclosure_rdfs_correct (S E : Graph) (h : SimpleEntails (GClosure true S E) E) :
    RdfsEntails T D_rdf S E := by
  rintro I ⟨A, hA, hS⟩
  exact h I.toSimpleInterp ⟨A, hA, gclosure_rdfs_sound I A S E hS⟩

end soundness

/-! ### The two worked examples of Appendix A -/

abbrev exT (s : String) : Term := exI s

/-- Appendix A, second example: "ex:a rdfs:subPropertyOf _:b . _:b rdfs:domain ex:c .
    ex:d ex:a ex:e ." derives "ex:d _:b ex:e . by rdfs7" and "ex:d rdf:type ex:c . by
    rdfs2" (the document prints "ex:d _:b ex:c", see Observations). -/
def appA_S2 : List Triple :=
  [⟨exT "ex:a", .iri .subPropertyOf, .bnode 0⟩, ⟨.bnode 0, .iri .domain, exT "ex:c"⟩,
   ⟨exT "ex:d", exT "ex:a", exT "ex:e"⟩]

theorem appA_example2 :
    GClosure true (ofList appA_S2) emptyGraph ⟨exT "ex:d", .iri .type, exT "ex:c"⟩ := by
  have h1 : GClosure true (ofList appA_S2) emptyGraph ⟨exT "ex:a", .iri .subPropertyOf, .bnode 0⟩ :=
    .src (by simp [ofList, appA_S2])
  have h2 : GClosure true (ofList appA_S2) emptyGraph ⟨.bnode 0, .iri .domain, exT "ex:c"⟩ :=
    .src (by simp [ofList, appA_S2])
  have h3 : GClosure true (ofList appA_S2) emptyGraph ⟨exT "ex:d", exT "ex:a", exT "ex:e"⟩ :=
    .src (by simp [ofList, appA_S2])
  exact .rdfs2 rfl h2 (.rdfs7 rfl h1 h3)

/-- Hence (soundness) the second example is an RDFS entailment. -/
theorem appA_example2_entailed :
    RdfsEntails ExT D_rdf (ofList appA_S2) (ofList [⟨exT "ex:d", .iri .type, exT "ex:c"⟩]) := by
  apply gclosure_rdfs_correct (E := ofList [⟨exT "ex:d", .iri .type, exT "ex:c"⟩])
  intro I ⟨A, hA, hC⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
  have := appA_example2
  -- same derivation, now towards the non-empty E (E only affects container axioms)
  have h1 : GClosure true (ofList appA_S2) (ofList [⟨exT "ex:d", .iri .type, exT "ex:c"⟩])
      ⟨exT "ex:a", .iri .subPropertyOf, .bnode 0⟩ := .src (by simp [ofList, appA_S2])
  have h2 : GClosure true (ofList appA_S2) (ofList [⟨exT "ex:d", .iri .type, exT "ex:c"⟩])
      ⟨.bnode 0, .iri .domain, exT "ex:c"⟩ := .src (by simp [ofList, appA_S2])
  have h3 : GClosure true (ofList appA_S2) (ofList [⟨exT "ex:d", .iri .type, exT "ex:c"⟩])
      ⟨exT "ex:d", exT "ex:a", exT "ex:e"⟩ := .src (by simp [ofList, appA_S2])
  exact hC _ (.rdfs2 rfl h2 (.rdfs7 rfl h1 h3))

/-- Appendix A, first example: "ex:a ex:p "string"^^xsd:string . ex:b ex:q
    "string"^^xsd:string ." gives ""string"^^xsd:string rdf:type xsd:string . by GrdfD1",
    and the closure then simply entails "ex:a ex:p _:b . ex:b ex:q _:b . _:b rdf:type
    xsd:string ." -/
def appA_S1 : List Triple :=
  [⟨exT "ex:a", exT "ex:p", litT "string" .xsdString⟩, ⟨exT "ex:b", exT "ex:q", litT "string" .xsdString⟩]

def appA_E1 : List Triple :=
  [⟨exT "ex:a", exT "ex:p", .bnode 0⟩, ⟨exT "ex:b", exT "ex:q", .bnode 0⟩,
   ⟨.bnode 0, .iri .type, .iri .xsdString⟩]

theorem appA_example1 :
    SimpleEntails (GClosure false (ofList appA_S1) (ofList appA_E1)) (ofList appA_E1) := by
  have hn : (ofList appA_E1).NoBNodePred := by
    intro t ht b hb; simp [ofList, appA_E1] at ht
    rcases ht with rfl | rfl | rfl <;> cases hb
  apply (interpolation _ _ hn).2
  refine ⟨fun _ => litT "string" .xsdString, ?_⟩
  have s1 : GClosure false (ofList appA_S1) (ofList appA_E1)
      ⟨exT "ex:a", exT "ex:p", litT "string" .xsdString⟩ := .src (by simp [ofList, appA_S1])
  rintro t ⟨u, hu, rfl⟩
  simp only [ofList, appA_E1, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact s1
  · exact .src (by simp [ofList, appA_S1, Triple.inst, Term.inst])
  · exact .grdfD1 (l := .typed "string" .xsdString) s1
      (show Iri.xsdString ≠ .langString by decide) (Or.inr rfl)

theorem appA_example1_entailed : RdfEntails ExT D_rdf (ofList appA_S1) (ofList appA_E1) :=
  gclosure_rdf_correct _ _ appA_example1

/-! ### An executable closure for finite graphs -/

def isDrdfB (i : Iri) : Bool := i == .langString || i == .xsdString

def litWFB : Literal → Bool
  | .typed _ d => d != .langString
  | .lang _ _ => true

/-- Conclusions of the one-premise rules (GrdfD1, rdfD2, rdfs4a, rdfs4b, rdfs6, rdfs8, rdfs10,
    rdfs12, rdfs13) on a triple. -/
def rules1 (rdfs : Bool) (t : Triple) : List Triple :=
  (match t.o with
    | .lit l => if litWFB l && isDrdfB l.dt then [⟨.lit l, .iri .type, .iri l.dt⟩] else []
    | _ => []) ++
  [⟨t.p, .iri .type, .iri .Property⟩] ++
  (if rdfs then
    [⟨t.s, .iri .type, .iri .Resource⟩, ⟨t.o, .iri .type, .iri .Resource⟩] ++
    (if t.p == .iri .type && t.o == .iri .Property then [⟨t.s, .iri .subPropertyOf, t.s⟩] else []) ++
    (if t.p == .iri .type && t.o == .iri .Class then
      [⟨t.s, .iri .subClassOf, .iri .Resource⟩, ⟨t.s, .iri .subClassOf, t.s⟩] else []) ++
    (if t.p == .iri .type && t.o == .iri .ContainerMembershipProperty then
      [⟨t.s, .iri .subPropertyOf, .iri .member⟩] else []) ++
    (if t.p == .iri .type && t.o == .iri .Datatype then
      [⟨t.s, .iri .subClassOf, .iri .Literal⟩] else [])
  else [])

/-- Conclusions of the two-premise rules (rdfs2, rdfs3, rdfs5, rdfs7, rdfs9, rdfs11) with t
    as first and u as second premise. -/
def rules2 (rdfs : Bool) (t u : Triple) : List Triple :=
  if rdfs then
    (if t.p == .iri .domain && u.p == t.s then [⟨u.s, .iri .type, t.o⟩] else []) ++
    (if t.p == .iri .range && u.p == t.s then [⟨u.o, .iri .type, t.o⟩] else []) ++
    (if t.p == .iri .subPropertyOf && u.p == .iri .subPropertyOf && u.s == t.o then
      [⟨t.s, .iri .subPropertyOf, u.o⟩] else []) ++
    (if t.p == .iri .subPropertyOf && u.p == t.s then [⟨u.s, t.o, u.o⟩] else []) ++
    (if t.p == .iri .subClassOf && u.p == .iri .type && u.o == t.s then
      [⟨u.s, .iri .type, t.o⟩] else []) ++
    (if t.p == .iri .subClassOf && u.p == .iri .subClassOf && u.s == t.o then
      [⟨t.s, .iri .subClassOf, u.o⟩] else [])
  else []

def dedupT : List Triple → List Triple
  | [] => []
  | t :: r => let r' := dedupT r; if r'.contains t then r' else t :: r'

/-- One round of rule application. -/
def ruleStep (rdfs : Bool) (L : List Triple) : List Triple :=
  dedupT (L ++ L.flatMap (rules1 rdfs) ++ L.flatMap fun t => L.flatMap (rules2 rdfs t))

/-- Rule application to exhaustion, with fuel: stops when a round adds nothing or the fuel
    runs out (modelling note: the fuel bounds the number of rounds; the document's "to
    exhaustion" is reached when `ruleStep` returns a list of the same length). -/
def closeFuel (rdfs : Bool) : Nat → List Triple → List Triple
  | 0, L => L
  | n + 1, L => let L' := ruleStep rdfs L; if L'.length == L.length then L else closeFuel rdfs n L'

/-- Container membership indices occurring in a finite graph. -/
def termCmps : Term → List Nat
  | .iri (.cmp n) => if 1 ≤ n then [n] else []
  | .lit l => match l.dt with
    | .cmp n => if 1 ≤ n then [n] else []
    | _ => []
  | _ => []

def cmpsOf (E : List Triple) : List Nat := E.flatMap fun t => termCmps t.s ++ termCmps t.p ++ termCmps t.o

/-- Steps 1-3 of the generalized closure (the starting set), for finite S, E. -/
def closureStart (rdfs : Bool) (S E : List Triple) : List Triple :=
  let ns := if (cmpsOf E).isEmpty then [1] else cmpsOf E
  S ++ rdfAxiomsBase ++ (if rdfs then rdfsAxiomsBase else []) ++
    ns.flatMap (fun n => rdfAxiomsCmp n ++ (if rdfs then rdfsAxiomsCmp n else [])) ++
    (if rdfs then [⟨.iri .langString, .iri .type, .iri .Datatype⟩,
                   ⟨.iri .xsdString, .iri .type, .iri .Datatype⟩] else [])

/-- The executable generalized closure with fuel. -/
def gclosureList (rdfs : Bool) (fuel : Nat) (S E : List Triple) : List Triple :=
  closeFuel rdfs fuel (closureStart rdfs S E)

/-- The executable rule step implements the inductive rules: everything it adds is in the
    inductive closure. -/
theorem rules1_sound {rdfs : Bool} {S E : Graph} {t u : Triple} (ht : GClosure rdfs S E t)
    (hu : u ∈ rules1 rdfs t) : GClosure rdfs S E u := by
  obtain ⟨ts, tp, to⟩ := t
  simp only [rules1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with ((hu | hu) | hu)
  · cases to with
    | lit l =>
      simp only at hu
      by_cases hc : (litWFB l && isDrdfB l.dt) = true
      · rw [if_pos hc] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
        simp only [Bool.and_eq_true] at hc
        refine .grdfD1 ht ?_ ?_
        · cases l with
          | typed s d => simpa [litWFB, Literal.WF] using hc.1
          | lang s t => trivial
        · simp only [isDrdfB, Bool.or_eq_true, beq_iff_eq] at hc; exact hc.2
      · rw [if_neg hc] at hu; cases hu
    | _ => cases hu
  · subst hu; exact .rdfD2 ht
  · cases rdfs with
    | false => simp at hu
    | true =>
      simp only [ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with (((((hu | hu) | hu) | hu) | hu) | hu)
      · subst hu; exact .rdfs4a rfl ht
      · subst hu; exact .rdfs4b rfl ht
      · split at hu
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
          exact .rdfs6 rfl ht
        · cases hu
      · split at hu
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact .rdfs8 rfl ht
          · exact .rdfs10 rfl ht
        · cases hu
      · split at hu
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
          exact .rdfs12 rfl ht
        · cases hu
      · split at hu
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
          exact .rdfs13 rfl ht
        · cases hu

theorem mem_ite_single {c : Bool} {x v : Triple} (h : v ∈ (if c = true then [x] else [])) :
    c = true ∧ v = x := by
  by_cases hc : c = true
  · rw [if_pos hc] at h; exact ⟨hc, List.mem_singleton.1 h⟩
  · rw [if_neg hc] at h; cases h

theorem rules2_sound {rdfs : Bool} {S E : Graph} {t u v : Triple} (ht : GClosure rdfs S E t)
    (hu : GClosure rdfs S E u) (hv : v ∈ rules2 rdfs t u) : GClosure rdfs S E v := by
  obtain ⟨ts, tp, to⟩ := t
  obtain ⟨us, up, uo⟩ := u
  cases rdfs with
  | false => simp [rules2] at hv
  | true =>
    simp only [rules2, ite_true, List.mem_append] at hv
    rcases hv with (((((hv | hv) | hv) | hv) | hv) | hv)
    · obtain ⟨hc, rfl⟩ := mem_ite_single hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc; exact .rdfs2 rfl ht hu
    · obtain ⟨hc, rfl⟩ := mem_ite_single hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc; exact .rdfs3 rfl ht hu
    · obtain ⟨hc, rfl⟩ := mem_ite_single hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc; exact .rdfs5 rfl ht hu
    · obtain ⟨hc, rfl⟩ := mem_ite_single hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc; exact .rdfs7 rfl ht hu
    · obtain ⟨hc, rfl⟩ := mem_ite_single hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc; exact .rdfs9 rfl ht hu
    · obtain ⟨hc, rfl⟩ := mem_ite_single hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc; exact .rdfs11 rfl ht hu

theorem mem_dedupT {t : Triple} : ∀ {L : List Triple}, t ∈ dedupT L → t ∈ L
  | [], h => h
  | u :: r, h => by
    simp only [dedupT] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupT h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_dedupT h)

theorem ruleStep_sound {rdfs : Bool} {S E : Graph} {L : List Triple}
    (hL : ∀ t ∈ L, GClosure rdfs S E t) : ∀ t ∈ ruleStep rdfs L, GClosure rdfs S E t := by
  intro t ht
  have ht := mem_dedupT ht
  simp only [List.mem_append, List.mem_flatMap] at ht
  rcases ht with ((ht | ⟨u, hu, ht⟩) | ⟨u, hu, w, hw, ht⟩)
  · exact hL t ht
  · exact rules1_sound (hL u hu) ht
  · exact rules2_sound (hL u hu) (hL w hw) ht

theorem closeFuel_sound {rdfs : Bool} {S E : Graph} :
    ∀ (n : Nat) (L : List Triple), (∀ t ∈ L, GClosure rdfs S E t) →
      ∀ t ∈ closeFuel rdfs n L, GClosure rdfs S E t
  | 0, _, hL => hL
  | n + 1, L, hL => by
    simp only [closeFuel]
    split
    · exact hL
    · exact closeFuel_sound n _ (ruleStep_sound hL)

/-- The executable closure is contained in the inductive closure (for D = {rdf:langString,
    xsd:string}; the starting set is proved separately only for its S and axiom parts). -/
theorem gclosureList_start_S {rdfs : Bool} {S E : List Triple} :
    ∀ t ∈ S, GClosure rdfs (ofList S) (ofList E) t := fun _ h => .src h

set_option maxRecDepth 100000 in
/-- The second example of Appendix A through the executable rules (no axioms, 2 rounds). -/
example : (closeFuel true 2 appA_S2).contains ⟨exT "ex:d", .iri .type, exT "ex:c"⟩ = true := by
  decide

/-! ### Earlier audit RS-1 against this model: the completeness statement is false -/

/-- IRIs that are not `other s` ("vocabulary IRIs"). -/
def Iri.isVocab : Iri → Bool
  | .other _ => false
  | _ => true

def Term.vocabOnly : Term → Bool
  | .iri i => i.isVocab
  | _ => false

/-- Every IRI in the generalized closure of S occurs in S or is a vocabulary IRI (axioms and
    rules only introduce rdf:/rdfs:/xsd: IRIs). -/
theorem gclosure_iris {rdfs : Bool} {S E : Graph} {t : Triple} (h : GClosure rdfs S E t) :
    ∀ i, t.names (.iri i) → S.hasIri i ∨ i.isVocab = true := by
  have triV : ∀ a b c : Iri, a.isVocab = true → b.isVocab = true → c.isVocab = true →
      ∀ i, (tri a b c).names (.iri i) → i.isVocab = true := by
    intro a b c ha hb hc i hi
    rcases hi with hi | hi | hi <;> simp only [tri, Term.names, Term.iri.injEq] at hi <;>
      (subst hi; assumption)
  have axV : ∀ L : List Triple, (∀ t ∈ L, ∃ a b c, t = tri a b c ∧ a.isVocab = true ∧
      b.isVocab = true ∧ c.isVocab = true) → ∀ t ∈ L, ∀ i, t.names (.iri i) → i.isVocab = true := by
    intro L hL t ht i hi
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hL t ht
    exact triV a b c ha hb hc i hi
  have vocabTri : ∀ L : List Triple, (∀ t ∈ L, ∃ a b c, t = tri a b c) →
      (L.all fun t => t.s.vocabOnly && t.p.vocabOnly && t.o.vocabOnly) = true →
      ∀ t ∈ L, ∃ a b c, t = tri a b c ∧ a.isVocab = true ∧ b.isVocab = true ∧ c.isVocab = true := by
    intro L hT hB t ht
    obtain ⟨a, b, c, rfl⟩ := hT t ht
    have := List.all_eq_true.1 hB _ ht
    simp only [tri, Term.vocabOnly, Bool.and_eq_true] at this
    exact ⟨a, b, c, rfl, this.1.1, this.1.2, this.2⟩
  have rdfB : ∀ t ∈ rdfAxiomsBase, ∀ i, t.names (.iri i) → i.isVocab = true :=
    axV _ (vocabTri _ (fun t ht => by
      simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h|h|h|h|h|h|h|h <;> exact ⟨_, _, _, h⟩) (by decide))
  have rdfsB : ∀ t ∈ rdfsAxiomsBase, ∀ i, t.names (.iri i) → i.isVocab = true :=
    axV _ (vocabTri _ rdfsAxiomsBase_tri (by decide))
  have cmpB : ∀ n, ∀ t ∈ rdfAxiomsCmp n ++ rdfsAxiomsCmp n, ∀ i, t.names (.iri i) →
      i.isVocab = true := by
    intro n; apply axV
    intro t ht
    simp only [rdfAxiomsCmp, rdfsAxiomsCmp, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with h | h | h | h <;> exact ⟨_, _, _, h, rfl, rfl, rfl⟩
  have one : ∀ (x : Term) (c : Iri), c.isVocab = true → ∀ i, (Term.iri c).names (.iri i) →
      i.isVocab = true := by
    intro x c hc i hi; simp only [Term.names, Term.iri.injEq] at hi; subst hi; exact hc
  induction h with
  | src h => intro i hi; exact Or.inl ⟨_, h, hi⟩
  | axRdf h => intro i hi; exact Or.inr (rdfB _ h i hi)
  | axRdfs _ h => intro i hi; exact Or.inr (rdfsB _ h i hi)
  | cmpE _ h => intro i hi; exact Or.inr (cmpB _ _ (List.mem_append_left _ h) i hi)
  | cmpEs _ _ h => intro i hi; exact Or.inr (cmpB _ _ (List.mem_append_right _ h) i hi)
  | cmp1 _ h => intro i hi; exact Or.inr (cmpB _ _ (List.mem_append_left _ h) i hi)
  | cmp1s _ _ h => intro i hi; exact Or.inr (cmpB _ _ (List.mem_append_right _ h) i hi)
  | @grdfD1 x a l _ _ hD ih =>
    intro i hi
    rcases hi with hi | hi | hi
    · exact ih i (Or.inr (Or.inr hi))
    · exact Or.inr (one x _ rfl i hi)
    · simp only [Term.names, Term.iri.injEq] at hi; subst hi
      rcases hD with h | h <;> rw [h] <;> exact Or.inr rfl
  | rdfD2 _ ih =>
    intro i hi
    rcases hi with hi | hi | hi
    · exact ih i (Or.inr (Or.inl hi))
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
  | @rdfs1 a _ hD =>
    intro i hi
    rcases hi with hi | hi | hi
    · simp only [Term.names, Term.iri.injEq] at hi; subst hi
      rcases hD with h | h <;> rw [h] <;> exact Or.inr rfl
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
  | rdfs2 _ _ _ ih1 ih2 =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih2 i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih1 i (Or.inr (Or.inr hi))
  | rdfs3 _ _ _ ih1 ih2 =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih2 i (Or.inr (Or.inr hi))
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih1 i (Or.inr (Or.inr hi))
  | rdfs4a _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
  | rdfs4b _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inr (Or.inr hi))
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
  | rdfs5 _ _ _ ih1 ih2 =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih1 i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih2 i (Or.inr (Or.inr hi))
  | rdfs6 _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih i (Or.inl hi)
  | rdfs7 _ _ _ ih1 ih2 =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih2 i (Or.inl hi)
    · exact ih1 i (Or.inr (Or.inr hi))
    · exact ih2 i (Or.inr (Or.inr hi))
  | rdfs8 _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
  | rdfs9 _ _ _ ih1 ih2 =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih2 i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih1 i (Or.inr (Or.inr hi))
  | rdfs10 _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih i (Or.inl hi)
  | rdfs11 _ _ _ ih1 ih2 =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih1 i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact ih2 i (Or.inr (Or.inr hi))
  | rdfs12 _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
  | rdfs13 _ _ ih =>
    intro i hi; rcases hi with hi | hi | hi
    · exact ih i (Or.inl hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)
    · exact Or.inr (one (.iri .type) _ rfl i hi)

/-- RS-1 witness: E = `ex:z rdf:type rdfs:Resource .`, S = empty graph. -/
def rs1E : Graph := (tri (.other "ex:z") .type .Resource).toGraph

/-- Earlier audit RS-1 reproduced on the full model: the empty graph is RDFS-consistent and
    RDFS-entails `ex:z rdf:type rdfs:Resource` (Section 9.2), but its generalized RDFS
    closure towards that graph does not simply entail it.  Hence the Appendix A completeness
    statement is false for RDFS. -/
theorem rs1_completeness_fails : ¬ CompletenessClaimRdfs ExT := by
  intro h
  have hE : rs1E.IsRdf := by
    rintro t rfl; exact ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
  have hS : emptyGraph.IsRdf := fun _ h => h.elim
  have := (h emptyGraph rs1E hS hE empty_rdfs_satisfiable).1
    (empty_rdfsEntails_type_resource ExT D_rdf _)
  apply new_iri_not_entailed (E := rs1E) (i := .other "ex:z") ⟨tri (.other "ex:z") .type .Resource, rfl, Or.inl rfl⟩ _ this
  rintro ⟨t, ht, hn⟩
  rcases gclosure_iris ht _ hn with ⟨_, h0, _⟩ | h0
  · exact h0
  · cases h0

/-! ## Appendix B: finite interpretations (informative) -/

/-- Appendix B: "a pre-interpretation over a vocabulary V to be a structure I similar to a
    simple interpretation but with a mapping only from V to its universe IR". -/
structure PreInterp (V : Term → Prop) where
  U : Type
  IR : U → Prop
  IP : U → Prop
  IEXT : U → U → U → Prop
  IV : (n : Term) → V n → Option U
  IR_nonempty : ∃ x, IR x
  IEXT_dom : ∀ p x y, IEXT p x y → IP p ∧ IR x ∧ IR y

/-- Appendix B (stated "without proof"): restricting to pre-interpretations over the names
    of G ∪ E with universes of size at most N+B+1 gives the same simple entailments.  Stated
    as a claim about finite graphs, not proved. -/
def FinitePreInterpClaim : Prop :=
  ∀ G E : List Triple, (ofList E).NoBNodePred →
    (SimpleEntails (ofList G) (ofList E) ↔
      ∀ I : SimpleInterp, ∀ (_ : ∃ l : List I.U, ∀ x, I.IR x → x ∈ l), I.Sat (ofList G) → I.Sat (ofList E))

/-! ## Appendix D: reification, containers, collections (informative) -/

def rdfT (i : Iri) : Term := .iri i

/-- Appendix D.1: the reification example "_:xxx rdf:type rdf:Statement . ... _:xxx
    ex:property ex:foo ." which the document says "does not entail _:yyy ex:property ex:foo
    .". -/
def reifS : List Triple :=
  [⟨.bnode 0, rdfT .type, rdfT .Statement⟩, ⟨.bnode 0, rdfT .subject, exT "ex:subject"⟩,
   ⟨.bnode 0, rdfT .predicate, exT "ex:predicate"⟩, ⟨.bnode 0, rdfT .object, exT "ex:object"⟩,
   ⟨.bnode 1, rdfT .type, rdfT .Statement⟩, ⟨.bnode 1, rdfT .subject, exT "ex:subject"⟩,
   ⟨.bnode 1, rdfT .predicate, exT "ex:predicate"⟩, ⟨.bnode 1, rdfT .object, exT "ex:object"⟩,
   ⟨.bnode 0, exT "ex:property", exT "ex:foo"⟩]

def reifE : List Triple := [⟨.bnode 1, exT "ex:property", exT "ex:foo"⟩]

/-- Appendix D.1, as written the non-entailment fails: read as a separate graph (Section 5.2:
    "We do not define a notion of entailment between sets of graphs"), `_:yyy ex:property
    ex:foo` IS simply entailed (map _:yyy to _:xxx), and so also RDF- and RDFS-entailed. -/
theorem reification_example_entailed : SimpleEntails (ofList reifS) (ofList reifE) := by
  have hn : (ofList reifE).NoBNodePred := by
    intro t ht b hb; simp [ofList, reifE] at ht; subst ht; cases hb
  exact (simpleEntailsB_correct _ _ hn).1 (by decide)

/-- Even read with the blank nodes shared (the premise does not entail itself plus the
    conclusion), the entailment holds: map both _:xxx and _:yyy to _:xxx. -/
theorem reification_example_entailed_shared :
    SimpleEntails (ofList reifS) (ofList (reifS ++ reifE)) := by
  have hn : (ofList (reifS ++ reifE)).NoBNodePred := by
    intro t ht b hb
    simp only [ofList, reifS, reifE, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb
  exact (simpleEntailsB_correct _ _ hn).1 (by decide)

/-- Appendix D.2: "_:xxx rdf:type rdf:Bag . _:xxx rdf:_1 ex:a . _:xxx rdf:_2 ex:b . does not
    entail _:xxx rdf:_1 ex:b . _:xxx rdf:_2 ex:a ." (simple entailment). -/
theorem bag_example_not_entailed :
    ¬ SimpleEntails
      (ofList [⟨.bnode 0, rdfT .type, rdfT .Bag⟩, ⟨.bnode 0, rdfT (.cmp 1), exT "ex:a"⟩,
               ⟨.bnode 0, rdfT (.cmp 2), exT "ex:b"⟩])
      (ofList [⟨.bnode 0, rdfT (.cmp 1), exT "ex:b"⟩, ⟨.bnode 0, rdfT (.cmp 2), exT "ex:a"⟩]) := by
  intro h
  have hn : (ofList [(⟨.bnode 0, rdfT (.cmp 1), exT "ex:b"⟩ : Triple),
      ⟨.bnode 0, rdfT (.cmp 2), exT "ex:a"⟩]).NoBNodePred := by
    intro t ht b hb; simp [ofList] at ht; rcases ht with rfl | rfl <;> cases hb
  have := (simpleEntailsB_correct _ _ hn).2 h
  revert this; decide

/-- Appendix D.2: "_:xxx rdf:type rdf:Seq. _:xxx rdf:_1 ex:a . _:xxx rdf:_3 ex:c . does not
    entail _:xxx rdf:_2 _:yyy ." (simple entailment). -/
theorem seq_gap_not_entailed :
    ¬ SimpleEntails
      (ofList [⟨.bnode 0, rdfT .type, rdfT .Seq⟩, ⟨.bnode 0, rdfT (.cmp 1), exT "ex:a"⟩,
               ⟨.bnode 0, rdfT (.cmp 3), exT "ex:c"⟩])
      (ofList [⟨.bnode 0, rdfT (.cmp 2), .bnode 1⟩]) := by
  intro h
  have hn : (ofList [(⟨.bnode 0, rdfT (.cmp 2), .bnode 1⟩ : Triple)]).NoBNodePred := by
    intro t ht b hb; simp [ofList] at ht; subst ht; cases hb
  have := (simpleEntailsB_correct _ _ hn).2 h
  revert this; decide

/-- Appendix D.3: the two-element collection does not entail the permuted collection
    (simple entailment). -/
theorem collection_permutation_not_entailed :
    ¬ SimpleEntails
      (ofList [⟨.bnode 1, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 1, rdfT .rest, .bnode 2⟩,
               ⟨.bnode 2, rdfT .first, exT "ex:bbb"⟩, ⟨.bnode 2, rdfT .rest, rdfT .nil⟩])
      (ofList [⟨.bnode 3, rdfT .first, exT "ex:bbb"⟩, ⟨.bnode 3, rdfT .rest, .bnode 4⟩,
               ⟨.bnode 4, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 4, rdfT .rest, rdfT .nil⟩]) := by
  intro h
  have hn : (ofList [(⟨.bnode 3, rdfT .first, exT "ex:bbb"⟩ : Triple), ⟨.bnode 3, rdfT .rest, .bnode 4⟩,
               ⟨.bnode 4, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 4, rdfT .rest, rdfT .nil⟩]).NoBNodePred := by
    intro t ht b hb; simp [ofList] at ht; rcases ht with rfl | rfl | rfl | rfl <;> cases hb
  have := (simpleEntailsB_correct _ _ hn).2 h
  revert this; decide

/-- Appendix D.3: "The RDFS semantic conditions require that any subject of the rdf:first
    property, and any subject or object of the rdf:rest property, be of rdf:type rdf:List"
    (from the axioms `rdf:first rdfs:domain rdf:List`, `rdf:rest rdfs:domain rdf:List`,
    `rdf:rest rdfs:range rdf:List`). -/
theorem first_rest_list {T : DatatypeTheory} {D : Iri → Prop} (I : RdfsInterp T D) (u v : I.U) :
    (I.IEXT (I.IS .first) u v → I.ICEXT (I.IS .List) u) ∧
    (I.IEXT (I.IS .rest) u v → I.ICEXT (I.IS .List) u ∧ I.ICEXT (I.IS .List) v) :=
  ⟨fun h => I.c_domain _ _ _ _ (I.rdfsAx .first .domain .List (by simp [rdfsAxiomsBase])) h,
   fun h => ⟨I.c_domain _ _ _ _ (I.rdfsAx .rest .domain .List (by simp [rdfsAxiomsBase])) h,
             I.c_range _ _ _ _ (I.rdfsAx .rest .range .List (by simp [rdfsAxiomsBase])) h⟩⟩

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
