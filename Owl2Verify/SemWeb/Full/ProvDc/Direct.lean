import Owl2Verify.SemWeb.Full.ProvDc.Vocab

/-!
  Owl2Verify.SemWeb.Full.ProvDc.Direct

  PROV-DC Section 3.1 (direct mappings): RDF graphs, the meaning of the mapping statements
  (`rdfs:subPropertyOf`, `rdfs:subClassOf`, `owl:equivalentClass`, `owl:equivalentProperty`) as
  conditions on interpretations, entailment, and the rule closure that "applying OWL 2 RL
  reasoning" computes (OWL 2 RL rules prp-spo1, cax-sco, cax-eqc1, cax-eqc2, prp-eqp1, prp-eqp2,
  and prp-inv1/prp-inv2 for an optional list of inverse properties), with a soundness theorem.

  Modelling notes.
  * An interpretation is a set of ground triples (`holds`); the mapping statements are read with
    their OWL 2 RL / RDFS "if" conditions. This is the fragment of RDFS / OWL 2 semantics the
    mapping uses, not the full RDF-based semantics (no axiomatic triples, no datatypes).
  * Inverse properties are not stated by the Note; Table 8 only says "Inverse property of ...".
    They are a parameter (`inv`); `provOInverses` gives the pairs declared with `owl:inverseOf`
    in the prov-o-inverses part of the PROV namespace file.
  * The closure is computed with fuel (number of rounds); `closure_sound` holds for every fuel.
-/

namespace Owl2Verify.SemWeb.Full.ProvDc

/-! ## RDF graphs -/

/-- RDF terms: IRIs, blank nodes (a number and a label, so that blank nodes made by the
CONSTRUCT templates keep their names), and literals with an optional datatype. -/
inductive Node where
  | iri (i : Iri)
  | bnode (n : Nat) (label : String)
  | lit (lex : String) (dt : Option Iri)
deriving DecidableEq, Repr

abbrev Triple := Node × Node × Node

abbrev Graph := List Triple

def Node.type : Node := .iri .rdfType

/-- Example 1 as an RDF graph. -/
def example1Graph : Graph :=
  example1.map fun (s, p, o) =>
    (.iri (.ex s), .iri (.dctP p),
      match o with
      | .inl e => .iri (.ex e)
      | .inr l => .lit l none)

/-! ## Semantics of the mapping statements -/

/-- An interpretation: the set of triples that hold. -/
structure Interp where
  holds : Triple → Prop

/-- Satisfaction of one mapping statement. A statement whose relation is not one of the four the
mapping uses (`Rel.otherRel`, e.g. the `owl:subClassOf` printed in the mapping file) imposes no
condition. -/
def Axiom.Sat (I : Interp) (a : Axiom) : Prop :=
  match a.r with
  | .subPropertyOf => ∀ x y, I.holds (x, .iri a.s, y) → I.holds (x, .iri a.o, y)
  | .subClassOf => ∀ x, I.holds (x, Node.type, .iri a.s) → I.holds (x, Node.type, .iri a.o)
  | .equivalentClass =>
      ∀ x, I.holds (x, Node.type, .iri a.s) ↔ I.holds (x, Node.type, .iri a.o)
  | .equivalentProperty => ∀ x y, I.holds (x, .iri a.s, y) ↔ I.holds (x, .iri a.o, y)
  | .otherRel _ _ => True

/-- `p` and `q` are inverse properties in `I`. -/
def InvSat (I : Interp) (p q : Iri) : Prop :=
  ∀ x y, I.holds (x, .iri p, y) ↔ I.holds (y, .iri q, x)

/-- `I` is a model of graph `G`, mapping statements `A` and inverse pairs `inv`. -/
def Model (A : List Axiom) (inv : List (Iri × Iri)) (G : Graph) (I : Interp) : Prop :=
  (∀ t ∈ G, I.holds t) ∧ (∀ a ∈ A, a.Sat I) ∧ (∀ pq ∈ inv, InvSat I pq.1 pq.2)

/-- Entailment: `t` holds in every model. -/
def Entails (A : List Axiom) (inv : List (Iri × Iri)) (G : Graph) (t : Triple) : Prop :=
  ∀ I, Model A inv G I → I.holds t

/-- Entailment is monotone in the graph. -/
theorem Entails.mono_graph {A inv G G' t} (h : Entails A inv G t) (hs : ∀ u ∈ G, u ∈ G') :
    Entails A inv G' t := fun I ⟨hg, ha, hi⟩ => h I ⟨fun u hu => hg u (hs u hu), ha, hi⟩

/-- Entailment is monotone in the mapping statements. -/
theorem Entails.mono_axioms {A A' inv G t} (h : Entails A inv G t) (hs : ∀ a ∈ A, a ∈ A') :
    Entails A' inv G t := fun I ⟨hg, ha, hi⟩ => h I ⟨hg, fun a h' => ha a (hs a h'), hi⟩

/-- The inverse pairs declared with `owl:inverseOf` in the prov-o-inverses ontology (part of the
PROV namespace file) for the two Table 8 targets that have one. `prov:has_provenance` (PROV-AQ) has
no inverse there. -/
def provOInverses : List (Iri × Iri) :=
  [(.prov .hadDerivation, .prov .wasDerivedFrom), (.prov .hadRevision, .prov .wasRevisionOf)]

/-! ## Rule closure ("applying OWL 2 RL reasoning") -/

/-- One rule application of a mapping statement to a triple (OWL 2 RL prp-spo1, cax-sco,
cax-eqc1/2, prp-eqp1/2). -/
def Axiom.apply (a : Axiom) (t : Triple) : List Triple :=
  match a.r with
  | .subPropertyOf => if t.2.1 = .iri a.s then [(t.1, .iri a.o, t.2.2)] else []
  | .subClassOf =>
      if t.2.1 = Node.type ∧ t.2.2 = .iri a.s then [(t.1, Node.type, .iri a.o)] else []
  | .equivalentClass =>
      (if t.2.1 = Node.type ∧ t.2.2 = .iri a.s then [(t.1, Node.type, .iri a.o)] else []) ++
      (if t.2.1 = Node.type ∧ t.2.2 = .iri a.o then [(t.1, Node.type, .iri a.s)] else [])
  | .equivalentProperty =>
      (if t.2.1 = .iri a.s then [(t.1, .iri a.o, t.2.2)] else []) ++
      (if t.2.1 = .iri a.o then [(t.1, .iri a.s, t.2.2)] else [])
  | .otherRel _ _ => []

/-- prp-inv1 / prp-inv2 for an inverse pair. -/
def applyInv (pq : Iri × Iri) (t : Triple) : List Triple :=
  (if t.2.1 = .iri pq.1 then [(t.2.2, .iri pq.2, t.1)] else []) ++
  (if t.2.1 = .iri pq.2 then [(t.2.2, .iri pq.1, t.1)] else [])

/-- Append without duplicates. -/
def addNew (acc : Graph) : Graph → Graph
  | [] => acc
  | t :: ts => addNew (if t ∈ acc then acc else acc ++ [t]) ts

theorem mem_addNew (acc ts : Graph) (t : Triple) : t ∈ addNew acc ts ↔ t ∈ acc ∨ t ∈ ts := by
  induction ts generalizing acc with
  | nil => simp [addNew]
  | cons u us ih =>
    simp only [addNew, ih]
    by_cases h : u ∈ acc
    · simp only [h, ite_true, List.mem_cons]
      constructor
      · intro h'; rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      · intro h'; rcases h' with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inl (h' ▸ h)
        · exact Or.inr h'
    · simp only [h, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h'; rcases h' with (h' | h') | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · intro h'; rcases h' with h' | h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

/-- Triples derived in one round. -/
def derive (A : List Axiom) (inv : List (Iri × Iri)) (G : Graph) : Graph :=
  G.flatMap fun t => A.flatMap (fun a => a.apply t) ++ inv.flatMap (fun pq => applyInv pq t)

/-- One round of the closure. -/
def step (A : List Axiom) (inv : List (Iri × Iri)) (G : Graph) : Graph :=
  addNew G (derive A inv G)

/-- `n` rounds of the closure. -/
def closure (A : List Axiom) (inv : List (Iri × Iri)) : Nat → Graph → Graph
  | 0, G => G
  | n + 1, G => closure A inv n (step A inv G)

theorem mem_ite_singleton {α : Type} {c : Prop} [Decidable c] {u v : α}
    (h : u ∈ (if c then [v] else [])) : c ∧ u = v := by
  by_cases hc : c
  · simp only [hc, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h; exact ⟨hc, h⟩
  · simp [hc] at h

theorem Axiom.apply_sound (I : Interp) (a : Axiom) (t u : Triple) (ha : a.Sat I)
    (ht : I.holds t) (hu : u ∈ a.apply t) : I.holds u := by
  obtain ⟨s, r, o⟩ := a
  obtain ⟨x, p, y⟩ := t
  cases r with
  | subPropertyOf =>
    simp only [Axiom.apply] at hu
    obtain ⟨h, rfl⟩ := mem_ite_singleton hu
    try dsimp only at h
    subst h; exact ha x y ht
  | subClassOf =>
    simp only [Axiom.apply] at hu
    obtain ⟨⟨h1, h2⟩, rfl⟩ := mem_ite_singleton hu
    try dsimp only at h1 h2
    subst h1 h2; exact ha x ht
  | equivalentClass =>
    simp only [Axiom.apply, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨⟨h1, h2⟩, rfl⟩ := mem_ite_singleton hu
      try dsimp only at h1 h2
      subst h1 h2; exact (ha x).1 ht
    · obtain ⟨⟨h1, h2⟩, rfl⟩ := mem_ite_singleton hu
      try dsimp only at h1 h2
      subst h1 h2; exact (ha x).2 ht
  | equivalentProperty =>
    simp only [Axiom.apply, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨h, rfl⟩ := mem_ite_singleton hu
      try dsimp only at h
      subst h; exact (ha x y).1 ht
    · obtain ⟨h, rfl⟩ := mem_ite_singleton hu
      try dsimp only at h
      subst h; exact (ha x y).2 ht
  | otherRel _ _ => simp [Axiom.apply] at hu

theorem applyInv_sound (I : Interp) (pq : Iri × Iri) (t u : Triple) (hi : InvSat I pq.1 pq.2)
    (ht : I.holds t) (hu : u ∈ applyInv pq t) : I.holds u := by
  obtain ⟨x, p, y⟩ := t
  simp only [applyInv, List.mem_append] at hu
  rcases hu with hu | hu
  · obtain ⟨h, rfl⟩ := mem_ite_singleton hu
    try dsimp only at h
    subst h; exact (hi x y).1 ht
  · obtain ⟨h, rfl⟩ := mem_ite_singleton hu
    try dsimp only at h
    subst h; exact (hi y x).2 ht

theorem step_sound (A : List Axiom) (inv : List (Iri × Iri)) (G : Graph) (I : Interp)
    (hA : ∀ a ∈ A, a.Sat I) (hi : ∀ pq ∈ inv, InvSat I pq.1 pq.2) (hG : ∀ t ∈ G, I.holds t) :
    ∀ t ∈ step A inv G, I.holds t := by
  intro u hu
  rcases (mem_addNew _ _ _).1 hu with hu | hu
  · exact hG u hu
  · simp only [derive, List.mem_flatMap, List.mem_append] at hu
    obtain ⟨t, ht, h⟩ := hu
    rcases h with ⟨a, ha, hu⟩ | ⟨pq, hpq, hu⟩
    · exact Axiom.apply_sound I a t u (hA a ha) (hG t ht) hu
    · exact applyInv_sound I pq t u (hi pq hpq) (hG t ht) hu

/-- Soundness of the closure: every triple it computes is entailed by the graph, the mapping
statements and the inverse pairs. -/
theorem closure_sound (A : List Axiom) (inv : List (Iri × Iri)) (n : Nat) (G : Graph) :
    ∀ t ∈ closure A inv n G, Entails A inv G t := by
  intro t ht I ⟨hG, hA, hi⟩
  induction n generalizing G with
  | zero => exact hG t ht
  | succ n ih => exact ih (step A inv G) ht (step_sound A inv G I hA hi hG)

/-- The closure only adds triples. -/
theorem closure_extends (A : List Axiom) (inv : List (Iri × Iri)) (n : Nat) (G : Graph) :
    ∀ t ∈ G, t ∈ closure A inv n G := by
  induction n generalizing G with
  | zero => intro t h; exact h
  | succ n ih => intro t h; exact ih _ t ((mem_addNew _ _ _).2 (Or.inl h))

/-- The PROV triples obtained from a DC graph by the direct mappings plus the refinements
(Section 1.2: the direct mappings "can be used to infer PROV binary relationships from DC
data"), with `n` rounds. -/
def directClosure (inv : List (Iri × Iri)) (n : Nat) (G : Graph) : Graph :=
  closure (directMappings ++ refinements) inv n G

/-- Objects of the triples with subject `s` and predicate `p` in `G`. -/
def objectsOf (G : Graph) (s p : Node) : List Node :=
  G.filterMap fun t => if t.1 = s ∧ t.2.1 = p then some t.2.2 else none

/-! ## Statements of Section 3.1 about Example 1 -/

def doc : Node := .iri (.ex "prov-dc-20130312")

/-- Two rounds reach the fixed point on Example 1 (a third round adds nothing). -/
theorem example1_fixpoint :
    directClosure [] 3 example1Graph = directClosure [] 2 example1Graph := by decide +kernel

/-- Section 3.1: "applying the direct mappings to a metadata record such as Example 1 will infer
that the resource (ex:prov-dc-20130312) was prov:generatedAtTime at two different times (two
generation dates are associated to the document: dct:created and dct:issued)". -/
theorem example1_two_generation_times :
    objectsOf (directClosure [] 2 example1Graph) doc (.iri (.prov .generatedAtTime)) =
      [.lit "2012-02-28" none, .lit "2012-02-29" none] := by decide +kernel

/-- The same statement as entailment, for any interpretation (not only the computed closure). -/
theorem example1_two_generation_times_entailed :
    Entails (directMappings ++ refinements) [] example1Graph
        (doc, .iri (.prov .generatedAtTime), .lit "2012-02-28" none) ∧
    Entails (directMappings ++ refinements) [] example1Graph
        (doc, .iri (.prov .generatedAtTime), .lit "2012-02-29" none) := by
  constructor
  · apply closure_sound _ _ 2; decide +kernel
  · apply closure_sound _ _ 2; decide +kernel

/-- Example 1 under the direct mappings: the document is attributed to the four creators and the
publisher (Table 4: dct:creator and dct:publisher are sub-properties of prov:wasAttributedTo). -/
theorem example1_attribution :
    objectsOf (directClosure [] 2 example1Graph) doc (.iri (.prov .wasAttributedTo)) =
      [.iri (.ex "kai"), .iri (.ex "daniel"), .iri (.ex "simon"), .iri (.ex "michael"),
       .iri (.ex "w3c")] := by decide +kernel

/-- Table 6 together with the inverse pair of prov-o-inverses: a `dct:hasVersion` statement
yields `prov:hadRevision` (Table 8) and then a `prov:wasRevisionOf` statement in the other
direction (Observation 6). -/
theorem hasVersion_gives_revision :
    (.iri (.ex "westSideStory"), .iri (.prov .wasRevisionOf), .iri (.ex "romeoAndJuliet")) ∈
      directClosure provOInverses 2
        [(.iri (.ex "romeoAndJuliet"), .iri (.dctP .hasVersion), .iri (.ex "westSideStory"))] := by
  decide +kernel

/-- Without the inverse pairs, `dct:hasVersion` gives only `prov:hadRevision`. -/
theorem hasVersion_without_inverses :
    directClosure [] 3
        [(.iri (.ex "romeoAndJuliet"), .iri (.dctP .hasVersion), .iri (.ex "westSideStory"))] =
      [(.iri (.ex "romeoAndJuliet"), .iri (.dctP .hasVersion), .iri (.ex "westSideStory")),
       (.iri (.ex "romeoAndJuliet"), .iri (.prov .hadRevision), .iri (.ex "westSideStory"))] := by
  decide +kernel

/-- Table 7 / Table 5: a `prov:Location` is a `dct:LocationPeriodOrJurisdiction`, and a
`dct:Location` is a `prov:Location` (via `owl:equivalentClass`) and hence also a
`dct:LocationPeriodOrJurisdiction` ("a superclass of dct:Location (equivalent to prov:Location)"). -/
theorem location_chain :
    (.iri (.ex "madrid"), Node.type, .iri (.dctC .LocationPeriodOrJurisdiction)) ∈
      directClosure [] 2 [(.iri (.ex "madrid"), Node.type, .iri (.dctC .Location))] := by
  decide +kernel

/-- With the mapping file as published, the Table 7 statement is lost (it uses `owl:subClassOf`),
so the same question has a different answer (Observation 3). -/
theorem location_chain_file :
    (.iri (.ex "madrid"), Node.type, .iri (.dctC .LocationPeriodOrJurisdiction)) ∉
      closure directMappingsTtl [] 3 [(.iri (.ex "madrid"), Node.type, .iri (.dctC .Location))] := by
  decide +kernel

/-- With the mapping file, `dct:references` gives no derivation and `dct:dateCopyrighted` gives no
generation time (Observations 2 and 4). -/
theorem references_dateCopyrighted_file :
    closure directMappingsTtl [] 2
        [(doc, .iri (.dctP .references), .iri (.ex "o1")),
         (doc, .iri (.dctP .dateCopyrighted), .lit "2013" none)] =
      [(doc, .iri (.dctP .references), .iri (.ex "o1")),
       (doc, .iri (.dctP .dateCopyrighted), .lit "2013" none)] := by decide +kernel

end Owl2Verify.SemWeb.Full.ProvDc
