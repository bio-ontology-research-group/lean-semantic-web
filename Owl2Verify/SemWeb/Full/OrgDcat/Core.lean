/-!
  Owl2Verify.SemWeb.Full.OrgDcat.Core
  Shared machinery for the complete translation of the W3C Recommendations
  "The Organization Ontology" (ORG, 2014-01-16) and "Data Catalog Vocabulary (DCAT) - Version 3"
  (2024-08-22).  Core Lean 4 only.

  Contents
  1. RDF graphs (terms, triples) with IRIs as prefixed-name strings.
  2. A small OWL ontology datatype (`ClassExpr`, `Axiom`, `Ontology`) covering exactly the
     constructs used by the two vocabulary files and documents.
  3. Model-theoretic semantics (`Interp`, `Axiom.Sat`, `Models`, `OntEntails`), in the style of
     RDF-based semantics: class membership is `rdf:type`.
  4. A forward-chaining closure (executable) with a proof that it is sound w.r.t. the semantics.
  5. Validation machinery: a datatype oracle (parameter), the "constraint reading" of class
     expressions over graphs, and generic checks (domain/range, functional, inverse functional,
     key, disjointness, property-chain/subproperty closure).
  6. Conformance and profiles (generic, instantiated in `Org` and `Dcat`).

  Modelling notes (apply to the whole translation)
  * IRIs are strings; prefixes are kept abbreviated ("org:Post").  Prefix tables are data in the
    `Org` and `Dcat` parts.  IRI resolution and comparison beyond string equality is a parameter
    delegated to RFC 3987 and is not modelled.
  * Datatype value spaces are a PARAMETER (`Datatypes`); `basicDatatypes` is a small lexical
    approximation, used only to check the specifications' examples.
  * `owl:unionOf` / `owl:intersectionOf` lists are folded into binary constructors.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat

/-! ## 1. RDF graphs -/

/-- An IRI, written as a prefixed name (modelling note: prefix expansion is not modelled). -/
abbrev IRI := String

/-- RDF terms.  Literals carry lexical form, datatype IRI and language tag ("" if none). -/
inductive Term where
  | iri (s : IRI)
  | bnode (s : String)
  | lit (lex : String) (dt : IRI) (lang : String)
  deriving DecidableEq, Repr

/-- An RDF triple; the predicate is always an IRI. -/
structure Triple where
  s : Term
  p : IRI
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, as a list of triples (finite; duplicates ignored). -/
abbrev Graph := List Triple

/-- `rdf:type`. -/
def rdfType : IRI := "rdf:type"

def Term.isLit : Term → Bool
  | .lit .. => true
  | _ => false

def Term.isBnode : Term → Bool
  | .bnode _ => true
  | _ => false

/-- Triple with IRI subject and object. -/
def tr (s p o : String) : Triple := ⟨.iri s, p, .iri o⟩
/-- Typing triple `s rdf:type c`. -/
def ty (s c : String) : Triple := ⟨.iri s, rdfType, .iri c⟩
/-- Plain/typed literal term. -/
def lt (lex dt : String) : Term := .lit lex dt ""
/-- Language-tagged string literal. -/
def ls (lex lang : String) : Term := .lit lex "rdf:langString" lang

namespace Graph
def has (g : Graph) (s : Term) (p : IRI) (o : Term) : Bool := g.contains ⟨s, p, o⟩
def objs (g : Graph) (s : Term) (p : IRI) : List Term :=
  g.filterMap fun t => if t.s == s && t.p == p then some t.o else none
def subjs (g : Graph) (p : IRI) (o : Term) : List Term :=
  g.filterMap fun t => if t.o == o && t.p == p then some t.s else none
/-- `s rdf:type c` is a triple of the graph. -/
def isA (g : Graph) (s : Term) (c : IRI) : Bool := g.has s rdfType (.iri c)
/-- All subjects occurring in the graph (with duplicates). -/
def allSubjects (g : Graph) : List Term := g.map (·.s)
end Graph

/-! ## 2. The ontology datatype -/

/-- Kind of a property declaration in a vocabulary file. -/
inductive PropKind where
  | rdfProperty   -- only `rdf:Property`
  | object        -- `owl:ObjectProperty`
  | datatype      -- `owl:DatatypeProperty`
  | annotation    -- `owl:AnnotationProperty`
  deriving DecidableEq, Repr

/-- Class expressions occurring in ORG and DCAT: named classes, binary union/intersection,
    `owl:allValuesFrom` and `owl:cardinality` restrictions. -/
inductive ClassExpr where
  | named (c : IRI)
  | union (a b : ClassExpr)
  | inter (a b : ClassExpr)
  | allValuesFrom (p : IRI) (c : ClassExpr)
  | card (p : IRI) (n : Nat)       -- owl:cardinality n on p
  deriving DecidableEq, Repr

/-- Axioms (and declarations) of the ontology datatype. -/
inductive Axiom where
  | declClass (c : IRI)                       -- `c a owl:Class, rdfs:Class`
  | declProp (p : IRI) (k : PropKind)         -- `p a owl:ObjectProperty, rdf:Property` ...
  | subClassOf (c : IRI) (e : ClassExpr)
  | equivClass (c : IRI) (e : ClassExpr)
  | disjointClasses (c d : IRI)
  | hasKey (c : IRI) (ps : List IRI)          -- owl:hasKey
  | domain (p : IRI) (e : ClassExpr)
  | range (p : IRI) (e : ClassExpr)
  | subPropertyOf (p q : IRI)
  | equivProp (p q : IRI)                     -- owl:equivalentProperty
  | inverseOf (p q : IRI)
  | transitive (p : IRI)
  | functional (p : IRI)
  | inverseFunctional (p : IRI)
  | chain (ps : List IRI) (q : IRI)           -- owl:propertyChainAxiom: ps[0] o ... o ps[n] ⊑ q
  | classAssertion (x : IRI) (c : IRI)        -- individual `x a c`
  | propAssertion (s p o : IRI)               -- triple `s p o` stated in the vocabulary file
  deriving DecidableEq, Repr

/-- An ontology is a list of axioms. -/
abbrev Ontology := List Axiom

/-- Named classes mentioned in a class expression that are certainly implied by membership in
    it (conjuncts). -/
def atoms : ClassExpr → List IRI
  | .named c => [c]
  | .inter a b => atoms a ++ atoms b
  | _ => []

/-! ## 3. Semantics -/

/-- An interpretation over a domain `α`, in RDF-based style: one extension per property IRI
    (including `rdf:type`); `val` interprets terms; `named` marks elements denoted by IRIs
    (needed for `owl:hasKey`). -/
structure Interp (α : Type) where
  val : Term → α
  prop : IRI → α → α → Prop
  named : α → Prop

namespace Interp
variable {α : Type}
/-- Class membership: `x rdf:type c`. -/
def isA (I : Interp α) (c : IRI) (x : α) : Prop := I.prop rdfType x (I.val (.iri c))
end Interp

/-- Extension of a class expression. -/
def ClassExpr.ext {α : Type} (I : Interp α) : ClassExpr → α → Prop
  | .named c, x => I.isA c x
  | .union a b, x => a.ext I x ∨ b.ext I x
  | .inter a b, x => a.ext I x ∧ b.ext I x
  | .allValuesFrom p c, x => ∀ y, I.prop p x y → c.ext I y
  | .card p n, x => ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ y, y ∈ l ↔ I.prop p x y

/-- Relation denoted by a property chain. -/
def chainRel {α : Type} (I : Interp α) : List IRI → α → α → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, I.prop p x z ∧ chainRel I ps z y

/-- Satisfaction of an axiom in an interpretation.  `owl:hasKey` is read per OWL 2: two NAMED
    instances of the class agreeing on a value of every key property are equal. -/
def Axiom.Sat {α : Type} (I : Interp α) : Axiom → Prop
  | .declClass c => I.isA "owl:Class" (I.val (.iri c)) ∧ I.isA "rdfs:Class" (I.val (.iri c))
  | .declProp p k => I.isA "rdf:Property" (I.val (.iri p)) ∧
      (match k with
       | .rdfProperty => True
       | .object => I.isA "owl:ObjectProperty" (I.val (.iri p))
       | .datatype => I.isA "owl:DatatypeProperty" (I.val (.iri p))
       | .annotation => I.isA "owl:AnnotationProperty" (I.val (.iri p)))
  | .subClassOf c e => ∀ x, I.isA c x → e.ext I x
  | .equivClass c e => ∀ x, I.isA c x ↔ e.ext I x
  | .disjointClasses c d => ∀ x, ¬ (I.isA c x ∧ I.isA d x)
  | .hasKey c ps => ∀ x y, I.named x → I.named y → I.isA c x → I.isA c y →
      (∀ p ∈ ps, ∃ v, I.prop p x v ∧ I.prop p y v) → x = y
  | .domain p e => ∀ x y, I.prop p x y → e.ext I x
  | .range p e => ∀ x y, I.prop p x y → e.ext I y
  | .subPropertyOf p q => ∀ x y, I.prop p x y → I.prop q x y
  | .equivProp p q => ∀ x y, I.prop p x y ↔ I.prop q x y
  | .inverseOf p q => ∀ x y, I.prop p x y ↔ I.prop q y x
  | .transitive p => ∀ x y z, I.prop p x y → I.prop p y z → I.prop p x z
  | .functional p => ∀ x y z, I.prop p x y → I.prop p x z → y = z
  | .inverseFunctional p => ∀ x y z, I.prop p y x → I.prop p z x → y = z
  | .chain ps q => ∀ x y, chainRel I ps x y → I.prop q x y
  | .classAssertion x c => I.isA c (I.val (.iri x))
  | .propAssertion s p o => I.prop p (I.val (.iri s)) (I.val (.iri o))

/-- `I` is a model of the ontology. -/
def Models {α : Type} (o : Ontology) (I : Interp α) : Prop := ∀ ax ∈ o, ax.Sat I

/-- A triple is true in `I`. -/
def Triple.Sat {α : Type} (I : Interp α) (t : Triple) : Prop := I.prop t.p (I.val t.s) (I.val t.o)

/-- All triples of the graph are true in `I`. -/
def SatGraph {α : Type} (I : Interp α) (g : Graph) : Prop := ∀ t ∈ g, t.Sat I

/-- Ontology entailment of an axiom (over all interpretations on `Type`). -/
def OntEntails (o : Ontology) (ax : Axiom) : Prop :=
  ∀ (α : Type) (I : Interp α), Models o I → ax.Sat I

/-- Entailment of a triple from an ontology and a graph. -/
def GraphEntails (o : Ontology) (g : Graph) (t : Triple) : Prop :=
  ∀ (α : Type) (I : Interp α), Models o I → SatGraph I g → t.Sat I

/-- `g` is consistent with the ontology: some model satisfies it. -/
def Consistent (o : Ontology) (g : Graph) : Prop :=
  ∃ (α : Type) (I : Interp α), Models o I ∧ SatGraph I g

theorem atoms_sound {α : Type} (I : Interp α) (e : ClassExpr) (x : α) (h : e.ext I x) :
    ∀ a ∈ atoms e, I.isA a x := by
  induction e generalizing x with
  | named c =>
    intro a ha
    simp [atoms] at ha
    subst ha
    exact h
  | inter a b iha ihb =>
    intro c hc
    simp only [atoms, List.mem_append] at hc
    rcases hc with hc | hc
    · exact iha x h.1 c hc
    · exact ihb x h.2 c hc
  | union a b => intro c hc; simp [atoms] at hc
  | allValuesFrom p c => intro a ha; simp [atoms] at ha
  | card p n => intro a ha; simp [atoms] at ha

/-! ## 4. Forward-chaining closure -/

/-- Consequences of one axiom from one triple `t` (using `g` for the second premise of
    transitivity and of length-2 property chains).  When `dr` is false, domain and range axioms
    do not fire (used for validation: see `Check`).  Modelling note: chains of length 2 only
    (all chains in ORG and DCAT have length 2); `owl:hasKey`, functional and inverse functional
    axioms (which entail `owl:sameAs`), disjointness and non-conjunctive class expressions
    derive nothing. -/
def deriveFrom (dr : Bool) (ax : Axiom) (t : Triple) (g : Graph) : List Triple :=
  match ax with
  | .subClassOf c e =>
      if t.p = rdfType ∧ t.o = .iri c then (atoms e).map (fun a => ⟨t.s, rdfType, .iri a⟩) else []
  | .equivClass c e =>
      (if t.p = rdfType ∧ t.o = .iri c then (atoms e).map (fun a => ⟨t.s, rdfType, .iri a⟩) else [])
      ++ (match e with
          | .named d => if t.p = rdfType ∧ t.o = .iri d then [⟨t.s, rdfType, .iri c⟩] else []
          | _ => [])
  | .subPropertyOf p q => if t.p = p then [⟨t.s, q, t.o⟩] else []
  | .equivProp p q =>
      (if t.p = p then [⟨t.s, q, t.o⟩] else []) ++ (if t.p = q then [⟨t.s, p, t.o⟩] else [])
  | .inverseOf p q =>
      (if t.p = p ∧ t.o.isLit = false then [⟨t.o, q, t.s⟩] else [])
      ++ (if t.p = q ∧ t.o.isLit = false then [⟨t.o, p, t.s⟩] else [])
  | .transitive p =>
      if t.p = p then
        (g.filter (fun u => u.p == p && u.s == t.o)).map (fun u => ⟨t.s, p, u.o⟩) else []
  | .chain [p1, p2] q =>
      if t.p = p1 then
        (g.filter (fun u => u.p == p2 && u.s == t.o)).map (fun u => ⟨t.s, q, u.o⟩) else []
  | .domain p e =>
      if dr = true ∧ t.p = p then (atoms e).map (fun a => ⟨t.s, rdfType, .iri a⟩) else []
  | .range p e =>
      if dr = true ∧ t.p = p ∧ t.o.isLit = false then
        (atoms e).map (fun a => ⟨t.o, rdfType, .iri a⟩) else []
  | _ => []

/-- Triples stated by one axiom itself: declarations (typing triples) and assertions. -/
def axFacts : Axiom → List Triple
  | .declClass c => [ty c "owl:Class", ty c "rdfs:Class"]
  | .declProp p k => ty p "rdf:Property" :: (match k with
      | .rdfProperty => []
      | .object => [ty p "owl:ObjectProperty"]
      | .datatype => [ty p "owl:DatatypeProperty"]
      | .annotation => [ty p "owl:AnnotationProperty"])
  | .classAssertion x c => [ty x c]
  | .propAssertion s p o => [tr s p o]
  | _ => []

/-- Facts stated by the ontology itself (declarations and individual assertions). -/
def ontFacts (o : Ontology) : Graph := o.flatMap axFacts

/-- Add the triples of `new` that are not yet present. -/
def addNew (g new : Graph) : Graph :=
  new.foldl (fun acc u => if acc.contains u then acc else acc ++ [u]) g

/-- One round of rule application. -/
def step (dr : Bool) (o : Ontology) (g : Graph) : Graph :=
  addNew g (o.flatMap fun ax => g.flatMap fun t => deriveFrom dr ax t g)

/-- Closure with fuel: at most `fuel` rounds, stopping at a fixpoint.  Modelling note: the fuel
    only bounds the number of rounds; for graphs reaching a fixpoint earlier (all examples) the
    result is the full closure. -/
def closureN (dr : Bool) (o : Ontology) : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g =>
      let g' := step dr o g
      if g'.length = g.length then g else closureN dr o n g'

/-- Closure of a graph under the ontology (with ontology facts added), 12 rounds of fuel. -/
def closure (o : Ontology) (g : Graph) : Graph := closureN true o 12 (addNew g (ontFacts o))

/-- Closure that does not apply domain/range axioms: the "explicitly typed" reading used for
    validation. -/
def closureNoDR (o : Ontology) (g : Graph) : Graph := closureN false o 12 (addNew g (ontFacts o))

theorem mem_addNew (g new : Graph) (u : Triple) : u ∈ addNew g new → u ∈ g ∨ u ∈ new := by
  unfold addNew
  have key : ∀ (l : Graph) (acc : Graph), u ∈ l.foldl
      (fun acc u => if acc.contains u then acc else acc ++ [u]) acc → u ∈ acc ∨ u ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      have := ih _ h
      rcases this with h1 | h1
      · split at h1
        · exact Or.inl h1
        · simp only [List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · subst h1; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h1)
  exact key new g

theorem deriveFrom_sound {α : Type} (I : Interp α) (dr : Bool) (ax : Axiom) (t : Triple)
    (g : Graph) (hax : ax.Sat I) (ht : t.Sat I) (hg : SatGraph I g) :
    ∀ u ∈ deriveFrom dr ax t g, u.Sat I := by
  intro u hu
  cases ax with
  | declClass c => simp [deriveFrom] at hu
  | declProp p k => simp [deriveFrom] at hu
  | subClassOf c e =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      simp only [List.mem_map] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      have h1 : I.isA c (I.val t.s) := by
        have := ht; unfold Triple.Sat at this; rw [h.1, h.2] at this; exact this
      exact atoms_sound I e _ (hax _ h1) a ha
    · simp at hu
  | equivClass c e =>
    simp only [deriveFrom, List.mem_append] at hu
    rcases hu with hu | hu
    · split at hu
      · rename_i h
        simp only [List.mem_map] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        have h1 : I.isA c (I.val t.s) := by
          have := ht; unfold Triple.Sat at this; rw [h.1, h.2] at this; exact this
        exact atoms_sound I e _ ((hax _).1 h1) a ha
      · simp at hu
    · split at hu
      · rename_i d
        split at hu
        · rename_i h
          simp only [List.mem_singleton] at hu
          subst hu
          have h1 : I.isA d (I.val t.s) := by
            have := ht; unfold Triple.Sat at this; rw [h.1, h.2] at this; exact this
          exact (hax _).2 h1
        · simp at hu
      · simp at hu
  | disjointClasses c d => simp [deriveFrom] at hu
  | hasKey c ps => simp [deriveFrom] at hu
  | functional p => simp [deriveFrom] at hu
  | inverseFunctional p => simp [deriveFrom] at hu
  | domain p e =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      simp only [List.mem_map] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h.2] at this; exact this
      exact atoms_sound I e _ (hax _ _ h1) a ha
    · simp at hu
  | range p e =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      simp only [List.mem_map] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h.2.1] at this; exact this
      exact atoms_sound I e _ (hax _ _ h1) a ha
    · simp at hu
  | subPropertyOf p q =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      simp only [List.mem_singleton] at hu
      subst hu
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h] at this; exact this
      exact hax _ _ h1
    · simp at hu
  | equivProp p q =>
    simp only [deriveFrom, List.mem_append] at hu
    rcases hu with hu | hu
    · split at hu
      · rename_i h
        simp only [List.mem_singleton] at hu
        subst hu
        have h1 : I.prop p (I.val t.s) (I.val t.o) := by
          have := ht; unfold Triple.Sat at this; rw [h] at this; exact this
        exact (hax _ _).1 h1
      · simp at hu
    · split at hu
      · rename_i h
        simp only [List.mem_singleton] at hu
        subst hu
        have h1 : I.prop q (I.val t.s) (I.val t.o) := by
          have := ht; unfold Triple.Sat at this; rw [h] at this; exact this
        exact (hax _ _).2 h1
      · simp at hu
  | inverseOf p q =>
    simp only [deriveFrom, List.mem_append] at hu
    rcases hu with hu | hu
    · split at hu
      · rename_i h
        simp only [List.mem_singleton] at hu
        subst hu
        have h1 : I.prop p (I.val t.s) (I.val t.o) := by
          have := ht; unfold Triple.Sat at this; rw [h.1] at this; exact this
        exact (hax _ _).1 h1
      · simp at hu
    · split at hu
      · rename_i h
        simp only [List.mem_singleton] at hu
        subst hu
        have h1 : I.prop q (I.val t.s) (I.val t.o) := by
          have := ht; unfold Triple.Sat at this; rw [h.1] at this; exact this
        exact (hax _ _).2 h1
      · simp at hu
  | transitive p =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hu
      obtain ⟨w, ⟨hw, hw1, hw2⟩, rfl⟩ := hu
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h] at this; exact this
      have h2 : I.prop p (I.val w.s) (I.val w.o) := by
        have := hg w hw; unfold Triple.Sat at this; rw [hw1] at this; exact this
      rw [hw2] at h2
      exact hax _ _ _ h1 h2
    · simp at hu
  | chain ps q =>
    match ps, hax with
    | [p1, p2], hax =>
      simp only [deriveFrom] at hu
      split at hu
      · rename_i h
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hu
        obtain ⟨w, ⟨hw, hw1, hw2⟩, rfl⟩ := hu
        have h1 : I.prop p1 (I.val t.s) (I.val t.o) := by
          have := ht; unfold Triple.Sat at this; rw [h] at this; exact this
        have h2 : I.prop p2 (I.val w.s) (I.val w.o) := by
          have := hg w hw; unfold Triple.Sat at this; rw [hw1] at this; exact this
        rw [hw2] at h2
        exact hax _ _ ⟨_, h1, _, h2, rfl⟩
      · simp at hu
    | [], _ => simp [deriveFrom] at hu
    | [_], _ => simp [deriveFrom] at hu
    | _ :: _ :: _ :: _, _ => simp [deriveFrom] at hu
  | classAssertion x c => simp [deriveFrom] at hu
  | propAssertion s p o => simp [deriveFrom] at hu

theorem ontFacts_sound {α : Type} (I : Interp α) (o : Ontology) (hm : Models o I) :
    SatGraph I (ontFacts o) := by
  intro t ht
  unfold ontFacts at ht
  simp only [List.mem_flatMap] at ht
  obtain ⟨ax, hax, h⟩ := ht
  have hs := hm ax hax
  cases ax with
  | declClass c =>
    simp only [axFacts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hs.1
    · exact hs.2
  | declProp p k =>
    simp only [axFacts, List.mem_cons] at h
    rcases h with rfl | h
    · exact hs.1
    · cases k <;> simp at h <;> subst h <;> exact hs.2
  | classAssertion x c =>
    simp only [axFacts, List.mem_singleton] at h
    subst h; exact hs
  | propAssertion a b c =>
    simp only [axFacts, List.mem_singleton] at h
    subst h; exact hs
  | _ => simp [axFacts] at h

theorem step_sound {α : Type} (I : Interp α) (dr : Bool) (o : Ontology) (g : Graph)
    (hm : Models o I) (hg : SatGraph I g) : SatGraph I (step dr o g) := by
  intro u hu
  unfold step at hu
  rcases mem_addNew _ _ _ hu with h | h
  · exact hg u h
  · simp only [List.mem_flatMap] at h
    obtain ⟨ax, hax, t, ht, hu⟩ := h
    exact deriveFrom_sound I dr ax t g (hm ax hax) (hg t ht) hg u hu

theorem closureN_sound {α : Type} (I : Interp α) (dr : Bool) (o : Ontology)
    (hm : Models o I) : ∀ (n : Nat) (g : Graph), SatGraph I g → SatGraph I (closureN dr o n g) := by
  intro n
  induction n with
  | zero => intro g hg; exact hg
  | succ n ih =>
    intro g hg
    unfold closureN
    simp only []
    split
    · exact hg
    · exact ih _ (step_sound I dr o g hm hg)

theorem addNew_sat {α : Type} (I : Interp α) (g new : Graph) (hg : SatGraph I g)
    (hn : SatGraph I new) : SatGraph I (addNew g new) := by
  intro u hu
  rcases mem_addNew _ _ _ hu with h | h
  · exact hg u h
  · exact hn u h

/-- Soundness of the closure: every triple in the closure is entailed by the graph and the
    ontology (in the semantics above). -/
theorem closure_sound (o : Ontology) (g : Graph) :
    ∀ t ∈ closure o g, GraphEntails o g t := by
  intro t ht α I hm hg
  exact closureN_sound I true o hm 12 _ (addNew_sat I _ _ hg (ontFacts_sound I o hm)) t ht

theorem closureNoDR_sound (o : Ontology) (g : Graph) :
    ∀ t ∈ closureNoDR o g, GraphEntails o g t := by
  intro t ht α I hm hg
  exact closureN_sound I false o hm 12 _ (addNew_sat I _ _ hg (ontFacts_sound I o hm)) t ht

/-- The ontology without its declarations (class and property declarations only contribute
    typing triples; leaving them out makes the executable closure much cheaper, and it remains
    sound for the full ontology). -/
def schemaOnly (o : Ontology) : Ontology :=
  o.filter fun ax => match ax with
    | .declClass _ => false
    | .declProp _ _ => false
    | _ => true

/-- Closure under the declaration-free part of the ontology (used for entailment examples). -/
def closureS (o : Ontology) (g : Graph) : Graph := closure (schemaOnly o) g

theorem closureS_sound (o : Ontology) (g : Graph) :
    ∀ t ∈ closureS o g, GraphEntails o g t := by
  intro t ht α I hm hg
  have hm' : Models (schemaOnly o) I := by
    intro ax hax
    exact hm ax (List.mem_filter.mp hax).1
  exact closure_sound (schemaOnly o) g t ht α I hm' hg


end Owl2Verify.SemWeb.Full.OrgDcat
