/-!
  Owl2Verify.SemWeb.Full.VoidDqv.Core
  Shared machinery for the translation of three W3C vocabulary documents:
  "Describing Linked Datasets with the VoID Vocabulary" (Interest Group Note 2011-03-03),
  "Data on the Web Best Practices: Data Quality Vocabulary" (DQV, Working Group Note
  2016-12-15) with the "Dataset Usage Vocabulary" (DUV, Working Group Note 2016-12-15), and
  "vCard Ontology - for describing People and Organizations" (Interest Group Note 2014-05-22).
  Core Lean 4 only.

  Contents
  1. RDF graphs (terms, triples); IRIs are kept as prefixed-name strings.
  2. A small OWL ontology datatype (`PropExpr`, `ClassExpr`, `Axiom`, `Ontology`) covering the
     constructs used by the four vocabulary files and documents (named classes and datatypes,
     binary union and intersection, existential, universal, value and (qualified) cardinality
     restrictions, inverse property expressions).
  3. Model-theoretic semantics (`Interp`, `Axiom.Sat`, `Models`, `OntEntails`, `GraphEntails`)
     in the RDF-based style: class membership is `rdf:type`.
  4. A forward-chaining closure (executable) with a proof that it is sound for the semantics.
  5. A closed-world "checking reading" of domain and range axioms over example graphs.

  Copied material (allowed by the brief, declared in the coverage file): the shape of `Term`,
  `Triple`, `Graph`, `Interp`, the closure loop (`addNew`, `step`, `closureN`) and the structure
  of the soundness proof follow `Owl2Verify/SemWeb/Full/OrgDcat/Core.lean`; they are restated
  here (not imported) and extended with inverse property expressions and value restrictions.

  Modelling notes (whole translation)
  * IRIs are strings, kept as prefixed names ("void:Dataset"); where a check needs the full
    IRI, prefix expansion is a function over a prefix table (`expand`).  IRI resolution against
    a base, normalisation and comparison beyond string equality are delegated to RFC 3986/3987
    and are not modelled.
  * Datatype value spaces are a PARAMETER of interpretations (`Interp.dt`) and of the checks
    (`Datatypes`); `basicDatatypes` is a lexical approximation used only on the examples.
  * `owl:unionOf` / `owl:intersectionOf` lists are folded into binary constructors.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv

/-! ## 1. RDF graphs -/

/-- An IRI, written as a prefixed name or as a full IRI string. -/
abbrev IRI := String

/-- RDF terms.  Literals carry lexical form, datatype IRI and language tag ("" if none). -/
inductive Term where
  | iri (s : IRI)
  | bnode (s : String)
  | lit (lex : String) (dt : IRI) (lang : String)
  deriving DecidableEq, Repr

/-- An RDF triple; the predicate is an IRI. -/
structure Triple where
  s : Term
  p : IRI
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, as a finite list of triples (duplicates are harmless). -/
abbrev Graph := List Triple

/-- `rdf:type`. -/
def rdfType : IRI := "rdf:type"

def Term.isLit : Term → Bool
  | .lit .. => true
  | _ => false

def Term.isIri : Term → Bool
  | .iri _ => true
  | _ => false

/-- Typing triple `s rdf:type c`. -/
def ty (s c : String) : Triple := ⟨.iri s, rdfType, .iri c⟩

namespace Graph
def has (g : Graph) (s : Term) (p : IRI) (o : Term) : Bool := g.contains ⟨s, p, o⟩
def objs (g : Graph) (s : Term) (p : IRI) : List Term :=
  g.filterMap fun t => if t.s == s && t.p == p then some t.o else none
def subjs (g : Graph) (p : IRI) (o : Term) : List Term :=
  g.filterMap fun t => if t.o == o && t.p == p then some t.s else none
/-- `s rdf:type c` is a triple of the graph. -/
def isA (g : Graph) (s : Term) (c : IRI) : Bool := g.has s rdfType (.iri c)
/-- Instances of `c` in the graph. -/
def instances (g : Graph) (c : IRI) : List Term := g.subjs rdfType (.iri c)
/-- Distinct elements of a list (first occurrence kept). -/
def dedup {β : Type} [BEq β] (l : List β) : List β :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
/-- Set inclusion of graphs. -/
def sub (g h : Graph) : Bool := g.all fun t => h.contains t
/-- Set equality of graphs. -/
def same (g h : Graph) : Bool := sub g h && sub h g
end Graph

/-! ## 2. The ontology datatype -/

/-- Property expressions: a named property or the inverse of one (`owl:inverseOf` blank node,
    `ObjectInverseOf`). -/
inductive PropExpr where
  | named (p : IRI)
  | inv (p : IRI)
  deriving DecidableEq, Repr

/-- Kind of a property declaration in a vocabulary file. -/
inductive PropKind where
  | rdfProperty      -- only `rdf:Property`
  | object           -- `owl:ObjectProperty`
  | datatype         -- `owl:DatatypeProperty`
  | annotation       -- `owl:AnnotationProperty`
  | other (t : IRI)  -- any other type used as a property declaration (e.g. `owl:FunctionalProperty`)
  deriving DecidableEq, Repr

/-- Class expressions (and data ranges) occurring in the four vocabularies. -/
inductive ClassExpr where
  | top                                     -- `owl:Thing` / `rdfs:Resource`
  | named (c : IRI)
  | dtype (d : IRI)                         -- a datatype used as a data range
  | union (a b : ClassExpr)
  | inter (a b : ClassExpr)
  | some (p : PropExpr) (c : ClassExpr)     -- `owl:someValuesFrom`
  | all (p : PropExpr) (c : ClassExpr)      -- `owl:allValuesFrom`
  | hasValue (p : PropExpr) (v : Term)      -- `owl:hasValue`
  | minCard (n : Nat) (p : PropExpr) (c : ClassExpr)  -- `owl:minCardinality` (c = top) or qualified
  | maxCard (n : Nat) (p : PropExpr) (c : ClassExpr)  -- `owl:maxCardinality` (c = top) or qualified
  deriving DecidableEq, Repr

/-- Axioms (and declarations) of the ontology datatype. -/
inductive Axiom where
  | declClass (c : IRI)                       -- `c a owl:Class` / `rdfs:Class`
  | declProp (p : IRI) (k : PropKind)
  | subClassOf (c : IRI) (e : ClassExpr)
  | equivClass (c : IRI) (e : ClassExpr)
  | disjointClasses (c d : IRI)
  | domain (p : IRI) (e : ClassExpr)
  | range (p : IRI) (e : ClassExpr)
  | subPropertyOf (p q : PropExpr)
  | equivProp (p q : IRI)                     -- `owl:equivalentProperty`
  | inverseOf (p q : IRI)
  | functional (p : IRI)
  | inverseFunctional (p : IRI)
  | transitive (p : IRI)
  | symmetric (p : IRI)
  | classAssertion (x : IRI) (c : IRI)        -- individual `x a c`
  | propAssertion (s p : IRI) (o : Term)      -- triple `s p o` stated in the vocabulary file
  | deprecated (x : IRI)                      -- `owl:deprecated true` (annotation, no semantics)
  deriving DecidableEq, Repr

/-- An ontology is a list of axioms. -/
abbrev Ontology := List Axiom

/-! ## 3. Semantics -/

/-- An interpretation over a domain `α`, in RDF-based style: one extension per property IRI
    (including `rdf:type`); `val` interprets terms; `dt d` is the value space of the datatype
    `d` (PARAMETER: delegated to XML Schema Datatypes). -/
structure Interp (α : Type) where
  val : Term → α
  prop : IRI → α → α → Prop
  dt : IRI → α → Prop

namespace Interp
variable {α : Type}
/-- Class membership: `x rdf:type c`. -/
def isA (I : Interp α) (c : IRI) (x : α) : Prop := I.prop rdfType x (I.val (.iri c))
end Interp

/-- Relation denoted by a property expression. -/
def PropExpr.rel {α : Type} (I : Interp α) : PropExpr → α → α → Prop
  | .named p, x, y => I.prop p x y
  | .inv p, x, y => I.prop p y x

/-- Extension of a class expression. -/
def ClassExpr.ext {α : Type} (I : Interp α) : ClassExpr → α → Prop
  | .top, _ => True
  | .named c, x => I.isA c x
  | .dtype d, x => I.dt d x
  | .union a b, x => a.ext I x ∨ b.ext I x
  | .inter a b, x => a.ext I x ∧ b.ext I x
  | .some p c, x => ∃ y, p.rel I x y ∧ c.ext I y
  | .all p c, x => ∀ y, p.rel I x y → c.ext I y
  | .hasValue p v, x => p.rel I x (I.val v)
  | .minCard n p c, x => ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, p.rel I x y ∧ c.ext I y
  | .maxCard n p c, x => ∀ l : List α, l.Nodup → (∀ y ∈ l, p.rel I x y ∧ c.ext I y) → l.length ≤ n

/-- Satisfaction of an axiom.  Declarations only assert typing triples. -/
def Axiom.Sat {α : Type} (I : Interp α) : Axiom → Prop
  | .declClass c => I.isA "owl:Class" (I.val (.iri c))
  | .declProp p k => I.isA "rdf:Property" (I.val (.iri p)) ∧
      (match k with
       | .rdfProperty => True
       | .object => I.isA "owl:ObjectProperty" (I.val (.iri p))
       | .datatype => I.isA "owl:DatatypeProperty" (I.val (.iri p))
       | .annotation => I.isA "owl:AnnotationProperty" (I.val (.iri p))
       | .other t => I.isA t (I.val (.iri p)))
  | .subClassOf c e => ∀ x, I.isA c x → e.ext I x
  | .equivClass c e => ∀ x, I.isA c x ↔ e.ext I x
  | .disjointClasses c d => ∀ x, ¬ (I.isA c x ∧ I.isA d x)
  | .domain p e => ∀ x y, I.prop p x y → e.ext I x
  | .range p e => ∀ x y, I.prop p x y → e.ext I y
  | .subPropertyOf p q => ∀ x y, p.rel I x y → q.rel I x y
  | .equivProp p q => ∀ x y, I.prop p x y ↔ I.prop q x y
  | .inverseOf p q => ∀ x y, I.prop p x y ↔ I.prop q y x
  | .functional p => ∀ x y z, I.prop p x y → I.prop p x z → y = z
  | .inverseFunctional p => ∀ x y z, I.prop p y x → I.prop p z x → y = z
  | .transitive p => ∀ x y z, I.prop p x y → I.prop p y z → I.prop p x z
  | .symmetric p => ∀ x y, I.prop p x y → I.prop p y x
  | .classAssertion x c => I.isA c (I.val (.iri x))
  | .propAssertion s p o => I.prop p (I.val (.iri s)) (I.val o)
  | .deprecated _ => True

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

theorem models_sub {α : Type} (o o' : Ontology) (I : Interp α) (h : ∀ ax ∈ o, ax ∈ o')
    (hm : Models o' I) : Models o I := fun ax hax => hm ax (h ax hax)

/-- Entailment is monotone in the ontology. -/
theorem graphEntails_mono (o o' : Ontology) (g : Graph) (t : Triple) (h : ∀ ax ∈ o, ax ∈ o')
    (he : GraphEntails o g t) : GraphEntails o' g t :=
  fun α I hm hg => he α I (models_sub o o' I h hm) hg

/-! ## 4. Forward-chaining closure -/

/-- The triples about a node `x` that membership in a class expression guarantees: typing
    triples for named conjuncts and the value triple of `owl:hasValue`. -/
def consequences (x : Term) : ClassExpr → List Triple
  | .named c => [⟨x, rdfType, .iri c⟩]
  | .inter a b => consequences x a ++ consequences x b
  | .hasValue (.named p) v => [⟨x, p, v⟩]
  | .hasValue (.inv p) v => [⟨v, p, x⟩]
  | _ => []

/-- Named conjuncts of a class expression (used by the checks). -/
def atoms : ClassExpr → List IRI
  | .named c => [c]
  | .inter a b => atoms a ++ atoms b
  | _ => []

theorem consequences_sound {α : Type} (I : Interp α) (x : Term) (e : ClassExpr)
    (h : e.ext I (I.val x)) : ∀ u ∈ consequences x e, u.Sat I := by
  induction e with
  | named c =>
    intro u hu
    simp only [consequences, List.mem_singleton] at hu
    subst hu; exact h
  | inter a b iha ihb =>
    intro u hu
    simp only [consequences, List.mem_append] at hu
    rcases hu with hu | hu
    · exact iha h.1 u hu
    · exact ihb h.2 u hu
  | hasValue p v =>
    cases p with
    | named p =>
      intro u hu
      simp only [consequences, List.mem_singleton] at hu
      subst hu; exact h
    | inv p =>
      intro u hu
      simp only [consequences, List.mem_singleton] at hu
      subst hu; exact h
  | top => intro u hu; simp [consequences] at hu
  | dtype d => intro u hu; simp [consequences] at hu
  | union a b => intro u hu; simp [consequences] at hu
  | some p c => intro u hu; simp [consequences] at hu
  | all p c => intro u hu; simp [consequences] at hu
  | minCard n p c => intro u hu; simp [consequences] at hu
  | maxCard n p c => intro u hu; simp [consequences] at hu

/-- A single triple that suffices for membership in a class expression: a typing triple for a
    named class, or the value triple of an `owl:hasValue` restriction.  Returns the member. -/
def sufficient (t : Triple) : ClassExpr → Option Term
  | .named d => if t.p = rdfType ∧ t.o = .iri d then some t.s else none
  | .hasValue (.named p) v => if t.p = p ∧ t.o = v then some t.s else none
  | .hasValue (.inv p) v => if t.p = p ∧ t.s = v then some t.o else none
  | _ => none

theorem sufficient_sound {α : Type} (I : Interp α) (t : Triple) (e : ClassExpr) (x : Term)
    (h : sufficient t e = some x) (ht : t.Sat I) : e.ext I (I.val x) := by
  cases e with
  | named d =>
    simp only [sufficient] at h
    split at h
    · rename_i hc
      injection h with h; subst h
      unfold Triple.Sat at ht; rw [hc.1, hc.2] at ht; exact ht
    · simp at h
  | hasValue p v =>
    cases p with
    | named p =>
      simp only [sufficient] at h
      split at h
      · rename_i hc
        injection h with h; subst h
        unfold Triple.Sat at ht; rw [hc.1, hc.2] at ht; exact ht
      · simp at h
    | inv p =>
      simp only [sufficient] at h
      split at h
      · rename_i hc
        injection h with h; subst h
        unfold Triple.Sat at ht; rw [hc.1, hc.2] at ht; exact ht
      · simp at h
  | top => simp [sufficient] at h
  | dtype d => simp [sufficient] at h
  | union a b => simp [sufficient] at h
  | inter a b => simp [sufficient] at h
  | some p c => simp [sufficient] at h
  | all p c => simp [sufficient] at h
  | minCard n p c => simp [sufficient] at h
  | maxCard n p c => simp [sufficient] at h

/-- Read a triple through a property expression: `(x, y)` with `pe x y`. -/
def matchP (pe : PropExpr) (t : Triple) : Option (Term × Term) :=
  match pe with
  | .named p => if t.p = p then some (t.s, t.o) else none
  | .inv p => if t.p = p then some (t.o, t.s) else none

/-- The triple stating `pe x y`. -/
def mkP (pe : PropExpr) (x y : Term) : Triple :=
  match pe with
  | .named p => ⟨x, p, y⟩
  | .inv p => ⟨y, p, x⟩

theorem matchP_sound {α : Type} (I : Interp α) (pe : PropExpr) (t : Triple) (x y : Term)
    (h : matchP pe t = some (x, y)) (ht : t.Sat I) : pe.rel I (I.val x) (I.val y) := by
  cases pe with
  | named p =>
    simp only [matchP] at h
    split at h
    · rename_i hc
      injection h with h; injection h with h1 h2; subst h1; subst h2
      unfold Triple.Sat at ht; rw [hc] at ht; exact ht
    · simp at h
  | inv p =>
    simp only [matchP] at h
    split at h
    · rename_i hc
      injection h with h; injection h with h1 h2; subst h1; subst h2
      unfold Triple.Sat at ht; rw [hc] at ht; exact ht
    · simp at h

theorem mkP_sound {α : Type} (I : Interp α) (pe : PropExpr) (x y : Term)
    (h : pe.rel I (I.val x) (I.val y)) : (mkP pe x y).Sat I := by
  cases pe <;> exact h

/-- Consequences of one axiom from one triple `t` (using `g` for the second premise of
    transitivity).  When `dr` is false, domain and range axioms do not fire (the "explicitly
    typed" reading used by the checks).  Modelling note: cardinality, disjointness,
    functionality, union, existential and universal restrictions derive nothing (this is a
    sound, incomplete rule set). -/
def deriveFrom (dr : Bool) (ax : Axiom) (t : Triple) (g : Graph) : List Triple :=
  match ax with
  | .subClassOf c e =>
      if t.p = rdfType ∧ t.o = .iri c then consequences t.s e else []
  | .equivClass c e =>
      (if t.p = rdfType ∧ t.o = .iri c then consequences t.s e else [])
      ++ (match sufficient t e with
          | some x => [⟨x, rdfType, .iri c⟩]
          | none => [])
  | .domain p e => if dr = true ∧ t.p = p then consequences t.s e else []
  | .range p e => if dr = true ∧ t.p = p ∧ t.o.isLit = false then consequences t.o e else []
  | .subPropertyOf p q =>
      match matchP p t with
      | some (x, y) => [mkP q x y]
      | none => []
  | .equivProp p q =>
      (if t.p = p then [⟨t.s, q, t.o⟩] else []) ++ (if t.p = q then [⟨t.s, p, t.o⟩] else [])
  | .inverseOf p q =>
      (if t.p = p then [⟨t.o, q, t.s⟩] else []) ++ (if t.p = q then [⟨t.o, p, t.s⟩] else [])
  | .symmetric p => if t.p = p then [⟨t.o, p, t.s⟩] else []
  | .transitive p =>
      if t.p = p then
        (g.filter (fun u => u.p == p && u.s == t.o)).map (fun u => ⟨t.s, p, u.o⟩) else []
  | _ => []

/-- Triples stated by one axiom itself: declarations (typing triples) and assertions. -/
def axFacts : Axiom → List Triple
  | .declClass c => [ty c "owl:Class"]
  | .declProp p k => ty p "rdf:Property" :: (match k with
      | .rdfProperty => []
      | .object => [ty p "owl:ObjectProperty"]
      | .datatype => [ty p "owl:DatatypeProperty"]
      | .annotation => [ty p "owl:AnnotationProperty"]
      | .other t => [ty p t])
  | .classAssertion x c => [ty x c]
  | .propAssertion s p o => [⟨.iri s, p, o⟩]
  | _ => []

/-- Facts stated by the ontology itself. -/
def ontFacts (o : Ontology) : Graph := o.flatMap axFacts

/-- Add the triples of `new` that are not yet present. -/
def addNew (g new : Graph) : Graph :=
  new.foldl (fun acc u => if acc.contains u then acc else acc ++ [u]) g

/-- One round of rule application. -/
def step (dr : Bool) (o : Ontology) (g : Graph) : Graph :=
  addNew g (o.flatMap fun ax => g.flatMap fun t => deriveFrom dr ax t g)

/-- Closure with fuel: at most `fuel` rounds, stopping at a fixpoint.  Modelling note: the fuel
    only bounds the number of rounds; the examples reach a fixpoint earlier. -/
def closureN (dr : Bool) (o : Ontology) : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g =>
      let g' := step dr o g
      if g'.length = g.length then g else closureN dr o n g'

/-- The ontology without declarations and annotations (they only contribute typing triples;
    leaving them out keeps the executable closure small and it stays sound). -/
def schemaOnly (o : Ontology) : Ontology :=
  o.filter fun ax => match ax with
    | .declClass _ => false
    | .declProp _ _ => false
    | .deprecated _ => false
    | _ => true

/-- The individual assertions of an ontology (class and property assertions), as triples. -/
def assertionFacts (o : Ontology) : Graph :=
  ontFacts (o.filter fun ax => match ax with
    | .classAssertion _ _ => true
    | .propAssertion _ _ _ => true
    | _ => false)

/-- Closure of a graph (with the ontology's individual assertions added) under the schema part
    of the ontology, 8 rounds of fuel. -/
def closure (o : Ontology) (g : Graph) : Graph :=
  closureN true (schemaOnly o) 8 (addNew g (assertionFacts o))

/-- Closure without domain/range inference: the "explicitly typed" reading used for checks. -/
def closureNoDR (o : Ontology) (g : Graph) : Graph :=
  closureN false (schemaOnly o) 8 (addNew g (assertionFacts o))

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
  | subClassOf c e =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      have h1 : I.isA c (I.val t.s) := by
        have := ht; unfold Triple.Sat at this; rw [h.1, h.2] at this; exact this
      exact consequences_sound I t.s e (hax _ h1) u hu
    · simp at hu
  | equivClass c e =>
    simp only [deriveFrom, List.mem_append] at hu
    rcases hu with hu | hu
    · split at hu
      · rename_i h
        have h1 : I.isA c (I.val t.s) := by
          have := ht; unfold Triple.Sat at this; rw [h.1, h.2] at this; exact this
        exact consequences_sound I t.s e ((hax _).1 h1) u hu
      · simp at hu
    · split at hu
      · rename_i x hx
        simp only [List.mem_singleton] at hu
        subst hu
        exact (hax _).2 (sufficient_sound I t e x hx ht)
      · simp at hu
  | domain p e =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h.2] at this; exact this
      exact consequences_sound I t.s e (hax _ _ h1) u hu
    · simp at hu
  | range p e =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h.2.1] at this; exact this
      exact consequences_sound I t.o e (hax _ _ h1) u hu
    · simp at hu
  | subPropertyOf p q =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i x y hm
      simp only [List.mem_singleton] at hu
      subst hu
      exact mkP_sound I q x y (hax _ _ (matchP_sound I p t x y hm ht))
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
  | symmetric p =>
    simp only [deriveFrom] at hu
    split at hu
    · rename_i h
      simp only [List.mem_singleton] at hu
      subst hu
      have h1 : I.prop p (I.val t.s) (I.val t.o) := by
        have := ht; unfold Triple.Sat at this; rw [h] at this; exact this
      exact hax _ _ h1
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
  | declClass c => simp [deriveFrom] at hu
  | declProp p k => simp [deriveFrom] at hu
  | disjointClasses c d => simp [deriveFrom] at hu
  | functional p => simp [deriveFrom] at hu
  | inverseFunctional p => simp [deriveFrom] at hu
  | classAssertion x c => simp [deriveFrom] at hu
  | propAssertion s p o => simp [deriveFrom] at hu
  | deprecated x => simp [deriveFrom] at hu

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

theorem schemaOnly_models {α : Type} (I : Interp α) (o : Ontology) (hm : Models o I) :
    Models (schemaOnly o) I := fun ax hax => hm ax (List.mem_filter.mp hax).1

/-- The facts stated by an ontology hold in its models. -/
theorem ontFacts_sound {α : Type} (I : Interp α) (o : Ontology) (hm : Models o I) :
    SatGraph I (ontFacts o) := by
  intro t ht
  unfold ontFacts at ht
  simp only [List.mem_flatMap] at ht
  obtain ⟨ax, hax, h⟩ := ht
  have hs := hm ax hax
  cases ax with
  | declClass c =>
    simp only [axFacts, List.mem_singleton] at h
    subst h; exact hs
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

theorem addNew_sat {α : Type} (I : Interp α) (g new : Graph) (hg : SatGraph I g)
    (hn : SatGraph I new) : SatGraph I (addNew g new) := by
  intro u hu
  rcases mem_addNew _ _ _ hu with h | h
  · exact hg u h
  · exact hn u h

theorem assertionFacts_sound {α : Type} (I : Interp α) (o : Ontology) (hm : Models o I) :
    SatGraph I (assertionFacts o) :=
  ontFacts_sound I _ (fun ax hax => hm ax (List.mem_filter.mp hax).1)

/-- Soundness of the closure: every triple in it is entailed by the graph and the ontology. -/
theorem closure_sound (o : Ontology) (g : Graph) :
    ∀ t ∈ closure o g, GraphEntails o g t := by
  intro t ht α I hm hg
  exact closureN_sound I true _ (schemaOnly_models I o hm) 8 _
    (addNew_sat I _ _ hg (assertionFacts_sound I o hm)) t ht

theorem closureNoDR_sound (o : Ontology) (g : Graph) :
    ∀ t ∈ closureNoDR o g, GraphEntails o g t := by
  intro t ht α I hm hg
  exact closureN_sound I false _ (schemaOnly_models I o hm) 8 _
    (addNew_sat I _ _ hg (assertionFacts_sound I o hm)) t ht

/-! ## 5. Checking reading of domains and ranges -/

/-- PARAMETER.  The datatype map is delegated to XML Schema Datatypes.  `isDatatype d` says
    that `d` names a datatype or literal class (so that its members are literals); `inSpace l d`
    says that the literal term `l` is in the value space of `d`. -/
structure Datatypes where
  isDatatype : IRI → Bool
  inSpace : Term → IRI → Bool

private def isIntLex (s : String) : Bool :=
  let cs := s.toList
  let cs := match cs with
    | '+' :: r => r
    | '-' :: r => r
    | r => r
  !cs.isEmpty && cs.all Char.isDigit

/-- A lexical approximation of the datatype map, sufficient for the examples (SIMPLIFIED: only
    integer lexical forms are validated; otherwise the datatype IRI of the literal is compared,
    with `xsd:integer` accepted where `xsd:decimal` is expected). -/
def basicDatatypes : Datatypes where
  isDatatype d := ["rdfs:Literal", "xsd:anySimpleType", "xsd:string", "xsd:integer",
    "xsd:decimal", "xsd:double", "xsd:boolean", "xsd:date", "xsd:dateTime", "xsd:anyURI",
    "rdf:langString", "xsd:nonNegativeInteger", "xsd:gYear"].contains d
  inSpace l d := match l with
    | .lit lex dt _ =>
      if d = "rdfs:Literal" ∨ d = "xsd:anySimpleType" then true
      else if d = "xsd:integer" then dt == "xsd:integer" && isIntLex lex
      else if d = "xsd:decimal" then dt == "xsd:decimal" || dt == "xsd:integer"
      else dt == d
    | _ => false

/-- Kinds of findings of the checking reading. -/
inductive Finding where
  /-- subject of `p` not (explicitly or by subclass/subproperty closure) typed with the domain -/
  | domainUntyped (t : Triple) (c : IRI)
  /-- non-literal object of `p` not typed with the range class -/
  | rangeUntyped (t : Triple) (c : IRI)
  /-- literal object where the range is a class (not a datatype) -/
  | literalForClass (t : Triple) (c : IRI)
  /-- IRI or blank node object where the range is a datatype -/
  | resourceForDatatype (t : Triple) (d : IRI)
  /-- literal object outside the value space of the range datatype -/
  | datatypeMismatch (t : Triple) (d : IRI)
  /-- a node typed (after entailment closure) with two disjoint classes -/
  | disjoint (x : Term) (c d : IRI)
  deriving DecidableEq, Repr

/-- Hard findings: those that are errors whatever other triples exist (open-world safe). -/
def Finding.isHard : Finding → Bool
  | .domainUntyped .. => false
  | .rangeUntyped .. => false
  | _ => true

/-- Classes that every resource belongs to. -/
def isTopClass (c : IRI) : Bool := c == "rdfs:Resource" || c == "owl:Thing"

/-- Checks of one triple against the domain and range axioms of the ontology, reading the
    typing in `cl` (the graph closed without domain/range inference). -/
def checkTriple (D : Datatypes) (o : Ontology) (cl : Graph) (t : Triple) : List Finding :=
  o.flatMap fun ax => match ax with
    | .domain p e =>
        if t.p = p then
          (atoms e).filterMap fun c =>
            if isTopClass c || cl.isA t.s c then none else some (.domainUntyped t c)
        else []
    | .range p (.dtype d) =>
        if t.p = p then
          (if t.o.isLit then (if D.inSpace t.o d then [] else [.datatypeMismatch t d])
           else [.resourceForDatatype t d])
        else []
    | .range p e =>
        if t.p = p then
          (atoms e).filterMap fun c =>
            if D.isDatatype c then
              (if t.o.isLit then (if D.inSpace t.o c then none else some (.datatypeMismatch t c))
               else some (.resourceForDatatype t c))
            else if isTopClass c then none
            else if t.o.isLit then some (.literalForClass t c)
            else if cl.isA t.o c then none else some (.rangeUntyped t c)
        else []
    | _ => []

/-- Disjointness conflicts after full (entailment) closure. -/
def disjointFindings (o : Ontology) (g : Graph) : List Finding :=
  let cl := closure o g
  o.flatMap fun ax => match ax with
    | .disjointClasses c d =>
        ((cl.instances c).filter fun x => cl.isA x d).map fun x => .disjoint x c d
    | _ => []

/-- All findings of the checking reading for a graph. -/
def check (D : Datatypes) (o : Ontology) (g : Graph) : List Finding :=
  let cl := closureNoDR o g
  Graph.dedup (g.flatMap (checkTriple D o cl) ++ disjointFindings o g)

/-- Hard findings only. -/
def hardCheck (D : Datatypes) (o : Ontology) (g : Graph) : List Finding :=
  (check D o g).filter Finding.isHard

/-! ## 6. Vocabulary bookkeeping -/

/-- Declared classes of an ontology. -/
def Ontology.classes (o : Ontology) : List IRI :=
  o.filterMap fun ax => match ax with
    | .declClass c => some c
    | _ => none

/-- Declared properties (each once). -/
def Ontology.props (o : Ontology) : List IRI :=
  Graph.dedup (o.filterMap fun ax => match ax with
    | .declProp p _ => some p
    | _ => none)

/-- Prefix of a prefixed name ("void:Dataset" ↦ "void"). -/
def prefixOf (s : String) : String := String.ofList (s.toList.takeWhile (· ≠ ':'))

/-- Terms of namespace `pfx` used in a graph (predicates and classes in `rdf:type` objects). -/
def usedTerms (pfx : String) (g : Graph) : List IRI :=
  Graph.dedup (g.flatMap fun t =>
    (if prefixOf t.p == pfx then [t.p] else []) ++
    (match t.p == rdfType, t.o with
     | true, .iri c => if prefixOf c == pfx then [c] else []
     | _, _ => []))

/-- Terms of namespace `pfx` used in a graph but declared neither as class nor as property nor
    as individual by the ontology. -/
def undeclaredTerms (pfx : String) (o : Ontology) (g : Graph) : List IRI :=
  let known := o.classes ++ o.props ++ o.filterMap (fun ax => match ax with
    | .classAssertion x _ => some x
    | _ => none)
  (usedTerms pfx g).filter fun c => !known.contains c

/-! ## 7. Prefix expansion -/

/-- A prefix table: prefix name ↦ namespace IRI. -/
abbrev Prefixes := List (String × String)

/-- Expansion of a prefixed name `pfx:local` (the first ':' separates prefix and local name).
    Strings whose prefix is not in the table are returned unchanged. -/
def expand (ps : Prefixes) (s : String) : String :=
  match s.toList.span (· ≠ ':') with
  | (pfx, ':' :: rest) =>
    match ps.lookup (String.ofList pfx) with
    | some ns => ns ++ String.ofList rest
    | none => s
  | _ => s

end Owl2Verify.SemWeb.Full.VoidDqv
