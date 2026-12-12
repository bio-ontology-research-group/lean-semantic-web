import Owl2Verify.SemWeb.Full.DcTerms.Core

/-!
  Owl2Verify.SemWeb.Full.DcTerms.Rdfs
  The formal reading of the schema statements that DCMI Metadata Terms and FOAF use, as an
  RDF-based model theory, with an executable closure and two theorems: the closure is sound,
  and a graph that is closed under the rules (and uses no OWL constraint) has a model, so a
  triple missing from it is not entailed.

  Source of the conditions.  DCMI Abstract Model 2007-06-04, Section 2.3 (has domain, has
  range, sub-class of, sub-property of) and Section 5, Table 1 (these are `rdfs:domain`,
  `rdfs:range`, `rdfs:subClassOf`, `rdfs:subPropertyOf`; "the formal semantics can be defined
  by reference to the RDF and RDF Schema semantics"); RDF Semantics 2004, the extensional
  RDFS conditions for those four properties.  FOAF uses in addition `owl:equivalentClass`,
  `owl:equivalentProperty`, `owl:inverseOf`, `owl:disjointWith`, `owl:FunctionalProperty`,
  `owl:InverseFunctionalProperty`; their conditions are the OWL 2 RDF-Based Semantics
  conditions restricted to these constructs.  `dcam:domainIncludes` / `dcam:rangeIncludes`
  have NO semantic condition: DCMI Metadata Terms Section 1 defines them as "a suggested class"
  (`rangeIncludes_no_effect`).

  Modelling notes
  * Only the extensional "if" conditions are modelled (no axiomatic triples, no datatypes, no
    container membership properties): this is the fragment that the vocabularies use.
  * The closure does not derive triples with a literal subject (RDF triples cannot have one),
    so it is sound but not complete when a range applies to a literal value.
  * The model built from a closed graph (`herbrand`) puts every literal into every class; it is
    used only for graphs with no OWL constraint triples (`owlFree`) and with no schema triple
    about `rdf:type` itself (`typeFree`), both checked by `decide`.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms

/-! ## Vocabulary of the conditions -/

def pSubProp : Iri := V.rdfs_subPropertyOf
def pSubClass : Iri := V.rdfs_subClassOf
def pDomain : Iri := V.rdfs_domain
def pRange : Iri := V.rdfs_range
def pEqProp : Iri := V.owl_equivalentProperty
def pEqClass : Iri := V.owl_equivalentClass
def pInverse : Iri := V.owl_inverseOf
def pDisjoint : Iri := V.owl_disjointWith
def cFunctional : Iri := V.owl_FunctionalProperty
def cInvFunctional : Iri := V.owl_InverseFunctionalProperty

/-! ## Interpretations -/

/-- An interpretation over a domain `D`: a denotation for IRIs and literals, and one binary
    extension for every element (the property extension IEXT; `rdf:type` gives class
    membership, ICEXT). -/
structure Interp (D : Type) where
  den : Obj → D
  ext : D → D → D → Prop

namespace Interp
variable {D : Type} (I : Interp D)
/-- Denotation of an IRI. -/
def di (i : Iri) : D := I.den (.iri i)
/-- Extension of the property named `p`. -/
def rel (p : Iri) (x y : D) : Prop := I.ext (I.di p) x y
/-- Class membership. -/
def isA (x c : D) : Prop := I.ext (I.di rdfType) x c
/-- A triple is true. -/
def holds (t : Triple) : Prop := I.ext (I.di t.p) (I.di t.s) (I.den t.o)

/-- The semantic conditions (see the module comment).  Each one is triggered by a schema
    statement holding in the interpretation, as in RDFS. -/
structure Conds : Prop where
  subProp : ∀ p q, I.rel pSubProp p q → ∀ x y, I.ext p x y → I.ext q x y
  subClass : ∀ c d, I.rel pSubClass c d → ∀ x, I.isA x c → I.isA x d
  domain : ∀ p c, I.rel pDomain p c → ∀ x y, I.ext p x y → I.isA x c
  range : ∀ p c, I.rel pRange p c → ∀ x y, I.ext p x y → I.isA y c
  eqProp : ∀ p q, I.rel pEqProp p q → ∀ x y, (I.ext p x y ↔ I.ext q x y)
  eqClass : ∀ c d, I.rel pEqClass c d → ∀ x, (I.isA x c ↔ I.isA x d)
  inverse : ∀ p q, I.rel pInverse p q → ∀ x y, (I.ext p x y ↔ I.ext q y x)
  disjoint : ∀ c d, I.rel pDisjoint c d → ∀ x, ¬ (I.isA x c ∧ I.isA x d)
  functional : ∀ p, I.isA p (I.di cFunctional) → ∀ x y z, I.ext p x y → I.ext p x z → y = z
  invFunctional : ∀ p, I.isA p (I.di cInvFunctional) → ∀ x y z, I.ext p x z → I.ext p y z → x = y
end Interp

/-- A model of a graph: the conditions hold and every triple is true. -/
def Model {D : Type} (I : Interp D) (g : Graph) : Prop :=
  I.Conds ∧ ∀ t ∈ g, I.holds t

/-- Entailment of a triple (over all domains in `Type`). -/
def Entails (g : Graph) (t : Triple) : Prop :=
  ∀ (D : Type) (I : Interp D), Model I g → I.holds t

/-! ## Rules -/

/-- rdfs7: `p subPropertyOf q`, `x p y` give `x q y`. -/
def rSubProp (a b : Triple) : List Triple :=
  if a.p = pSubProp ∧ b.p = a.s then (match a.o with | .iri q => [⟨b.s, q, b.o⟩] | _ => []) else []
/-- rdfs9: `c subClassOf d`, `x type c` give `x type d`. -/
def rSubClass (a b : Triple) : List Triple :=
  if a.p = pSubClass ∧ b.p = rdfType ∧ b.o = .iri a.s then [⟨b.s, rdfType, a.o⟩] else []
/-- rdfs2: `p domain c`, `x p y` give `x type c`. -/
def rDomain (a b : Triple) : List Triple :=
  if a.p = pDomain ∧ b.p = a.s then [⟨b.s, rdfType, a.o⟩] else []
/-- rdfs3: `p range c`, `x p y` give `y type c` (not produced when `y` is a literal). -/
def rRange (a b : Triple) : List Triple :=
  if a.p = pRange ∧ b.p = a.s then (match b.o with | .iri y => [⟨y, rdfType, a.o⟩] | _ => []) else []
/-- `p equivalentProperty q`, `x p y` give `x q y`. -/
def rEqProp1 (a b : Triple) : List Triple :=
  if a.p = pEqProp ∧ b.p = a.s then (match a.o with | .iri q => [⟨b.s, q, b.o⟩] | _ => []) else []
/-- `p equivalentProperty q`, `x q y` give `x p y`. -/
def rEqProp2 (a b : Triple) : List Triple :=
  if a.p = pEqProp ∧ a.o = .iri b.p then [⟨b.s, a.s, b.o⟩] else []
/-- `c equivalentClass d`, `x type c` give `x type d`. -/
def rEqClass1 (a b : Triple) : List Triple :=
  if a.p = pEqClass ∧ b.p = rdfType ∧ b.o = .iri a.s then [⟨b.s, rdfType, a.o⟩] else []
/-- `c equivalentClass d`, `x type d` give `x type c`. -/
def rEqClass2 (a b : Triple) : List Triple :=
  if a.p = pEqClass ∧ b.p = rdfType ∧ b.o = a.o then [⟨b.s, rdfType, .iri a.s⟩] else []
/-- `p inverseOf q`, `x p y` give `y q x` (not when `y` is a literal). -/
def rInv1 (a b : Triple) : List Triple :=
  if a.p = pInverse ∧ b.p = a.s then
    (match a.o, b.o with | .iri q, .iri y => [⟨y, q, .iri b.s⟩] | _, _ => []) else []
/-- `p inverseOf q`, `x q y` give `y p x` (not when `y` is a literal). -/
def rInv2 (a b : Triple) : List Triple :=
  if a.p = pInverse ∧ a.o = .iri b.p then
    (match b.o with | .iri y => [⟨y, a.s, .iri b.s⟩] | _ => []) else []

/-- All rule conclusions from a schema triple `a` and a data triple `b`. -/
def derive (a b : Triple) : List Triple :=
  rSubProp a b ++ rSubClass a b ++ rDomain a b ++ rRange a b ++ rEqProp1 a b ++ rEqProp2 a b ++
  rEqClass1 a b ++ rEqClass2 a b ++ rInv1 a b ++ rInv2 a b

/-- The predicates of schema triples that trigger a rule. -/
def schemaPreds : List Iri := [pSubProp, pSubClass, pDomain, pRange, pEqProp, pEqClass, pInverse]

/-- One round of rule application. -/
def step (g : Graph) : Graph :=
  (g.filter fun a => schemaPreds.contains a.p).flatMap fun a => g.flatMap fun b => derive a b

/-- Add the new conclusions of one round. -/
def addNew (g : Graph) : Graph :=
  g ++ dedup ((step g).filter fun t => !g.contains t)

/-- `n` rounds (the fuel `n` is a modelling device; `closed` checks that a fixpoint has been
    reached). -/
def closure : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g => closure n (addNew g)

/-- A graph is closed when one more round adds nothing. -/
def closed (g : Graph) : Bool := subsetL (step g) g

/-! ## Soundness -/

section Soundness
variable {D : Type} (I : Interp D)

theorem rSubProp_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rSubProp ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rSubProp] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    cases ao with
    | iri q => simp at h; subst h; exact hc.subProp _ _ ha _ _ hb
    | lit _ _ _ => simp at h
  · simp at h

theorem rSubClass_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rSubClass ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rSubClass] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    simp at h; subst h; exact hc.subClass _ _ ha _ hb
  · simp at h

theorem rDomain_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rDomain ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rDomain] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    simp at h; subst h; exact hc.domain _ _ ha _ _ hb
  · simp at h

theorem rRange_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rRange ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rRange] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    cases bo with
    | iri y => simp at h; subst h; exact hc.range _ _ ha _ _ hb
    | lit _ _ _ => simp at h
  · simp at h

theorem rEqProp1_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rEqProp1 ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rEqProp1] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    cases ao with
    | iri q => simp at h; subst h; exact (hc.eqProp _ _ ha _ _).1 hb
    | lit _ _ _ => simp at h
  · simp at h

theorem rEqProp2_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rEqProp2 ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rEqProp2] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    simp at h; subst h; exact (hc.eqProp _ _ ha _ _).2 hb
  · simp at h

theorem rEqClass1_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rEqClass1 ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rEqClass1] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    simp at h; subst h; exact (hc.eqClass _ _ ha _).1 hb
  · simp at h

theorem rEqClass2_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rEqClass2 ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rEqClass2] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    simp at h; subst h; exact (hc.eqClass _ _ ha _).2 hb
  · simp at h

theorem rInv1_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rInv1 ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rInv1] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    cases ao with
    | iri q =>
      cases bo with
      | iri y => simp at h; subst h; exact (hc.inverse _ _ ha _ _).1 hb
      | lit _ _ _ => simp at h
    | lit _ _ _ => simp at h
  · simp at h

theorem rInv2_sound (hc : I.Conds) (as ap bs bp : Iri) (ao bo : Obj)
    (ha : I.holds ⟨as, ap, ao⟩) (hb : I.holds ⟨bs, bp, bo⟩) :
    ∀ c ∈ rInv2 ⟨as, ap, ao⟩ ⟨bs, bp, bo⟩, I.holds c := by
  intro c h
  simp only [rInv2] at h
  split at h
  · rename_i hh
    obtain ⟨rfl, rfl⟩ := hh
    cases bo with
    | iri y => simp at h; subst h; exact (hc.inverse _ _ ha _ _).2 hb
    | lit _ _ _ => simp at h
  · simp at h

theorem derive_sound (hc : I.Conds) (a b : Triple) (ha : I.holds a) (hb : I.holds b) :
    ∀ c ∈ derive a b, I.holds c := by
  intro c hcm
  rcases a with ⟨as, ap, ao⟩
  rcases b with ⟨bs, bp, bo⟩
  simp only [derive, List.mem_append] at hcm
  rcases hcm with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact rSubProp_sound I hc as ap bs bp ao bo ha hb c h
  · exact rSubClass_sound I hc as ap bs bp ao bo ha hb c h
  · exact rDomain_sound I hc as ap bs bp ao bo ha hb c h
  · exact rRange_sound I hc as ap bs bp ao bo ha hb c h
  · exact rEqProp1_sound I hc as ap bs bp ao bo ha hb c h
  · exact rEqProp2_sound I hc as ap bs bp ao bo ha hb c h
  · exact rEqClass1_sound I hc as ap bs bp ao bo ha hb c h
  · exact rEqClass2_sound I hc as ap bs bp ao bo ha hb c h
  · exact rInv1_sound I hc as ap bs bp ao bo ha hb c h
  · exact rInv2_sound I hc as ap bs bp ao bo ha hb c h

theorem step_sound (g : Graph) (hm : Model I g) : ∀ t ∈ step g, I.holds t := by
  intro t ht
  simp only [step, List.mem_flatMap, List.mem_filter] at ht
  obtain ⟨a, ⟨ha, _⟩, b, hb, htd⟩ := ht
  exact derive_sound I hm.1 a b (hm.2 a ha) (hm.2 b hb) t htd

theorem dedup_sub {α : Type} [BEq α] [LawfulBEq α] (l : List α) : ∀ x ∈ dedup l, x ∈ l := by
  unfold dedup
  suffices h : ∀ (acc : List α) x, x ∈ l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc →
      x ∈ acc ∨ x ∈ l by
    intro x hx
    rcases h [] x hx with h | h
    · simp at h
    · exact h
  induction l with
  | nil => intro acc x hx; left; simpa using hx
  | cons y ys ih =>
    intro acc x hx
    simp only [List.foldl_cons] at hx
    rcases ih _ x hx with h | h
    · split at h
      · left; exact h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · left; exact h
        · right; subst h; simp
    · right; simp [h]

theorem addNew_sound (g : Graph) (hm : Model I g) : Model I (addNew g) := by
  refine ⟨hm.1, ?_⟩
  intro t ht
  simp only [addNew, List.mem_append] at ht
  rcases ht with ht | ht
  · exact hm.2 t ht
  · have := dedup_sub _ t ht
    simp only [List.mem_filter] at this
    exact step_sound I g hm t this.1

/-- Soundness of the closure: every triple of `closure n g` is true in every model of `g`. -/
theorem closure_sound (n : Nat) : ∀ g : Graph, Model I g → Model I (closure n g) := by
  induction n with
  | zero => intro g h; exact h
  | succ n ih => intro g h; exact ih _ (addNew_sound I g h)

end Soundness

/-- Entailment by closure membership. -/
theorem entails_of_closure (n : Nat) (g : Graph) (t : Triple)
    (h : (closure n g).contains t = true) : Entails g t := by
  intro D I hm
  exact (closure_sound I n g hm).2 t (by simpa using h)

/-! ## A model from a closed graph -/

/-- No triple of the graph has a predicate `owl:disjointWith`, and no `rdf:type` triple
    makes something functional or inverse functional. -/
def owlFree (g : Graph) : Bool :=
  g.all fun t => t.p != pDisjoint && !(t.p == rdfType &&
    (t.o == .iri cFunctional || t.o == .iri cInvFunctional))

/-- No schema triple has `rdf:type` as subject (so membership of literals in every class
    interacts with no rule). -/
def typeFree (g : Graph) : Bool :=
  g.all fun t => !(schemaPreds.contains t.p && t.s == rdfType) &&
    !(t.p == pSubProp && t.o == .iri rdfType) &&
    !(t.p == pEqProp && t.o == .iri rdfType) && !(t.p == pInverse && t.o == .iri rdfType)

/-- The interpretation read off a graph: the domain is the set of IRIs and literals, a
    property holds of `(x, y)` when the triple is in the graph, and every literal is a
    member of every class. -/
def herbrand (g : Graph) : Interp Obj where
  den := id
  ext p x y := (∃ t ∈ g, Obj.iri t.p = p ∧ Obj.iri t.s = x ∧ t.o = y) ∨
    (p = .iri rdfType ∧ ∃ l la d, x = .lit l la d)

theorem step_mem (g : Graph) (a b c : Triple) (ha : a ∈ g) (hs : schemaPreds.contains a.p = true)
    (hb : b ∈ g) (hc : c ∈ derive a b) : c ∈ step g := by
  simp only [step, List.mem_flatMap, List.mem_filter]
  exact ⟨a, ⟨ha, hs⟩, b, hb, hc⟩

theorem closed_mem (g : Graph) (h : closed g = true) (c : Triple) (hc : c ∈ step g) : c ∈ g := by
  simp only [closed, subsetL, List.all_eq_true] at h
  simpa using h c hc

end Owl2Verify.SemWeb.Full.DcTerms
