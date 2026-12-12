import Owl2Verify.SemWeb.Full.DcTerms.Rdfs

/-!
  Owl2Verify.SemWeb.Full.DcTerms.RdfsModel
  A graph that is closed under the rules of `Rdfs` and uses no OWL constraint has a model (the
  graph itself read as an interpretation, `herbrand`).  Hence a triple that is not in such a
  closed graph is not entailed by it: this is how non-entailments (for instance with the
  2020-01-20 schemas, which lack `rdfs:subPropertyOf`) are proved.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V
set_option linter.unusedSimpArgs false

/-- Schema triples have IRI objects, and nothing uses `owl:inverseOf` (the model below cannot
    hold inverse values of literals). -/
def schemaObjsIri (g : Graph) : Bool :=
  g.all fun t => !schemaPreds.contains t.p || (match t.o with | .iri _ => true | _ => false)

def inverseFree (g : Graph) : Bool := g.all fun t => t.p != pInverse

/-- Distinctness of the vocabulary numbers used in the proof. -/
theorem vocab_distinct :
    pSubProp ≠ rdfType ∧ pSubClass ≠ rdfType ∧ pDomain ≠ rdfType ∧ pRange ≠ rdfType ∧
    pEqProp ≠ rdfType ∧ pEqClass ≠ rdfType ∧ pInverse ≠ rdfType ∧ pDisjoint ≠ rdfType := by
  decide

section

/-- A relation of the herbrand interpretation named by a schema predicate other than
    `rdf:type` comes from a triple of the graph. -/
theorem herbrand_rel (g : Graph) (q : Iri) (hq : q ≠ rdfType) (x y : Obj)
    (h : (herbrand g).rel q x y) : ∃ a ∈ g, a.p = q ∧ x = .iri a.s ∧ y = a.o := by
  rcases h with ⟨a, ha, h1, h2, h3⟩ | ⟨h1, _⟩
  · exact ⟨a, ha, by simpa [Interp.di, herbrand] using h1, h2.symm, h3.symm⟩
  · simp [Interp.di, herbrand] at h1; exact absurd h1 hq

theorem mem_of_derive (g : Graph) (hcl : closed g = true) (a b : Triple) (ha : a ∈ g) (hs : schemaPreds.contains a.p = true)
    (hb : b ∈ g) (c : Triple) (hc : c ∈ derive a b) : c ∈ g :=
  closed_mem g hcl c (step_mem g a b c ha hs hb hc)

theorem in_graph_holds (g : Graph) (c : Triple) (hc : c ∈ g) : (herbrand g).holds c :=
  Or.inl ⟨c, hc, rfl, rfl, rfl⟩

theorem schema_iri (g : Graph) (hi : schemaObjsIri g = true) (a : Triple) (ha : a ∈ g) (hs : schemaPreds.contains a.p = true) :
    ∃ q, a.o = .iri q := by
  have := (List.all_eq_true.mp hi) a ha
  simp only [hs, Bool.not_true, Bool.false_or] at this
  cases h : a.o with
  | iri q => exact ⟨q, rfl⟩
  | lit _ _ _ => rw [h] at this; simp at this

theorem schema_subject_not_type (g : Graph) (ht : typeFree g = true) (a : Triple) (ha : a ∈ g) (hs : schemaPreds.contains a.p = true) :
    a.s ≠ rdfType := by
  have := (List.all_eq_true.mp ht) a ha
  intro h
  simp [h] at this
  exact this.1.1.1 (by simpa using hs)

/-- The data part of a herbrand relation: either a triple of the graph or, for `rdf:type`, a
    literal subject. -/
theorem herbrand_ext_cases (g : Graph) (p x y : Obj) (h : (herbrand g).ext p x y) :
    (∃ b ∈ g, p = .iri b.p ∧ x = .iri b.s ∧ y = b.o) ∨
      (p = .iri rdfType ∧ ∃ l la d, x = .lit l la d) := by
  rcases h with ⟨b, hb, h1, h2, h3⟩ | h
  · exact Or.inl ⟨b, hb, h1.symm, h2.symm, h3.symm⟩
  · exact Or.inr h

/-- Closed graphs without OWL constraints have a model. -/
theorem herbrand_model (g : Graph) (hcl : closed g = true) (ho : owlFree g = true)
    (ht : typeFree g = true) (hi : schemaObjsIri g = true) (hinv : inverseFree g = true) :
    Model (herbrand g) g := by
  have hsp : schemaPreds.contains pSubProp = true := by decide
  have hsc : schemaPreds.contains pSubClass = true := by decide
  have hdo : schemaPreds.contains pDomain = true := by decide
  have hra : schemaPreds.contains pRange = true := by decide
  have hep : schemaPreds.contains pEqProp = true := by decide
  have hec : schemaPreds.contains pEqClass = true := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun t ht' => in_graph_holds g t ht'⟩
  · -- sub-property
    intro p q hpq x y hxy
    obtain ⟨a, ha, hap, rfl, rfl⟩ := herbrand_rel g pSubProp vocab_distinct.1 p q hpq
    obtain ⟨q', hq'⟩ := schema_iri g hi a ha (hap ▸ hsp)
    rcases herbrand_ext_cases g _ x y hxy with ⟨b, hb, hbp, rfl, rfl⟩ | ⟨hp, _⟩
    · have hc : (⟨b.s, q', b.o⟩ : Triple) ∈ derive a b := by
        simp only [derive, List.mem_append]
        left; left; left; left; left; left; left; left; left
        simp only [rSubProp, hap, hq']
        simp [Interp.di, herbrand] at hbp
        simp [hbp]
      have := mem_of_derive g hcl a b ha (hap ▸ hsp) hb _ hc
      rw [hq']
      exact in_graph_holds g _ this
    · simp [Interp.di, herbrand] at hp
      exact absurd hp (schema_subject_not_type g ht a ha (hap ▸ hsp))
  · -- sub-class
    intro c d hcd x hx
    obtain ⟨a, ha, hap, rfl, rfl⟩ := herbrand_rel g pSubClass vocab_distinct.2.1 c d hcd
    rcases herbrand_ext_cases g _ x _ hx with ⟨b, hb, hbp, rfl, hbo⟩ | ⟨_, hl⟩
    · have hc : (⟨b.s, rdfType, a.o⟩ : Triple) ∈ derive a b := by
        simp only [derive, List.mem_append]
        left; left; left; left; left; left; left; left; right
        simp [Interp.di, herbrand] at hbp
        simp [rSubClass, hap, hbp, hbo]
      exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hsc) hb _ hc)
    · exact Or.inr ⟨rfl, hl⟩
  · -- domain
    intro p c hpc x y hxy
    obtain ⟨a, ha, hap, rfl, rfl⟩ := herbrand_rel g pDomain vocab_distinct.2.2.1 p c hpc
    rcases herbrand_ext_cases g _ x y hxy with ⟨b, hb, hbp, rfl, rfl⟩ | ⟨hp, _⟩
    · have hc : (⟨b.s, rdfType, a.o⟩ : Triple) ∈ derive a b := by
        simp only [derive, List.mem_append]
        left; left; left; left; left; left; left; right
        simp [Interp.di, herbrand] at hbp
        simp [rDomain, hap, hbp]
      exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hdo) hb _ hc)
    · simp [Interp.di, herbrand] at hp
      exact absurd hp (schema_subject_not_type g ht a ha (hap ▸ hdo))
  · -- range
    intro p c hpc x y hxy
    obtain ⟨a, ha, hap, rfl, rfl⟩ := herbrand_rel g pRange vocab_distinct.2.2.2.1 p c hpc
    rcases herbrand_ext_cases g _ x y hxy with ⟨b, hb, hbp, rfl, rfl⟩ | ⟨hp, _⟩
    · cases hbo : b.o with
      | iri y' =>
        have hc : (⟨y', rdfType, a.o⟩ : Triple) ∈ derive a b := by
          simp only [derive, List.mem_append]
          left; left; left; left; left; left; right
          simp [Interp.di, herbrand] at hbp
          simp [rRange, hap, hbp, hbo]
        exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hra) hb _ hc)
      | lit l la d => exact Or.inr ⟨rfl, l, la, d, rfl⟩
    · simp [Interp.di, herbrand] at hp
      exact absurd hp (schema_subject_not_type g ht a ha (hap ▸ hra))
  · -- equivalent property
    intro p q hpq x y
    obtain ⟨a, ha, hap, rfl, rfl⟩ := herbrand_rel g pEqProp vocab_distinct.2.2.2.2.1 p q hpq
    obtain ⟨q', hq'⟩ := schema_iri g hi a ha (hap ▸ hep)
    constructor
    · intro hxy
      rcases herbrand_ext_cases g _ x y hxy with ⟨b, hb, hbp, rfl, rfl⟩ | ⟨hp, _⟩
      · have hc : (⟨b.s, q', b.o⟩ : Triple) ∈ derive a b := by
          simp only [derive, List.mem_append]
          left; left; left; left; left; right
          simp [Interp.di, herbrand] at hbp
          simp [rEqProp1, hap, hbp, hq']
        rw [hq']
        exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hep) hb _ hc)
      · simp [Interp.di, herbrand] at hp
        exact absurd hp (schema_subject_not_type g ht a ha (hap ▸ hep))
    · intro hxy
      rw [hq'] at hxy
      rcases herbrand_ext_cases g _ x y hxy with ⟨b, hb, hbp, rfl, rfl⟩ | ⟨hp, _⟩
      · have hc : (⟨b.s, a.s, b.o⟩ : Triple) ∈ derive a b := by
          simp only [derive, List.mem_append]
          left; left; left; left; right
          simp [Interp.di, herbrand] at hbp
          simp [rEqProp2, hap, hbp, hq']
        exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hep) hb _ hc)
      · simp [Interp.di, herbrand] at hp
        have := (List.all_eq_true.mp ht) a ha
        simp [hap, hq', hp, pEqProp] at this
  · -- equivalent class
    intro c d hcd x
    obtain ⟨a, ha, hap, rfl, rfl⟩ := herbrand_rel g pEqClass vocab_distinct.2.2.2.2.2.1 c d hcd
    constructor
    · intro hx
      rcases herbrand_ext_cases g _ x _ hx with ⟨b, hb, hbp, rfl, hbo⟩ | ⟨_, hl⟩
      · have hc : (⟨b.s, rdfType, a.o⟩ : Triple) ∈ derive a b := by
          simp only [derive, List.mem_append]
          left; left; left; right
          simp [Interp.di, herbrand] at hbp
          simp [rEqClass1, hap, hbp, hbo]
        exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hec) hb _ hc)
      · exact Or.inr ⟨rfl, hl⟩
    · intro hx
      rcases herbrand_ext_cases g _ x _ hx with ⟨b, hb, hbp, rfl, hbo⟩ | ⟨_, hl⟩
      · have hc : (⟨b.s, rdfType, .iri a.s⟩ : Triple) ∈ derive a b := by
          simp only [derive, List.mem_append]
          left; left; right
          simp [Interp.di, herbrand] at hbp
          simp [rEqClass2, hap, hbp, hbo]
        exact in_graph_holds g _ (mem_of_derive g hcl a b ha (hap ▸ hec) hb _ hc)
      · exact Or.inr ⟨rfl, hl⟩
  · -- inverse: no `owl:inverseOf` triple
    intro p q hpq
    obtain ⟨a, ha, hap, _, _⟩ := herbrand_rel g pInverse vocab_distinct.2.2.2.2.2.2.1 p q hpq
    have := (List.all_eq_true.mp hinv) a ha
    simp [hap] at this
  · -- disjointness: no `owl:disjointWith` triple
    intro c d hcd
    obtain ⟨a, ha, hap, _, _⟩ := herbrand_rel g pDisjoint vocab_distinct.2.2.2.2.2.2.2 c d hcd
    have := (List.all_eq_true.mp ho) a ha
    simp [hap] at this
  · -- functional: no `rdf:type owl:FunctionalProperty` triple; literals have no values
    intro p hp x y z hxy _
    rcases herbrand_ext_cases g _ p _ hp with ⟨b, hb, hbp, _, hbo⟩ | ⟨_, l, la, d, rfl⟩
    · have hall := (List.all_eq_true.mp ho) b hb
      have h1 : b.p = rdfType := by simp [Interp.di, herbrand] at hbp; exact hbp.symm
      have h2 : b.o = .iri cFunctional := by simp [Interp.di, herbrand] at hbo; exact hbo.symm
      rw [h1, h2] at hall
      exact absurd hall (by decide)
    · rcases herbrand_ext_cases g _ x y hxy with ⟨b, _, hbp, _, _⟩ | ⟨hp', _⟩
      · simp [Interp.di, herbrand] at hbp
      · simp at hp'
  · -- inverse functional: likewise
    intro p hp x y z hxz _
    rcases herbrand_ext_cases g _ p _ hp with ⟨b, hb, hbp, _, hbo⟩ | ⟨_, l, la, d, rfl⟩
    · have hall := (List.all_eq_true.mp ho) b hb
      have h1 : b.p = rdfType := by simp [Interp.di, herbrand] at hbp; exact hbp.symm
      have h2 : b.o = .iri cInvFunctional := by simp [Interp.di, herbrand] at hbo; exact hbo.symm
      rw [h1, h2] at hall
      exact absurd hall (by decide)
    · rcases herbrand_ext_cases g _ x z hxz with ⟨b, _, hbp, _, _⟩ | ⟨hp', _⟩
      · simp [Interp.di, herbrand] at hbp
      · simp at hp'

end

/-- A triple missing from a closed, OWL-free graph is not entailed by it. -/
theorem not_entails_of_closed (g : Graph) (t : Triple) (hcl : closed g = true)
    (ho : owlFree g = true) (ht : typeFree g = true) (hi : schemaObjsIri g = true)
    (hinv : inverseFree g = true) (hnot : g.contains t = false) : ¬ Entails g t := by
  intro he
  have hm := herbrand_model g hcl ho ht hi hinv
  rcases he Obj (herbrand g) hm with ⟨c, hc, h1, h2, h3⟩ | ⟨h1, l, la, d, h2⟩
  · have : c = t := by
      cases c; cases t
      simp only [Obj.iri.injEq] at h1 h2
      simp_all [herbrand, Interp.di]
    subst this
    simp [hc] at hnot
  · simp [herbrand, Interp.di] at h2

end Owl2Verify.SemWeb.Full.DcTerms
