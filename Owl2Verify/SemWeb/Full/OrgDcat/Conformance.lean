import Owl2Verify.SemWeb.Full.OrgDcat.Check

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.Conformance
  Completion pass (December 2026).  Facts about the conformance clauses of ORG section 3 and DCAT
  section 4 that were only stated in prose in the first translation, proved in the semantics of
  `Core`, and the full list of profile constraints (cardinalities, access mechanisms).

  * `Conformant` (the graph has a model together with the vocabulary axioms) is closed under
    subgraphs, and "additional non-vocabulary metadata may be included" (DCAT section 4: "DCAT-compliant
    catalogs MAY include additional non-DCAT metadata fields and additional RDF data") holds for
    every triple whose predicate is not used by any axiom: `consistent_extend`.
  * `ProfileX`: a profile with all the constraint kinds the two documents list, the access
    mechanism requirement being a PARAMETER (it is not about the data).
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat

/-! ## Predicates used by an axiom -/

/-- Property IRIs (including `rdf:type`) that a class expression refers to. -/
def ClassExpr.props : ClassExpr → List IRI
  | .named _ => []
  | .union a b => a.props ++ b.props
  | .inter a b => a.props ++ b.props
  | .allValuesFrom p c => p :: c.props
  | .card p _ => [p]

/-- Property IRIs (including `rdf:type`, through class membership) that an axiom refers to. -/
def Axiom.props : Axiom → List IRI
  | .declClass _ => [rdfType]
  | .declProp _ _ => [rdfType]
  | .subClassOf _ e => rdfType :: e.props
  | .equivClass _ e => rdfType :: e.props
  | .disjointClasses _ _ => [rdfType]
  | .hasKey _ ps => rdfType :: ps
  | .domain p e => p :: rdfType :: e.props
  | .range p e => p :: rdfType :: e.props
  | .subPropertyOf p q => [p, q]
  | .equivProp p q => [p, q]
  | .inverseOf p q => [p, q]
  | .transitive p => [p]
  | .functional p => [p]
  | .inverseFunctional p => [p]
  | .chain ps q => q :: ps
  | .classAssertion _ _ => [rdfType]
  | .propAssertion _ p _ => [p]

section agree
variable {α : Type} (I : Interp α) (P : IRI → α → α → Prop)

/-- The interpretation `I` with the property extensions replaced by `P`. -/
def Interp.withProp : Interp α := { I with prop := P }

theorem ext_agree (e : ClassExpr) (h : ∀ p ∈ rdfType :: e.props, P p = I.prop p) (x : α) :
    e.ext (I.withProp P) x ↔ e.ext I x := by
  induction e generalizing x with
  | named c =>
    have := h rdfType (by simp [ClassExpr.props])
    simp only [ClassExpr.ext, Interp.isA, Interp.withProp]
    rw [this]
  | union a b iha ihb =>
    simp only [ClassExpr.ext]
    rw [iha (fun p hp => h p (by simp [ClassExpr.props] at hp ⊢; grind)) x,
        ihb (fun p hp => h p (by simp [ClassExpr.props] at hp ⊢; grind)) x]
  | inter a b iha ihb =>
    simp only [ClassExpr.ext]
    rw [iha (fun p hp => h p (by simp [ClassExpr.props] at hp ⊢; grind)) x,
        ihb (fun p hp => h p (by simp [ClassExpr.props] at hp ⊢; grind)) x]
  | allValuesFrom p c ih =>
    have hp := h p (by simp [ClassExpr.props])
    have hc : ∀ y, c.ext (I.withProp P) y ↔ c.ext I y :=
      fun y => ih (fun q hq => h q (by simp [ClassExpr.props] at hq ⊢; grind)) y
    simp only [ClassExpr.ext, Interp.withProp]
    constructor
    · intro hh y hy
      have hy' : P p x y := by rw [hp]; exact hy
      exact (hc y).1 (hh y hy')
    · intro hh y hy
      have hy' : I.prop p x y := by rw [← hp]; exact hy
      exact (hc y).2 (hh y hy')
  | card p n =>
    have hp := h p (by simp [ClassExpr.props])
    simp only [ClassExpr.ext, Interp.withProp]
    rw [hp]

theorem chainRel_agree (ps : List IRI) (h : ∀ p ∈ ps, P p = I.prop p) (x y : α) :
    chainRel (I.withProp P) ps x y ↔ chainRel I ps x y := by
  induction ps generalizing x with
  | nil => simp [chainRel]
  | cons p ps ih =>
    simp only [chainRel, Interp.withProp]
    have hp := h p (by simp)
    have ih' : ∀ z, chainRel (I.withProp P) ps z y ↔ chainRel I ps z y :=
      fun z => ih (fun q hq => h q (by simp [hq])) z
    constructor
    · rintro ⟨z, hz, hr⟩
      exact ⟨z, by rw [← hp]; exact hz, (ih' z).1 hr⟩
    · rintro ⟨z, hz, hr⟩
      exact ⟨z, by rw [hp]; exact hz, (ih' z).2 hr⟩

theorem withProp_val : (I.withProp P).val = I.val := rfl
theorem withProp_named : (I.withProp P).named = I.named := rfl
theorem withProp_prop : (I.withProp P).prop = P := rfl
theorem withProp_prop' (p : IRI) : (I.withProp P).prop p = P p := rfl

theorem isA_agree (hr : P rdfType = I.prop rdfType) (c : IRI) (x : α) :
    (I.withProp P).isA c x ↔ I.isA c x := by
  simp only [Interp.isA, Interp.withProp]
  rw [hr]

/-- An axiom is satisfied by `I` iff by `I` with the extensions of the properties the axiom does not
    mention changed arbitrarily. -/
theorem sat_agree (ax : Axiom) (h : ∀ p ∈ ax.props, P p = I.prop p) :
    ax.Sat (I.withProp P) ↔ ax.Sat I := by
  cases ax with
  | declClass c =>
    have hr := h rdfType (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, withProp_val, isA_agree I P hr]
  | declProp p k =>
    have hr := h rdfType (by simp [Axiom.props])
    cases k <;> simp only [withProp_prop', Axiom.Sat, withProp_val, isA_agree I P hr]
  | subClassOf c e =>
    have hr := h rdfType (by simp [Axiom.props])
    have he := ext_agree I P e (fun q hq => h q (by simp [Axiom.props] at hq ⊢; grind))
    simp only [withProp_prop', Axiom.Sat, isA_agree I P hr, he]
  | equivClass c e =>
    have hr := h rdfType (by simp [Axiom.props])
    have he := ext_agree I P e (fun q hq => h q (by simp [Axiom.props] at hq ⊢; grind))
    simp only [withProp_prop', Axiom.Sat, isA_agree I P hr, he]
  | disjointClasses c d =>
    have hr := h rdfType (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, isA_agree I P hr]
  | hasKey c ps =>
    have hr := h rdfType (by simp [Axiom.props])
    have hps : ∀ p ∈ ps, P p = I.prop p := fun p hp => h p (by simp [Axiom.props, hp])
    simp only [withProp_prop', Axiom.Sat, withProp_named, isA_agree I P hr]
    constructor
    · intro hh x y hx hy hcx hcy hk
      refine hh x y hx hy hcx hcy (fun p hp => ?_)
      obtain ⟨v, h1, h2⟩ := hk p hp
      exact ⟨v, by show P p x v; rw [hps p hp]; exact h1, by show P p y v; rw [hps p hp]; exact h2⟩
    · intro hh x y hx hy hcx hcy hk
      refine hh x y hx hy hcx hcy (fun p hp => ?_)
      obtain ⟨v, h1, h2⟩ := hk p hp
      exact ⟨v, by have h1' : P p x v := h1; rw [hps p hp] at h1'; exact h1', by have h2' : P p y v := h2; rw [hps p hp] at h2'; exact h2'⟩
  | domain p e =>
    have hp := h p (by simp [Axiom.props])
    have he := ext_agree I P e (fun q hq => h q (by simp [Axiom.props] at hq ⊢; grind))
    simp only [withProp_prop', Axiom.Sat, hp, he]
  | range p e =>
    have hp := h p (by simp [Axiom.props])
    have he := ext_agree I P e (fun q hq => h q (by simp [Axiom.props] at hq ⊢; grind))
    simp only [withProp_prop', Axiom.Sat, hp, he]
  | subPropertyOf p q =>
    have hp := h p (by simp [Axiom.props])
    have hq := h q (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, hp, hq]
  | equivProp p q =>
    have hp := h p (by simp [Axiom.props])
    have hq := h q (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, hp, hq]
  | inverseOf p q =>
    have hp := h p (by simp [Axiom.props])
    have hq := h q (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, hp, hq]
  | transitive p =>
    have hp := h p (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, hp]
  | functional p =>
    have hp := h p (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, hp]
  | inverseFunctional p =>
    have hp := h p (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, hp]
  | chain ps q =>
    have hq := h q (by simp [Axiom.props])
    have hc := chainRel_agree I P ps (fun p hp => h p (by simp [Axiom.props, hp]))
    simp only [withProp_prop', Axiom.Sat, hq, hc]
  | classAssertion x c =>
    have hr := h rdfType (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, withProp_val, isA_agree I P hr]
  | propAssertion s p o =>
    have hp := h p (by simp [Axiom.props])
    simp only [withProp_prop', Axiom.Sat, withProp_val, hp]

end agree

/-! ## Conformance is closed under subgraphs; extra non-vocabulary triples preserve it -/

/-- A graph that is a subgraph of a conformant (consistent) graph is conformant. -/
theorem consistent_subgraph (o : Ontology) (g g' : Graph) (h : ∀ t ∈ g', t ∈ g) :
    Consistent o g → Consistent o g' := by
  rintro ⟨α, I, hm, hg⟩
  exact ⟨α, I, hm, fun t ht => hg t (h t ht)⟩

/-- DCAT section 4: "DCAT-compliant catalogs MAY include additional non-DCAT metadata fields and
    additional RDF data" (and ORG section 3: a conforming interchange "may include terms from other
    vocabularies").  Formal reading: adding triples whose predicate occurs in no axiom of the
    vocabulary keeps the graph consistent with the vocabulary. -/
theorem consistent_extend (o : Ontology) (g e : Graph)
    (hfresh : ∀ t ∈ e, ∀ ax ∈ o, t.p ∉ ax.props) :
    Consistent o g → Consistent o (g ++ e) := by
  rintro ⟨α, I, hm, hg⟩
  let P : IRI → α → α → Prop := fun p x y =>
    I.prop p x y ∨ ∃ t ∈ e, t.p = p ∧ I.val t.s = x ∧ I.val t.o = y
  refine ⟨α, I.withProp P, ?_, ?_⟩
  · intro ax hax
    refine (sat_agree I P ax ?_).2 (hm ax hax)
    intro p hp
    funext x y
    apply propext
    constructor
    · rintro (h1 | ⟨t, ht, hpt, _⟩)
      · exact h1
      · exact absurd (hpt ▸ hp) (hfresh t ht ax hax)
    · intro h1; exact Or.inl h1
  · intro t ht
    rcases List.mem_append.mp ht with h1 | h1
    · exact Or.inl (hg t h1)
    · exact Or.inr ⟨t, h1, rfl, rfl, rfl⟩

/-- Predicates of the triples of `e` do not occur in the ontology (decidable form of the
    hypothesis of `consistent_extend`). -/
def FreshFor (o : Ontology) (e : Graph) : Bool :=
  e.all fun t => o.all fun ax => !(ax.props.contains t.p)

theorem freshFor_sound (o : Ontology) (e : Graph) (h : FreshFor o e = true) :
    ∀ t ∈ e, ∀ ax ∈ o, t.p ∉ ax.props := by
  intro t ht ax hax hmem
  simp only [FreshFor, List.all_eq_true] at h
  have := h t ht ax hax
  simp [hmem] at this

/-! ## Profiles with the full list of constraint kinds -/

/-- A cardinality requirement of a profile (ORG 3: "a minimum set of required terms"; DCAT 4:
    "Cardinality constraints, including a minimum set of required metadata fields"): every explicit
    instance of `cls` has between `min` and `max` distinct values of `prop` (`max = none`: no upper
    bound). -/
structure CardReq where
  cls : IRI
  prop : IRI
  min : Nat
  max : Option Nat

/-- The requirement holds in the graph (explicit instances only, distinct values counted). -/
def CardReq.Holds (g : Graph) (r : CardReq) : Prop :=
  ∀ x ∈ g.subjs rdfType (.iri r.cls),
    r.min ≤ (dedup (g.objs x r.prop)).length
    ∧ (match r.max with
       | none => True
       | some m => (dedup (g.objs x r.prop)).length ≤ m)

/-- DCAT section 4 / ORG section 3: a profile with every constraint kind the documents list.  The
    requirements on access mechanisms ("RDF syntaxes, protocols" of the catalog's RDF description)
    are not about the data: `access` is a PARAMETER. -/
structure ProfileX extends Profile where
  cardReqs : List CardReq
  access : Graph → Prop

/-- Conformance to an extended profile. -/
def ProfileX.Conforms (P : ProfileX) (o : Ontology) (g : Graph) : Prop :=
  P.toProfile.Conforms o g ∧ (∀ r ∈ P.cardReqs, r.Holds g) ∧ P.access g

/-- "A data catalog that conforms to the profile also conforms to DCAT" (and likewise for ORG),
    for the extended profile. -/
theorem ProfileX.conforms_base (P : ProfileX) (o : Ontology) (g : Graph) :
    P.Conforms o g → Conformant o g := fun h => Profile.conforms_base P.toProfile o g h.1

/-! ## Membership in the graph helpers -/

theorem Graph.mem_objs (g : Graph) (s : Term) (p : IRI) (o : Term) :
    o ∈ g.objs s p ↔ (⟨s, p, o⟩ : Triple) ∈ g := by
  unfold Graph.objs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases t with
    | mk ts tp to =>
      simp only at h
      by_cases hc : (ts == s && tp == p) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := hc
        subst h1 h2 h
        exact ht
      · rw [if_neg hc] at h
        exact absurd h (by simp)
  · intro h
    exact ⟨⟨s, p, o⟩, h, by simp⟩

theorem Graph.mem_subjs (g : Graph) (p : IRI) (o s : Term) :
    s ∈ g.subjs p o ↔ (⟨s, p, o⟩ : Triple) ∈ g := by
  unfold Graph.subjs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases t with
    | mk ts tp to =>
      simp only at h
      by_cases hc : (to == o && tp == p) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := hc
        subst h1 h2 h
        exact ht
      · rw [if_neg hc] at h
        exact absurd h (by simp)
  · intro h
    exact ⟨⟨s, p, o⟩, h, by simp⟩

end Owl2Verify.SemWeb.Full.OrgDcat
