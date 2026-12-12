import Owl2Verify.SemWeb.Full.ProvN.Sem

/-!
  Owl2Verify.SemWeb.Full.ProvN.SemRules

  PROV-SEM §5 (the inferences and constraints of PROV-CONSTRAINTS restated as first-order
  formulas, each with a soundness sketch) and §6 (soundness and weak completeness), over the
  structures of `ProvN/Sem.lean`.

  Each inference / constraint is stated as a `Prop` about a structure, on denotations:
  identifier positions range over Objects (Semantics 16), time positions over all elements of
  the carrier (see Observations: with quantification over Objects only, the existential time
  variables of Inferences 5-10 and 13 could not be witnessed, since nothing makes times
  objects), attribute lists over lists of attribute/value pairs.  Soundness ("the inference or
  constraint holds in every PROV structure") is proved for the items whose sketch the document
  gives and which go through cheaply; the rest are listed in the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.ProvN.Sem

variable {Attr : Type}

/-- Shorthand: an atom over denotations. -/
abbrev A (W : Structure Attr) := Atom Attr (Option W.D)

/-- Attribute lists over denotations. -/
abbrev Attrs (W : Structure Attr) := List (Attr × Option W.D)

/-! ## Helper lemmas about PROV structures -/

section helpers
variable {W : Structure Attr} {R : Reserved Attr W.D}

theorem match_nil (o : W.D) : W.match_ o [] := by
  intro p hp; cases hp

theorem match_append {o : W.D} {a b : Attrs W} (ha : W.match_ o a) (hb : W.match_ o b) :
    W.match_ o (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem gen_event (hW : IsPROVStructure W R) {g : W.D} (h : W.Generations g) : W.Events g :=
  (hW.comps.events_partition g).mpr (Or.inr (Or.inr (Or.inl h)))

theorem use_event (hW : IsPROVStructure W R) {g : W.D} (h : W.Usages g) : W.Events g :=
  (hW.comps.events_partition g).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem inv_event (hW : IsPROVStructure W R) {g : W.D} (h : W.Invalidations g) : W.Events g :=
  (hW.comps.events_partition g).mpr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem start_event (hW : IsPROVStructure W R) {g : W.D} (h : W.Starts g) : W.Events g :=
  (hW.comps.events_partition g).mpr (Or.inl h)

theorem end_event (hW : IsPROVStructure W R) {g : W.D} (h : W.Ends g) : W.Events g :=
  (hW.comps.events_partition g).mpr (Or.inr (Or.inl h))

theorem event_influence (hW : IsPROVStructure W R) {g : W.D} (h : W.Events g) : W.Influences g :=
  (hW.comps.influences_union g).mpr (Or.inl h)

theorem event_object (hW : IsPROVStructure W R) {g : W.D} (h : W.Events g) : W.Objects g :=
  hW.comps.influences_objects g (event_influence hW h)

theorem end_not_inv (hW : IsPROVStructure W R) {g : W.D} (h : W.Ends g) (h' : W.Invalidations g) :
    False :=
  hW.comps.event_kinds_disjoint g (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))))))

theorem start_not_inv (hW : IsPROVStructure W R) {g : W.D} (h : W.Starts g)
    (h' : W.Invalidations g) : False :=
  hW.comps.event_kinds_disjoint g (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))

theorem gen_not_inv (hW : IsPROVStructure W R) {g : W.D} (h : W.Generations g)
    (h' : W.Invalidations g) : False := by
  apply hW.comps.event_kinds_disjoint g
  iterate 8 apply Or.inr
  exact Or.inl ⟨h, h'⟩

theorem use_not_inv (hW : IsPROVStructure W R) {g : W.D} (h : W.Usages g)
    (h' : W.Invalidations g) : False := by
  apply hW.comps.event_kinds_disjoint g
  iterate 9 apply Or.inr
  exact ⟨h, h'⟩

end helpers

/-! ## §5.1 Inferences -/

/-- Inference 5 (communication-generation-use-inference): ∀id,a2,a1,attrs.
wasInformedBy(id,a2,a1,attrs) ⇒ ∃e,gen,t1,use,t2. wasGeneratedBy(gen,e,a1,t1,[]) ∧
used(use,a2,e,t2,[]) -/
def Inference5 (W : Structure Attr) : Prop :=
  ∀ (id a2 a1 : Option W.D) (attrs : Attrs W), SatAtom W (.wasInformedBy id a2 a1 attrs) →
    ∃ e gen use t1 t2 : W.D, W.Objects e ∧ W.Objects gen ∧ W.Objects use ∧
      SatAtom W (.wasGeneratedBy (some gen) (some e) a1 (some t1) []) ∧
      SatAtom W (.used (some use) a2 (some e) (some t2) [])

/-- "This follows immediately from the semantics of wasInformedBy." -/
theorem inference5_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference5 W := by
  intro id a2 a1 attrs h
  obtain ⟨comm, act2, act1, _, h2, h1, _, hA1, hA2, ⟨gen, use, ent, hg, hu, _, hgen, huse⟩, _⟩ := h
  have hgc := hW.comps.generated_codomain gen hg
  rw [hgen] at hgc
  refine ⟨ent, gen, use, W.time gen, W.time use, hW.comps.entities_objects ent hgc.1,
    event_object hW (gen_event hW hg), event_object hW (use_event hW hu), ?_, ?_⟩
  · exact ⟨gen, ent, act1, W.time gen, rfl, rfl, h1, rfl, hg, hgc.1, hA1,
      hW.comps.time_times gen (gen_event hW hg), rfl, hgen, match_nil _⟩
  · exact ⟨use, act2, ent, W.time use, rfl, h2, rfl, rfl, hu, hA2, hgc.1,
      hW.comps.time_times use (use_event hW hu), rfl, huse, match_nil _⟩

/-- Inference 6 (generation-use-communication-inference): wasGeneratedBy(gen,e,a1,t1,attrs1) ∧
used(use,a2,e,t2,attrs2) ⇒ ∃id. wasInformedBy(id,a2,a1,[]) -/
def Inference6 (W : Structure Attr) : Prop :=
  ∀ (gen e a1 t1 use a2 t2 : Option W.D) (attrs1 attrs2 : Attrs W),
    SatAtom W (.wasGeneratedBy gen e a1 t1 attrs1) → SatAtom W (.used use a2 e t2 attrs2) →
    ∃ id : W.D, W.Objects id ∧ SatAtom W (.wasInformedBy (some id) a2 a1 [])

/-- "This follows from the semantics of wasInformedBy and Axiom 1." -/
theorem inference6_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference6 W := by
  intro gen e a1 t1 use a2 t2 attrs1 attrs2 hg hu
  obtain ⟨g, ent, act1, _, _, he, ha1, _, hG, _, hA1, _, _, hgen, _⟩ := hg
  obtain ⟨u, act2, ent', _, _, ha2, he', _, hU, hA2, _, _, _, huse, _⟩ := hu
  rw [he] at he'
  cases he'
  obtain ⟨c, hc, hcomm⟩ := hW.axioms.ax1 g u ent act1 act2 hG hU hgen huse
  exact ⟨c, hW.comps.influences_objects c (hW.comps.communications_influences c hc),
    c, act2, act1, rfl, ha2, ha1, hc, hA1, hA2, ⟨g, u, ent, hG, hU, hcomm, hgen, huse⟩,
    match_nil _⟩

/-- Inference 7 (entity-generation-invalidation-inference): entity(e,attrs) ⇒
∃gen,a1,t1,inv,a2,t2. wasGeneratedBy(gen,e,a1,t1,[]) ∧ wasInvalidatedBy(inv,e,a2,t2,[]) -/
def Inference7 (W : Structure Attr) : Prop :=
  ∀ (e : Option W.D) (attrs : Attrs W), SatAtom W (.entity e attrs) →
    ∃ gen a1 t1 inv a2 t2 : W.D, W.Objects gen ∧ W.Objects a1 ∧ W.Objects inv ∧ W.Objects a2 ∧
      SatAtom W (.wasGeneratedBy (some gen) e (some a1) (some t1) []) ∧
      SatAtom W (.wasInvalidatedBy (some inv) e (some a2) (some t2) [])

/-- "This follows from Axiom 2". -/
theorem inference7_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference7 W := by
  intro e attrs h
  obtain ⟨ent, he, hE, _⟩ := h
  obtain ⟨gen, inv, a, a', hG, hI, hgen, hinv⟩ := hW.axioms.ax2 ent hE
  have hgc := hW.comps.generated_codomain gen hG
  have hic := hW.comps.invalidated_codomain inv hI
  rw [hgen] at hgc
  rw [hinv] at hic
  refine ⟨gen, a, W.time gen, inv, a', W.time inv, event_object hW (gen_event hW hG),
    hW.comps.activities_objects a hgc.2, event_object hW (inv_event hW hI),
    hW.comps.activities_objects a' hic.2, ?_, ?_⟩
  · exact ⟨gen, ent, a, W.time gen, rfl, he, rfl, rfl, hG, hE, hgc.2,
      hW.comps.time_times gen (gen_event hW hG), rfl, hgen, match_nil _⟩
  · exact ⟨inv, ent, a', W.time inv, rfl, he, rfl, rfl, hI, hE, hic.2,
      hW.comps.time_times inv (inv_event hW hI), rfl, hinv, match_nil _⟩

/-- Inference 9 (wasStartedBy-inference): wasStartedBy(id,a,e1,a1,t,attrs) ⇒ ∃gen,t1.
wasGeneratedBy(gen,e1,a1,t1,[]) -/
def Inference9 (W : Structure Attr) : Prop :=
  ∀ (id a e1 a1 t : Option W.D) (attrs : Attrs W), SatAtom W (.wasStartedBy id a e1 a1 t attrs) →
    ∃ gen t1 : W.D, W.Objects gen ∧ SatAtom W (.wasGeneratedBy (some gen) e1 a1 (some t1) [])

/-- "This follows from Axiom 3." -/
theorem inference9_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference9 W := by
  intro id a e1 a1 t attrs h
  obtain ⟨evt, act2, ent, act1, _, _, _, he, ha1, _, hS, _, hE, hA1, _, hst, _⟩ := h
  obtain ⟨gen, hG, hgen⟩ := hW.axioms.ax3 evt act2 ent act1 hS hst
  exact ⟨gen, W.time gen, event_object hW (gen_event hW hG),
    gen, ent, act1, W.time gen, rfl, he, ha1, rfl, hG, hE, hA1,
    hW.comps.time_times gen (gen_event hW hG), rfl, hgen, match_nil _⟩

/-- Inference 10 (wasEndedBy-inference): wasEndedBy(id,a,e1,a1,t,attrs) ⇒ ∃gen,t1.
wasGeneratedBy(gen,e1,a1,t1,[]) -/
def Inference10 (W : Structure Attr) : Prop :=
  ∀ (id a e1 a1 t : Option W.D) (attrs : Attrs W), SatAtom W (.wasEndedBy id a e1 a1 t attrs) →
    ∃ gen t1 : W.D, W.Objects gen ∧ SatAtom W (.wasGeneratedBy (some gen) e1 a1 (some t1) [])

/-- "This follows from Axiom 4." -/
theorem inference10_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference10 W := by
  intro id a e1 a1 t attrs h
  obtain ⟨evt, act2, ent, act1, _, _, _, he, ha1, _, hS, _, hE, hA1, _, _, hst, _⟩ := h
  obtain ⟨gen, hG, hgen⟩ := hW.axioms.ax4 evt act2 ent act1 hS hst
  exact ⟨gen, W.time gen, event_object hW (gen_event hW hG),
    gen, ent, act1, W.time gen, rfl, he, ha1, rfl, hG, hE, hA1,
    hW.comps.time_times gen (gen_event hW hG), rfl, hgen, match_nil _⟩

/-- Inference 12 (revision-is-alternate-inference): wasDerivedFrom(id,e2,e1,a,g,u,
[prov:type=prov:Revision]) ⇒ alternateOf(e2,e1) -/
def Inference12 (W : Structure Attr) (R : Reserved Attr W.D) : Prop :=
  ∀ (id e2 e1 a g u : Option W.D),
    SatAtom W (.wasDerivedFrom id e2 e1 a g u [(R.provType, some R.provRevision)]) →
    SatAtom W (.alternateOf e2 e1)

/-- "This follows from the semantics of derivation steps (precise or imprecise) and
Axiom 5." -/
theorem inference12_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference12 W R := by
  intro id e2 e1 a g u h
  obtain ⟨d, ent2, ent1, _, h2, h1, hD, hE1, hE2, hm, hpath⟩ := h
  obtain ⟨v, hv, hval⟩ := hm _ (List.Mem.head _)
  cases hv
  have hends : pathEnds (W.derivationPath d) ent2 ent1 := by
    rcases hpath with ⟨act, gen, use, _, _, _, _, _, _, hp⟩ | ⟨_, _, _, hp⟩
    · rw [hp]; exact ⟨rfl, rfl⟩
    · exact hp
  exact ⟨ent2, ent1, h2, h1, hE2, hE1, (hW.axioms.ax5 d ent2 ent1 hD hval hends).symm⟩

/-- Inference 16 (alternate-reflexive): entity(e) ⇒ alternateOf(e,e) -/
def Inference16 (W : Structure Attr) : Prop :=
  ∀ (e : Option W.D) (attrs : Attrs W), SatAtom W (.entity e attrs) → SatAtom W (.alternateOf e e)

/-- "Clearly ent∈Entities and thingOf(ent)=thingOf(ent)". -/
theorem inference16_sound (W : Structure Attr) : Inference16 W := by
  intro e attrs h
  obtain ⟨ent, he, hE, _⟩ := h
  exact ⟨ent, ent, he, he, hE, hE, rfl⟩

/-- Inference 17 (alternate-transitive) -/
def Inference17 (W : Structure Attr) : Prop :=
  ∀ (e1 e2 e3 : Option W.D), SatAtom W (.alternateOf e1 e2) → SatAtom W (.alternateOf e2 e3) →
    SatAtom W (.alternateOf e1 e3)

theorem inference17_sound (W : Structure Attr) : Inference17 W := by
  intro e1 e2 e3 h12 h23
  obtain ⟨x1, x2, h1, h2, hx1, _, t12⟩ := h12
  obtain ⟨y2, y3, h2', h3, _, hy3, t23⟩ := h23
  rw [h2] at h2'
  cases h2'
  exact ⟨x1, y3, h1, h3, hx1, hy3, t12.trans t23⟩

/-- Inference 18 (alternate-symmetric) -/
def Inference18 (W : Structure Attr) : Prop :=
  ∀ (e1 e2 : Option W.D), SatAtom W (.alternateOf e1 e2) → SatAtom W (.alternateOf e2 e1)

theorem inference18_sound (W : Structure Attr) : Inference18 W := by
  intro e1 e2 h
  obtain ⟨x1, x2, h1, h2, hx1, hx2, t⟩ := h
  exact ⟨x2, x1, h2, h1, hx2, hx1, t.symm⟩

/-- Inference 19 (specialization-transitive) -/
def Inference19 (W : Structure Attr) : Prop :=
  ∀ (e1 e2 e3 : Option W.D), SatAtom W (.specializationOf e1 e2) →
    SatAtom W (.specializationOf e2 e3) → SatAtom W (.specializationOf e1 e3)

/-- "events(e1)⊆events(e2)⊆events(e3). Moreover, value(obj2,attr)⊇value(obj3,attr), and
similarly value(obj1,attr)⊇value(obj2,attr) ... Finally, at least one of the inclusions between
obj1 and obj2 is strict, so the same is the case for obj1 and obj3." -/
theorem inference19_sound (W : Structure Attr) : Inference19 W := by
  intro e1 e2 e3 h12 h23
  obtain ⟨x1, x2, h1, h2, hx1, _, t12, ev12, va12, strict12⟩ := h12
  obtain ⟨y2, y3, h2', h3, _, hy3, t23, ev23, va23, _⟩ := h23
  rw [h2] at h2'
  cases h2'
  refine ⟨x1, y3, h1, h3, hx1, hy3, t12.trans t23, fun evt h => ev23 evt (ev12 evt h),
    fun att v h => va12 att v (va23 att v h), ?_⟩
  rcases strict12 with ⟨evt, hin, hout⟩ | ⟨att, v, hin, hout⟩
  · exact Or.inl ⟨evt, ev23 evt hin, hout⟩
  · exact Or.inr ⟨att, v, hin, fun h => hout (va23 att v h)⟩

/-- Inference 20 (specialization-alternate-inference) -/
def Inference20 (W : Structure Attr) : Prop :=
  ∀ (e1 e2 : Option W.D), SatAtom W (.specializationOf e1 e2) → SatAtom W (.alternateOf e1 e2)

theorem inference20_sound (W : Structure Attr) : Inference20 W := by
  intro e1 e2 h
  obtain ⟨x1, x2, h1, h2, hx1, hx2, t, _⟩ := h
  exact ⟨x1, x2, h1, h2, hx1, hx2, t⟩

/-- Inference 21 (specialization-attributes-inference): entity(e1,attrs) ∧
specializationOf(e2,e1) ⇒ entity(e2,attrs) -/
def Inference21 (W : Structure Attr) : Prop :=
  ∀ (e1 e2 : Option W.D) (attrs : Attrs W), SatAtom W (.entity e1 attrs) →
    SatAtom W (.specializationOf e2 e1) → SatAtom W (.entity e2 attrs)

theorem inference21_sound (W : Structure Attr) : Inference21 W := by
  intro e1 e2 attrs h hs
  obtain ⟨ent1, h1, _, hm⟩ := h
  obtain ⟨x2, x1, h2, h1', hx2, _, _, _, va, _⟩ := hs
  rw [h1] at h1'
  cases h1'
  exact ⟨x2, h2, hx2, fun p hp => by
    obtain ⟨v, hv, hval⟩ := hm p hp
    exact ⟨v, hv, va p.1 v hval⟩⟩

/-- Inference 8 (activity-start-end-inference): activity(a,t1,t2,attrs) ⇒ ∃start,e1,a1,end,a2,e2.
wasStartedBy(start,a,e1,a1,t1,[]) ∧ wasEndedBy(end,a,e2,a2,t2,[]) -/
def Inference8 (W : Structure Attr) : Prop :=
  ∀ (a t1 t2 : Option W.D) (attrs : Attrs W), SatAtom W (.activity a t1 t2 attrs) →
    ∃ start e1 a1 en a2 e2 : W.D,
      SatAtom W (.wasStartedBy (some start) a (some e1) (some a1) t1 []) ∧
      SatAtom W (.wasEndedBy (some en) a (some e2) (some a2) t2 [])

/-- "This follows from the semantics of activity formulas, specifically the requirement that
there exist start and end events". -/
theorem inference8_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference8 W := by
  intro a t1 t2 attrs h
  obtain ⟨act, v1, v2, ha, h1, h2, hA, _, hst, het, ⟨s, hS, hs⟩, hall, ⟨en, hE, hen⟩, hallE, _⟩ := h
  have cs := hW.comps.started_codomain s hS
  have ce := hW.comps.ended_codomain en hE
  refine ⟨s, (W.started s).2.1, (W.started s).2.2, en, (W.ended en).2.2, (W.ended en).2.1, ?_, ?_⟩
  · refine ⟨s, act, (W.started s).2.1, (W.started s).2.2, v1, rfl, ha, rfl, rfl, h1, hS, hA,
      cs.2.1, cs.2.2, ?_, ?_, match_nil _⟩
    · rw [← hst, hall s hS hs]
    · rw [← hs]
  · refine ⟨en, act, (W.ended en).2.1, (W.ended en).2.2, v2, rfl, ha, rfl, rfl, h2, hE, hA,
      ce.2.1, ce.2.2, het.symm, hallE en hE hen, ?_, match_nil _⟩
    rw [← hen]

/-- Inference 11 (derivation-generation-use-inference): notNull(a) ∧ notNull(gen2) ∧
notNull(use1) ∧ wasDerivedFrom(id,e2,e1,a,gen2,use1,attrs) ⇒ ∃t1,t2. used(use1,a,e1,t1,[]) ∧
wasGeneratedBy(gen2,e2,a,t2,[]) -/
def Inference11 (W : Structure Attr) : Prop :=
  ∀ (id e2 e1 a g u : Option W.D) (attrs : Attrs W), a ≠ none → g ≠ none → u ≠ none →
    SatAtom W (.wasDerivedFrom id e2 e1 a g u attrs) →
    ∃ t1 t2 : W.D, SatAtom W (.used u a e1 (some t1) []) ∧
      SatAtom W (.wasGeneratedBy g e2 a (some t2) [])

/-- "This follows from the semantics of precise derivation steps." -/
theorem inference11_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference11 W := by
  intro id e2 e1 a g u attrs ha _ _ h
  obtain ⟨d, ent2, ent1, _, h2, h1, hD, hE1, hE2, _, hpath⟩ := h
  rcases hpath with ⟨act, gen, use, hact, hg, hu, hA, hG, hU, hp⟩ | ⟨ha', _⟩
  · have hok := hW.comps.derivationPath_ok d hD
    rw [hp] at hok
    obtain ⟨_, _, _, _, hgen, huse, _⟩ := hok
    refine ⟨W.time use, W.time gen, ?_, ?_⟩
    · exact ⟨use, act, ent1, W.time use, hu, hact, h1, rfl, hU, hA, hE1,
        hW.comps.time_times use (use_event hW hU), rfl, huse, match_nil _⟩
    · exact ⟨gen, ent2, act, W.time gen, hg, h2, hact, rfl, hG, hE2, hA,
        hW.comps.time_times gen (gen_event hW hG), rfl, hgen, match_nil _⟩
  · exact absurd ha' ha

/-- Inference 13 (attribution-inference): wasAttributedTo(att,e,ag,attrs) ⇒ ∃a,t,gen,assoc,pl.
wasGeneratedBy(gen,e,a,t,[]) ∧ wasAssociatedWith(assoc,a,ag,pl,[]).  The plan `pl` may be the
null symbol. -/
def Inference13 (W : Structure Attr) : Prop :=
  ∀ (att e ag : Option W.D) (attrs : Attrs W), SatAtom W (.wasAttributedTo att e ag attrs) →
    ∃ (a t gen assoc : W.D) (pl : Option W.D),
      SatAtom W (.wasGeneratedBy (some gen) e (some a) (some t) []) ∧
      SatAtom W (.wasAssociatedWith (some assoc) (some a) ag pl [])

/-- "This follows from the semantics of generation, association, and attribution, by
Axiom 6." -/
theorem inference13_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference13 W := by
  intro att e ag attrs h
  obtain ⟨t, ent, agent, _, he, hag, hAt, hE, hAg, hat, _⟩ := h
  obtain ⟨gen, assoc, a, pl, hG, hAs, hgen, has⟩ := hW.axioms.ax6 t ent agent hAt hat
  have cg := hW.comps.generated_codomain gen hG
  have ca := hW.comps.associatedWith_codomain assoc hAs
  rw [hgen] at cg
  rw [has] at ca
  refine ⟨a, W.time gen, gen, assoc, pl, ?_, ?_⟩
  · exact ⟨gen, ent, a, W.time gen, rfl, he, rfl, rfl, hG, hE, cg.2,
      hW.comps.time_times gen (gen_event hW hG), rfl, hgen, match_nil _⟩
  · exact ⟨assoc, a, agent, rfl, rfl, hag, hAs, cg.2, hAg, ca.2.2, has, match_nil _⟩

/-- Inference 14 (delegation-inference): actedOnBehalfOf(id,ag1,ag2,a,attrs) ⇒ ∃id1,pl1,id2,pl2.
wasAssociatedWith(id1,a,ag1,pl1,[]) ∧ wasAssociatedWith(id2,a,ag2,pl2,[]) -/
def Inference14 (W : Structure Attr) : Prop :=
  ∀ (id ag1 ag2 a : Option W.D) (attrs : Attrs W), SatAtom W (.actedOnBehalfOf id ag1 ag2 a attrs) →
    ∃ (id1 id2 : W.D) (pl1 pl2 : Option W.D),
      SatAtom W (.wasAssociatedWith (some id1) a ag1 pl1 []) ∧
      SatAtom W (.wasAssociatedWith (some id2) a ag2 pl2 [])

/-- "This follows from the semantics of association and delegation, by Axiom 7." -/
theorem inference14_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference14 W := by
  intro id ag1 ag2 a attrs h
  obtain ⟨dl, agent1, agent2, act, _, h1, h2, ha, hDl, hA, hAg2, hAg1, hact, _⟩ := h
  obtain ⟨as1, as2, pl1, pl2, hAs1, hAs2, has1, has2⟩ := hW.axioms.ax7 dl agent1 agent2 act hDl hact
  have c1 := hW.comps.associatedWith_codomain as2 hAs2
  have c2 := hW.comps.associatedWith_codomain as1 hAs1
  rw [has2] at c1
  rw [has1] at c2
  exact ⟨as2, as1, pl2, pl1,
    ⟨as2, act, agent1, rfl, ha, h1, hAs2, hA, hAg1, c1.2.2, has2, match_nil _⟩,
    ⟨as1, act, agent2, rfl, ha, h2, hAs1, hA, hAg2, c2.2.2, has1, match_nil _⟩⟩

/-! ### Inference 15 (influence-inference) -/

/-- Inference 15, first clause: wasGeneratedBy(id,e,a,t,attrs) ⇒ wasInfluencedBy(id,e,a,attrs) -/
def Inference15gen (W : Structure Attr) : Prop :=
  ∀ (id e a t : Option W.D) (attrs : Attrs W), SatAtom W (.wasGeneratedBy id e a t attrs) →
    SatAtom W (.wasInfluencedBy id e a attrs)

/-- "This follows via Axioms 8 through 17" (Axiom 8). -/
theorem inference15gen_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15gen W := by
  intro id e a t attrs h
  obtain ⟨evt, ent, act, _, hi, he, ha, _, hG, hE, hA, _, _, hgen, hm⟩ := h
  exact ⟨evt, ent, act, hi, he, ha, event_influence hW (gen_event hW hG),
    hW.comps.activities_objects act hA, hW.comps.entities_objects ent hE,
    (hW.axioms.ax8 evt hG).trans hgen, hm⟩

/-- Inference 15, second clause: used(id,a,e,t,attrs) ⇒ wasInfluencedBy(id,a,e,attrs) -/
def Inference15use (W : Structure Attr) : Prop :=
  ∀ (id a e t : Option W.D) (attrs : Attrs W), SatAtom W (.used id a e t attrs) →
    SatAtom W (.wasInfluencedBy id a e attrs)

/-- Axiom 9. -/
theorem inference15use_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15use W := by
  intro id a e t attrs h
  obtain ⟨evt, act, ent, _, hi, ha, he, _, hU, hA, hE, _, _, huse, hm⟩ := h
  exact ⟨evt, act, ent, hi, ha, he, event_influence hW (use_event hW hU),
    hW.comps.entities_objects ent hE, hW.comps.activities_objects act hA,
    (hW.axioms.ax9 evt hU).trans huse, hm⟩

/-- Inference 15, third clause: wasInformedBy(id,a2,a1,attrs) ⇒ wasInfluencedBy(id,a2,a1,attrs) -/
def Inference15comm (W : Structure Attr) : Prop :=
  ∀ (id a2 a1 : Option W.D) (attrs : Attrs W), SatAtom W (.wasInformedBy id a2 a1 attrs) →
    SatAtom W (.wasInfluencedBy id a2 a1 attrs)

/-- Axiom 10. -/
theorem inference15comm_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15comm W := by
  intro id a2 a1 attrs h
  obtain ⟨comm, act2, act1, hi, h2, h1, hC, hA1, hA2, ⟨_, _, _, _, _, hcomm, _, _⟩, hm⟩ := h
  exact ⟨comm, act2, act1, hi, h2, h1, hW.comps.communications_influences comm hC,
    hW.comps.activities_objects act1 hA1, hW.comps.activities_objects act2 hA2,
    (hW.axioms.ax10 comm hC).trans hcomm, hm⟩

/-- Inference 15, fourth clause: wasStartedBy(id,a2,e,a1,t,attrs) ⇒ wasInfluencedBy(id,a2,e,attrs) -/
def Inference15start (W : Structure Attr) : Prop :=
  ∀ (id a2 e a1 t : Option W.D) (attrs : Attrs W), SatAtom W (.wasStartedBy id a2 e a1 t attrs) →
    SatAtom W (.wasInfluencedBy id a2 e attrs)

/-- Axiom 11. -/
theorem inference15start_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15start W := by
  intro id a2 e a1 t attrs h
  obtain ⟨evt, act2, ent, act1, _, hi, h2, he, _, _, hS, hA2, hE, _, _, hst, hm⟩ := h
  refine ⟨evt, act2, ent, hi, h2, he, event_influence hW (start_event hW hS),
    hW.comps.entities_objects ent hE, hW.comps.activities_objects act2 hA2, ?_, hm⟩
  simp [hW.axioms.ax11 evt hS, hst]

/-- Inference 15, fifth clause: wasEndedBy(id,a2,e,a1,t,attrs) ⇒ wasInfluencedBy(id,a2,e,attrs) -/
def Inference15end (W : Structure Attr) : Prop :=
  ∀ (id a2 e a1 t : Option W.D) (attrs : Attrs W), SatAtom W (.wasEndedBy id a2 e a1 t attrs) →
    SatAtom W (.wasInfluencedBy id a2 e attrs)

/-- Axiom 12. -/
theorem inference15end_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15end W := by
  intro id a2 e a1 t attrs h
  obtain ⟨evt, act2, ent, act1, _, hi, h2, he, _, _, hS, hA2, hE, _, _, _, hst, hm⟩ := h
  refine ⟨evt, act2, ent, hi, h2, he, event_influence hW (end_event hW hS),
    hW.comps.entities_objects ent hE, hW.comps.activities_objects act2 hA2, ?_, hm⟩
  simp [hW.axioms.ax12 evt hS, hst]

/-- Inference 15, sixth clause: wasInvalidatedBy(id,e,a,t,attrs) ⇒ wasInfluencedBy(id,e,a,attrs) -/
def Inference15inv (W : Structure Attr) : Prop :=
  ∀ (id e a t : Option W.D) (attrs : Attrs W), SatAtom W (.wasInvalidatedBy id e a t attrs) →
    SatAtom W (.wasInfluencedBy id e a attrs)

/-- Axiom 13. -/
theorem inference15inv_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15inv W := by
  intro id e a t attrs h
  obtain ⟨evt, ent, act, _, hi, he, ha, _, hI, hE, hA, _, _, hinv, hm⟩ := h
  exact ⟨evt, ent, act, hi, he, ha, event_influence hW (inv_event hW hI),
    hW.comps.activities_objects act hA, hW.comps.entities_objects ent hE,
    (hW.axioms.ax13 evt hI).trans hinv, hm⟩

/-- Inference 15, seventh clause: wasDerivedFrom(id,e2,e1,a,g,u,attrs) ⇒
wasInfluencedBy(id,e2,e1,attrs) -/
def Inference15der (W : Structure Attr) : Prop :=
  ∀ (id e2 e1 a g u : Option W.D) (attrs : Attrs W),
    SatAtom W (.wasDerivedFrom id e2 e1 a g u attrs) → SatAtom W (.wasInfluencedBy id e2 e1 attrs)

/-- Axiom 14. -/
theorem inference15der_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15der W := by
  intro id e2 e1 a g u attrs h
  obtain ⟨d, ent2, ent1, hi, h2, h1, hD, hE1, hE2, hm, hpath⟩ := h
  have hends : pathEnds (W.derivationPath d) ent2 ent1 := by
    rcases hpath with ⟨act, gen, use, _, _, _, _, _, _, hp⟩ | ⟨_, _, _, hp⟩
    · rw [hp]; exact ⟨rfl, rfl⟩
    · exact hp
  exact ⟨d, ent2, ent1, hi, h2, h1, hW.comps.derivations_influences d hD,
    hW.comps.entities_objects ent1 hE1, hW.comps.entities_objects ent2 hE2,
    hW.axioms.ax14 d ent2 ent1 hD hends, hm⟩

/-- Inference 15, eighth clause: wasAttributedTo(id,e,ag,attrs) ⇒ wasInfluencedBy(id,e,ag,attrs) -/
def Inference15att (W : Structure Attr) : Prop :=
  ∀ (id e ag : Option W.D) (attrs : Attrs W), SatAtom W (.wasAttributedTo id e ag attrs) →
    SatAtom W (.wasInfluencedBy id e ag attrs)

/-- Axiom 15. -/
theorem inference15att_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15att W := by
  intro id e ag attrs h
  obtain ⟨att, ent, agent, hi, he, hag, hAt, hE, hAg, hat, hm⟩ := h
  exact ⟨att, ent, agent, hi, he, hag, hW.comps.attributions_influences att hAt,
    hW.comps.agents_objects agent hAg, hW.comps.entities_objects ent hE,
    (hW.axioms.ax15 att hAt).trans hat, hm⟩

/-- Inference 15, ninth clause: wasAssociatedWith(id,a,ag,pl,attrs) ⇒
wasInfluencedBy(id,a,ag,attrs) -/
def Inference15assoc (W : Structure Attr) : Prop :=
  ∀ (id a ag pl : Option W.D) (attrs : Attrs W), SatAtom W (.wasAssociatedWith id a ag pl attrs) →
    SatAtom W (.wasInfluencedBy id a ag attrs)

/-- Axiom 16, in the role reading (activity, agent). -/
theorem inference15assoc_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15assoc W := by
  intro id a ag pl attrs h
  obtain ⟨assoc, act, agent, hi, ha, hag, hAs, hA, hAg, _, has, hm⟩ := h
  refine ⟨assoc, act, agent, hi, ha, hag, hW.comps.associations_influences assoc hAs,
    hW.comps.agents_objects agent hAg, hW.comps.activities_objects act hA, ?_, hm⟩
  simp [hW.axioms.ax16 assoc hAs, has]

/-- Inference 15, tenth clause: actedOnBehalfOf(id,ag2,ag1,a,attrs) ⇒
wasInfluencedBy(id,ag2,ag1,attrs) -/
def Inference15deleg (W : Structure Attr) : Prop :=
  ∀ (id ag2 ag1 a : Option W.D) (attrs : Attrs W), SatAtom W (.actedOnBehalfOf id ag2 ag1 a attrs) →
    SatAtom W (.wasInfluencedBy id ag2 ag1 attrs)

/-- Axiom 17. -/
theorem inference15deleg_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Inference15deleg W := by
  intro id ag2 ag1 a attrs h
  obtain ⟨dl, agent2, agent1, act, hi, h2, h1, _, hDl, _, hAg1, hAg2, hact, hm⟩ := h
  refine ⟨dl, agent2, agent1, hi, h2, h1, hW.comps.delegations_influences dl hDl,
    hW.comps.agents_objects agent1 hAg1, hW.comps.agents_objects agent2 hAg2, ?_, hm⟩
  simp [hW.axioms.ax17 dl hDl, hact]

/-! ## §5.2.1 Uniqueness constraints -/

/-- Constraint 22 (key-object), entity part: entity(id,attrs1) ∧ entity(id,attrs2) ⇒
entity(id,attrs1∪attrs2) -/
def Constraint22entity (W : Structure Attr) : Prop :=
  ∀ (id : Option W.D) (a1 a2 : Attrs W), SatAtom W (.entity id a1) → SatAtom W (.entity id a2) →
    SatAtom W (.entity id (a1 ++ a2))

/-- "These properties follow immediately from the definitions of the semantics of the
respective assertions, because functions are used for the underlying data." -/
theorem constraint22entity_sound (W : Structure Attr) : Constraint22entity W := by
  intro id a1 a2 h1 h2
  obtain ⟨e, he, hE, hm1⟩ := h1
  obtain ⟨e', he', _, hm2⟩ := h2
  rw [he] at he'
  cases he'
  exact ⟨e, he, hE, match_append hm1 hm2⟩

/-- Constraint 22, agent part. -/
def Constraint22agent (W : Structure Attr) : Prop :=
  ∀ (id : Option W.D) (a1 a2 : Attrs W), SatAtom W (.agent id a1) → SatAtom W (.agent id a2) →
    SatAtom W (.agent id (a1 ++ a2))

theorem constraint22agent_sound (W : Structure Attr) : Constraint22agent W := by
  intro id a1 a2 h1 h2
  obtain ⟨e, he, hE, hm1⟩ := h1
  obtain ⟨e', he', _, hm2⟩ := h2
  rw [he] at he'
  cases he'
  exact ⟨e, he, hE, match_append hm1 hm2⟩

/-- Constraint 22, activity part: activity(id,t1,t2,attrs1) ∧ activity(id,t1′,t2′,attrs2) ⇒
activity(id,t1,t2,attrs1∪attrs2) ∧ t1=t1′ ∧ t2=t2′ -/
def Constraint22activity (W : Structure Attr) : Prop :=
  ∀ (id t1 t2 t1' t2' : Option W.D) (a1 a2 : Attrs W),
    SatAtom W (.activity id t1 t2 a1) → SatAtom W (.activity id t1' t2' a2) →
    SatAtom W (.activity id t1 t2 (a1 ++ a2)) ∧ t1 = t1' ∧ t2 = t2'

theorem constraint22activity_sound (W : Structure Attr) : Constraint22activity W := by
  intro id t1 t2 t1' t2' a1 a2 h1 h2
  obtain ⟨act, s1, e1, hid, hs1, he1, hA, hT, hst, het, hex1, hall1, hex2, hall2, hm1⟩ := h1
  obtain ⟨act', s1', e1', hid', hs1', he1', _, _, hst', het', _, _, _, _, hm2⟩ := h2
  rw [hid] at hid'
  cases hid'
  refine ⟨⟨act, s1, e1, hid, hs1, he1, hA, hT, hst, het, hex1, hall1, hex2, hall2,
    match_append hm1 hm2⟩, ?_, ?_⟩
  · rw [hs1, hs1', ← hst, ← hst']
  · rw [he1, he1', ← het, ← het']

/-- Constraint 23 (key-properties), generation part: wasGeneratedBy(id,e,a,t,attrs1) ∧
wasGeneratedBy(id,e′,a′,t′,attrs2) ⇒ wasGeneratedBy(id,e,a,t,attrs1∪attrs2) ∧ e=e′ ∧ a=a′ ∧ t=t′ -/
def Constraint23gen (W : Structure Attr) : Prop :=
  ∀ (id e a t e' a' t' : Option W.D) (a1 a2 : Attrs W),
    SatAtom W (.wasGeneratedBy id e a t a1) → SatAtom W (.wasGeneratedBy id e' a' t' a2) →
    SatAtom W (.wasGeneratedBy id e a t (a1 ++ a2)) ∧ e = e' ∧ a = a' ∧ t = t'

theorem constraint23gen_sound (W : Structure Attr) : Constraint23gen W := by
  intro id e a t e' a' t' a1 a2 h1 h2
  obtain ⟨evt, ent, act, tv, hid, he, ha, ht, hG, hE, hA, hT, htime, hgen, hm1⟩ := h1
  obtain ⟨evt', ent', act', tv', hid', he', ha', ht', _, _, _, _, htime', hgen', hm2⟩ := h2
  rw [hid] at hid'
  cases hid'
  rw [hgen] at hgen'
  cases hgen'
  refine ⟨⟨evt, ent, act, tv, hid, he, ha, ht, hG, hE, hA, hT, htime, hgen,
    match_append hm1 hm2⟩, he.trans he'.symm, ha.trans ha'.symm, ?_⟩
  rw [ht, ht', ← htime, ← htime']

/-- Constraint 24 (unique-generation): wasGeneratedBy(gen1,e,a,t1,attrs1) ∧
wasGeneratedBy(gen2,e,a,t2,attrs2) ⇒ gen1=gen2 -/
def Constraint24 (W : Structure Attr) : Prop :=
  ∀ (g1 g2 e a t1 t2 : Option W.D) (a1 a2 : Attrs W),
    SatAtom W (.wasGeneratedBy g1 e a t1 a1) → SatAtom W (.wasGeneratedBy g2 e a t2 a2) → g1 = g2

/-- "This follows from Axiom 18." -/
theorem constraint24_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint24 W := by
  intro g1 g2 e a t1 t2 a1 a2 h1 h2
  obtain ⟨evt, ent, act, _, hid, he, ha, _, hG, _, _, _, _, hgen, _⟩ := h1
  obtain ⟨evt', ent', act', _, hid', he', ha', _, hG', _, _, _, _, hgen', _⟩ := h2
  rw [he] at he'; cases he'
  rw [ha] at ha'; cases ha'
  rw [hid, hid', hW.axioms.ax18 evt evt' hG hG' (hgen.trans hgen'.symm)]

/-- Constraint 25 (unique-invalidation) -/
def Constraint25 (W : Structure Attr) : Prop :=
  ∀ (i1 i2 e a t1 t2 : Option W.D) (a1 a2 : Attrs W),
    SatAtom W (.wasInvalidatedBy i1 e a t1 a1) → SatAtom W (.wasInvalidatedBy i2 e a t2 a2) →
    i1 = i2

/-- "This follows from Axiom 19." -/
theorem constraint25_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint25 W := by
  intro i1 i2 e a t1 t2 a1 a2 h1 h2
  obtain ⟨evt, ent, act, _, hid, he, ha, _, hI, _, _, _, _, hinv, _⟩ := h1
  obtain ⟨evt', ent', act', _, hid', he', ha', _, hI', _, _, _, _, hinv', _⟩ := h2
  rw [he] at he'; cases he'
  rw [ha] at ha'; cases ha'
  rw [hid, hid', hW.axioms.ax19 evt evt' hI hI' (hinv.trans hinv'.symm)]

/-- Constraint 26 (unique-wasStartedBy): wasStartedBy(start1,a,e1,a0,t1,attrs1) ∧
wasStartedBy(start2,a,e2,a0,t2,attrs2) ⇒ start1=start2 -/
def Constraint26 (W : Structure Attr) : Prop :=
  ∀ (s1 s2 a e1 e2 a0 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy s1 a e1 a0 t1 x1) → SatAtom W (.wasStartedBy s2 a e2 a0 t2 x2) →
    s1 = s2

/-- "This follows from Axiom 20." -/
theorem constraint26_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint26 W := by
  intro s1 s2 a e1 e2 a0 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, act2, ent, act1, _, hid, ha2, _, ha1, _, hS, _, _, _, _, hst, _⟩ := h1
  obtain ⟨evt', act2', ent', act1', _, hid', ha2', _, ha1', _, hS', _, _, _, _, hst', _⟩ := h2
  rw [ha2] at ha2'; cases ha2'
  rw [ha1] at ha1'; cases ha1'
  rw [hid, hid', hW.axioms.ax20 evt evt' hS hS' (by simp [hst, hst']) (by simp [hst, hst'])]

/-- Constraint 27 (unique-wasEndedBy) -/
def Constraint27 (W : Structure Attr) : Prop :=
  ∀ (s1 s2 a e1 e2 a0 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasEndedBy s1 a e1 a0 t1 x1) → SatAtom W (.wasEndedBy s2 a e2 a0 t2 x2) → s1 = s2

/-- "This follows from Axiom 21." -/
theorem constraint27_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint27 W := by
  intro s1 s2 a e1 e2 a0 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, act2, ent, act1, _, hid, ha2, _, ha1, _, hS, _, _, _, _, _, hst, _⟩ := h1
  obtain ⟨evt', act2', ent', act1', _, hid', ha2', _, ha1', _, hS', _, _, _, _, _, hst', _⟩ := h2
  rw [ha2] at ha2'; cases ha2'
  rw [ha1] at ha1'; cases ha1'
  rw [hid, hid', hW.axioms.ax21 evt evt' hS hS' (by simp [hst, hst']) (by simp [hst, hst'])]

/-- Constraint 28 (unique-startTime): activity(a2,t1,t2,attrs) ∧
wasStartedBy(start,a2,e,a1,t,attrs1) ⇒ t1=t -/
def Constraint28 (W : Structure Attr) : Prop :=
  ∀ (s a1 a2 t t1 t2 e : Option W.D) (x x1 : Attrs W),
    SatAtom W (.activity a2 t1 t2 x) → SatAtom W (.wasStartedBy s a2 e a1 t x1) → t1 = t

/-- "since the start times must both match that of the activity" (via Semantics 18). -/
theorem constraint28_sound (W : Structure Attr) : Constraint28 W := by
  intro s a1 a2 t t1 t2 e x x1 h1 h2
  obtain ⟨act, v1, v2, hid, h1', _, _, _, hst, _, _, hall, _, _, _⟩ := h1
  obtain ⟨evt, act2, ent, act1, tv, hid2, ha2, _, _, ht, hS, _, _, _, htv, hstd, _⟩ := h2
  rw [hid] at ha2; cases ha2
  have := hall evt hS (by simp [hstd])
  rw [h1', ht, htv, ← this, hst]

/-- Constraint 29 (unique-endTime) -/
def Constraint29 (W : Structure Attr) : Prop :=
  ∀ (s a1 a2 t t1 t2 e : Option W.D) (x x1 : Attrs W),
    SatAtom W (.activity a2 t1 t2 x) → SatAtom W (.wasEndedBy s a2 e a1 t x1) → t2 = t

theorem constraint29_sound (W : Structure Attr) : Constraint29 W := by
  intro s a1 a2 t t1 t2 e x x1 h1 h2
  obtain ⟨act, v1, v2, hid, _, h2', _, _, _, het, _, _, _, _, _⟩ := h1
  obtain ⟨evt, act2, ent, act1, tv, hid2, ha2, _, _, ht, _, _, _, _, htv, _, _, _⟩ := h2
  rw [hid] at ha2; cases ha2
  rw [h2', ht, htv, het]

/-! ## §5.2.2 Ordering constraints -/

/-- Constraint 30 (start-precedes-end): wasStartedBy(start,a,e1,a1,t1,attrs1) ∧
wasEndedBy(end,a,e2,a2,t2,attrs2) ⇒ start precedes end -/
def Constraint30 (W : Structure Attr) : Prop :=
  ∀ (s en a e1 e2 a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy s a e1 a1 t1 x1) → SatAtom W (.wasEndedBy en a e2 a2 t2 x2) →
    SatAtom W (.precedes s en)

/-- "This follows from Axiom 22." -/
theorem constraint30_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint30 W := by
  intro s en a e1 e2 a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, act, _, _, _, hid, ha, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
  obtain ⟨evt', act', _, _, _, hid', ha', _, _, _, hE, _, _, _, _, _, hend, _⟩ := h2
  rw [ha] at ha'; cases ha'
  have hin : W.events act evt' := by
    have := (hW.comps.ended_events evt' hE).1
    rw [hend] at this; exact this
  have hp := hW.axioms.ax22 evt evt' hS (by rw [hst]; exact hin) (end_not_inv hW hE)
  exact ⟨evt, evt', hid, hid', start_event hW hS, end_event hW hE, hp⟩

/-- Constraint 36 (generation-precedes-invalidation): wasGeneratedBy(gen,e,a1,t1,attrs1) ∧
wasInvalidatedBy(inv,e,a2,t2,attrs2) ⇒ gen precedes inv -/
def Constraint36 (W : Structure Attr) : Prop :=
  ∀ (g i e a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasGeneratedBy g e a1 t1 x1) → SatAtom W (.wasInvalidatedBy i e a2 t2 x2) →
    SatAtom W (.precedes g i)

/-- "This follows from Axiom 24." -/
theorem constraint36_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint36 W := by
  intro g i e a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, ent, _, _, hid, he, _, _, hG, _, _, _, _, hgen, _⟩ := h1
  obtain ⟨evt', ent', _, _, hid', he', _, _, hI, _, _, _, _, hinv, _⟩ := h2
  rw [he] at he'; cases he'
  have hin : W.events ent evt' := by
    have := (hW.comps.invalidated_events evt' hI).1
    rw [hinv] at this; exact this
  exact ⟨evt, evt', hid, hid', gen_event hW hG, inv_event hW hI,
    hW.axioms.ax24 evt evt' hG (by rw [hgen]; exact hin)⟩

/-- Constraint 40 (invalidation-invalidation-ordering) -/
def Constraint40 (W : Structure Attr) : Prop :=
  ∀ (i1 i2 e a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasInvalidatedBy i1 e a1 t1 x1) → SatAtom W (.wasInvalidatedBy i2 e a2 t2 x2) →
    SatAtom W (.precedes i1 i2)

/-- "This follows from Axiom 25." -/
theorem constraint40_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint40 W := by
  intro i1 i2 e a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, ent, _, _, hid, he, _, _, hI, _, _, _, _, hinv, _⟩ := h1
  obtain ⟨evt', ent', _, _, hid', he', _, _, hI', _, _, _, _, hinv', _⟩ := h2
  rw [he] at he'; cases he'
  have hin : W.events ent evt := by
    have := (hW.comps.invalidated_events evt hI).1
    rw [hinv] at this; exact this
  exact ⟨evt, evt', hid, hid', inv_event hW hI, inv_event hW hI',
    hW.axioms.ax25 evt' evt hI' (by rw [hinv']; exact hin)⟩

/-- Constraint 37 (generation-precedes-usage): wasGeneratedBy(gen,e,a1,t1,attrs1) ∧
used(use,a2,e,t2,attrs2) ⇒ gen precedes use -/
def Constraint37 (W : Structure Attr) : Prop :=
  ∀ (g u e a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasGeneratedBy g e a1 t1 x1) → SatAtom W (.used u a2 e t2 x2) →
    SatAtom W (.precedes g u)

/-- "This follows from Axiom 24." -/
theorem constraint37_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint37 W := by
  intro g u e a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, ent, _, _, hid, he, _, _, hG, _, _, _, _, hgen, _⟩ := h1
  obtain ⟨evt', _, ent', _, hid', _, he', _, hU, _, _, _, _, huse, _⟩ := h2
  rw [he] at he'; cases he'
  have hin : W.events ent evt' := by
    have := (hW.comps.used_events evt' hU).2
    rw [huse] at this; exact this
  exact ⟨evt, evt', hid, hid', gen_event hW hG, use_event hW hU,
    hW.axioms.ax24 evt evt' hG (by rw [hgen]; exact hin)⟩

/-- Constraint 38 (usage-precedes-invalidation): used(use,a1,e,t1,attrs1) ∧
wasInvalidatedBy(inv,e,a2,t2,attrs2) ⇒ use precedes inv -/
def Constraint38 (W : Structure Attr) : Prop :=
  ∀ (u i a1 a2 e t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.used u a1 e t1 x1) → SatAtom W (.wasInvalidatedBy i e a2 t2 x2) →
    SatAtom W (.precedes u i)

/-- "This follows from Axiom 25." -/
theorem constraint38_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint38 W := by
  intro u i a1 a2 e t1 t2 x1 x2 h1 h2
  obtain ⟨evt, _, ent, _, hid, _, he, _, hU, _, _, _, _, huse, _⟩ := h1
  obtain ⟨evt', ent', _, _, hid', he', _, _, hI, _, _, _, _, hinv, _⟩ := h2
  rw [he] at he'; cases he'
  have hin : W.events ent evt := by
    have := (hW.comps.used_events evt hU).2
    rw [huse] at this; exact this
  exact ⟨evt, evt', hid, hid', use_event hW hU, inv_event hW hI,
    hW.axioms.ax25 evt' evt hI (by rw [hinv]; exact hin)⟩

/-- Constraint 39 (generation-generation-ordering) -/
def Constraint39 (W : Structure Attr) : Prop :=
  ∀ (g1 g2 e a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasGeneratedBy g1 e a1 t1 x1) → SatAtom W (.wasGeneratedBy g2 e a2 t2 x2) →
    SatAtom W (.precedes g1 g2)

/-- "This follows from Axiom 24." -/
theorem constraint39_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint39 W := by
  intro g1 g2 e a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, ent, _, _, hid, he, _, _, hG, _, _, _, _, hgen, _⟩ := h1
  obtain ⟨evt', ent', _, _, hid', he', _, _, hG', _, _, _, _, hgen', _⟩ := h2
  rw [he] at he'; cases he'
  have hin : W.events ent evt' := by
    have := (hW.comps.generated_events evt' hG').1
    rw [hgen'] at this; exact this
  exact ⟨evt, evt', hid, hid', gen_event hW hG, gen_event hW hG',
    hW.axioms.ax24 evt evt' hG (by rw [hgen]; exact hin)⟩

/-- Constraint 41 (derivation-usage-generation-ordering): notNull(a) ∧ notNull(gen2) ∧
notNull(use1) ∧ wasDerivedFrom(d,e2,e1,a,gen2,use1,attrs) ⇒ use1 precedes gen2 -/
def Constraint41 (W : Structure Attr) : Prop :=
  ∀ (d e2 e1 a g u : Option W.D) (x : Attrs W), a ≠ none → g ≠ none → u ≠ none →
    SatAtom W (.wasDerivedFrom d e2 e1 a g u x) → SatAtom W (.precedes u g)

/-- "This follows from Axiom 26." -/
theorem constraint41_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint41 W := by
  intro d e2 e1 a g u x ha hg hu h
  obtain ⟨der, ent2, ent1, _, _, _, hD, _, _, _, hpath⟩ := h
  rcases hpath with ⟨act, gen, use, _, hg', hu', _, hG, hU, hp⟩ | ⟨ha', _, _, _⟩
  · refine ⟨use, gen, hu', hg', use_event hW hU, gen_event hW hG, ?_⟩
    exact hW.axioms.ax26 der ent2 gen act use ent1 hD ⟨[], [], by simp [hp]⟩
  · exact absurd ha' ha

/-- Constraint 46 (specialization-invalidation-ordering): specializationOf(e1,e2) ∧
wasInvalidatedBy(inv1,e1,...) ∧ wasInvalidatedBy(inv2,e2,...) ⇒ inv1 precedes inv2 -/
def Constraint46 (W : Structure Attr) : Prop :=
  ∀ (i1 i2 e1 e2 a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.specializationOf e1 e2) → SatAtom W (.wasInvalidatedBy i1 e1 a1 t1 x1) →
    SatAtom W (.wasInvalidatedBy i2 e2 a2 t2 x2) → SatAtom W (.precedes i1 i2)

/-- "This follows from Axiom 25 and the fact that if e2 specializes e1 then all of the events
of e2 are events of e1." -/
theorem constraint46_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint46 W := by
  intro i1 i2 e1 e2 a1 a2 t1 t2 x1 x2 hs h1 h2
  obtain ⟨ent1, ent2, he1, he2, _, _, _, hev, _, _⟩ := hs
  obtain ⟨inv1, ent1', _, _, hid1, he1', _, _, hI1, _, _, _, _, hinv1, _⟩ := h1
  obtain ⟨inv2, ent2', _, _, hid2, he2', _, _, hI2, _, _, _, _, hinv2, _⟩ := h2
  rw [he1] at he1'; cases he1'
  rw [he2] at he2'; cases he2'
  have hin : W.events ent1 inv1 := by
    have := (hW.comps.invalidated_events inv1 hI1).1
    rw [hinv1] at this; exact this
  exact ⟨inv1, inv2, hid1, hid2, inv_event hW hI1, inv_event hW hI2,
    hW.axioms.ax25 inv2 inv1 hI2 (by rw [hinv2]; exact hev inv1 hin)⟩

/-! ## §5.2.3 Typing constraints (some clauses) -/

/-- Constraint 50 (typing), first three clauses: entity(e,attrs) ⇒ typeOf(e,entity);
agent(ag,attrs) ⇒ typeOf(ag,agent); activity(a,t1,t2,attrs) ⇒ typeOf(a,activity) -/
theorem constraint50_elements (W : Structure Attr) (x t1 t2 : Option W.D) (a : Attrs W) :
    (SatAtom W (.entity x a) → SatAtom W (.typeOf x .entity)) ∧
    (SatAtom W (.agent x a) → SatAtom W (.typeOf x .agent)) ∧
    (SatAtom W (.activity x t1 t2 a) → SatAtom W (.typeOf x .activity)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, he, hE, _⟩; exact ⟨e, he, hE⟩
  · rintro ⟨e, he, hE, _⟩; exact ⟨e, he, hE⟩
  · rintro ⟨e, _, _, he, _, _, hE, _⟩; exact ⟨e, he, hE⟩

/-- Constraint 50, the two derivation clauses as printed conclude typeOf(e1,activity) for the
used entity e1.  In every PROV structure a derivation makes e1 an entity, and entities and
activities are disjoint, so the printed clause can hold only in structures that satisfy no
derivation at all; the intended conclusion is typeOf(e1,entity) (see Observations). -/
theorem constraint50_derivation_as_printed_fails {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (id e2 e1 a g u : Option W.D) (x : Attrs W)
    (h : SatAtom W (.wasDerivedFrom id e2 e1 a g u x)) :
    ¬ SatAtom W (.typeOf e1 .activity) ∧ SatAtom W (.typeOf e1 .entity) := by
  obtain ⟨_, _, ent1, _, _, h1, _, hE1, _, _, _⟩ := h
  refine ⟨?_, ⟨ent1, h1, hE1⟩⟩
  rintro ⟨d, hd, hA⟩
  rw [h1] at hd; cases hd
  exact hW.comps.entities_activities_disjoint ent1 hE1 hA

/-- Constraint 50, hadMember clause: hadMember(c,e) ⇒ typeOf(c,Collection) ∧ typeOf(e,entity) -/
theorem constraint50_membership (W : Structure Attr) (c e : Option W.D) :
    SatAtom W (.hadMember c e) →
      SatAtom W (.typeOf c .collection) ∧ SatAtom W (.typeOf e .entity) := by
  rintro ⟨coll, ent, hc, he, hC, hE, _⟩
  exact ⟨⟨coll, hc, hC⟩, ⟨ent, he, hE⟩⟩

/-! ## §5.2.4 Impossibility constraints -/

/-- Constraint 51 (impossible-unspecified-derivation-generation-use), first clause:
notNull(g) ∧ wasDerivedFrom(id,e2,e1,−,g,−,attrs) ⇒ False; "the semantics of wasDerivedFrom
only allows formulas to hold when either all three of a,g,u are "−" ... or none of them are". -/
theorem constraint51 (W : Structure Attr) (id e2 e1 g u : Option W.D) (x : Attrs W) :
    (g ≠ none → ¬ SatAtom W (.wasDerivedFrom id e2 e1 none g none x)) ∧
    (u ≠ none → ¬ SatAtom W (.wasDerivedFrom id e2 e1 none none u x)) ∧
    (g ≠ none → u ≠ none → ¬ SatAtom W (.wasDerivedFrom id e2 e1 none g u x)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro hg ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ha, _⟩ | ⟨_, hg', _⟩⟩
    · cases ha
    · exact hg hg'
  · rintro hu ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ha, _⟩ | ⟨_, _, hu', _⟩⟩
    · cases ha
    · exact hu hu'
  · rintro hg - ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ha, _⟩ | ⟨_, hg', _⟩⟩
    · cases ha
    · exact hg hg'

/-- Constraint 52 (impossible-specialization-reflexive): specializationOf(e,e) ⇒ False;
"the requirement that one of the inclusions is strict implies that the two entities cannot be
the same". -/
theorem constraint52 (W : Structure Attr) (e : Option W.D) :
    ¬ SatAtom W (.specializationOf e e) := by
  rintro ⟨x, y, hx, hy, _, _, _, _, _, hstrict⟩
  rw [hx] at hy; cases hy
  rcases hstrict with ⟨evt, hin, hout⟩ | ⟨att, v, hin, hout⟩
  · exact hout hin
  · exact hout hin

/-- Constraint 53 (impossible-property-overlap), the pair used / wasGeneratedBy:
used(id,...) ∧ wasGeneratedBy(id,...) ⇒ False. -/
theorem constraint53_used_generated {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (id a e t e' a' t' : Option W.D) (x1 x2 : Attrs W) :
    SatAtom W (.used id a e t x1) → ¬ SatAtom W (.wasGeneratedBy id e' a' t' x2) := by
  rintro ⟨u, _, _, _, hid, _, _, _, hU, _⟩ ⟨g, _, _, _, hid', _, _, _, hG, _⟩
  rw [hid] at hid'; cases hid'
  apply hW.comps.event_kinds_disjoint u
  iterate 7 apply Or.inr
  exact Or.inl ⟨hG, hU⟩

/-- Constraint 53, the pair wasAttributedTo / wasAssociatedWith (holds because Semantics 27 is
read with Attributions, not with the printed "Associations"). -/
theorem constraint53_attributed_associated {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (id e ag a ag' pl : Option W.D) (x1 x2 : Attrs W) :
    SatAtom W (.wasAttributedTo id e ag x1) → ¬ SatAtom W (.wasAssociatedWith id a ag' pl x2) := by
  rintro ⟨t, _, _, hid, _, _, hAt, _⟩ ⟨s, _, _, hid', _, _, hAs, _⟩
  rw [hid] at hid'; cases hid'
  apply hW.comps.kinds_disjoint t
  iterate 5 apply Or.inr
  exact Or.inl ⟨hAs, hAt⟩

/-- Constraint 54 (impossible-object-property-overlap), entity / used:
entity(id,...) ∧ used(id,...) ⇒ False. -/
theorem constraint54_entity_used {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (id a e t : Option W.D) (x1 x2 : Attrs W) :
    SatAtom W (.entity id x1) → ¬ SatAtom W (.used id a e t x2) := by
  rintro ⟨d, hid, hE, _⟩ ⟨u, _, _, _, hid', _, _, _, hU, _⟩
  rw [hid] at hid'; cases hid'
  exact hW.comps.influences_disjoint d (event_influence hW (use_event hW hU)) (Or.inl hE)

/-- Constraint 55 (entity-activity-disjoint): typeOf(id,entity) ∧ typeOf(id,activity) ⇒ False -/
theorem constraint55 {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (x : Option W.D) :
    SatAtom W (.typeOf x .entity) → ¬ SatAtom W (.typeOf x .activity) := by
  rintro ⟨d, hd, hE⟩ ⟨d', hd', hA⟩
  rw [hd] at hd'; cases hd'
  exact hW.comps.entities_activities_disjoint d hE hA

/-- Constraint 56 (membership-empty-collection): hasMember(c,e) ∧ typeOf(c,EmptyCollection) ⇒
False ("hasMember" read as hadMember). -/
theorem constraint56 (W : Structure Attr) (c e : Option W.D) :
    SatAtom W (.hadMember c e) → ¬ SatAtom W (.typeOf c .emptyCollection) := by
  rintro ⟨coll, ent, hc, _, _, _, hm⟩ ⟨c', hc', _, hnone⟩
  rw [hc] at hc'; cases hc'
  exact hnone ent hm

/-! ## Further facts the document states -/

/-- §6.2: "entity(e,[a=1]) agent(e,[b=2]) ... in every model satisfying the instance, it is
also true that: entity(e,[a=1,b=2]) agent(e,[a=1,b=2])". -/
theorem weak_completeness_example (W : Structure Attr) (e : Option W.D) (a b : Attr)
    (v1 v2 : Option W.D) :
    SatAtom W (.entity e [(a, v1)]) → SatAtom W (.agent e [(b, v2)]) →
    SatAtom W (.entity e [(a, v1), (b, v2)]) ∧ SatAtom W (.agent e [(a, v1), (b, v2)]) := by
  rintro ⟨x, hx, hE, hm1⟩ ⟨y, hy, hAg, hm2⟩
  rw [hx] at hy; cases hy
  have hm : W.match_ x [(a, v1), (b, v2)] := match_append (a := [(a, v1)]) (b := [(b, v2)]) hm1 hm2
  exact ⟨⟨x, hx, hE, hm⟩, ⟨x, hx, hAg, hm⟩⟩

/-- Semantics 26 requires ρ(t)=endTime(act2) for every end event, whereas Semantics 25 has no
such clause for starts.  Hence two ends of the same activity can only be satisfied with equal
times, although §6.2.2 says "PROV-CONSTRAINTS does not require that the times of multiple start
or end events match for an activity with no activity statement" (see Observations). -/
theorem two_ends_same_time (W : Structure Attr) (i1 i2 a e1 e2 a1 a2 t1 t2 : Option W.D)
    (x1 x2 : Attrs W) :
    SatAtom W (.wasEndedBy i1 a e1 a1 t1 x1) → SatAtom W (.wasEndedBy i2 a e2 a2 t2 x2) →
    t1 = t2 := by
  rintro ⟨_, act, _, _, tv, _, ha, _, _, ht, _, _, _, _, htv, _⟩
    ⟨_, act', _, _, tv', _, ha', _, _, ht', _, _, _, _, htv', _⟩
  rw [ha] at ha'; cases ha'
  rw [ht, ht', htv, htv']

/-- For starts the analogous statement is not forced by Semantics 25: the start time only has
to equal the time of the start event, which may differ between events. -/
theorem start_time_is_event_time (W : Structure Attr) (i a e a1 t : Option W.D) (x : Attrs W) :
    SatAtom W (.wasStartedBy i a e a1 t x) → ∃ evt, i = some evt ∧ t = some (W.time evt) := by
  rintro ⟨evt, _, _, _, tv, hi, _, _, _, ht, _, _, _, _, htv, _⟩
  exact ⟨evt, hi, by rw [ht, htv]⟩

/-! ## §6 Soundness and weak completeness (stated, parametric in PROV-CONSTRAINTS) -/

/-- Theorem 39 (soundness-theorem), part 5: "If W⊨I then I is valid."  Validity is defined in
PROV-CONSTRAINTS (normalisation then constraint checking), a separate Recommendation; it is a
parameter here.  Stated, not proved. -/
def SoundnessPart5 {Ident Const : Type} (Valid : List (Atom Attr (Term Ident Const)) → Prop) : Prop :=
  ∀ (W : Structure Attr) (R : Reserved Attr W.D) (κ : Const → W.D) I,
    IsPROVStructure W R → Models W κ I → Valid I

/-- Theorem 41 (weak-completeness-theorem): "Suppose J is a valid PROV instance. Then there
exists a PROV structure M such that M⊨J."  Stated, not proved. -/
def WeakCompleteness {Ident Const : Type} (Valid : List (Atom Attr (Term Ident Const)) → Prop) :
    Prop :=
  ∀ I, Valid I → ∃ (W : Structure Attr) (R : Reserved Attr W.D) (κ : Const → W.D),
    IsPROVStructure W R ∧ Models W κ I

/-- Lemma 40 (time-grounding): "If I is valid then S(I) is valid, where S is any substitution
that maps time variables to time constants."  Stated with the substitution as a parameter. -/
def TimeGrounding {Ident Const : Type} (Valid : List (Atom Attr (Term Ident Const)) → Prop)
    (S : Atom Attr (Term Ident Const) → Atom Attr (Term Ident Const)) : Prop :=
  ∀ I, Valid I → Valid (I.map S)

end Owl2Verify.SemWeb.Full.ProvN.Sem
