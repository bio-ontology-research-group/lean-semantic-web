import Owl2Verify.SemWeb.Full.ProvN.SemRules

/-!
  Owl2Verify.SemWeb.Full.ProvN.SemRules2

  PROV-SEM §5.2 continued: the ordering Constraints 31-35, 42-45, 47-49 (soundness from
  Axioms 22-35), the remaining clauses of the key-properties Constraint 23 and of the typing
  Constraint 50, and the impossibility Constraints 53 and 54 for every pair of relation names.
-/

namespace Owl2Verify.SemWeb.Full.ProvN.Sem

variable {Attr : Type}

section events
variable {W : Structure Attr} {R : Reserved Attr W.D}

theorem started_act_events (hW : IsPROVStructure W R) {s a e a1 : W.D} (hS : W.Starts s)
    (h : W.started s = (a, e, a1)) : W.events a s := by
  have := (hW.comps.started_events s hS).1; rw [h] at this; exact this

theorem started_ent_events (hW : IsPROVStructure W R) {s a e a1 : W.D} (hS : W.Starts s)
    (h : W.started s = (a, e, a1)) : W.events e s := by
  have := (hW.comps.started_events s hS).2.1; rw [h] at this; exact this

theorem ended_act_events (hW : IsPROVStructure W R) {s a e a1 : W.D} (hS : W.Ends s)
    (h : W.ended s = (a, e, a1)) : W.events a s := by
  have := (hW.comps.ended_events s hS).1; rw [h] at this; exact this

theorem ended_ent_events (hW : IsPROVStructure W R) {s a e a1 : W.D} (hS : W.Ends s)
    (h : W.ended s = (a, e, a1)) : W.events e s := by
  have := (hW.comps.ended_events s hS).2.1; rw [h] at this; exact this

theorem generated_ent_events (hW : IsPROVStructure W R) {g e a : W.D} (hG : W.Generations g)
    (h : W.generated g = (e, a)) : W.events e g := by
  have := (hW.comps.generated_events g hG).1; rw [h] at this; exact this

theorem generated_act_events (hW : IsPROVStructure W R) {g e a : W.D} (hG : W.Generations g)
    (h : W.generated g = (e, a)) : W.events a g := by
  have := (hW.comps.generated_events g hG).2; rw [h] at this; exact this

theorem used_act_events (hW : IsPROVStructure W R) {u a e : W.D} (hU : W.Usages u)
    (h : W.used u = (a, e)) : W.events a u := by
  have := (hW.comps.used_events u hU).1; rw [h] at this; exact this

theorem used_ent_events (hW : IsPROVStructure W R) {u a e : W.D} (hU : W.Usages u)
    (h : W.used u = (a, e)) : W.events e u := by
  have := (hW.comps.used_events u hU).2; rw [h] at this; exact this

theorem invalidated_ent_events (hW : IsPROVStructure W R) {i e a : W.D} (hI : W.Invalidations i)
    (h : W.invalidated i = (e, a)) : W.events e i := by
  have := (hW.comps.invalidated_events i hI).1; rw [h] at this; exact this

end events

/-! ## §5.2.2 Ordering constraints, continued -/

/-- Constraint 31 (start-start-ordering): wasStartedBy(start1,a,e1,a1,t1,attrs1) ∧
wasStartedBy(start2,a,e2,a2,t2,attrs2) ⇒ start1 precedes start2 -/
def Constraint31 (W : Structure Attr) : Prop :=
  ∀ (s1 s2 a e1 e2 a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy s1 a e1 a1 t1 x1) → SatAtom W (.wasStartedBy s2 a e2 a2 t2 x2) →
    SatAtom W (.precedes s1 s2)

/-- "This follows from Axiom 22." -/
theorem constraint31_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint31 W := by
  intro s1 s2 a e1 e2 a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, act, _, _, _, hid, ha, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
  obtain ⟨evt', act', _, _, _, hid', ha', _, _, _, hS', _, _, _, _, hst', _⟩ := h2
  rw [ha] at ha'; cases ha'
  have hin := started_act_events hW hS' hst'
  exact ⟨evt, evt', hid, hid', start_event hW hS, start_event hW hS',
    hW.axioms.ax22 evt evt' hS (by rw [hst]; exact hin) (start_not_inv hW hS')⟩

/-- Constraint 32 (end-end-ordering): wasEndedBy(end1,a,e1,a1,t1,attrs1) ∧
wasEndedBy(end2,a,e2,a2,t2,attrs2) ⇒ end1 precedes end2 -/
def Constraint32 (W : Structure Attr) : Prop :=
  ∀ (s1 s2 a e1 e2 a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasEndedBy s1 a e1 a1 t1 x1) → SatAtom W (.wasEndedBy s2 a e2 a2 t2 x2) →
    SatAtom W (.precedes s1 s2)

/-- "This follows from Axiom 23." -/
theorem constraint32_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint32 W := by
  intro s1 s2 a e1 e2 a1 a2 t1 t2 x1 x2 h1 h2
  obtain ⟨evt, act, _, _, _, hid, ha, _, _, _, hE, _, _, _, _, _, hen, _⟩ := h1
  obtain ⟨evt', act', _, _, _, hid', ha', _, _, _, hE', _, _, _, _, _, hen', _⟩ := h2
  rw [ha] at ha'; cases ha'
  have hin := ended_act_events hW hE hen
  exact ⟨evt, evt', hid, hid', end_event hW hE, end_event hW hE',
    hW.axioms.ax23 evt' evt hE' (by rw [hen']; exact hin) (end_not_inv hW hE)⟩

/-- Constraint 33 (usage-within-activity), part 1: wasStartedBy(start,a,e1,a1,t1,attrs1) ∧
used(use,a,e2,t2,attrs2) ⇒ start precedes use; part 2: used(use,a,e1,t1,attrs1) ∧
wasEndedBy(end,a,e2,a2,t2,attrs2) ⇒ use precedes end -/
def Constraint33 (W : Structure Attr) : Prop :=
  (∀ (s u a e1 e2 a1 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy s a e1 a1 t1 x1) → SatAtom W (.used u a e2 t2 x2) →
    SatAtom W (.precedes s u)) ∧
  (∀ (u en a e1 e2 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.used u a e1 t1 x1) → SatAtom W (.wasEndedBy en a e2 a2 t2 x2) →
    SatAtom W (.precedes u en))

/-- "Part 1 follows from Axiom 22 and part 2 follows from Axiom 23." -/
theorem constraint33_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint33 W := by
  constructor
  · intro s u a e1 e2 a1 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, act, _, _, _, hid, ha, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt', act', ent', _, hid', ha', he', _, hU, _, _, _, _, huse, _⟩ := h2
    rw [ha] at ha'; cases ha'
    have hin := used_act_events hW hU huse
    exact ⟨evt, evt', hid, hid', start_event hW hS, use_event hW hU,
      hW.axioms.ax22 evt evt' hS (by rw [hst]; exact hin) (use_not_inv hW hU)⟩
  · intro u en a e1 e2 a2 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, act, ent, _, hid, ha, he, _, hU, _, _, _, _, huse, _⟩ := h1
    obtain ⟨evt', act', _, _, _, hid', ha', _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [ha] at ha'; cases ha'
    have hin := used_act_events hW hU huse
    exact ⟨evt, evt', hid, hid', use_event hW hU, end_event hW hE,
      hW.axioms.ax23 evt' evt hE (by rw [hen]; exact hin) (use_not_inv hW hU)⟩

/-- Constraint 34 (generation-within-activity), part 1: wasStartedBy(start,a,e1,a1,t1,attrs1) ∧
wasGeneratedBy(gen,e2,a,t2,attrs2) ⇒ start precedes gen; part 2: wasGeneratedBy(gen,e,a,t,attrs)
∧ wasEndedBy(end,a,e1,a1,t1,attrs1) ⇒ gen precedes end -/
def Constraint34 (W : Structure Attr) : Prop :=
  (∀ (s g a e1 e2 a1 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy s a e1 a1 t1 x1) → SatAtom W (.wasGeneratedBy g e2 a t2 x2) →
    SatAtom W (.precedes s g)) ∧
  (∀ (g en a e e1 a1 t t1 : Option W.D) (x x1 : Attrs W),
    SatAtom W (.wasGeneratedBy g e a t x) → SatAtom W (.wasEndedBy en a e1 a1 t1 x1) →
    SatAtom W (.precedes g en))

/-- "Part 1 follows from Axiom 22 and part 2 follows from Axiom 23." -/
theorem constraint34_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint34 W := by
  constructor
  · intro s g a e1 e2 a1 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, act, _, _, _, hid, ha, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt', ent', act', _, hid', _, ha', _, hG, _, _, _, _, hgen, _⟩ := h2
    rw [ha] at ha'; cases ha'
    have hin := generated_act_events hW hG hgen
    exact ⟨evt, evt', hid, hid', start_event hW hS, gen_event hW hG,
      hW.axioms.ax22 evt evt' hS (by rw [hst]; exact hin) (gen_not_inv hW hG)⟩
  · intro g en a e e1 a1 t t1 x x1 h1 h2
    obtain ⟨evt, ent, act, _, hid, _, ha, _, hG, _, _, _, _, hgen, _⟩ := h1
    obtain ⟨evt', act', _, _, _, hid', ha', _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [ha] at ha'; cases ha'
    have hin := generated_act_events hW hG hgen
    exact ⟨evt, evt', hid, hid', gen_event hW hG, end_event hW hE,
      hW.axioms.ax23 evt' evt hE (by rw [hen]; exact hin) (gen_not_inv hW hG)⟩

/-- Constraint 35 (wasInformedBy-ordering): wasInformedBy(id,a2,a1,attrs) ∧
wasStartedBy(start,a1,e1,a1′,t1,attrs1) ∧ wasEndedBy(end,a2,e2,a2′,t2,attrs2) ⇒
start precedes end -/
def Constraint35 (W : Structure Attr) : Prop :=
  ∀ (i s en a1 a1' a2 a2' e1 e2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasInformedBy i a2 a1 x) → SatAtom W (.wasStartedBy s a1 e1 a1' t1 x1) →
    SatAtom W (.wasEndedBy en a2 e2 a2' t2 x2) → SatAtom W (.precedes s en)

/-- "This follows from the semantics of wasInformedBy, Axiom 24, and the previous two
constraints, because wasInformedBy implies the existence of intermediate generation and usage
events linking a1 and a2 through an entity e.  The generation of e must precede its use." -/
theorem constraint35_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint35 W := by
  intro i s en a1 a1' a2 a2' e1 e2 t1 t2 x x1 x2 h h1 h2
  obtain ⟨comm, act2, act1, _, hb2, hb1, _, hA1, hA2, ⟨gen, use, ent, hg, hu, _, hgen, huse⟩, _⟩ := h
  obtain ⟨evt, actS, _, _, _, hid, ha, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
  obtain ⟨evt', actE, _, _, _, hid', ha', _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
  rw [hb1] at ha; cases ha
  rw [hb2] at ha'; cases ha'
  have p1 : W.prec evt gen := hW.axioms.ax22 evt gen hS
    (by rw [hst]; exact generated_act_events hW hg hgen) (gen_not_inv hW hg)
  have p2 : W.prec gen use := hW.axioms.ax24 gen use hg
    (by rw [hgen]; exact used_ent_events hW hu huse)
  have p3 : W.prec use evt' := hW.axioms.ax23 evt' use hE
    (by rw [hen]; exact used_act_events hW hu huse) (use_not_inv hW hu)
  exact ⟨evt, evt', hid, hid', start_event hW hS, end_event hW hE,
    hW.comps.prec_trans _ _ _ p1 (hW.comps.prec_trans _ _ _ p2 p3)⟩

/-- Constraint 42 (derivation-generation-generation-ordering):
wasDerivedFrom(d,e2,e1,a,g,u,attrs) ∧ wasGeneratedBy(gen1,e1,a1,t1,attrs1) ∧
wasGeneratedBy(gen2,e2,a2,t2,attrs2) ⇒ gen1 strictlyPrecedes gen2 -/
def Constraint42 (W : Structure Attr) : Prop :=
  ∀ (d g1 g2 e1 e2 a a1 a2 g u t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasDerivedFrom d e2 e1 a g u x) → SatAtom W (.wasGeneratedBy g1 e1 a1 t1 x1) →
    SatAtom W (.wasGeneratedBy g2 e2 a2 t2 x2) → SatAtom W (.strictlyPrecedes g1 g2)

/-- "This follows from Axiom 27." -/
theorem constraint42_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint42 W := by
  intro d g1 g2 e1 e2 a a1 a2 g u t1 t2 x x1 x2 h h1 h2
  obtain ⟨der, ent2, ent1, _, hd2, hd1, hD, _, _, _, hpath⟩ := h
  obtain ⟨evt1, entA, _, _, hid1, he1, _, _, hG1, _, _, _, _, hgen1, _⟩ := h1
  obtain ⟨evt2, entB, _, _, hid2, he2, _, _, hG2, _, _, _, _, hgen2, _⟩ := h2
  rw [hd1] at he1; cases he1
  rw [hd2] at he2; cases he2
  have hends : pathEnds (W.derivationPath der) ent2 ent1 := by
    rcases hpath with ⟨act, gen, use, _, _, _, _, _, _, hp⟩ | ⟨_, _, _, hp⟩
    · simp [pathEnds, hp]
    · exact hp
  exact ⟨evt1, evt2, hid1, hid2, gen_event hW hG1, gen_event hW hG2,
    hW.axioms.ax27 der ent2 ent1 evt1 evt2 hD hends hG1 hG2 (by rw [hgen1]) (by rw [hgen2])⟩

/-- Constraint 43 (wasStartedBy-ordering), part 1: wasGeneratedBy(gen,e,a1,t1,attrs1) ∧
wasStartedBy(start,a,e,a2,t2,attrs2) ⇒ gen precedes start; part 2:
wasStartedBy(start,a,e,a1,t1,attrs1) ∧ wasInvalidatedBy(inv,e,a2,t2,attrs2) ⇒
start precedes inv -/
def Constraint43 (W : Structure Attr) : Prop :=
  (∀ (g s e a a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasGeneratedBy g e a1 t1 x1) → SatAtom W (.wasStartedBy s a e a2 t2 x2) →
    SatAtom W (.precedes g s)) ∧
  (∀ (s i e a a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy s a e a1 t1 x1) → SatAtom W (.wasInvalidatedBy i e a2 t2 x2) →
    SatAtom W (.precedes s i))

/-- "Part 1 follows from Axiom 24.  Part 2 follows from Axiom 25." -/
theorem constraint43_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint43 W := by
  constructor
  · intro g s e a a1 a2 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, ent, _, _, hid, he, _, _, hG, _, _, _, _, hgen, _⟩ := h1
    obtain ⟨evt', _, ent', _, _, hid', _, he', _, _, hS, _, _, _, _, hst, _⟩ := h2
    rw [he] at he'; cases he'
    have hin := started_ent_events hW hS hst
    exact ⟨evt, evt', hid, hid', gen_event hW hG, start_event hW hS,
      hW.axioms.ax24 evt evt' hG (by rw [hgen]; exact hin)⟩
  · intro s i e a a1 a2 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, _, ent, _, _, hid, _, he, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt', ent', _, _, hid', he', _, _, hI, _, _, _, _, hinv, _⟩ := h2
    rw [he] at he'; cases he'
    have hin := started_ent_events hW hS hst
    exact ⟨evt, evt', hid, hid', start_event hW hS, inv_event hW hI,
      hW.axioms.ax25 evt' evt hI (by rw [hinv]; exact hin)⟩

/-- Constraint 44 (wasEndedBy-ordering), part 1: wasGeneratedBy(gen,e,a1,t1,attrs1) ∧
wasEndedBy(end,a,e,a2,t2,attrs2) ⇒ gen precedes end; part 2:
wasEndedBy(end,a,e,a1,t1,attrs1) ∧ wasInvalidatedBy(inv,e,a2,t2,attrs2) ⇒ end precedes inv -/
def Constraint44 (W : Structure Attr) : Prop :=
  (∀ (g en e a a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasGeneratedBy g e a1 t1 x1) → SatAtom W (.wasEndedBy en a e a2 t2 x2) →
    SatAtom W (.precedes g en)) ∧
  (∀ (en i e a a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasEndedBy en a e a1 t1 x1) → SatAtom W (.wasInvalidatedBy i e a2 t2 x2) →
    SatAtom W (.precedes en i))

/-- "Part 1 follows from Axiom 24.  Part 2 follows from Axiom 25." -/
theorem constraint44_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint44 W := by
  constructor
  · intro g en e a a1 a2 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, ent, _, _, hid, he, _, _, hG, _, _, _, _, hgen, _⟩ := h1
    obtain ⟨evt', _, ent', _, _, hid', _, he', _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [he] at he'; cases he'
    have hin := ended_ent_events hW hE hen
    exact ⟨evt, evt', hid, hid', gen_event hW hG, end_event hW hE,
      hW.axioms.ax24 evt evt' hG (by rw [hgen]; exact hin)⟩
  · intro en i e a a1 a2 t1 t2 x1 x2 h1 h2
    obtain ⟨evt, _, ent, _, _, hid, _, he, _, _, hE, _, _, _, _, _, hen, _⟩ := h1
    obtain ⟨evt', ent', _, _, hid', he', _, _, hI, _, _, _, _, hinv, _⟩ := h2
    rw [he] at he'; cases he'
    have hin := ended_ent_events hW hE hen
    exact ⟨evt, evt', hid, hid', end_event hW hE, inv_event hW hI,
      hW.axioms.ax25 evt' evt hI (by rw [hinv]; exact hin)⟩

/-- Constraint 45 (specialization-generation-ordering): specializationOf(e2,e1) ∧
wasGeneratedBy(gen1,e1,a1,t1,attrs1) ∧ wasGeneratedBy(gen2,e2,a2,t2,attrs2) ⇒
gen1 precedes gen2 -/
def Constraint45 (W : Structure Attr) : Prop :=
  ∀ (g1 g2 e1 e2 a1 a2 t1 t2 : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.specializationOf e2 e1) → SatAtom W (.wasGeneratedBy g1 e1 a1 t1 x1) →
    SatAtom W (.wasGeneratedBy g2 e2 a2 t2 x2) → SatAtom W (.precedes g1 g2)

/-- "This follows from Axiom 24 and the fact that if e2 specializes e1 then all of the events
of e2 are events of e1.  Thus, the generation of e1 precedes all events of e2." -/
theorem constraint45_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint45 W := by
  intro g1 g2 e1 e2 a1 a2 t1 t2 x1 x2 hs h1 h2
  obtain ⟨ent2, ent1, he2, he1, _, _, _, hev, _, _⟩ := hs
  obtain ⟨evt1, entA, _, _, hid1, hea, _, _, hG1, _, _, _, _, hgen1, _⟩ := h1
  obtain ⟨evt2, entB, _, _, hid2, heb, _, _, hG2, _, _, _, _, hgen2, _⟩ := h2
  rw [he1] at hea; cases hea
  rw [he2] at heb; cases heb
  have hin := generated_ent_events hW hG2 hgen2
  exact ⟨evt1, evt2, hid1, hid2, gen_event hW hG1, gen_event hW hG2,
    hW.axioms.ax24 evt1 evt2 hG1 (by rw [hgen1]; exact hev _ hin)⟩

/-- Constraint 47 (wasAssociatedWith-ordering); "pl may be a placeholder -": the four parts. -/
def Constraint47 (W : Structure Attr) : Prop :=
  (∀ (assoc s i a ag pl e1 a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasAssociatedWith assoc a ag pl x) → SatAtom W (.wasStartedBy s a e1 a1 t1 x1) →
    SatAtom W (.wasInvalidatedBy i ag a2 t2 x2) → SatAtom W (.precedes s i)) ∧
  (∀ (assoc g en a ag pl e2 a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasAssociatedWith assoc a ag pl x) → SatAtom W (.wasGeneratedBy g ag a1 t1 x1) →
    SatAtom W (.wasEndedBy en a e2 a2 t2 x2) → SatAtom W (.precedes g en)) ∧
  (∀ (assoc s en a ag pl e1 e2 a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasAssociatedWith assoc a ag pl x) → SatAtom W (.wasStartedBy s a e1 a1 t1 x1) →
    SatAtom W (.wasEndedBy en ag e2 a2 t2 x2) → SatAtom W (.precedes s en)) ∧
  (∀ (assoc s en a ag pl e1 e2 a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasAssociatedWith assoc a ag pl x) → SatAtom W (.wasStartedBy s ag e1 a1 t1 x1) →
    SatAtom W (.wasEndedBy en a e2 a2 t2 x2) → SatAtom W (.precedes s en))

/-- "The four parts follow from Axiom 28 through Axiom 31 respectively." -/
theorem constraint47_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint47 W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro assoc s i a ag pl e1 a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨as, act, agent, hid0, ha, hag, hAs, _, _, _, hassoc, _⟩ := h
    obtain ⟨evt, actS, _, _, _, hid, haS, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt', entI, _, _, hid', hagI, _, _, hI, _, _, _, _, hinv, _⟩ := h2
    rw [ha] at haS; cases haS
    rw [hag] at hagI; cases hagI
    exact ⟨evt, evt', hid, hid', start_event hW hS, inv_event hW hI,
      hW.axioms.ax28 as evt evt' hAs hS hI (by rw [hst, hassoc]) (by rw [hinv, hassoc])⟩
  · intro assoc g en a ag pl e2 a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨as, act, agent, hid0, ha, hag, hAs, _, _, _, hassoc, _⟩ := h
    obtain ⟨evt, entG, _, _, hid, hagG, _, _, hG, _, _, _, _, hgen, _⟩ := h1
    obtain ⟨evt', actE, _, _, _, hid', haE, _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [ha] at haE; cases haE
    rw [hag] at hagG; cases hagG
    exact ⟨evt, evt', hid, hid', gen_event hW hG, end_event hW hE,
      hW.axioms.ax29 as evt evt' hAs hG hE (by rw [hgen, hassoc]) (by rw [hen, hassoc])⟩
  · intro assoc s en a ag pl e1 e2 a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨as, act, agent, hid0, ha, hag, hAs, _, _, _, hassoc, _⟩ := h
    obtain ⟨evt, actS, _, _, _, hid, haS, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt', actE, _, _, _, hid', hagE, _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [ha] at haS; cases haS
    rw [hag] at hagE; cases hagE
    exact ⟨evt, evt', hid, hid', start_event hW hS, end_event hW hE,
      hW.axioms.ax30 as evt evt' hAs hS hE (by rw [hst, hassoc]) (by rw [hen, hassoc])⟩
  · intro assoc s en a ag pl e1 e2 a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨as, act, agent, hid0, ha, hag, hAs, _, _, _, hassoc, _⟩ := h
    obtain ⟨evt, actS, _, _, _, hid, hagS, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt', actE, _, _, _, hid', haE, _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [hag] at hagS; cases hagS
    rw [ha] at haE; cases haE
    exact ⟨evt, evt', hid, hid', start_event hW hS, end_event hW hE,
      hW.axioms.ax31 as evt evt' hAs hS hE (by rw [hst, hassoc]) (by rw [hen, hassoc])⟩

/-- Constraint 48 (wasAttributedTo-ordering): wasAttributedTo(att,e,ag,attrs) ∧
wasGeneratedBy(gen1,ag,a1,t1,attrs1) ∧ wasGeneratedBy(gen2,e,a2,t2,attrs2) ⇒ gen1 precedes gen2;
and wasAttributedTo(att,e,ag,attrs) ∧ wasStartedBy(start1,ag,e1,a1,t1,attrs1) ∧
wasGeneratedBy(gen2,e,a2,t2,attrs2) ⇒ start1 precedes gen2 -/
def Constraint48 (W : Structure Attr) : Prop :=
  (∀ (att g1 g2 e ag a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasAttributedTo att e ag x) → SatAtom W (.wasGeneratedBy g1 ag a1 t1 x1) →
    SatAtom W (.wasGeneratedBy g2 e a2 t2 x2) → SatAtom W (.precedes g1 g2)) ∧
  (∀ (att s g e ag e1 a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.wasAttributedTo att e ag x) → SatAtom W (.wasStartedBy s ag e1 a1 t1 x1) →
    SatAtom W (.wasGeneratedBy g e a2 t2 x2) → SatAtom W (.precedes s g))

/-- "These properties follow from Axiom 32 and Axiom 33." -/
theorem constraint48_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint48 W := by
  constructor
  · intro att g1 g2 e ag a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨at', ent, agent, hid0, he, hag, hAt, _, _, hatt, _⟩ := h
    obtain ⟨evt1, entA, _, _, hid1, hagA, _, _, hG1, _, _, _, _, hgen1, _⟩ := h1
    obtain ⟨evt2, entB, _, _, hid2, heB, _, _, hG2, _, _, _, _, hgen2, _⟩ := h2
    rw [hag] at hagA; cases hagA
    rw [he] at heB; cases heB
    exact ⟨evt1, evt2, hid1, hid2, gen_event hW hG1, gen_event hW hG2,
      hW.axioms.ax32 at' evt1 evt2 hAt hG1 hG2 (by rw [hgen1, hatt]) (by rw [hgen2, hatt])⟩
  · intro att s g e ag e1 a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨at', ent, agent, hid0, he, hag, hAt, _, _, hatt, _⟩ := h
    obtain ⟨evt1, actS, _, _, _, hid1, hagS, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt2, entB, _, _, hid2, heB, _, _, hG2, _, _, _, _, hgen2, _⟩ := h2
    rw [hag] at hagS; cases hagS
    rw [he] at heB; cases heB
    exact ⟨evt1, evt2, hid1, hid2, start_event hW hS, gen_event hW hG2,
      hW.axioms.ax33 at' evt1 evt2 hAt hS hG2 (by rw [hst, hatt]) (by rw [hgen2, hatt])⟩

/-- Constraint 49 (actedOnBehalfOf-ordering): actedOnBehalfOf(del,ag2,ag1,a,attrs) ∧
wasGeneratedBy(gen1,ag1,a1,t1,attrs1) ∧ wasInvalidatedBy(inv2,ag2,a2,t2,attrs2) ⇒
gen1 precedes inv2; and actedOnBehalfOf(del,ag2,ag1,a,attrs) ∧
wasStartedBy(start1,ag1,e1,a1,t1,attrs1) ∧ wasEndedBy(end2,ag2,e2,a2,t2,attrs2) ⇒
start1 precedes end2 -/
def Constraint49 (W : Structure Attr) : Prop :=
  (∀ (del g i ag1 ag2 a a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.actedOnBehalfOf del ag2 ag1 a x) → SatAtom W (.wasGeneratedBy g ag1 a1 t1 x1) →
    SatAtom W (.wasInvalidatedBy i ag2 a2 t2 x2) → SatAtom W (.precedes g i)) ∧
  (∀ (del s en ag1 ag2 a e1 e2 a1 a2 t1 t2 : Option W.D) (x x1 x2 : Attrs W),
    SatAtom W (.actedOnBehalfOf del ag2 ag1 a x) → SatAtom W (.wasStartedBy s ag1 e1 a1 t1 x1) →
    SatAtom W (.wasEndedBy en ag2 e2 a2 t2 x2) → SatAtom W (.precedes s en))

/-- "These properties follow from Axiom 34 and Axiom 35." -/
theorem constraint49_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint49 W := by
  constructor
  · intro del g i ag1 ag2 a a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨dl, agent2, agent1, act, hid0, hb2, hb1, ha, hDel, _, _, _, hact, _⟩ := h
    obtain ⟨evt1, entA, _, _, hid1, hagA, _, _, hG1, _, _, _, _, hgen1, _⟩ := h1
    obtain ⟨evt2, entB, _, _, hid2, hagB, _, _, hI2, _, _, _, _, hinv2, _⟩ := h2
    rw [hb1] at hagA; cases hagA
    rw [hb2] at hagB; cases hagB
    exact ⟨evt1, evt2, hid1, hid2, gen_event hW hG1, inv_event hW hI2,
      hW.axioms.ax34 dl evt1 evt2 hDel hG1 hI2 (by rw [hgen1, hact]) (by rw [hinv2, hact])⟩
  · intro del s en ag1 ag2 a e1 e2 a1 a2 t1 t2 x x1 x2 h h1 h2
    obtain ⟨dl, agent2, agent1, act, hid0, hb2, hb1, ha, hDel, _, _, _, hact, _⟩ := h
    obtain ⟨evt1, actS, _, _, _, hid1, hagS, _, _, _, hS, _, _, _, _, hst, _⟩ := h1
    obtain ⟨evt2, actE, _, _, _, hid2, hagE, _, _, _, hE, _, _, _, _, _, hen, _⟩ := h2
    rw [hb1] at hagS; cases hagS
    rw [hb2] at hagE; cases hagE
    exact ⟨evt1, evt2, hid1, hid2, start_event hW hS, end_event hW hE,
      hW.axioms.ax35 dl evt1 evt2 hDel hS hE (by rw [hst, hact]) (by rw [hen, hact])⟩
/-! ## §5.2.1 Constraint 23 (key-properties), the clauses after the generation clause

The printed clauses have slips (primes and names that differ between hypothesis and conclusion);
they are read as the evident intended statement, listed in the coverage file's Observations. -/

/-- Constraint 23, usage: used(id,a,e,t,attrs1) ∧ used(id,a′,e′,t′,attrs2) ⇒
used(id,a,e′,t,attrs1∪attrs2) ∧ e=e′ ∧ a=a′ ∧ t=t′ (the conclusion as printed has e′). -/
def Constraint23use (W : Structure Attr) : Prop :=
  ∀ (id a e t a' e' t' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.used id a e t x1) → SatAtom W (.used id a' e' t' x2) →
    SatAtom W (.used id a e' t (x1 ++ x2)) ∧ e = e' ∧ a = a' ∧ t = t'

theorem constraint23use_sound (W : Structure Attr) : Constraint23use W := by
  intro id a e t a' e' t' x1 x2 h1 h2
  obtain ⟨evt, act, ent, tv, hid, ha, he, ht, hU, hA, hE, hT, htime, huse, hm1⟩ := h1
  obtain ⟨evt', act', ent', tv', hid', ha', he', ht', _, _, _, _, htime', huse', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [huse] at huse'; cases huse'
  exact ⟨⟨evt, act, ent, tv, hid, ha, he', ht, hU, hA, hE, hT, htime, huse, match_append hm1 hm2⟩,
    he.trans he'.symm, ha.trans ha'.symm, by rw [ht, ht', ← htime, ← htime']⟩

/-- Constraint 23, communication: wasInformedBy(id,a1,a2,attrs1) ∧ wasInformedBy(id,a1′,a2′,attrs2)
⇒ wasInformedBy(id,a1,a2,attrs1∪attrs2) ∧ a1=a1′ ∧ a2=a2′ -/
def Constraint23informed (W : Structure Attr) : Prop :=
  ∀ (id a1 a2 a1' a2' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasInformedBy id a1 a2 x1) → SatAtom W (.wasInformedBy id a1' a2' x2) →
    SatAtom W (.wasInformedBy id a1 a2 (x1 ++ x2)) ∧ a1 = a1' ∧ a2 = a2'

theorem constraint23informed_sound (W : Structure Attr) : Constraint23informed W := by
  intro id a1 a2 a1' a2' x1 x2 h1 h2
  obtain ⟨c, p2, p1, hid, hp2, hp1, hC, hA1, hA2, hex, hm1⟩ := h1
  obtain ⟨c', q2, q1, hid', hq2, hq1, hC', _, _, ⟨g', u', n', _, _, hcom', _, _⟩, hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  obtain ⟨g, u, n, hg, hu, hcom, hgen, huse⟩ := hex
  rw [hcom] at hcom'; cases hcom'
  exact ⟨⟨c, p2, p1, hid, hp2, hp1, hC, hA1, hA2, ⟨g, u, n, hg, hu, hcom, hgen, huse⟩,
    match_append hm1 hm2⟩, hp2.trans hq2.symm, hp1.trans hq1.symm⟩

/-- Constraint 23, start: wasStartedBy(id,a2,e,a1,t,attrs1) ∧ wasStartedBy(id,a2′,e′,a1′,t′,attrs2)
⇒ wasStartedBy(id,a2,e,a1,t,attrs1∪attrs2) ∧ a1=a1′ ∧ e=e′ ∧ a2=a2′ ∧ t=t′ -/
def Constraint23start (W : Structure Attr) : Prop :=
  ∀ (id a2 e a1 t a2' e' a1' t' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasStartedBy id a2 e a1 t x1) → SatAtom W (.wasStartedBy id a2' e' a1' t' x2) →
    SatAtom W (.wasStartedBy id a2 e a1 t (x1 ++ x2)) ∧ a1 = a1' ∧ e = e' ∧ a2 = a2' ∧ t = t'

theorem constraint23start_sound (W : Structure Attr) : Constraint23start W := by
  intro id a2 e a1 t a2' e' a1' t' x1 x2 h1 h2
  obtain ⟨evt, b2, en, b1, tv, hid, h2a, hea, h1a, hta, hS, hA2, hE, hA1, htm, hst, hm1⟩ := h1
  obtain ⟨evt', b2', en', b1', tv', hid', h2a', hea', h1a', hta', _, _, _, _, htm', hst', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hst] at hst'; cases hst'
  exact ⟨⟨evt, b2, en, b1, tv, hid, h2a, hea, h1a, hta, hS, hA2, hE, hA1, htm, hst,
    match_append hm1 hm2⟩, h1a.trans h1a'.symm, hea.trans hea'.symm, h2a.trans h2a'.symm,
    by rw [hta, hta', htm, htm']⟩

/-- Constraint 23, end: wasEndedBy(id,a2,e,a1,t,attrs1) ∧ wasEndedBy(id,a2′,e′,a1′,t′,attrs2) ⇒
wasEndedBy(id,a2,e,a1,t,attrs1∪attrs2) ∧ a1=a1′ ∧ e=e′ ∧ a2=a2′ ∧ t=t′ -/
def Constraint23end (W : Structure Attr) : Prop :=
  ∀ (id a2 e a1 t a2' e' a1' t' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasEndedBy id a2 e a1 t x1) → SatAtom W (.wasEndedBy id a2' e' a1' t' x2) →
    SatAtom W (.wasEndedBy id a2 e a1 t (x1 ++ x2)) ∧ a1 = a1' ∧ e = e' ∧ a2 = a2' ∧ t = t'

theorem constraint23end_sound (W : Structure Attr) : Constraint23end W := by
  intro id a2 e a1 t a2' e' a1' t' x1 x2 h1 h2
  obtain ⟨evt, b2, en, b1, tv, hid, h2a, hea, h1a, hta, hS, hA2, hE, hA1, htm, htm2, hen, hm1⟩ := h1
  obtain ⟨evt', b2', en', b1', tv', hid', h2a', hea', h1a', hta', _, _, _, _, htm', htm2', hen', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hen] at hen'; cases hen'
  exact ⟨⟨evt, b2, en, b1, tv, hid, h2a, hea, h1a, hta, hS, hA2, hE, hA1, htm, htm2, hen,
    match_append hm1 hm2⟩, h1a.trans h1a'.symm, hea.trans hea'.symm, h2a.trans h2a'.symm,
    by rw [hta, hta', htm, htm']⟩

/-- Constraint 23, invalidation: wasInvalidatedBy(id,e,a,t,attrs1) ∧
wasInvalidatedBy(id,e′,a′,t′,attrs2) ⇒ wasInvalidatedBy(id,e,a,t,attrs1∪attrs2) ∧ e=e′ ∧ a=a′ ∧ t=t′ -/
def Constraint23inv (W : Structure Attr) : Prop :=
  ∀ (id e a t e' a' t' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasInvalidatedBy id e a t x1) → SatAtom W (.wasInvalidatedBy id e' a' t' x2) →
    SatAtom W (.wasInvalidatedBy id e a t (x1 ++ x2)) ∧ e = e' ∧ a = a' ∧ t = t'

theorem constraint23inv_sound (W : Structure Attr) : Constraint23inv W := by
  intro id e a t e' a' t' x1 x2 h1 h2
  obtain ⟨evt, ent, act, tv, hid, he, ha, ht, hI, hE, hA, hT, htime, hinv, hm1⟩ := h1
  obtain ⟨evt', ent', act', tv', hid', he', ha', ht', _, _, _, _, htime', hinv', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hinv] at hinv'; cases hinv'
  exact ⟨⟨evt, ent, act, tv, hid, he, ha, ht, hI, hE, hA, hT, htime, hinv, match_append hm1 hm2⟩,
    he.trans he'.symm, ha.trans ha'.symm, by rw [ht, ht', ← htime, ← htime']⟩

/-- Constraint 23, attribution: wasAttributedTo(id,e,ag,attrs1) ∧ wasAttributedTo(id,e′,ag′,attrs2)
⇒ wasAttributedTo(id,e,ag,attrs1∪attrs2) ∧ e=e′ ∧ ag=ag′ -/
def Constraint23attr (W : Structure Attr) : Prop :=
  ∀ (id e ag e' ag' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasAttributedTo id e ag x1) → SatAtom W (.wasAttributedTo id e' ag' x2) →
    SatAtom W (.wasAttributedTo id e ag (x1 ++ x2)) ∧ e = e' ∧ ag = ag'

theorem constraint23attr_sound (W : Structure Attr) : Constraint23attr W := by
  intro id e ag e' ag' x1 x2 h1 h2
  obtain ⟨t, ent, agent, hid, he, hag, hAt, hE, hAg, hatt, hm1⟩ := h1
  obtain ⟨t', ent', agent', hid', he', hag', _, _, _, hatt', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hatt] at hatt'; cases hatt'
  exact ⟨⟨t, ent, agent, hid, he, hag, hAt, hE, hAg, hatt, match_append hm1 hm2⟩,
    he.trans he'.symm, hag.trans hag'.symm⟩

/-- Constraint 23, association: wasAssociatedWith(id,a,ag,pl,attrs1) ∧
wasAssociatedWith(id,a′,ag′,pl′,attrs2) ⇒ wasAssociatedWith(id,a,ag,pl,attrs1∪attrs2) ∧
a=a′ ∧ ag=ag′ ∧ pl=pl′ -/
def Constraint23assoc (W : Structure Attr) : Prop :=
  ∀ (id a ag pl a' ag' pl' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasAssociatedWith id a ag pl x1) → SatAtom W (.wasAssociatedWith id a' ag' pl' x2) →
    SatAtom W (.wasAssociatedWith id a ag pl (x1 ++ x2)) ∧ a = a' ∧ ag = ag' ∧ pl = pl'

theorem constraint23assoc_sound (W : Structure Attr) : Constraint23assoc W := by
  intro id a ag pl a' ag' pl' x1 x2 h1 h2
  obtain ⟨s, act, agent, hid, ha, hag, hAs, hAc, hAg, hpl, hassoc, hm1⟩ := h1
  obtain ⟨s', act', agent', hid', ha', hag', _, _, _, hpl', hassoc', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hassoc] at hassoc'
  have hx := Prod.mk.inj hassoc'
  have hy := Prod.mk.inj hx.2
  refine ⟨⟨s, act, agent, hid, ha, hag, hAs, hAc, hAg, hpl, hassoc, match_append hm1 hm2⟩, ?_, ?_, ?_⟩
  · rw [ha, ha', hy.1]
  · rw [hag, hag', hx.1]
  · exact hy.2

/-- Constraint 23, delegation: actedOnBehalfOf(id,ag2,ag1,a,attrs1) ∧
actedOnBehalfOf(id,ag2′,ag1′,a′,attrs2) ⇒ actedOnBehalfOf(id,ag2,ag1,a,attrs1∪attrs2) ∧
ag1=ag1′ ∧ ag2=ag2′ ∧ a=a′ -/
def Constraint23deleg (W : Structure Attr) : Prop :=
  ∀ (id ag2 ag1 a ag2' ag1' a' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.actedOnBehalfOf id ag2 ag1 a x1) → SatAtom W (.actedOnBehalfOf id ag2' ag1' a' x2) →
    SatAtom W (.actedOnBehalfOf id ag2 ag1 a (x1 ++ x2)) ∧ ag1 = ag1' ∧ ag2 = ag2' ∧ a = a'

theorem constraint23deleg_sound (W : Structure Attr) : Constraint23deleg W := by
  intro id ag2 ag1 a ag2' ag1' a' x1 x2 h1 h2
  obtain ⟨d, b2, b1, act, hid, h2a, h1a, ha, hD, hA, hB1, hB2, hact, hm1⟩ := h1
  obtain ⟨d', b2', b1', act', hid', h2a', h1a', ha', _, _, _, _, hact', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hact] at hact'; cases hact'
  exact ⟨⟨d, b2, b1, act, hid, h2a, h1a, ha, hD, hA, hB1, hB2, hact, match_append hm1 hm2⟩,
    h1a.trans h1a'.symm, h2a.trans h2a'.symm, ha.trans ha'.symm⟩

/-- Constraint 23, influence: wasInfluencedBy(id,o2,o1,attrs1) ∧ wasInfluencedBy(id,o2′,o1′,attrs2)
⇒ wasInfluencedBy(id,o2,o1,attrs1∪attrs2) ∧ o1=o1′ ∧ o2=o2′ (the printed hypothesis has o2′,o1′
in both atoms and the conclusion the unprimed o2,o1) -/
def Constraint23infl (W : Structure Attr) : Prop :=
  ∀ (id o2 o1 o2' o1' : Option W.D) (x1 x2 : Attrs W),
    SatAtom W (.wasInfluencedBy id o2 o1 x1) → SatAtom W (.wasInfluencedBy id o2' o1' x2) →
    SatAtom W (.wasInfluencedBy id o2 o1 (x1 ++ x2)) ∧ o1 = o1' ∧ o2 = o2'

theorem constraint23infl_sound (W : Structure Attr) : Constraint23infl W := by
  intro id o2 o1 o2' o1' x1 x2 h1 h2
  obtain ⟨inf, b2, b1, hid, h2a, h1a, hI, hB1, hB2, hinf, hm1⟩ := h1
  obtain ⟨inf', b2', b1', hid', h2a', h1a', _, _, _, hinf', hm2⟩ := h2
  rw [hid] at hid'; cases hid'
  rw [hinf] at hinf'; cases hinf'
  exact ⟨⟨inf, b2, b1, hid, h2a, h1a, hI, hB1, hB2, hinf, match_append hm1 hm2⟩,
    h1a.trans h1a'.symm, h2a.trans h2a'.symm⟩

/-- Constraint 23, derivation, for two precise formulas: wasDerivedFrom(id,e2,e1,a,g,u,attrs1) ∧
wasDerivedFrom(id,e2′,e1′,a′,g′,u′,attrs2) ⇒ wasDerivedFrom(id,e2,e1,a,g,u,attrs1∪attrs2) ∧
e1=e1′ ∧ e2=e2′ ∧ a=a′ ∧ g=g′ ∧ u=u′ (the printed hypothesis writes g2,u1 for g,u). -/
def Constraint23derivPrecise (W : Structure Attr) : Prop :=
  ∀ (id e2 e1 a g u e2' e1' a' g' u' : Option W.D) (x1 x2 : Attrs W),
    a ≠ none → a' ≠ none →
    SatAtom W (.wasDerivedFrom id e2 e1 a g u x1) → SatAtom W (.wasDerivedFrom id e2' e1' a' g' u' x2) →
    SatAtom W (.wasDerivedFrom id e2 e1 a g u (x1 ++ x2)) ∧ e1 = e1' ∧ e2 = e2' ∧ a = a' ∧
      g = g' ∧ u = u'

theorem constraint23derivPrecise_sound (W : Structure Attr) : Constraint23derivPrecise W := by
  intro id e2 e1 a g u e2' e1' a' g' u' x1 x2 hna hna' h1 h2
  obtain ⟨d, n2, n1, hid, h2a, h1a, hD, hE1, hE2, hm1, hp1⟩ := h1
  obtain ⟨d', n2', n1', hid', h2a', h1a', _, _, _, hm2, hp2⟩ := h2
  rw [hid] at hid'; cases hid'
  rcases hp1 with ⟨act, gen, use, ha, hg, hu, hAc, hGe, hUs, hpa⟩ | ⟨ha, _, _, _⟩
  · rcases hp2 with ⟨act', gen', use', ha', hg', hu', _, _, _, hpb⟩ | ⟨ha', _, _, _⟩
    · rw [hpa] at hpb
      have h5 := List.cons.inj hpb
      have h4 := List.cons.inj h5.2
      have h3 := List.cons.inj h4.2
      have h2 := List.cons.inj h3.2
      have h1 := List.cons.inj h2.2
      refine ⟨⟨d, n2, n1, hid, h2a, h1a, hD, hE1, hE2, match_append hm1 hm2, Or.inl ⟨act, gen, use, ha, hg, hu, hAc, hGe, hUs, hpa⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1a, h1a', h1.1]
      · rw [h2a, h2a', h5.1]
      · rw [ha, ha', h3.1]
      · rw [hg, hg', h4.1]
      · rw [hu, hu', h2.1]
    · exact absurd ha' hna'
  · exact absurd ha hna

/-- Constraint 23, derivation, mixed case: every precise formula wasDerivedFrom(id,e2,e1,a,g,u,attrs)
implies the imprecise formula wasDerivedFrom(id,e2,e1,−,−,−,[]) for the same id (the path
e2⋅gen⋅act⋅use⋅e1 ends in e2 and e1).  So a precise and an imprecise formula with the same id
can hold together, and then the printed conclusion `a=a′ ∧ g=g′ ∧ u=u′` is false (a denotes an
activity, a′ is ⊥): `constraint23deriv_mixed_not_equal` (Observation 29). -/
theorem derivation_precise_implies_imprecise (W : Structure Attr) (id e2 e1 a g u : Option W.D)
    (x : Attrs W) (ha : a ≠ none) (h : SatAtom W (.wasDerivedFrom id e2 e1 a g u x)) :
    SatAtom W (.wasDerivedFrom id e2 e1 none none none []) := by
  obtain ⟨d, n2, n1, hid, h2a, h1a, hD, hE1, hE2, _, hp⟩ := h
  rcases hp with ⟨act, gen, use, _, _, _, _, _, _, hpa⟩ | ⟨ha', _, _, _⟩
  · exact ⟨d, n2, n1, hid, h2a, h1a, hD, hE1, hE2, match_nil _,
      Or.inr ⟨rfl, rfl, rfl, by simp [pathEnds, hpa]⟩⟩
  · exact absurd ha' ha

theorem constraint23deriv_mixed_not_equal (W : Structure Attr) (a : Option W.D) (h : a ≠ none) :
    ¬ (a = (none : Option W.D)) := h

/-- Constraint 23, derivation, two imprecise formulas. -/
theorem constraint23derivImprecise_sound (W : Structure Attr) (id e2 e1 e2' e1' : Option W.D)
    (x1 x2 : Attrs W) :
    SatAtom W (.wasDerivedFrom id e2 e1 none none none x1) →
    SatAtom W (.wasDerivedFrom id e2' e1' none none none x2) →
    SatAtom W (.wasDerivedFrom id e2 e1 none none none (x1 ++ x2)) ∧ e1 = e1' ∧ e2 = e2' := by
  intro h1 h2
  obtain ⟨d, n2, n1, hid, h2a, h1a, hD, hE1, hE2, hm1, hp1⟩ := h1
  obtain ⟨d', n2', n1', hid', h2a', h1a', _, _, _, hm2, hp2⟩ := h2
  rw [hid] at hid'; cases hid'
  rcases hp1 with ⟨act, _, _, ha, _⟩ | ⟨ha, hg, hu, hp⟩
  · cases ha
  · rcases hp2 with ⟨act', _, _, ha', _⟩ | ⟨ha', hg', hu', hp'⟩
    · cases ha'
    · have hh := hp.1; have hh' := hp'.1
      have hl := hp.2; have hl' := hp'.2
      rw [hh] at hh'; rw [hl] at hl'
      have e2eq := Option.some.inj hh'
      have e1eq := Option.some.inj hl'
      exact ⟨⟨d, n2, n1, hid, h2a, h1a, hD, hE1, hE2, match_append hm1 hm2,
        Or.inr ⟨ha, hg, hu, hp⟩⟩, h1a.trans (by rw [h1a', e1eq]), h2a.trans (by rw [h2a', e2eq])⟩


/-! ## §5.2.3 Constraint 50 (typing), the remaining clauses

"Each typing constraint follows immediately from well-formedness criteria marked [WF] in the
corresponding semantics for formulas." -/

/-- Constraint 50, used and wasGeneratedBy: ⇒ typeOf(a,activity) ∧ typeOf(e,entity) -/
theorem constraint50_used (W : Structure Attr) (u a e t : Option W.D) (x : Attrs W) :
    SatAtom W (.used u a e t x) → SatAtom W (.typeOf a .activity) ∧ SatAtom W (.typeOf e .entity) := by
  rintro ⟨_, act, ent, _, _, ha, he, _, _, hA, hE, _⟩
  exact ⟨⟨act, ha, hA⟩, ⟨ent, he, hE⟩⟩

theorem constraint50_generation (W : Structure Attr) (g e a t : Option W.D) (x : Attrs W) :
    SatAtom W (.wasGeneratedBy g e a t x) →
      SatAtom W (.typeOf a .activity) ∧ SatAtom W (.typeOf e .entity) := by
  rintro ⟨_, ent, act, _, _, he, ha, _, _, hE, hA, _⟩
  exact ⟨⟨act, ha, hA⟩, ⟨ent, he, hE⟩⟩

/-- Constraint 50, wasInformedBy: ⇒ typeOf(a1,activity) ∧ typeOf(a2,activity) (the printed atom has an
extra argument t). -/
theorem constraint50_informed (W : Structure Attr) (i a2 a1 : Option W.D) (x : Attrs W) :
    SatAtom W (.wasInformedBy i a2 a1 x) →
      SatAtom W (.typeOf a1 .activity) ∧ SatAtom W (.typeOf a2 .activity) := by
  rintro ⟨_, act2, act1, _, h2, h1, _, hA1, hA2, _⟩
  exact ⟨⟨act1, h1, hA1⟩, ⟨act2, h2, hA2⟩⟩

/-- Constraint 50, wasStartedBy: ⇒ typeOf(a1,activity) ∧ typeOf(a2,activity) ∧ typeOf(e,entity) -/
theorem constraint50_start (W : Structure Attr) (s a2 e a1 t : Option W.D) (x : Attrs W) :
    SatAtom W (.wasStartedBy s a2 e a1 t x) → SatAtom W (.typeOf a1 .activity) ∧
      SatAtom W (.typeOf a2 .activity) ∧ SatAtom W (.typeOf e .entity) := by
  rintro ⟨_, act2, ent, act1, _, _, h2, he, h1, _, _, hA2, hE, hA1, _⟩
  exact ⟨⟨act1, h1, hA1⟩, ⟨act2, h2, hA2⟩, ⟨ent, he, hE⟩⟩

/-- Constraint 50, wasEndedBy: ⇒ typeOf(a1,activity) ∧ typeOf(a2,activity) ∧ typeOf(e,entity) -/
theorem constraint50_end (W : Structure Attr) (s a2 e a1 t : Option W.D) (x : Attrs W) :
    SatAtom W (.wasEndedBy s a2 e a1 t x) → SatAtom W (.typeOf a1 .activity) ∧
      SatAtom W (.typeOf a2 .activity) ∧ SatAtom W (.typeOf e .entity) := by
  rintro ⟨_, act2, ent, act1, _, _, h2, he, h1, _, _, hA2, hE, hA1, _⟩
  exact ⟨⟨act1, h1, hA1⟩, ⟨act2, h2, hA2⟩, ⟨ent, he, hE⟩⟩

/-- Constraint 50, wasInvalidatedBy: ⇒ typeOf(a,activity) ∧ typeOf(e,entity) -/
theorem constraint50_invalidation (W : Structure Attr) (i e a t : Option W.D) (x : Attrs W) :
    SatAtom W (.wasInvalidatedBy i e a t x) →
      SatAtom W (.typeOf a .activity) ∧ SatAtom W (.typeOf e .entity) := by
  rintro ⟨_, ent, act, _, _, he, ha, _, _, hE, hA, _⟩
  exact ⟨⟨act, ha, hA⟩, ⟨ent, he, hE⟩⟩

/-- Constraint 50, precise derivation: notNull(a) ∧ notNull(g) ∧ notNull(u) ∧
wasDerivedFrom(id,e2,e1,a,g,u,attrs) ⇒ typeOf(e2,entity) ∧ typeOf(e1,entity) ∧ typeOf(a,activity)
(the printed conclusion has typeOf(e1,activity), refuted by `constraint50_derivation_as_printed_fails`;
Observation 22). -/
theorem constraint50_derivation_precise (W : Structure Attr) (id e2 e1 a g u : Option W.D)
    (x : Attrs W) (ha : a ≠ none) :
    SatAtom W (.wasDerivedFrom id e2 e1 a g u x) → SatAtom W (.typeOf e2 .entity) ∧
      SatAtom W (.typeOf e1 .entity) ∧ SatAtom W (.typeOf a .activity) := by
  rintro ⟨_, n2, n1, _, h2, h1, _, hE1, hE2, _, hp⟩
  rcases hp with ⟨act, _, _, ha', _, _, hAc, _, _, _⟩ | ⟨ha', _, _, _⟩
  · exact ⟨⟨n2, h2, hE2⟩, ⟨n1, h1, hE1⟩, ⟨act, ha', hAc⟩⟩
  · exact absurd ha' ha

/-- Constraint 50, imprecise derivation: wasDerivedFrom(id,e2,e1,−,−,−,attrs) ⇒ typeOf(e2,entity) ∧
typeOf(e1,entity) (the printed conclusion has typeOf(e1,activity); Observation 22). -/
theorem constraint50_derivation_imprecise (W : Structure Attr) (id e2 e1 : Option W.D)
    (x : Attrs W) :
    SatAtom W (.wasDerivedFrom id e2 e1 none none none x) →
      SatAtom W (.typeOf e2 .entity) ∧ SatAtom W (.typeOf e1 .entity) := by
  rintro ⟨_, n2, n1, _, h2, h1, _, hE1, hE2, _, _⟩
  exact ⟨⟨n2, h2, hE2⟩, ⟨n1, h1, hE1⟩⟩

/-- Constraint 50, wasAttributedTo: ⇒ typeOf(e,entity) ∧ typeOf(ag,agent) -/
theorem constraint50_attribution (W : Structure Attr) (id e ag : Option W.D) (x : Attrs W) :
    SatAtom W (.wasAttributedTo id e ag x) →
      SatAtom W (.typeOf e .entity) ∧ SatAtom W (.typeOf ag .agent) := by
  rintro ⟨_, ent, agent, _, he, hag, _, hE, hAg, _⟩
  exact ⟨⟨ent, he, hE⟩, ⟨agent, hag, hAg⟩⟩

/-- Constraint 50, wasAssociatedWith with a plan: notNull(pl) ∧ wasAssociatedWith(id,a,ag,pl,attrs) ⇒
typeOf(a,activity) ∧ typeOf(ag,agent) ∧ typeOf(pl,entity); a plan is an entity (Component 4). -/
theorem constraint50_association_plan {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (id a ag pl : Option W.D) (x : Attrs W) (hpl : pl ≠ none) :
    SatAtom W (.wasAssociatedWith id a ag pl x) → SatAtom W (.typeOf a .activity) ∧
      SatAtom W (.typeOf ag .agent) ∧ SatAtom W (.typeOf pl .entity) := by
  rintro ⟨_, act, agent, _, ha, hag, _, hAc, hAg, hP, _, _⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hpl
  exact ⟨⟨act, ha, hAc⟩, ⟨agent, hag, hAg⟩, ⟨p, hp, hW.comps.plans_entities p (hP p hp)⟩⟩

/-- Constraint 50, wasAssociatedWith without a plan: ⇒ typeOf(a,activity) ∧ typeOf(ag,agent) -/
theorem constraint50_association (W : Structure Attr) (id a ag pl : Option W.D) (x : Attrs W) :
    SatAtom W (.wasAssociatedWith id a ag pl x) →
      SatAtom W (.typeOf a .activity) ∧ SatAtom W (.typeOf ag .agent) := by
  rintro ⟨_, act, agent, _, ha, hag, _, hAc, hAg, _, _, _⟩
  exact ⟨⟨act, ha, hAc⟩, ⟨agent, hag, hAg⟩⟩

/-- Constraint 50, actedOnBehalfOf: ⇒ typeOf(ag2,agent) ∧ typeOf(ag1,agent) ∧ typeOf(a,activity) -/
theorem constraint50_delegation (W : Structure Attr) (id ag2 ag1 a : Option W.D) (x : Attrs W) :
    SatAtom W (.actedOnBehalfOf id ag2 ag1 a x) → SatAtom W (.typeOf ag2 .agent) ∧
      SatAtom W (.typeOf ag1 .agent) ∧ SatAtom W (.typeOf a .activity) := by
  rintro ⟨_, b2, b1, act, _, h2, h1, ha, _, hAc, hB1, hB2, _, _⟩
  exact ⟨⟨b2, h2, hB2⟩, ⟨b1, h1, hB1⟩, ⟨act, ha, hAc⟩⟩

/-- Constraint 50, alternateOf and specializationOf: ⇒ typeOf(e2,entity) ∧ typeOf(e1,entity) -/
theorem constraint50_alternate (W : Structure Attr) (e2 e1 : Option W.D) :
    SatAtom W (.alternateOf e2 e1) → SatAtom W (.typeOf e2 .entity) ∧ SatAtom W (.typeOf e1 .entity) := by
  rintro ⟨n2, n1, h2, h1, hE2, hE1, _⟩
  exact ⟨⟨n2, h2, hE2⟩, ⟨n1, h1, hE1⟩⟩

theorem constraint50_specialization (W : Structure Attr) (e2 e1 : Option W.D) :
    SatAtom W (.specializationOf e2 e1) →
      SatAtom W (.typeOf e2 .entity) ∧ SatAtom W (.typeOf e1 .entity) := by
  rintro ⟨n2, n1, h2, h1, hE2, hE1, _⟩
  exact ⟨⟨n2, h2, hE2⟩, ⟨n1, h1, hE1⟩⟩

/-- Constraint 50, empty collection: entity(c,[prov:type=prov:emptyCollection]) ⇒ typeOf(c,entity) ∧
typeOf(c,Collection) ∧ typeOf(c,EmptyCollection); "The final constraint requires Axiom 36." -/
theorem constraint50_empty_collection {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) (c : Option W.D) :
    SatAtom W (.entity c [(R.provType, some R.provEmptyCollection)]) →
      SatAtom W (.typeOf c .entity) ∧ SatAtom W (.typeOf c .collection) ∧
        SatAtom W (.typeOf c .emptyCollection) := by
  rintro ⟨ent, hc, hE, hm⟩
  obtain ⟨v, hv, hval⟩ := hm (R.provType, some R.provEmptyCollection) (List.mem_singleton.mpr rfl)
  have hv' : v = R.provEmptyCollection := (Option.some.inj hv).symm
  rw [hv'] at hval
  obtain ⟨hC, hmem⟩ := hW.axioms.ax36 ent hE hval
  exact ⟨⟨ent, hc, hE⟩, ⟨ent, hc, hC⟩, ⟨ent, hc, hC, hmem⟩⟩

/-! ## §5.2.4 Constraints 53 and 54 for every pair of relation names -/

/-- The relation names of Constraints 53 and 54 (`influence` is the generic wasInfluencedBy, which
Constraint 54 lists but Constraint 53 excludes: "generic influences are allowed to overlap with
more specific kinds of influence"). -/
inductive Rel where
  | used | generation | invalidation | start | «end» | informed | attributed | associated
  | delegated | influence
  deriving DecidableEq

/-- A formula built from relation `r` with identifier `id` holds (any other arguments). -/
def relSat (W : Structure Attr) : Rel → Option W.D → Prop
  | .used, id => ∃ a e t x, SatAtom W (.used id a e t x)
  | .generation, id => ∃ e a t x, SatAtom W (.wasGeneratedBy id e a t x)
  | .invalidation, id => ∃ e a t x, SatAtom W (.wasInvalidatedBy id e a t x)
  | .start, id => ∃ a2 e a1 t x, SatAtom W (.wasStartedBy id a2 e a1 t x)
  | .«end», id => ∃ a2 e a1 t x, SatAtom W (.wasEndedBy id a2 e a1 t x)
  | .informed, id => ∃ a2 a1 x, SatAtom W (.wasInformedBy id a2 a1 x)
  | .attributed, id => ∃ e ag x, SatAtom W (.wasAttributedTo id e ag x)
  | .associated, id => ∃ a ag pl x, SatAtom W (.wasAssociatedWith id a ag pl x)
  | .delegated, id => ∃ ag2 ag1 a x, SatAtom W (.actedOnBehalfOf id ag2 ag1 a x)
  | .influence, id => ∃ o2 o1 x, SatAtom W (.wasInfluencedBy id o2 o1 x)

/-- Each relation's identifier denotes an element of the matching set. -/
def Rel.kind (W : Structure Attr) : Rel → W.D → Prop
  | .used => W.Usages
  | .generation => W.Generations
  | .invalidation => W.Invalidations
  | .start => W.Starts
  | .«end» => W.Ends
  | .informed => W.Communications
  | .attributed => W.Attributions
  | .associated => W.Associations
  | .delegated => W.Delegations
  | .influence => W.Influences

theorem relSat_kind {W : Structure Attr} {r : Rel} {id : Option W.D} (h : relSat W r id) :
    ∃ x, id = some x ∧ r.kind W x := by
  cases r <;> simp only [relSat] at h <;> simp only [Rel.kind]
  · obtain ⟨a, e, t, x, evt, _, _, _, hid, _, _, _, hU, _⟩ := h; exact ⟨evt, hid, hU⟩
  · obtain ⟨e, a, t, x, evt, _, _, _, hid, _, _, _, hG, _⟩ := h; exact ⟨evt, hid, hG⟩
  · obtain ⟨e, a, t, x, evt, _, _, _, hid, _, _, _, hI, _⟩ := h; exact ⟨evt, hid, hI⟩
  · obtain ⟨a2, e, a1, t, x, evt, _, _, _, _, hid, _, _, _, _, hS, _⟩ := h; exact ⟨evt, hid, hS⟩
  · obtain ⟨a2, e, a1, t, x, evt, _, _, _, _, hid, _, _, _, _, hE, _⟩ := h; exact ⟨evt, hid, hE⟩
  · obtain ⟨a2, a1, x, c, _, _, hid, _, _, hC, _⟩ := h; exact ⟨c, hid, hC⟩
  · obtain ⟨e, ag, x, c, _, _, hid, _, _, hA, _⟩ := h; exact ⟨c, hid, hA⟩
  · obtain ⟨a, ag, pl, x, c, _, _, hid, _, _, hA, _⟩ := h; exact ⟨c, hid, hA⟩
  · obtain ⟨ag2, ag1, a, x, c, _, _, _, hid, _, _, _, hD, _⟩ := h; exact ⟨c, hid, hD⟩
  · obtain ⟨o2, o1, x, c, _, _, hid, _, _, hI, _⟩ := h; exact ⟨c, hid, hI⟩


/-- Different relation names (other than the generic `influence`) have disjoint sets: events by
Component 9, the other four kinds by Component 8. -/
theorem rel_kinds_disjoint {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) {r s : Rel} (hr : r ≠ .influence) (hs : s ≠ .influence)
    (hne : r ≠ s) {x : W.D} (h1 : r.kind W x) (h2 : s.kind W x) : False := by
  have e1 : W.Starts x → W.Events x := start_event hW
  have e2 : W.Ends x → W.Events x := end_event hW
  have e3 : W.Generations x → W.Events x := gen_event hW
  have e4 : W.Usages x → W.Events x := use_event hW
  have e5 : W.Invalidations x → W.Events x := inv_event hW
  cases r <;> cases s <;> simp only [Rel.kind] at h1 h2 <;>
    first
    | exact absurd rfl hne
    | exact absurd rfl hr
    | exact absurd rfl hs
    | (apply hW.comps.event_kinds_disjoint x; simp [h1, h2]; done)
    | (apply hW.comps.kinds_disjoint x; simp_all; done)

/-- Constraint 53 (impossible-property-overlap): "For each r and s∈{used,wasGeneratedBy,
wasInvalidatedBy,wasStartedBy,wasEndedBy,wasInformedBy,wasAttributedTo,wasAssociatedWith,
actedOnBehalfOf} such that r and s are different relation names, ∀id,a1,…,am,b1,…,bn.
r(id,a1,…,am)∧s(id,b1,…,bn)⇒False". -/
def Constraint53 (W : Structure Attr) : Prop :=
  ∀ (r s : Rel), r ≠ .influence → s ≠ .influence → r ≠ s →
    ∀ id : Option W.D, relSat W r id → relSat W s id → False

/-- "This follows from the assumption that the different kinds of influences are disjoint sets,
characterized by their types." -/
theorem constraint53_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint53 W := by
  intro r s hr hs hne id h1 h2
  obtain ⟨x, hx, hk1⟩ := relSat_kind h1
  obtain ⟨y, hy, hk2⟩ := relSat_kind h2
  rw [hx] at hy; cases hy
  exact rel_kinds_disjoint hW hr hs hne hk1 hk2

/-- The object kinds `p` of Constraint 54. -/
inductive ObjKind where
  | entity | activity | agent
  deriving DecidableEq

/-- A formula p(id,a1,…,am) holds (any other arguments). -/
def objSat (W : Structure Attr) : ObjKind → Option W.D → Prop
  | .entity, id => ∃ x, SatAtom W (.entity id x)
  | .activity, id => ∃ st et x, SatAtom W (.activity id st et x)
  | .agent, id => ∃ x, SatAtom W (.agent id x)

/-- Constraint 54 (impossible-object-property-overlap): "For each p∈{entity,activity,agent} and
each r∈{used,wasGeneratedBy,wasInvalidatedBy,wasStartedBy,wasEndedBy,wasInformedBy,wasAttributedTo,
wasAssociatedWith,actedOnBehalfOf,wasInfluencedBy}, ∀id,a1,…,am,b1,…,bn. p(id,a1,…,am)∧
r(id,b1,…,bn)⇒False". -/
def Constraint54 (W : Structure Attr) : Prop :=
  ∀ (p : ObjKind) (r : Rel) (id : Option W.D), objSat W p id → relSat W r id → False

/-- "This follows from the assumption that influences are distinct from other objects (entities,
activities or agents)." -/
theorem constraint54_sound {W : Structure Attr} {R : Reserved Attr W.D}
    (hW : IsPROVStructure W R) : Constraint54 W := by
  intro p r id hp hr
  obtain ⟨x, hx, hk⟩ := relSat_kind hr
  have hinf : W.Influences x := by
    cases r <;> simp only [Rel.kind] at hk
    · exact event_influence hW (use_event hW hk)
    · exact event_influence hW (gen_event hW hk)
    · exact event_influence hW (inv_event hW hk)
    · exact event_influence hW (start_event hW hk)
    · exact event_influence hW (end_event hW hk)
    · exact hW.comps.communications_influences x hk
    · exact hW.comps.attributions_influences x hk
    · exact hW.comps.associations_influences x hk
    · exact hW.comps.delegations_influences x hk
    · exact hk
  cases p
  · obtain ⟨a, y, hy, hE, _⟩ := hp
    rw [hx] at hy; cases hy
    exact hW.comps.influences_disjoint _ hinf (Or.inl hE)
  · obtain ⟨st, et, a, y, _, _, hy, _, _, hA, _⟩ := hp
    rw [hx] at hy; cases hy
    exact hW.comps.influences_disjoint _ hinf (Or.inr (Or.inl hA))
  · obtain ⟨a, y, hy, hAg, _⟩ := hp
    rw [hx] at hy; cases hy
    exact hW.comps.influences_disjoint _ hinf (Or.inr (Or.inr hAg))

end Owl2Verify.SemWeb.Full.ProvN.Sem
