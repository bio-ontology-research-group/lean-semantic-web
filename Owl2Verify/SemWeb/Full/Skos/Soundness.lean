import Owl2Verify.SemWeb.Full.Skos.Rules

/-!
  Owl2Verify.SemWeb.Full.Skos.Soundness
  Soundness of the forward-chaining procedure of `Rules`: every triple of the closure holds in
  every interpretation of the data model that satisfies the graph (`closure_sound`), hence
  membership in the closure proves entailment (`entails_of_mem_closure`) and a clash in the
  closure proves inconsistency (`not_consistent_of_clashes`).
-/

namespace Owl2Verify.SemWeb.Full.Skos

variable {Res : Type} {I : Interp Res} {A : Nat → Res}

/-- All triples of the graph are true under `I` and `A`. -/
def Sound (I : Interp Res) (A : Nat → Res) (g : Graph) : Prop := ∀ t ∈ g, I.holdsT A t

theorem holdsT_of_pred {t : Triple} {p : Voc} (h : t.p = p.term) (ht : I.holdsT A t) :
    I.ext (I.iV p) (I.iT A t.s) (I.iT A t.o) := by
  unfold Interp.holdsT at ht
  rw [h] at ht
  exact ht

theorem Sound.mono {g g' : Graph} (h : Sound I A g') (hs : g ⊆ g') : Sound I A g :=
  fun t ht => h t (hs ht)

/-! ## Soundness of the individual rules -/

theorem rSub_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rSub ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at hu hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht)
  have h2 := holdsT_of_pred (p := .rdfs .subPropertyOf) hu.2 (hall u hu.1)
  rw [hc] at h2
  exact hB.subProp _ _ h2 _ _ h1

theorem rSubClass_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rSubClass ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at ht hu hc
  have h1 := holdsT_of_pred (p := .rdf .type) ht.2 (hall t (List.mem_append_right _ ht.1))
  have h2 := holdsT_of_pred (p := .rdfs .subClassOf) hu.2 (hall u hu.1)
  rw [hc] at h2
  exact hB.subClass _ _ h2 _ h1

theorem rDom_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rDom ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at hu hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht)
  have h2 := holdsT_of_pred (p := .rdfs .domain) hu.2 (hall u hu.1)
  rw [hc] at h2
  exact hB.domain _ _ h2 _ _ h1

theorem rRng_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rRng ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at hu hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht)
  have h2 := holdsT_of_pred (p := .rdfs .range) hu.2 (hall u hu.1)
  rw [hc] at h2
  exact hB.range _ _ h2 _ _ h1

theorem rInv1_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rInv1 ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at hu hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht)
  have h2 := holdsT_of_pred (p := .owl .inverseOf) hu.2 (hall u hu.1)
  rw [hc] at h2
  exact (hB.inverse _ _ h2 _ _).1 h1

theorem rInv2_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rInv2 ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at hu hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht)
  have h2 := holdsT_of_pred (p := .owl .inverseOf) hu.2 (hall u hu.1)
  rw [hc] at h2
  exact (hB.inverse _ _ h2 _ _).2 h1

theorem rSym_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rSym ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, decide_eq_true_eq] at hu hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht)
  have h2 := holdsT_of_pred (p := .rdf .type) hu.2.1 (hall u hu.1)
  rw [hc] at h2
  have h3 : I.inst (I.iT A t.p) (I.iV (.owl .SymmetricProperty)) := by
    rw [hu.2.2] at h2; exact h2
  exact hB.symmetric _ h3 _ _ h1

theorem rTrans_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rTrans ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, decide_eq_true_eq] at ht hc
  have h1 : I.holdsT A t := hall t (List.mem_append_right _ ht.1)
  have h3 : I.inst (I.iT A t.p) (I.iV (.owl .TransitiveProperty)) := by
    have hmem := ht.2
    unfold transProps at hmem
    obtain ⟨d, hd, hds⟩ := List.mem_map.1 hmem
    simp only [List.mem_filter, decide_eq_true_eq] at hd
    have := holdsT_of_pred (p := .rdf .type) hd.2.1 (hall d hd.1)
    rw [hds, hd.2.2] at this
    exact this
  have h2 : I.holdsT A u := hall u hu
  unfold Interp.holdsT at h2
  rw [hc.1, hc.2] at h2
  exact hB.transitive _ h3 _ _ _ h1 h2

theorem rDisjSym_sound (hB : BaseSem I) {g : Graph} (hall : Sound I A g) :
    Sound I A (rDisjSym g) := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at ht
  have h1 := holdsT_of_pred (p := .owl .disjointWith) ht.2 (hall t ht.1)
  exact hB.disjointSymm _ _ h1

theorem rSameSym_sound (hB : BaseSem I) {g : Graph} (hall : Sound I A g) :
    Sound I A (rSameSym g) := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at ht
  have h1 := holdsT_of_pred (p := .owl .sameAs) ht.2 (hall t ht.1)
  exact hB.sameAsSymm _ _ h1

theorem rSameS_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rSameS ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at ht hc
  have h1 := holdsT_of_pred (p := .owl .sameAs) ht.2 (hall t (List.mem_append_right _ ht.1))
  have e := hB.sameAs _ _ h1
  have h2 : I.holdsT A u := hall u hu
  unfold Interp.holdsT at h2 ⊢
  rw [hc, e] at h2
  exact h2

theorem rSameO_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rSameO ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at ht hc
  have h1 := holdsT_of_pred (p := .owl .sameAs) ht.2 (hall t (List.mem_append_right _ ht.1))
  have e := hB.sameAs _ _ h1
  have h2 : I.holdsT A u := hall u hu
  unfold Interp.holdsT at h2 ⊢
  rw [hc, e] at h2
  exact h2

theorem rSameP_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (rSameP ax g) := by
  intro r hr
  obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
  simp only [List.mem_filter, isP, decide_eq_true_eq] at ht hc
  have h1 := holdsT_of_pred (p := .owl .sameAs) ht.2 (hall t (List.mem_append_right _ ht.1))
  have e := hB.sameAs _ _ h1
  have h2 : I.holdsT A u := hall u hu
  unfold Interp.holdsT at h2 ⊢
  rw [hc, e] at h2
  exact h2

theorem baseRules_sound (hB : BaseSem I) {ax g : Graph} (hall : Sound I A (ax ++ g)) :
    Sound I A (baseRules ax g) := by
  have hg : Sound I A g := hall.mono (fun _ h => List.mem_append_right _ h)
  intro r hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatten.1 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rSub_sound hB hall r hr
  · exact rSubClass_sound hB hall r hr
  · exact rDom_sound hB hall r hr
  · exact rRng_sound hB hall r hr
  · exact rInv1_sound hB hall r hr
  · exact rInv2_sound hB hall r hr
  · exact rSym_sound hB hall r hr
  · exact rTrans_sound hB hall r hr
  · exact rDisjSym_sound hB hg r hr
  · exact rSameSym_sound hB hg r hr
  · exact rSameS_sound hB hall r hr
  · exact rSameO_sound hB hall r hr
  · exact rSameP_sound hB hall r hr

theorem rChain_sound {axs : List Axiom} (hax : ∀ a ∈ axs, a.holds I) {g : Graph}
    (hall : Sound I A g) : Sound I A (rChain axs g) := by
  intro r hr
  simp only [rChain, List.mem_flatMap] at hr
  obtain ⟨a, ha, hr⟩ := hr
  have hh := hax a ha
  cases a with
  | chain p q s =>
    obtain ⟨t, ht, u, hu, hc, rfl⟩ := mem_rule2.1 hr
    simp only [List.mem_filter, isP, decide_eq_true_eq] at ht hu hc
    have h1 := holdsT_of_pred ht.2 (hall t ht.1)
    have h2 := holdsT_of_pred hu.2 (hall u hu.1)
    rw [hc] at h2
    exact hh _ _ _ h1 h2
  | triple _ _ _ => simp at hr
  | rangeUnion _ _ _ => simp at hr
  | rangePlain _ => simp at hr
  | disjointProps _ _ => simp at hr
  | prefLabelOnePerTag => simp at hr
  | prefLabelOnePerTagPrinted => simp at hr
  | memberListItems => simp at hr
  | exactlyOne _ _ => simp at hr

theorem lpairs_sound {g : Graph} (hall : Sound I A g) :
    ∀ n, ∀ pr ∈ lpairs g n, ∃ l0, I.ext (I.iV (.skos .memberList)) (I.iT A pr.1) (I.iT A l0) ∧
      RTC (fun a b => I.ext (I.iV (.rdf .rest)) a b) (I.iT A l0) (I.iT A pr.2) := by
  intro n
  induction n with
  | zero =>
    intro pr hpr
    simp only [lpairs, lpInit, List.mem_map, List.mem_filter, isP, decide_eq_true_eq] at hpr
    obtain ⟨t, ht, rfl⟩ := hpr
    exact ⟨t.o, holdsT_of_pred (p := .skos .memberList) ht.2 (hall t ht.1), RTC.refl _⟩
  | succ n ih =>
    intro pr hpr
    simp only [lpairs, lpStep, mem_union, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hpr
    rcases hpr with hpr | ⟨pr', hpr', t, ht, rfl⟩
    · exact ih pr hpr
    · obtain ⟨l0, h0, hR⟩ := ih pr' hpr'
      refine ⟨l0, h0, RTC.tail hR ?_⟩
      have h1 := holdsT_of_pred (p := .rdf .rest) ht.2.1 (hall t ht.1)
      rw [ht.2.2] at h1
      exact h1

theorem rList_sound {axs : List Axiom} (hax : ∀ a ∈ axs, a.holds I) {g : Graph}
    (hall : Sound I A g) : Sound I A (rList axs g) := by
  intro r hr
  unfold rList at hr
  split at hr
  · rename_i hm
    have h36 := hax _ hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
    obtain ⟨pr, hpr, t, ht, rfl⟩ := hr
    obtain ⟨l0, h0, hR⟩ := lpairs_sound hall _ pr hpr
    have h1 := holdsT_of_pred (p := .rdf .first) ht.2.1 (hall t ht.1)
    rw [ht.2.2] at h1
    exact h36 _ _ _ h0 ⟨_, hR, h1⟩
  · simp at hr

theorem step_sound {stmts : List Statement} (hM : DataModel I stmts) {ax g : Graph}
    (hall : Sound I A (ax ++ g)) : Sound I A (step (axiomsOf stmts) ax g) := by
  have hax : ∀ a ∈ axiomsOf stmts, a.holds I := fun a ha => by
    obtain ⟨s, hs, ha'⟩ := mem_axiomsOf.1 ha
    exact hM.holds s hs a ha'
  intro r hr
  simp only [step, mem_union, List.mem_append] at hr
  rcases hr with hr | (hr | hr) | hr
  · exact hall r (List.mem_append_right _ hr)
  · exact baseRules_sound hM.base hall r hr
  · exact rChain_sound hax hall r hr
  · exact rList_sound hax hall r hr

theorem iter_sound {stmts : List Statement} (hM : DataModel I stmts) {ax : Graph}
    (hax : Sound I A ax) : ∀ (n : Nat) (g : Graph), Sound I A g →
      Sound I A (iter (step (axiomsOf stmts) ax) n g) := by
  intro n
  induction n with
  | zero => intro g hg; exact hg
  | succ n ih =>
    intro g hg
    apply ih
    apply step_sound hM
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hax t h
    · exact hg t h

/-- The statements that are RDF triples hold in every interpretation of the data model. -/
theorem tripleGraph_sound {stmts : List Statement} (hM : DataModel I stmts) :
    Sound I A (tripleGraph (axiomsOf stmts)) := by
  intro t ht
  simp only [tripleGraph, List.mem_filterMap] at ht
  obtain ⟨a, ha, h⟩ := ht
  obtain ⟨s, hs, ha'⟩ := mem_axiomsOf.1 ha
  cases a with
  | triple x p o =>
    simp at h
    subst h
    exact hM.holds s hs _ ha'
  | _ => simp at h

/-- Soundness of the closure: every triple of `closure stmts fuel g` holds in every
    interpretation of the data model that satisfies `g` (with the same blank node
    mapping). -/
theorem closure_sound {stmts : List Statement} (hM : DataModel I stmts) {g : Graph}
    (hg : Sound I A g) (fuel : Nat) : Sound I A (closure stmts fuel g) := by
  unfold closure
  have hax := tripleGraph_sound (A := A) hM
  intro t ht
  rcases mem_union.1 ht with h | h
  · exact hax t h
  · refine iter_sound hM hax fuel _ ?_ t h
    intro t ht
    rcases mem_union.1 ht with h | h
    · exact hg t h
    · exact rDisjSym_sound hM.base hax t h

/-! ## Entailment by membership in the closure -/

/-- Substitution of blank nodes. -/
def Term.subst (σ : Nat → Term) : Term → Term
  | .bnode n => σ n
  | t => t

def Triple.subst (σ : Nat → Term) (t : Triple) : Triple :=
  ⟨t.s.subst σ, t.p.subst σ, t.o.subst σ⟩

theorem iT_subst (I : Interp Res) (A : Nat → Res) (σ : Nat → Term) (x : Term) :
    I.iT A (x.subst σ) = I.iT (fun n => I.iT A (σ n)) x := by
  cases x <;> rfl

theorem holdsT_subst (I : Interp Res) (A : Nat → Res) (σ : Nat → Term) (t : Triple) :
    I.holdsT A (t.subst σ) ↔ I.holdsT (fun n => I.iT A (σ n)) t := by
  unfold Interp.holdsT Triple.subst
  simp only [iT_subst]

/-- If every triple of `h`, after replacing blank nodes by terms (`σ`), is in the closure of
    `g`, then `g` entails `h`. -/
theorem entails_of_closure_subst {stmts : List Statement} {g h : Graph} (fuel : Nat)
    (σ : Nat → Term) (hm : ∀ t ∈ h, t.subst σ ∈ closure stmts fuel g) :
    EntailsWrt stmts g h := by
  intro R I hI ⟨A, hA⟩
  have hs := closure_sound hI hA fuel
  exact ⟨fun n => I.iT A (σ n), fun t ht => (holdsT_subst I A σ t).1 (hs _ (hm t ht))⟩

theorem Term.subst_bnode (t : Term) : t.subst Term.bnode = t := by cases t <;> rfl

theorem Triple.subst_bnode (t : Triple) : t.subst Term.bnode = t := by
  cases t; simp [Triple.subst, Term.subst_bnode]

/-- Entailment of a graph all of whose triples are in the closure. -/
theorem entails_of_mem_closure {stmts : List Statement} {g h : Graph} (fuel : Nat)
    (hm : ∀ t ∈ h, t ∈ closure stmts fuel g) : EntailsWrt stmts g h :=
  entails_of_closure_subst fuel Term.bnode (fun t ht => by rw [Triple.subst_bnode]; exact hm t ht)

/-! ## Clashes (sound inconsistency detection) -/

theorem defDistinct_sound (I : Interp Res) (A : Nat → Res) {a b : Term}
    (h : a.defDistinct b = true) : I.iT A a ≠ I.iT A b := by
  cases a <;> cases b <;> simp [Term.defDistinct] at h <;> intro e
  · rename_i l g l' g'
    obtain ⟨h1, h2⟩ := I.iPlain_inj _ _ _ _ e
    simp [h1, h2] at h
  · exact I.plain_ne_typed _ _ _ _ e
  · exact I.plain_ne_typed _ _ _ _ e.symm

/-- Clash of one statement: a configuration of triples that no interpretation of the statement
    can satisfy. -/
def Axiom.Clash (c : Graph) : Axiom → Prop
  | .triple _ _ _ => False
  | .rangeUnion _ _ _ => False
  | .rangePlain p => ∃ t ∈ c, t.p = p.term ∧ t.o.isTyped = true
  | .disjointProps p q => ∃ t ∈ c, t.p = p.term ∧ (⟨t.s, q.term, t.o⟩ : Triple) ∈ c
  | .prefLabelOnePerTag =>
      ∃ t ∈ c, t.p = T.pref ∧ t.o.langOf.isSome = true ∧
        ∃ u ∈ c, u.p = T.pref ∧ t.s = u.s ∧ t.o.langKey = u.o.langKey ∧
          t.o.defDistinct u.o = true
  | .prefLabelOnePerTagPrinted =>
      ∃ t ∈ c, t.p = T.pref ∧ t.o.hasTag = true ∧
        ∃ u ∈ c, u.p = T.pref ∧ t.s = u.s ∧ t.o.langKey = u.o.langKey ∧
          t.o.defDistinct u.o = true
  | .memberListItems => False
  | .exactlyOne cl p =>
      ∃ t ∈ c, t.p = T.type ∧ t.o = cl.term ∧ ∃ u ∈ c, u.s = t.s ∧ u.p = p.term ∧
        ∃ w ∈ c, w.s = t.s ∧ w.p = p.term ∧ u.o.defDistinct w.o = true
  | .chain _ _ _ => False

instance (c : Graph) (a : Axiom) : Decidable (a.Clash c) := by
  cases a <;> simp only [Axiom.Clash] <;> infer_instance

/-- Clashes that come from the RDFS/OWL meaning of the vocabulary: `owl:disjointWith`,
    `owl:sameAs` between certainly different resources, `owl:differentFrom` of a resource
    with itself, and a functional property with certainly different values. -/
def BaseClash (c : Graph) : Prop :=
  (∃ t ∈ c, t.p = T.disjointWith ∧ ∃ u ∈ c, u.p = T.type ∧ u.o = t.s ∧
      (⟨u.s, T.type, t.o⟩ : Triple) ∈ c) ∨
  (∃ t ∈ c, t.p = T.sameAs ∧ t.s.defDistinct t.o = true) ∨
  (∃ t ∈ c, t.p = T.differentFrom ∧ t.s = t.o) ∨
  (∃ t ∈ c, t.p = T.type ∧ t.o = T.funcProp ∧ ∃ u ∈ c, u.p = t.s ∧
      ∃ w ∈ c, w.p = t.s ∧ u.s = w.s ∧ u.o.defDistinct w.o = true)

instance (c : Graph) : Decidable (BaseClash c) := by
  unfold BaseClash; infer_instance

/-- The graph `c` contains a clash with the data model `stmts`. -/
def Clashes (stmts : List Statement) (c : Graph) : Prop :=
  BaseClash c ∨ ∃ a ∈ axiomsOf stmts, a.Clash c

instance (stmts : List Statement) (c : Graph) : Decidable (Clashes stmts c) := by
  unfold Clashes; infer_instance

theorem baseClash_false (hB : BaseSem I) {c : Graph} (hc : Sound I A c) : ¬ BaseClash c := by
  rintro (⟨t, ht, hp, u, hu, hup, huo, hw⟩ | ⟨t, ht, hp, hd⟩ | ⟨t, ht, hp, he⟩ |
    ⟨t, ht, hp, ho, u, hu, hup, w, hw, hwp, hus, hd⟩)
  · have h1 := holdsT_of_pred (p := .owl .disjointWith) hp (hc t ht)
    have h2 := holdsT_of_pred (p := .rdf .type) hup (hc u hu)
    have h3 := holdsT_of_pred (p := .rdf .type) (t := ⟨u.s, T.type, t.o⟩) rfl (hc _ hw)
    rw [huo] at h2
    exact hB.disjointWith _ _ h1 (I.iT A u.s) ⟨h2, h3⟩
  · exact defDistinct_sound I A hd (hB.sameAs _ _ (holdsT_of_pred (p := .owl .sameAs) hp (hc t ht)))
  · exact hB.differentFrom _ _ (holdsT_of_pred (p := .owl .differentFrom) hp (hc t ht))
      (by rw [he])
  · have h1 : I.inst (I.iT A t.s) (I.iV (.owl .FunctionalProperty)) := by
      have := holdsT_of_pred (p := .rdf .type) hp (hc t ht)
      rw [ho] at this; exact this
    have h2 : I.holdsT A u := hc u hu
    have h3 : I.holdsT A w := hc w hw
    unfold Interp.holdsT at h2 h3
    rw [hup] at h2
    rw [hwp, ← hus] at h3
    exact defDistinct_sound I A hd (hB.functional _ h1 _ _ _ h2 h3)

theorem axiomClash_false {a : Axiom} (hI : a.holds I) {c : Graph}
    (hc : Sound I A c) : ¬ a.Clash c := by
  cases a with
  | triple => intro h; exact h
  | rangeUnion => intro h; exact h
  | memberListItems => intro h; exact h
  | chain => intro h; exact h
  | rangePlain p =>
    rintro ⟨t, ht, hp, hty⟩
    have h1 := holdsT_of_pred hp (hc t ht)
    obtain ⟨l, g, e⟩ := hI _ _ h1
    cases hto : t.o <;> simp [hto, Term.isTyped] at hty
    rw [hto] at e
    exact I.plain_ne_typed l g _ _ e.symm
  | disjointProps p q =>
    rintro ⟨t, ht, hp, hq⟩
    exact hI (I.iT A t.s) (I.iT A t.o) ⟨holdsT_of_pred hp (hc t ht), holdsT_of_pred (t := ⟨t.s, q.term, t.o⟩) rfl (hc _ hq)⟩
  | prefLabelOnePerTag =>
    rintro ⟨t, ht, htp, _, u, hu, hup, hs, hl, hd⟩
    have h1 := holdsT_of_pred (p := .skos .prefLabel) htp (hc t ht)
    have h2 := holdsT_of_pred (p := .skos .prefLabel) hup (hc u hu)
    rw [← hs] at h2
    generalize t.o = a at h1 hl hd
    generalize u.o = b at h2 hl hd
    cases a <;> cases b <;> simp [Term.langKey, Term.langOf] at hl <;>
      first | (simp [Term.defDistinct] at hd; done) | skip
    rename_i l g l' g'
    simp only [Interp.iT] at h1 h2
    rw [← I.iPlain_case l' g g' hl] at h2
    have := hI _ _ _ l l' g h1 h2 rfl rfl
    exact defDistinct_sound I A hd (this.trans (I.iPlain_case l' g g' hl))
  | prefLabelOnePerTagPrinted =>
    rintro ⟨t, ht, htp, hsome, u, hu, hup, hs, hl, hd⟩
    have h1 := holdsT_of_pred (p := .skos .prefLabel) htp (hc t ht)
    have h2 := holdsT_of_pred (p := .skos .prefLabel) hup (hc u hu)
    rw [← hs] at h2
    generalize t.o = a at h1 hl hd hsome
    generalize u.o = b at h2 hl hd
    cases a <;> cases b <;> simp [Term.langKey, Term.langOf] at hl <;>
      first | (simp [Term.defDistinct] at hd; done) | (simp [Term.hasTag] at hsome; done) | skip
    rename_i l g l' g'
    cases g with
    | none => simp [Term.hasTag] at hsome
    | some tag =>
    simp only [Interp.iT] at h1 h2
    rw [← I.iPlain_case l' (some tag) g' hl] at h2
    have := hI _ _ _ l l' tag h1 h2 rfl rfl
    exact defDistinct_sound I A hd (this.trans (I.iPlain_case l' (some tag) g' hl))
  | exactlyOne cl p =>
    rintro ⟨t, ht, htp, hto, u, hu, hus, hup, w, hw, hws, hwp, hd⟩
    have h1 : I.inst (I.iT A t.s) (I.iV cl) := by
      have := holdsT_of_pred (p := .rdf .type) htp (hc t ht)
      rw [hto] at this; exact this
    obtain ⟨y, hy, huniq⟩ := hI _ h1
    have h2 := holdsT_of_pred hup (hc u hu)
    have h3 := holdsT_of_pred hwp (hc w hw)
    rw [hus] at h2; rw [hws] at h3
    exact defDistinct_sound I A hd ((huniq _ h2).trans (huniq _ h3).symm)

/-- A term and its abstract-syntax form (tags in lower case) denote the same resource. -/
theorem iT_norm (I : Interp Res) (A : Nat → Res) (x : Term) : I.iT A x.norm = I.iT A x := by
  cases x with
  | plain l g => exact I.iPlain_case l (g.map normTag) g (tagKeyOpt_normTag g)
  | _ => rfl

theorem holdsT_norm (I : Interp Res) (A : Nat → Res) (t : Triple) :
    I.holdsT A t.norm ↔ I.holdsT A t := by
  unfold Interp.holdsT Triple.norm
  simp only [iT_norm]

/-- A clash in the closure of the graph (with language tags normalised to lower case, so that
    literals differing only in the case of the tag are matched) proves inconsistency. -/
theorem not_consistent_of_clashes {stmts : List Statement} {g : Graph} (fuel : Nat)
    (h : Clashes stmts (closure stmts fuel (g.map Triple.norm))) : ¬ ConsistentWrt stmts g := by
  rintro ⟨R, I, hI, A, hA⟩
  have hA' : ∀ t ∈ g.map Triple.norm, I.holdsT A t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact (holdsT_norm I A u).2 (hA u hu)
  have hc := closure_sound hI hA' fuel
  rcases h with h | ⟨a, ha, h⟩
  · exact baseClash_false hI.base hc h
  · obtain ⟨s, hs, ha'⟩ := mem_axiomsOf.1 ha
    exact axiomClash_false (hI.holds s hs a ha') hc h

end Owl2Verify.SemWeb.Full.Skos
