import Owl2Verify.SemWeb.Full.OboGraphs.Owl
/-!
  Owl2Verify.SemWeb.Full.OboGraphs.Proofs

  The OWL mapping of README-owlmapping.md preserves meaning, for every ontology and every
  vocabulary and configuration, provided the node types fit the ontology (`tyFits`):

  * `fromOwl_sound`: every model of the ontology is a model of the graph's OWL reading;
  * `fromOwl_complete`: every model of the graph's OWL reading satisfies every translated
    axiom of the ontology.

  So on the translated axioms the graph and the ontology have the same models; the
  untranslated axioms (second component of `fromOwl`) are exactly what is lost.  Each rule is
  proved separately (`edge_rule`, `lda_rule`, `ens_rule`, `chain_rule`, and the domain / range
  / all-values-from rules inside `dr_sound`, `dr_complete`).
-/

namespace Owl2Verify.SemWeb.Full.OboGraphs

/-- Two axioms have the same models. -/
def SameSat (a b : Axiom) : Prop := ∀ I, a.sat I ↔ b.sat I

theorem SameSat.symm {a b : Axiom} (h : SameSat a b) : SameSat b a := fun I => (h I).symm

/-- Equivalence of two class expressions. -/
theorem sat_eqv2 (I : Interp) (a b : CE) (anns : List Annotation) :
    (Axiom.equivalentClasses [a, b] anns).sat I ↔ ∀ x, a.sem I x ↔ b.sem I x := by
  simp only [Axiom.sat, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h x; exact h a (Or.inl rfl) b (Or.inr rfl) x
  · intro h u hu v hv x
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Iff.rfl
    · exact h x
    · exact (h x).symm
    · exact Iff.rfl

/-! ## Edges -/

theorem builtin_ne {p : String} (h : (!builtinPreds.contains p) = true) :
    p ≠ "is_a" ∧ p ≠ "subPropertyOf" ∧ p ≠ "inverseOf" ∧ p ≠ "type" := by
  simp [builtinPreds] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Each edge rule: the edge's OWL reading has the same models as the source axiom. -/
theorem edge_rule (V : Vocab) (cfg : Config) (ty : String → Option NodeType) (ax : Axiom)
    (e : Edge) (hfit : axFits ty ax = true) (he : edgeOf V cfg ax = some e) :
    ∃ ax', edgeAxiom ty e = some ax' ∧ SameSat ax ax' := by
  unfold edgeOf at he
  split at he
  all_goals try (cases he; exact ⟨_, rfl, fun _ => Iff.rfl⟩)
  all_goals (try split at he)
  all_goals (cases he)
  all_goals
    simp only [axFits, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hfit
    obtain ⟨⟨hp, h1⟩, h2⟩ := hfit
    obtain ⟨n1, n2, n3, n4⟩ := builtin_ne hp
    simp only [edgeAxiom, n1, n2, n3, n4, h1, h2, ite_false, ite_true, Option.some.injEq,
      exists_eq_left', reduceCtorEq]
    try exact fun _ => Iff.rfl

/-- The edge rules always give an edge with a reading (the existence half of `edge_rule`). -/
theorem edge_mem (V : Vocab) (cfg : Config) (ty : String → Option NodeType) (o : Ontology)
    (ax : Axiom) (hax : ax ∈ o.axioms) (hfit : axFits ty ax = true) (e : Edge)
    (he : edgeOf V cfg ax = some e) :
    ∃ ax', ax' ∈ (fromOwl V cfg o).1.axiomsWith ty ∧ SameSat ax ax' := by
  obtain ⟨ax', h1, h2⟩ := edge_rule V cfg ty ax e hfit he
  refine ⟨ax', ?_, h2⟩
  simp only [fromOwl, Graph.axiomsWith, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_filterMap.2
    ⟨e, List.mem_filterMap.2 ⟨ax, hax, he⟩, h1⟩))))

/-! ## Logical definitions -/

/-- Generic: an intersection whose operands are genus / differentia atoms means the same as
the regrouped intersection (genera first). -/
theorem ld_mem (xs : List CE) (h : ∀ c ∈ xs, isLdOperand c = true) (c : CE) :
    c ∈ (xs.filterMap genusOf).map CE.cls ++ (xs.filterMap restrOf).filterMap
      (fun r => match r.propertyId, r.fillerId with
        | some p, some d => some (CE.some (.named p) (.cls d)) | _, _ => none) ↔ c ∈ xs := by
  constructor
  · intro hc
    simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hc
    rcases hc with ⟨g, ⟨y, hy, hg⟩, rfl⟩ | ⟨r, ⟨y, hy, hr⟩, hc⟩
    · cases y <;> simp [genusOf] at hg
      subst hg; exact hy
    · cases y with
      | some p d =>
        cases p <;> cases d <;> simp [restrOf] at hr
        subst hr; simp at hc; subst hc; exact hy
      | _ => simp [restrOf] at hr
  · intro hc
    have hop := h c hc
    simp only [List.mem_append, List.mem_map, List.mem_filterMap]
    cases c with
    | cls g => exact Or.inl ⟨g, ⟨.cls g, hc, rfl⟩, rfl⟩
    | some p d =>
      cases p <;> cases d <;> simp [isLdOperand, genusOf, restrOf] at hop
      exact Or.inr ⟨_, ⟨_, hc, rfl⟩, rfl⟩
    | _ => simp [isLdOperand, genusOf, restrOf] at hop

theorem semAll_congr (I : Interp) (xs ys : List CE) (h : ∀ c, c ∈ ys ↔ c ∈ xs) (x : I.Δ) :
    CE.semAll I xs x ↔ CE.semAll I ys x := by
  rw [CE.semAll_iff, CE.semAll_iff]
  constructor
  · intro hx c hc; exact hx c ((h c).1 hc)
  · intro hy c hc; exact hy c ((h c).2 hc)

theorem restr_some (xs : List CE) :
    ((xs.filterMap restrOf).all (fun r => r.propertyId.isSome && r.fillerId.isSome)) = true := by
  simp only [List.all_eq_true, List.mem_filterMap, Bool.and_eq_true]
  rintro r ⟨y, _, hy⟩
  cases y with
  | some p d => cases p <;> cases d <;> simp [restrOf] at hy; subst hy; simp
  | _ => simp [restrOf] at hy

/-- The logical-definition rule preserves meaning. -/
theorem lda_rule (V : Vocab) (ax : Axiom) (l : LogicalDefinitionAxiom)
    (hl : ldaOf V ax = some l) : ∃ ax', ldaAxiom l = some ax' ∧ SameSat ax ax' := by
  unfold ldaOf at hl
  split at hl
  · rename_i c xs anns
    split at hl
    · rename_i hall
      cases hl
      refine ⟨_, by simp only [ldaAxiom, restr_some, ite_true]; rfl, fun I => ?_⟩
      rw [sat_eqv2, sat_eqv2]
      have hm := ld_mem xs (by simpa [List.all_eq_true] using hall)
      exact forall_congr' (fun x => iff_congr Iff.rfl
        (by simp only [CE.sem]; exact semAll_congr I _ _ hm x))
    · cases hl
  · rename_i xs c anns
    split at hl
    · rename_i hall
      cases hl
      refine ⟨_, by simp only [ldaAxiom, restr_some, ite_true]; rfl, fun I => ?_⟩
      rw [sat_eqv2, sat_eqv2]
      have hm := ld_mem xs (by simpa [List.all_eq_true] using hall)
      exact forall_congr' (fun x => (iff_comm.trans (iff_congr Iff.rfl
        (by simp only [CE.sem]; exact semAll_congr I _ _ hm x))))
    · cases hl
  · cases hl

/-! ## Equivalent node sets and property chains -/

theorem named_roundtrip (xs : List CE) (h : xs.all (fun c => c.name?.isSome) = true) :
    (xs.filterMap CE.name?).map CE.cls = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases c <;> simp [CE.name?] at h1
    simp [CE.name?, ih h2]

theorem namedOPE_roundtrip (ps : List OPE) (h : ps.all (fun q => q.name?.isSome) = true) :
    (ps.filterMap OPE.name?).map OPE.named = ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases q <;> simp [OPE.name?] at h1
    simp [OPE.name?, ih h2]

/-- The equivalence-set rule preserves meaning. -/
theorem ens_rule (V : Vocab) (cfg : Config) (ax : Axiom) (s : EquivalentNodesSet)
    (hs : ensOf V cfg ax = some s) : SameSat ax (ensAxiom s) := by
  unfold ensOf at hs
  split at hs
  · rename_i xs anns
    split at hs
    · rename_i hall
      cases hs
      simp only [Bool.and_eq_true] at hall
      intro I
      simp only [ensAxiom, named_roundtrip xs hall.1, Axiom.sat]
    · cases hs
  · cases hs

/-- The property-chain rule preserves meaning. -/
theorem chain_rule (V : Vocab) (ax : Axiom) (c : PropertyChainAxiom)
    (hc : chainOf V ax = some c) : ∃ ax', chainAxiom c = some ax' ∧ SameSat ax ax' := by
  unfold chainOf at hc
  split at hc
  · rename_i ps p anns
    split at hc
    · rename_i hall
      cases hc
      refine ⟨_, rfl, fun I => ?_⟩
      simp only [namedOPE_roundtrip ps hall, Axiom.sat]
    · cases hc
  · cases hc

/-! ## Domain, range and all-values-from -/

theorem mem_dedupAux (x : String) (xs seen : List String) :
    x ∈ dedupAux seen xs ↔ x ∈ xs ∧ x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupAux]
  | cons y ys ih =>
    unfold dedupAux
    by_cases hy : seen.contains y = true
    · simp only [hy, ite_true, ih, List.mem_cons]
      have : y ∈ seen := by simpa using hy
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd this h2
        · exact ⟨h1, h2⟩
    · simp only [hy, Bool.false_eq_true, ite_false, List.mem_cons, ih]
      have : y ∉ seen := by simpa using hy
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, this⟩
        · exact ⟨Or.inr h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨h1, fun h => by
              rcases h with h | h
              · exact hxy h
              · exact h2 h⟩

theorem mem_dedup (x : String) (xs : List String) : x ∈ dedup xs ↔ x ∈ xs := by
  simp [dedup, mem_dedupAux]

theorem domFor_some {p d : String} {ax : Axiom} (h : domFor p ax = some d) :
    ∃ anns, ax = .objectPropertyDomain (.named p) (.cls d) anns := by
  unfold domFor domainOf at h
  split at h
  · rename_i heq
    split at heq
    · cases heq; split at h
      · cases h; rename_i hq; subst hq; exact ⟨_, rfl⟩
      · cases h
    · cases heq
  · cases h

theorem ranFor_some {p r : String} {ax : Axiom} (h : ranFor p ax = some r) :
    ∃ anns, ax = .objectPropertyRange (.named p) (.cls r) anns := by
  unfold ranFor rangeOf at h
  split at h
  · rename_i heq
    split at heq
    · cases heq; split at h
      · cases h; rename_i hq; subst hq; exact ⟨_, rfl⟩
      · cases h
    · cases heq
  · cases h

theorem avfFor_some {V : Vocab} {p : String} {e : Edge} {ax : Axiom}
    (h : avfFor V p ax = some e) :
    ∃ c d anns, ax = .subClassOf (.cls c) (.all (.named p) (.cls d)) anns ∧
      e.sub = some c ∧ e.pred = some p ∧ e.obj = some d := by
  unfold avfFor avfOf at h
  split at h
  · rename_i heq
    split at heq
    · cases heq; split at h
      · cases h; rename_i hq; subst hq; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases heq
  · cases h

/-- Every axiom in the OWL reading of the domain / range objects of `fromOwl` has the same
models as some axiom of the ontology. -/
theorem dr_sound (V : Vocab) (axs : List Axiom) (ax' : Axiom)
    (h : ax' ∈ ((domainRangeAxiomsOf V axs).map drAxioms).flatten) :
    ∃ ax ∈ axs, SameSat ax ax' := by
  simp only [List.mem_flatten, List.mem_map, domainRangeAxiomsOf] at h
  obtain ⟨l, ⟨a, ⟨p, _, rfl⟩, rfl⟩, hl⟩ := h
  simp only [drAxioms, List.mem_append, List.mem_map, List.mem_filterMap] at hl
  rcases hl with (⟨d, ⟨ax, hax, hd⟩, rfl⟩ | ⟨r, ⟨ax, hax, hr⟩, rfl⟩) | ⟨e, ⟨ax, hax, he⟩, hx⟩
  · obtain ⟨anns, rfl⟩ := domFor_some hd
    exact ⟨_, hax, fun _ => Iff.rfl⟩
  · obtain ⟨anns, rfl⟩ := ranFor_some hr
    exact ⟨_, hax, fun _ => Iff.rfl⟩
  · obtain ⟨c, d, anns, rfl, h1, h2, h3⟩ := avfFor_some he
    simp only [h1, h2, h3, Option.some.injEq] at hx
    subst hx
    exact ⟨_, hax, fun _ => Iff.rfl⟩

theorem drProp_of_dom {V : Vocab} {ax : Axiom} {p d : String} (h : domainOf ax = some (p, d)) :
    drPropOf V ax = some p := by
  simp [drPropOf, h]

theorem drProp_of_ran {V : Vocab} {ax : Axiom} {p r : String} (h : rangeOf ax = some (p, r)) :
    drPropOf V ax = some p := by
  unfold drPropOf; rw [h]
  cases hd : domainOf ax with
  | none => rfl
  | some q => cases ax <;> simp [domainOf, rangeOf] at hd h

theorem drProp_of_avf {V : Vocab} {ax : Axiom} {p : String} {e : Edge}
    (h : avfOf V ax = some (p, e)) : drPropOf V ax = some p := by
  unfold drPropOf; rw [h]
  cases hd : domainOf ax with
  | some q => cases ax <;> simp [domainOf, avfOf] at hd h
  | none =>
    cases hr : rangeOf ax with
    | some q => cases ax <;> simp [rangeOf, avfOf] at hr h
    | none => rfl

/-- Every domain, range or all-values-from axiom of the ontology has a same-model axiom in the
OWL reading of the domain / range objects. -/
theorem dr_complete (V : Vocab) (axs : List Axiom) (ax : Axiom) (hax : ax ∈ axs)
    (h : (domainOf ax).isSome || (rangeOf ax).isSome || (avfOf V ax).isSome) :
    ∃ ax' ∈ ((domainRangeAxiomsOf V axs).map drAxioms).flatten, SameSat ax ax' := by
  simp only [List.mem_flatten, List.mem_map, domainRangeAxiomsOf]
  cases hd : domainOf ax with
  | some pd =>
    obtain ⟨p, d⟩ := pd
    have hp : p ∈ dedup (axs.filterMap (drPropOf V)) :=
      (mem_dedup _ _).2 (List.mem_filterMap.2 ⟨ax, hax, drProp_of_dom hd⟩)
    have hdf : domFor p ax = some d := by simp [domFor, hd]
    obtain ⟨anns, rfl⟩ := domFor_some hdf
    refine ⟨.objectPropertyDomain (.named p) (.cls d) [], ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩,
      fun _ => Iff.rfl⟩
    simp only [drAxioms, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨d, List.mem_filterMap.2 ⟨_, hax, hdf⟩, rfl⟩)
  | none =>
    cases hr : rangeOf ax with
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have hp : p ∈ dedup (axs.filterMap (drPropOf V)) :=
        (mem_dedup _ _).2 (List.mem_filterMap.2 ⟨ax, hax, drProp_of_ran hr⟩)
      have hrf : ranFor p ax = some r := by simp [ranFor, hr]
      obtain ⟨anns, rfl⟩ := ranFor_some hrf
      refine ⟨.objectPropertyRange (.named p) (.cls r) [], ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩,
        fun _ => Iff.rfl⟩
      simp only [drAxioms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨r, List.mem_filterMap.2 ⟨_, hax, hrf⟩, rfl⟩)
    | none =>
      cases ha : avfOf V ax with
      | none => simp [hd, hr, ha] at h
      | some pe =>
        obtain ⟨p, e⟩ := pe
        have hp : p ∈ dedup (axs.filterMap (drPropOf V)) :=
          (mem_dedup _ _).2 (List.mem_filterMap.2 ⟨ax, hax, drProp_of_avf ha⟩)
        have haf : avfFor V p ax = some e := by simp [avfFor, ha]
        obtain ⟨c, d, anns, rfl, h1, h2, h3⟩ := avfFor_some haf
        refine ⟨.subClassOf (.cls c) (.all (.named p) (.cls d)) [],
          ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩, fun _ => Iff.rfl⟩
        simp only [drAxioms, List.mem_append, List.mem_filterMap]
        exact Or.inr ⟨e, ⟨_, hax, haf⟩, by simp [h1, h2, h3]⟩

/-! ## The mapping preserves meaning -/

theorem fits_of_mem {ty : String → Option NodeType} {o : Ontology} (h : tyFits ty o = true)
    {ax : Axiom} (hax : ax ∈ o.axioms) : axFits ty ax = true :=
  List.all_eq_true.1 h ax hax

/-- Soundness of the mapping: every model of an ontology is a model of the OWL reading of its
OBO graph, for any vocabulary and configuration, when the node types fit the ontology. -/
theorem fromOwl_sound (V : Vocab) (cfg : Config) (o : Ontology) (I : Interp)
    (ty : String → Option NodeType) (hfit : tyFits ty o = true) (hI : o.sat I) :
    (fromOwl V cfg o).1.Holds I ty := by
  intro ax' hax'
  simp only [fromOwl, Graph.axiomsWith, List.mem_append, List.mem_filterMap, List.mem_map]
    at hax'
  rcases hax' with ((((⟨e, ⟨ax, hax, he⟩, he'⟩ | ⟨l, ⟨ax, hax, hl⟩, hl'⟩) |
      ⟨s, ⟨ax, hax, hs⟩, rfl⟩) | hdr) | ⟨c, ⟨ax, hax, hc⟩, hc'⟩)
  · obtain ⟨b, hb, hsame⟩ := edge_rule V cfg ty ax e (fits_of_mem hfit hax) he
    rw [hb] at he'; cases he'
    exact (hsame I).1 (hI ax hax)
  · obtain ⟨b, hb, hsame⟩ := lda_rule V ax l hl
    rw [hb] at hl'; cases hl'
    exact (hsame I).1 (hI ax hax)
  · exact (ens_rule V cfg ax s hs I).1 (hI ax hax)
  · obtain ⟨ax, hax, hsame⟩ := dr_sound V o.axioms ax' hdr
    exact (hsame I).1 (hI ax hax)
  · obtain ⟨b, hb, hsame⟩ := chain_rule V ax c hc
    rw [hb] at hc'; cases hc'
    exact (hsame I).1 (hI ax hax)

/-- Completeness on the translated part: every model of the OWL reading of the graph satisfies
every axiom of the ontology that some rule translates.  With `fromOwl_sound`: on translated
axioms, ontology and graph have the same models. -/
theorem fromOwl_complete (V : Vocab) (cfg : Config) (o : Ontology) (I : Interp)
    (ty : String → Option NodeType) (hfit : tyFits ty o = true)
    (hG : (fromOwl V cfg o).1.Holds I ty) :
    ∀ ax ∈ o.axioms, translated V cfg ax = true → ax.sat I := by
  intro ax hax htr
  have drcase : ((domainOf ax).isSome || (rangeOf ax).isSome || (avfOf V ax).isSome) = true →
      ax.sat I := by
    intro h
    obtain ⟨ax', hmem, hsame⟩ := dr_complete V o.axioms ax hax h
    refine (hsame I).2 (hG ax' ?_)
    simp only [fromOwl, Graph.axiomsWith, List.mem_append]
    exact Or.inl (Or.inr hmem)
  simp only [translated, Bool.or_eq_true] at htr
  rcases htr with ((((((hda | he) | ha) | hd) | hr) | hc) | hl) | hs
  · split at hda <;> first | exact trivial | cases hda
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 he
    obtain ⟨ax', hmem, hsame⟩ := edge_mem V cfg ty o ax hax (fits_of_mem hfit hax) e he
    exact (hsame I).2 (hG ax' hmem)
  · exact drcase (by simp [ha])
  · exact drcase (by simp [hd])
  · exact drcase (by simp [hr])
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨ax', h1, hsame⟩ := chain_rule V ax c hc
    refine (hsame I).2 (hG ax' ?_)
    simp only [fromOwl, Graph.axiomsWith, List.mem_append]
    exact Or.inr (List.mem_filterMap.2 ⟨c, List.mem_filterMap.2 ⟨ax, hax, hc⟩, h1⟩)
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨ax', h1, hsame⟩ := lda_rule V ax l hl
    refine (hsame I).2 (hG ax' ?_)
    simp only [fromOwl, Graph.axiomsWith, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_filterMap.2 ⟨l, List.mem_filterMap.2 ⟨ax, hax, hl⟩, h1⟩))))
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
    refine (ens_rule V cfg ax s hs I).2 (hG _ ?_)
    simp only [fromOwl, Graph.axiomsWith, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨s, List.mem_filterMap.2 ⟨ax, hax, hs⟩, rfl⟩)))

/-- On the translated axioms, the ontology and the OWL reading of its graph have the same
models. -/
theorem fromOwl_same_models (V : Vocab) (cfg : Config) (o : Ontology) (I : Interp)
    (ty : String → Option NodeType) (hfit : tyFits ty o = true)
    (hall : o.axioms.all (translated V cfg) = true) :
    o.sat I ↔ (fromOwl V cfg o).1.Holds I ty :=
  ⟨fromOwl_sound V cfg o I ty hfit,
   fun hG ax hax => fromOwl_complete V cfg o I ty hfit hG ax hax (List.all_eq_true.1 hall ax hax)⟩

/-- Nothing is lost silently: an axiom of the ontology is either translated or listed as
untranslated. -/
theorem fromOwl_partition (V : Vocab) (cfg : Config) (o : Ontology) (ax : Axiom)
    (hax : ax ∈ o.axioms) : translated V cfg ax = true ∨ ax ∈ (fromOwl V cfg o).2 := by
  cases h : translated V cfg ax
  · right; simp [fromOwl, List.mem_filter, hax, h]
  · left; rfl

/-! ## Synonyms: the OBO-syntax route and the OWL route agree -/

/-- Mapping document, "Synonym Meta objects": translating an OBO synonym clause directly, or
through its OWL annotation and the Meta construction, gives the same synonym entry (with the
OBO vocabulary; the clause's xrefs and type ride on the annotation). -/
theorem synonym_routes_agree (s : OboSynonym) :
    (metaOfAnns oboVocab true none [s.toAnnotation]).synonyms = [s.toPV] := by
  obtain ⟨val, scope, ty, xrefs⟩ := s
  have hx : ∀ xs : List String,
      subOfKind oboVocab .xref (xs.map (fun x => (oboInOwl "hasDbXref", x))) = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, subOfKind, List.filterMap_cons] at ih ⊢
      rw [ih]; rfl
  have hx2 : ∀ xs : List String,
      subOfKind oboVocab .synonymType (xs.map (fun x => (oboInOwl "hasDbXref", x))) = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, subOfKind, List.filterMap_cons] at ih ⊢
      rw [ih]; rfl
  have k1 : ∀ s : SynonymScope, oboVocab.kind s.iri = .synonym s := by
    intro s; cases s <;> decide
  have k2 : oboVocab.kind (oboInOwl "hasSynonymType") = .synonymType := by decide
  have hsub : ∀ (k : AnnKind) (p : String × String) (xs : List (String × String)),
      subOfKind oboVocab k (p :: xs) =
        (if oboVocab.kind p.1 = k then [p.2] else []) ++ subOfKind oboVocab k xs := by
    intro k p xs
    by_cases h : oboVocab.kind p.1 = k <;> simp [subOfKind, h]
  cases ty <;>
    simp [metaOfAnns, OboSynonym.toAnnotation, OboSynonym.toPV, Meta.synonyms, k1, k2, hsub,
      hx, hx2]

end Owl2Verify.SemWeb.Full.OboGraphs
