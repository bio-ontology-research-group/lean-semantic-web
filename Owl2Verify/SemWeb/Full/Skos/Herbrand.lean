import Owl2Verify.SemWeb.Full.Skos.Soundness

/-!
  Owl2Verify.SemWeb.Full.Skos.Herbrand
  Certified consistency: a finite graph `c` that is closed under the rules and free of
  violations determines a (Herbrand) interpretation whose universe is the set of terms and
  whose extensions are read off `c`.  That interpretation satisfies the whole data model, so any
  graph contained in `c` is consistent (`consistent_of_closure`).  This is the checker side of
  the "consistent" examples of the document; the "not consistent" ones use `Clashes`
  (`Soundness`).
-/

namespace Owl2Verify.SemWeb.Full.Skos

/-- The Herbrand interpretation of a graph: resources are terms; a plain literal denotes its
    abstract-syntax form (tag in lower case, [RDF-CONCEPTS] 6.5); `ext p x y` holds when the
    triple `(x, p, y)` is in the graph. -/
def herbrand (c : Graph) : Interp Term where
  iV := Term.voc
  iEx := Term.ex
  iPlain l g := Term.plain l (g.map normTag)
  iTyped := Term.typed
  ext p x y := (⟨x, p, y⟩ : Triple) ∈ c
  iPlain_inj := by
    intro l g l' g' h
    injection h with h1 h2
    refine ⟨h1, ?_⟩
    rw [← map_normTag_toList g, ← map_normTag_toList g', h2]
  iPlain_case := by
    intro l g g' h
    show Term.plain l (g.map normTag) = Term.plain l (g'.map normTag)
    rw [map_normTag_eq, map_normTag_eq, h]
  plain_ne_typed := by
    intro l g l' d h
    cases h

theorem herbrand_iT (c : Graph) (t : Term) : (herbrand c).iT Term.bnode t = t.norm := by
  cases t <;> rfl

theorem herbrand_holdsT (c : Graph) (t : Triple) :
    (herbrand c).holdsT Term.bnode t ↔ t.norm ∈ c := by
  unfold Interp.holdsT
  rw [herbrand_iT, herbrand_iT, herbrand_iT]
  rfl

theorem herbrand_satisfies {c g : Graph} (h : ∀ t ∈ g, t.norm ∈ c) : (herbrand c).Satisfies g :=
  ⟨Term.bnode, fun t ht => (herbrand_holdsT c t).2 (h t ht)⟩

/-! ## Helper lemmas: rule instances in a saturated graph -/

theorem mem_nil_append (c : Graph) : [] ++ c = c := rfl

theorem rSub_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c) (hp : u.p = T.subProp)
    (hc : u.s = t.p) : (⟨t.s, u.o, t.o⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rSub [] c, by simp, ?_⟩
  exact rule2_intro ht (List.mem_filter.2 ⟨hu, by simp [isP, hp]⟩) (by simp [hc])

theorem rSubClass_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c)
    (htp : t.p = T.type) (hp : u.p = T.subClass) (hc : u.s = t.o) :
    (⟨t.s, T.type, u.o⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rSubClass [] c, by simp, ?_⟩
  exact rule2_intro (List.mem_filter.2 ⟨ht, by simp [isP, htp]⟩)
    (List.mem_filter.2 ⟨hu, by simp [isP, hp]⟩) (by simp [hc])

theorem rDom_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c) (hp : u.p = T.domain)
    (hc : u.s = t.p) : (⟨t.s, T.type, u.o⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rDom [] c, by simp, ?_⟩
  exact rule2_intro ht (List.mem_filter.2 ⟨hu, by simp [isP, hp]⟩) (by simp [hc])

theorem rRng_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c) (hp : u.p = T.range)
    (hc : u.s = t.p) : (⟨t.o, T.type, u.o⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rRng [] c, by simp, ?_⟩
  exact rule2_intro ht (List.mem_filter.2 ⟨hu, by simp [isP, hp]⟩) (by simp [hc])

theorem rInv1_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c)
    (hp : u.p = T.inverseOf) (hc : u.s = t.p) :
    (⟨t.o, u.o, t.s⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rInv1 [] c, by simp, ?_⟩
  exact rule2_intro ht (List.mem_filter.2 ⟨hu, by simp [isP, hp]⟩) (by simp [hc])

theorem rInv2_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c)
    (hp : u.p = T.inverseOf) (hc : u.o = t.p) :
    (⟨t.o, u.s, t.s⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rInv2 [] c, by simp, ?_⟩
  exact rule2_intro ht (List.mem_filter.2 ⟨hu, by simp [isP, hp]⟩) (by simp [hc])

theorem rSym_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hu : u ∈ c)
    (hp : u.p = T.type) (ho : u.o = T.symProp) (hc : u.s = t.p) :
    (⟨t.o, t.p, t.s⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rSym [] c, by simp, ?_⟩
  exact rule2_intro ht (List.mem_filter.2 ⟨hu, by simp [hp, ho]⟩) (by simp [hc])

theorem rTrans_intro {c : Graph} {t u : Triple} (ht : t ∈ c) (hd : (⟨t.p, T.type, T.transProp⟩ : Triple) ∈ c)
    (hu : u ∈ c) (hp : u.p = t.p) (hc : u.s = t.o) :
    (⟨t.s, t.p, u.o⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rTrans [] c, by simp, ?_⟩
  have hmem : t.p ∈ transProps ([] ++ c) :=
    List.mem_map.2 ⟨⟨t.p, T.type, T.transProp⟩, List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩
  exact rule2_intro (List.mem_filter.2 ⟨ht, decide_eq_true hmem⟩) hu (by simp [hp, hc])

theorem rDisjSym_intro {c : Graph} {t : Triple} (ht : t ∈ c) (hp : t.p = T.disjointWith) :
    (⟨t.o, T.disjointWith, t.s⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rDisjSym c, by simp, ?_⟩
  exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [isP, hp]⟩, rfl⟩

theorem rSameSym_intro {c : Graph} {t : Triple} (ht : t ∈ c) (hp : t.p = T.sameAs) :
    (⟨t.o, T.sameAs, t.s⟩ : Triple) ∈ baseRules [] c := by
  refine List.mem_flatten.2 ⟨rSameSym c, by simp, ?_⟩
  exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [isP, hp]⟩, rfl⟩

/-! ## The certificate -/

/-- Conditions on a graph `c` that make its Herbrand interpretation satisfy the RDFS/OWL
    meaning of the vocabulary: closed under the rules, and free of violations of
    `owl:disjointWith`, `owl:sameAs`, `owl:differentFrom`, `owl:FunctionalProperty`. -/
def BaseOk (c : Graph) : Prop :=
  (∀ t ∈ baseRules [] c, t ∈ c) ∧
  (∀ t ∈ c, t.p = T.disjointWith → ∀ u ∈ c, u.p = T.type → u.o = t.s →
      (⟨u.s, T.type, t.o⟩ : Triple) ∉ c) ∧
  (∀ t ∈ c, t.p = T.sameAs → t.s = t.o) ∧
  (∀ t ∈ c, t.p = T.differentFrom → t.s ≠ t.o) ∧
  (∀ t ∈ c, t.p = T.type → t.o = T.funcProp → ∀ u ∈ c, u.p = t.s →
      ∀ w ∈ c, w.p = t.s → u.s = w.s → u.o = w.o)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (c : Graph) : Decidable (BaseOk c) := by unfold BaseOk; infer_instance

/-- Check of one statement against the graph `c` (for the Herbrand interpretation). -/
def Axiom.Ok (c : Graph) : Axiom → Prop
  | .triple s p o => (⟨s.term, p.term, o.term⟩ : Triple) ∈ c
  | .rangeUnion p a b => ∀ t ∈ c, t.p = p.term →
      (⟨t.o, T.type, a.term⟩ : Triple) ∈ c ∨ (⟨t.o, T.type, b.term⟩ : Triple) ∈ c
  | .rangePlain p => ∀ t ∈ c, t.p = p.term → t.o.isPlain = true
  | .disjointProps p q => ∀ t ∈ c, t.p = p.term → (⟨t.s, q.term, t.o⟩ : Triple) ∉ c
  | .prefLabelOnePerTag => ∀ t ∈ c, t.p = T.pref → t.o.langOf.isSome = true →
      ∀ u ∈ c, u.p = T.pref → t.s = u.s → t.o.langOf = u.o.langOf → t.o = u.o
  | .prefLabelOnePerTagPrinted => ∀ t ∈ c, t.p = T.pref → t.o.hasTag = true →
      ∀ u ∈ c, u.p = T.pref → t.s = u.s → t.o.langOf = u.o.langOf → t.o = u.o
  | .memberListItems =>
      (∀ t ∈ c, t.p = T.memberList → (t.s, t.o) ∈ lpairs c listFuel) ∧
      (∀ pr ∈ lpairs c listFuel, ∀ t ∈ c, t.p = T.rest → t.s = pr.2 →
        (pr.1, t.o) ∈ lpairs c listFuel) ∧
      (∀ pr ∈ lpairs c listFuel, ∀ t ∈ c, t.p = T.first → t.s = pr.2 →
        (⟨pr.1, T.member, t.o⟩ : Triple) ∈ c)
  | .exactlyOne cl p => ∀ t ∈ c, t.p = T.type → t.o = cl.term →
      ∃ u ∈ c, u.s = t.s ∧ u.p = p.term ∧ ∀ w ∈ c, w.s = t.s → w.p = p.term → w.o = u.o
  | .chain p q r => ∀ t ∈ c, t.p = p.term → ∀ u ∈ c, u.p = q.term → u.s = t.o →
      (⟨t.s, r.term, u.o⟩ : Triple) ∈ c

instance (c : Graph) (a : Axiom) : Decidable (a.Ok c) := by
  cases a <;> simp only [Axiom.Ok] <;> infer_instance

/-- `c` is a certificate that the Herbrand interpretation of `c` models the data model
    `stmts`: closed and clash-free (`BaseOk`), every statement checked, and every language tag
    in lower-case (abstract-syntax) form. -/
def ModelOk (stmts : List Statement) (c : Graph) : Prop :=
  BaseOk c ∧ (∀ a ∈ axiomsOf stmts, a.Ok c) ∧ (∀ t ∈ c, t.isNorm = true)

instance (stmts : List Statement) (c : Graph) : Decidable (ModelOk stmts c) := by
  unfold ModelOk; infer_instance

theorem baseSem_herbrand {c : Graph} (h : BaseOk c) : BaseSem (herbrand c) := by
  obtain ⟨hcl, hdis, hsame, hdiff, hfun⟩ := h
  have hcl' : ∀ t, t ∈ baseRules [] c → t ∈ c := hcl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h x y hxy
    exact hcl' _ (rSub_intro (t := ⟨x, p, y⟩) (u := ⟨p, T.subProp, q⟩) hxy h rfl rfl)
  · intro d e h x hx
    exact hcl' _ (rSubClass_intro (t := ⟨x, T.type, d⟩) (u := ⟨d, T.subClass, e⟩) hx h rfl rfl rfl)
  · intro p d h x y hxy
    exact hcl' _ (rDom_intro (t := ⟨x, p, y⟩) (u := ⟨p, T.domain, d⟩) hxy h rfl rfl)
  · intro p d h x y hxy
    exact hcl' _ (rRng_intro (t := ⟨x, p, y⟩) (u := ⟨p, T.range, d⟩) hxy h rfl rfl)
  · intro p q h x y
    constructor
    · intro hxy
      exact hcl' _ (rInv1_intro (t := ⟨x, p, y⟩) (u := ⟨p, T.inverseOf, q⟩) hxy h rfl rfl)
    · intro hyx
      exact hcl' _ (rInv2_intro (t := ⟨y, q, x⟩) (u := ⟨p, T.inverseOf, q⟩) hyx h rfl rfl)
  · intro p hp x y hxy
    exact hcl' _ (rSym_intro (t := ⟨x, p, y⟩) (u := ⟨p, T.type, T.symProp⟩) hxy hp rfl rfl rfl)
  · intro p hp x y z hxy hyz
    exact hcl' _ (rTrans_intro (t := ⟨x, p, y⟩) (u := ⟨y, p, z⟩) hxy hp hyz rfl rfl)
  · intro p hp x y z hxy hxz
    exact hfun _ hp rfl rfl ⟨x, p, y⟩ hxy rfl ⟨x, p, z⟩ hxz rfl rfl
  · intro d e h x ⟨hx1, hx2⟩
    exact hdis _ h rfl ⟨x, T.type, d⟩ hx1 rfl rfl hx2
  · intro d e h
    exact hcl' _ (rDisjSym_intro (t := ⟨d, T.disjointWith, e⟩) h rfl)
  · intro x y h
    exact hsame _ h rfl
  · intro x y h
    exact hcl' _ (rSameSym_intro (t := ⟨x, T.sameAs, y⟩) h rfl)
  · intro x y h
    exact hdiff _ h rfl

theorem axiom_holds_herbrand {c : Graph} {a : Axiom} (hn : ∀ t ∈ c, t.isNorm = true)
    (h : a.Ok c) : a.holds (herbrand c) := by
  cases a with
  | triple s p o => exact h
  | rangeUnion p a b =>
    intro x y hxy
    exact h ⟨x, p.term, y⟩ hxy rfl
  | rangePlain p =>
    intro x y hxy
    have := h ⟨x, p.term, y⟩ hxy rfl
    have hny : y.isNorm = true := by
      have := hn _ hxy
      simp only [Triple.isNorm, Bool.and_eq_true] at this
      exact this.2
    cases y <;> simp [Term.isPlain] at this
    rename_i l g
    exact ⟨l, g, (Term.norm_of_isNorm hny).symm⟩
  | disjointProps p q =>
    intro x y ⟨h1, h2⟩
    exact h ⟨x, p.term, y⟩ h1 rfl h2
  | prefLabelOnePerTag =>
    intro x y₁ y₂ l₁ l₂ g h1 h2 e1 e2
    subst e1; subst e2
    exact h ⟨x, T.pref, Term.plain l₁ (g.map normTag)⟩ h1 rfl rfl
      ⟨x, T.pref, Term.plain l₂ (g.map normTag)⟩ h2 rfl rfl rfl
  | prefLabelOnePerTagPrinted =>
    intro x y₁ y₂ l₁ l₂ tag h1 h2 e1 e2
    subst e1; subst e2
    exact h ⟨x, T.pref, Term.plain l₁ (some (normTag tag))⟩ h1 rfl rfl
      ⟨x, T.pref, Term.plain l₂ (some (normTag tag))⟩ h2 rfl rfl rfl
  | memberListItems =>
    obtain ⟨h1, h2, h3⟩ := h
    intro cc l x hcl ⟨l', hR, hf⟩
    have key : ∀ m, RTC (fun a b => (herbrand c).ext ((herbrand c).iV (.rdf .rest)) a b) l m →
        (cc, m) ∈ lpairs c listFuel := by
      intro m hm
      induction hm with
      | refl => exact h1 ⟨cc, T.memberList, l⟩ hcl rfl
      | tail _ hstep ih => exact h2 _ ih ⟨_, T.rest, _⟩ hstep rfl rfl
    exact h3 _ (key l' hR) ⟨l', T.first, x⟩ hf rfl rfl
  | exactlyOne cl p =>
    intro x hx
    obtain ⟨u, hu, hus, hup, huniq⟩ := h ⟨x, T.type, cl.term⟩ hx rfl rfl
    refine ⟨u.o, ?_, ?_⟩
    · have : u = ⟨x, p.term, u.o⟩ := by cases u; simp at hus hup ⊢; exact ⟨hus, hup⟩
      show (⟨x, p.term, u.o⟩ : Triple) ∈ c
      rw [← this]; exact hu
    · intro y hy
      exact huniq ⟨x, p.term, y⟩ hy rfl rfl
  | chain p q r =>
    intro x y z hxy hyz
    exact h _ hxy rfl _ hyz rfl rfl

/-- A certificate gives a model of the data model. -/
theorem dataModel_herbrand {stmts : List Statement} {c : Graph} (h : ModelOk stmts c) :
    DataModel (herbrand c) stmts :=
  ⟨baseSem_herbrand h.1, fun s hs a ha =>
    axiom_holds_herbrand h.2.2 (h.2.1 a (mem_axiomsOf.2 ⟨s, hs, ha⟩))⟩

/-- A graph whose abstract-syntax form is contained in a certificate is consistent. -/
theorem consistent_of_ok {stmts : List Statement} {g c : Graph} (hg : ∀ t ∈ g, t.norm ∈ c)
    (h : ModelOk stmts c) : ConsistentWrt stmts g :=
  ⟨Term, herbrand c, dataModel_herbrand h, herbrand_satisfies hg⟩

theorem subset_iter {f : Graph → Graph} (hf : ∀ g, g ⊆ f g) (n : Nat) :
    ∀ g, g ⊆ iter f n g := by
  induction n with
  | zero => intro g; exact fun _ h => h
  | succ n ih => intro g t ht; exact ih (f g) (hf g ht)

theorem subset_closure (stmts : List Statement) (fuel : Nat) (g : Graph) :
    g ⊆ closure stmts fuel g := by
  intro t ht
  unfold closure
  refine mem_union.2 (Or.inr ?_)
  refine subset_iter (fun g t ht => ?_) fuel _ (mem_union.2 (Or.inl ht))
  exact mem_union.2 (Or.inl ht)

/-- Certified consistency: if the closure of `g ++ e`, with language tags normalised to lower
    case (`e` is a list of extra triples chosen by the user to complete the model, e.g. the
    types of untyped members), passes the model check, then `g` is consistent. -/
theorem consistent_of_closure {stmts : List Statement} {g : Graph} (e : Graph) (fuel : Nat)
    (h : ModelOk stmts (closure stmts fuel (g.map Triple.norm ++ e))) : ConsistentWrt stmts g :=
  consistent_of_ok (fun t ht => subset_closure stmts fuel _
    (List.mem_append_left _ (List.mem_map_of_mem ht))) h

/-- The term contains no blank node. -/
def Term.ground : Term → Bool
  | .bnode _ => false
  | _ => true

/-- The triple contains no blank node. -/
def Triple.ground (t : Triple) : Bool := t.s.ground && t.p.ground && t.o.ground

theorem herbrand_iT_ground (c : Graph) (A : Nat → Term) (x : Term) (hx : x.ground = true) :
    (herbrand c).iT A x = x.norm := by
  cases x <;> first | rfl | simp [Term.ground] at hx

/-- Non-entailment by a certificate: if the closure of `g` (tags normalised) passes the model
    check and the normal form of a ground triple of `h` is not in it, then `g` does not entail
    `h`. -/
theorem not_entails_of_closure {stmts : List Statement} {g h : Graph} (fuel : Nat)
    (t : Triple) (ht : t ∈ h) (hgr : t.ground = true)
    (hd : ModelOk stmts (closure stmts fuel (g.map Triple.norm)) ∧
      t.norm ∉ closure stmts fuel (g.map Triple.norm)) :
    ¬ EntailsWrt stmts g h := by
  intro he
  obtain ⟨A, hA⟩ := he Term (herbrand (closure stmts fuel (g.map Triple.norm)))
    (dataModel_herbrand hd.1)
    (herbrand_satisfies (fun t ht => subset_closure stmts fuel _ (List.mem_map_of_mem ht)))
  have h1 := hA t ht
  unfold Interp.holdsT at h1
  simp only [Triple.ground, Bool.and_eq_true] at hgr
  rw [herbrand_iT_ground _ A _ hgr.1.2, herbrand_iT_ground _ A _ hgr.1.1,
    herbrand_iT_ground _ A _ hgr.2] at h1
  exact hd.2 h1

/-- Consistency of a graph follows from consistency of a substitution instance of it (blank
    nodes identified with terms). -/
theorem consistent_of_subst {stmts : List Statement} {g : Graph} (σ : Nat → Term)
    (h : ConsistentWrt stmts (g.map (Triple.subst σ))) : ConsistentWrt stmts g := by
  obtain ⟨R, I, hI, A, hA⟩ := h
  exact ⟨R, I, hI, fun n => I.iT A (σ n), fun t ht =>
    (holdsT_subst I A σ t).1 (hA _ (List.mem_map.2 ⟨t, ht, rfl⟩))⟩

end Owl2Verify.SemWeb.Full.Skos
