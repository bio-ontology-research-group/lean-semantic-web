import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Simple

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Skolem

  RDF 1.1 Semantics, part 3 of 5: the example of Section 5.1.1 (shared blank nodes), the
  decision procedure for simple entailment that Section 5.3 calls "clearly decidable", and
  Section 6 (skolemization) with its four stated properties (proofs of Appendix C).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Section 5.1.1: shared blank nodes (informative example) -/

inductive Person where
  | Alice | Bob | Monica | Ruth
  deriving DecidableEq

/-- Section 5.1.1: "a simple interpretation I over the universe {Alice, Bob, Monica, Ruth}
    with: I(ex:Alice)=Alice, I(ex:Bob)=Bob, IEXT(I(ex:hasChild))={<Alice,Monica>,<Bob,Ruth>}".
    The property I(ex:hasChild) is an extra element `none` of IP outside the universe; every
    other name denotes Alice. -/
def familyInterp : SimpleInterp where
  U := Option Person
  IR := fun x => x.isSome
  IP := fun x => x = none
  IEXT := fun p x y => p = none ∧
    ((x = some .Alice ∧ y = some .Monica) ∨ (x = some .Bob ∧ y = some .Ruth))
  IS := fun i => if i = .other "ex:hasChild" then none
    else if i = .other "ex:Bob" then some .Bob else some .Alice
  IL := fun _ => some (some .Alice)
  IR_nonempty := ⟨some .Alice, rfl⟩
  IEXT_dom := by
    rintro p x y ⟨h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> exact ⟨h, rfl, rfl⟩
  IS_range := by
    intro i
    by_cases h1 : i = .other "ex:hasChild"
    · exact Or.inr (by simp [h1])
    · by_cases h2 : i = .other "ex:Bob" <;> simp [h1, h2]
  IL_range := fun _ _ h => by cases h; rfl

/-- The two overlapping graphs of Section 5.1.1 share the blank node `_:x` (0). -/
def aliceGraph : List Triple := [⟨exI "ex:Alice", exI "ex:hasChild", .bnode 0⟩]
def bobGraph : List Triple := [⟨exI "ex:Bob", exI "ex:hasChild", .bnode 0⟩]

/-- Section 5.1.1: "Each of the inner graphs is true under this interpretation, but the two
    of them together is not". -/
theorem shared_bnode_example :
    familyInterp.Sat (ofList aliceGraph) ∧ familyInterp.Sat (ofList bobGraph) ∧
      ¬ familyInterp.Sat ((ofList aliceGraph).union (ofList bobGraph)) := by
  refine ⟨⟨fun _ => some .Monica, fun _ => rfl, ?_⟩, ⟨fun _ => some .Ruth, fun _ => rfl, ?_⟩, ?_⟩
  · intro t ht
    simp only [ofList, aliceGraph, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    exact ⟨some .Alice, none, some .Monica, by simp [SimpleInterp.plus, SimpleInterp.den, familyInterp],
      by simp [SimpleInterp.plus, SimpleInterp.den, familyInterp], rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · intro t ht
    simp only [ofList, bobGraph, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    exact ⟨some .Bob, none, some .Ruth, by simp [SimpleInterp.plus, SimpleInterp.den, familyInterp],
      by simp [SimpleInterp.plus, SimpleInterp.den, familyInterp], rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨A, _, h⟩
    obtain ⟨s1, p1, o1, hs1, hp1, ho1, _, he1⟩ :=
      h ⟨exI "ex:Alice", exI "ex:hasChild", .bnode 0⟩ (Or.inl (by simp [ofList, aliceGraph]))
    obtain ⟨s2, p2, o2, hs2, hp2, ho2, _, he2⟩ :=
      h ⟨exI "ex:Bob", exI "ex:hasChild", .bnode 0⟩ (Or.inr (by simp [ofList, bobGraph]))
    simp [SimpleInterp.plus, SimpleInterp.den, familyInterp] at hs1 hs2 ho1 ho2
    cases hs1; cases hs2; cases ho1; cases ho2
    rcases he1.2 with ⟨_, h1⟩ | ⟨h1, _⟩
    · rcases he2.2 with ⟨h2, _⟩ | ⟨_, h2⟩
      · cases h2
      · rw [h1] at h2; cases h2
    · cases h1

/-! ## Section 5.3: "This is clearly decidable" -- a decision procedure for finite graphs -/

/-- A partial instance mapping, as an association list. -/
abbrev Subst := List (Nat × Term)

def Subst.lookup : Subst → Nat → Option Term
  | [], _ => none
  | (a, t) :: r, b => if a = b then some t else Subst.lookup r b

def Subst.toMap (σ : Subst) (b : Nat) : Term := (σ.lookup b).getD (.bnode b)

def Subst.Ext (σ τ : Subst) : Prop := ∀ b u, σ.lookup b = some u → τ.lookup b = some u

theorem Subst.ext_refl (σ : Subst) : σ.Ext σ := fun _ _ h => h

theorem Subst.ext_trans {σ τ ρ : Subst} (h1 : σ.Ext τ) (h2 : τ.Ext ρ) : σ.Ext ρ :=
  fun b u h => h2 b u (h1 b u h)

/-- Match a pattern term (blank nodes are variables) against a data term. -/
def matchTerm (σ : Subst) : Term → Term → Option Subst
  | .bnode b, t =>
    match σ.lookup b with
    | some u => if u = t then some σ else none
    | none => some ((b, t) :: σ)
  | pat, t => if pat = t then some σ else none

def matchTriple (σ : Subst) (pat g : Triple) : Option Subst :=
  (matchTerm σ pat.s g.s).bind fun σ1 =>
    (matchTerm σ1 pat.p g.p).bind fun σ2 => matchTerm σ2 pat.o g.o

/-- Backtracking search for an instance of the pattern triples inside G. -/
def search (G : List Triple) : Subst → List Triple → Bool
  | _, [] => true
  | σ, e :: es => G.any fun g =>
      match matchTriple σ e g with
      | some σ' => search G σ' es
      | none => false

/-- Simple entailment check for finite graphs: does some instance of E lie inside G? -/
def simpleEntailsB (G E : List Triple) : Bool := search G [] E

theorem matchTerm_sound {σ τ : Subst} {pat t : Term} (h : matchTerm σ pat t = some τ) :
    σ.Ext τ ∧ ∀ ρ : Subst, τ.Ext ρ → pat.inst ρ.toMap = t := by
  cases pat with
  | bnode b =>
    simp only [matchTerm] at h
    cases hl : σ.lookup b with
    | some u =>
      rw [hl] at h
      by_cases hu : u = t
      · simp [hu] at h; subst h
        refine ⟨Subst.ext_refl _, fun ρ hρ => ?_⟩
        simp [Term.inst, Subst.toMap, hρ b u hl, hu]
      · simp [hu] at h
    | none =>
      rw [hl] at h
      cases h
      refine ⟨fun c v hc => ?_, fun ρ hρ => ?_⟩
      · simp only [Subst.lookup]
        by_cases e : b = c
        · subst e; rw [hl] at hc; cases hc
        · simp [e, hc]
      · have : ρ.lookup b = some t := hρ b t (by simp [Subst.lookup])
        simp [Term.inst, Subst.toMap, this]
  | iri i =>
    simp only [matchTerm] at h
    by_cases e : Term.iri i = t
    · simp [e] at h; subst h; exact ⟨Subst.ext_refl _, fun _ _ => by rw [← e]; rfl⟩
    · simp [e] at h
  | lit l =>
    simp only [matchTerm] at h
    by_cases e : Term.lit l = t
    · simp [e] at h; subst h; exact ⟨Subst.ext_refl _, fun _ _ => by rw [← e]; rfl⟩
    · simp [e] at h

theorem matchTriple_sound {σ τ : Subst} {pat g : Triple} (h : matchTriple σ pat g = some τ) :
    σ.Ext τ ∧ ∀ ρ : Subst, τ.Ext ρ → pat.inst ρ.toMap = g := by
  simp only [matchTriple, Option.bind_eq_some_iff] at h
  obtain ⟨σ1, h1, σ2, h2, h3⟩ := h
  obtain ⟨e1, f1⟩ := matchTerm_sound h1
  obtain ⟨e2, f2⟩ := matchTerm_sound h2
  obtain ⟨e3, f3⟩ := matchTerm_sound h3
  refine ⟨Subst.ext_trans e1 (Subst.ext_trans e2 e3), fun ρ hρ => ?_⟩
  obtain ⟨gs, gp, go⟩ := g
  simp only [Triple.inst]
  rw [f1 ρ (Subst.ext_trans e2 (Subst.ext_trans e3 hρ)), f2 ρ (Subst.ext_trans e3 hρ), f3 ρ hρ]

theorem search_sound (G : List Triple) :
    ∀ (es : List Triple) (σ : Subst), search G σ es = true →
      ∃ τ : Subst, σ.Ext τ ∧ ∀ e ∈ es, e.inst τ.toMap ∈ G := by
  intro es
  induction es with
  | nil => intro σ _; exact ⟨σ, Subst.ext_refl _, fun _ h => by cases h⟩
  | cons e es ih =>
    intro σ h
    simp only [search, List.any_eq_true] at h
    obtain ⟨g, hg, hm⟩ := h
    cases hmt : matchTriple σ e g with
    | none => rw [hmt] at hm; cases hm
    | some σ' =>
      rw [hmt] at hm
      obtain ⟨τ, hτ, hall⟩ := ih σ' hm
      obtain ⟨e1, f1⟩ := matchTriple_sound hmt
      refine ⟨τ, Subst.ext_trans e1 hτ, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [f1 τ hτ]; exact hg
      · exact hall x hx

/-- σ agrees with the total instance map M wherever it is defined. -/
def Subst.Agrees (σ : Subst) (M : Nat → Term) : Prop := ∀ b u, σ.lookup b = some u → M b = u

theorem matchTerm_complete {σ : Subst} {M : Nat → Term} (hσ : σ.Agrees M) (pat : Term) :
    ∃ τ, matchTerm σ pat (pat.inst M) = some τ ∧ τ.Agrees M := by
  cases pat with
  | bnode b =>
    simp only [matchTerm, Term.inst]
    cases hl : σ.lookup b with
    | some u =>
      have := hσ b u hl
      exact ⟨σ, by simp [this], hσ⟩
    | none =>
      refine ⟨(b, M b) :: σ, rfl, fun c v hc => ?_⟩
      simp only [Subst.lookup] at hc
      by_cases e : b = c
      · subst e; simp at hc; exact hc
      · simp [e] at hc; exact hσ c v hc
  | iri i => exact ⟨σ, by simp [matchTerm, Term.inst], hσ⟩
  | lit l => exact ⟨σ, by simp [matchTerm, Term.inst], hσ⟩

theorem matchTriple_complete {σ : Subst} {M : Nat → Term} (hσ : σ.Agrees M) (pat : Triple) :
    ∃ τ, matchTriple σ pat (pat.inst M) = some τ ∧ τ.Agrees M := by
  obtain ⟨σ1, h1, a1⟩ := matchTerm_complete hσ pat.s
  obtain ⟨σ2, h2, a2⟩ := matchTerm_complete a1 pat.p
  obtain ⟨σ3, h3, a3⟩ := matchTerm_complete a2 pat.o
  exact ⟨σ3, by simp [matchTriple, Triple.inst, h1, h2, h3], a3⟩

theorem search_complete (G : List Triple) (M : Nat → Term) :
    ∀ (es : List Triple) (σ : Subst), σ.Agrees M → (∀ e ∈ es, e.inst M ∈ G) →
      search G σ es = true := by
  intro es
  induction es with
  | nil => intro _ _ _; rfl
  | cons e es ih =>
    intro σ hσ hall
    simp only [search, List.any_eq_true]
    obtain ⟨τ, hτ, aτ⟩ := matchTriple_complete hσ e
    refine ⟨e.inst M, hall e (List.mem_cons_self ..), ?_⟩
    rw [hτ]
    exact ih τ aτ (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Section 5.3: simple entailment between finite graphs is decidable; `simpleEntailsB`
    decides it exactly (for E without blank nodes in predicate position, e.g. RDF graphs). -/
theorem simpleEntailsB_correct (G E : List Triple) (hE : (ofList E).NoBNodePred) :
    simpleEntailsB G E = true ↔ SimpleEntails (ofList G) (ofList E) := by
  rw [interpolation _ _ hE]
  constructor
  · intro h
    obtain ⟨τ, _, hall⟩ := search_sound G E [] h
    exact ⟨τ.toMap, fun t ⟨u, hu, e⟩ => by rw [e]; exact hall u hu⟩
  · rintro ⟨M, hM⟩
    exact search_complete G M E [] (fun _ _ h => by cases h)
      (fun e he => hM _ ⟨e, he, rfl⟩)

/-- Simple entailment between finite RDF graphs is decidable. -/
def decSimpleEntails (G E : List Triple) (hE : (ofList E).NoBNodePred) :
    Decidable (SimpleEntails (ofList G) (ofList E)) :=
  decidable_of_iff _ (simpleEntailsB_correct G E hE)

/-- The Section 4 example graphs through the checker: the non-lean graph is entailed by its
    lean instance `ex:a ex:p _:x`, and conversely. -/
example : simpleEntailsB [⟨exI "ex:a", exI "ex:p", .bnode 0⟩] nonLeanEx = true := by decide
example : simpleEntailsB nonLeanEx [⟨exI "ex:a", exI "ex:p", .bnode 0⟩] = true := by decide
example : simpleEntailsB leanEx [⟨exI "ex:a", exI "ex:p", exI "ex:a"⟩] = false := by decide

/-! ## Section 6: skolemization (informative) -/

/-- Section 6: "sk is a skolemization mapping from the blank nodes in G to the skolem IRIs
    which are substituted for them".  The IRIs are "new": 1:1 on the blank nodes of G and
    not occurring in G. -/
structure Skolemization (G : Graph) where
  sk : Nat → Iri
  inj : ∀ a b, G.bnodes a → G.bnodes b → sk a = sk b → a = b
  fresh : ∀ b, G.bnodes b → ¬ G.hasIri (sk b)

/-- Apply a function to every position of a triple. -/
def Triple.mapT (f : Term → Term) (t : Triple) : Triple := ⟨f t.s, f t.p, f t.o⟩

namespace Skolemization

variable {G : Graph} (k : Skolemization G)

open Classical in
/-- The instance mapping that replaces each blank node of G by its skolem IRI. -/
noncomputable def map (b : Nat) : Term := if G.bnodes b then .iri (k.sk b) else .bnode b

/-- sk(H): replace the blank nodes of G occurring in H by their skolem IRIs. -/
noncomputable def apply (H : Graph) : Graph := H.inst k.map

open Classical in
/-- ks, "the inverse mapping which replaces each skolem IRI by the blank node it replaced"
    (Appendix C). -/
noncomputable def unsk : Term → Term
  | .iri i => if h : ∃ b, G.bnodes b ∧ k.sk b = i then .bnode (Classical.choose h) else .iri i
  | t => t

/-- ks(H). -/
noncomputable def ks (H : Graph) : Graph := fun t => ∃ u, H u ∧ t = u.mapT k.unsk

theorem unsk_sk {b : Nat} (hb : G.bnodes b) : k.unsk (.iri (k.sk b)) = .bnode b := by
  have h : ∃ c, G.bnodes c ∧ k.sk c = k.sk b := ⟨b, hb, rfl⟩
  simp only [unsk]
  rw [dif_pos h]
  have := Classical.choose_spec h
  congr 1
  exact k.inj _ _ this.1 hb this.2

theorem unsk_nonsk {i : Iri} (h : ∀ b, G.bnodes b → k.sk b ≠ i) : k.unsk (.iri i) = .iri i := by
  simp only [unsk]
  rw [dif_neg]
  rintro ⟨b, hb, e⟩; exact h b hb e

theorem map_of_bnode {b : Nat} (hb : G.bnodes b) : k.map b = .iri (k.sk b) := by
  simp [map, hb]

theorem map_of_not_bnode {b : Nat} (hb : ¬ G.bnodes b) : k.map b = .bnode b := by
  simp [map, hb]

/-- ks undoes sk on the terms of G. -/
theorem unsk_inst_G {u : Triple} (hu : G u) (x : Term) (hx : x = u.s ∨ x = u.p ∨ x = u.o) :
    k.unsk (x.inst k.map) = x := by
  have hn : ∀ n, x.names n → G.vocab n := by
    intro n h; refine ⟨u, hu, ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  cases x with
  | bnode b =>
    have hb : G.bnodes b := by
      refine ⟨u, hu, ?_⟩
      rcases hx with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    simp only [Term.inst]; rw [k.map_of_bnode hb, k.unsk_sk hb]
  | iri i =>
    simp only [Term.inst]
    apply k.unsk_nonsk
    rintro b hb rfl
    exact k.fresh b hb (hn _ rfl)
  | lit l => rfl

/-- Section 6, property 1: "sk(G) simply entails G (since sk(G) is an instance of G.)"
    (for G without blank nodes in predicate position, e.g. an RDF graph). -/
theorem sk_entails (hG : G.NoBNodePred) : SimpleEntails (k.apply G) G :=
  instance_entails hG ⟨k.map, rfl⟩

/-- Section 6, property 2: "G does not simply entail sk(G) (since sk(G) contains IRIs not in
    G.)" (when G has at least one blank node). -/
theorem not_entails_sk (hb : ∃ b, G.bnodes b) : ¬ SimpleEntails G (k.apply G) := by
  obtain ⟨b, u, hu, hub⟩ := hb
  apply new_iri_not_entailed (i := k.sk b) _ (k.fresh b ⟨u, hu, hub⟩)
  refine ⟨u.inst k.map, ⟨u, hu, rfl⟩, ?_⟩
  have hm := k.map_of_bnode ⟨u, hu, hub⟩
  rcases hub with h | h | h
  · exact Or.inl (by simp [Triple.inst, h, Term.inst, hm, Term.names])
  · exact Or.inr (Or.inl (by simp [Triple.inst, h, Term.inst, hm, Term.names]))
  · exact Or.inr (Or.inr (by simp [Triple.inst, h, Term.inst, hm, Term.names]))

/-- Section 6, property 4: "For any graph H which does not contain any of the "new" IRIs
    introduced into sk(G), sk(G) simply entails H if and only if G simply entails H." -/
theorem entails_iff (hG : G.NoBNodePred) (H : Graph) (hH : H.NoBNodePred)
    (hnew : ∀ b, G.bnodes b → ¬ H.hasIri (k.sk b)) :
    SimpleEntails (k.apply G) H ↔ SimpleEntails G H := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := interpolation_only_if h
    apply (interpolation G H hH).2
    refine ⟨fun b => k.unsk (M b), ?_⟩
    rintro t ⟨v, hv, rfl⟩
    obtain ⟨u, hu, he⟩ := hM _ ⟨v, hv, rfl⟩
    have comp : ∀ x : Term, (x = v.s ∨ x = v.p ∨ x = v.o) →
        x.inst (fun b => k.unsk (M b)) = k.unsk (x.inst M) := by
      intro x hx
      cases x with
      | bnode b => rfl
      | iri i =>
        simp only [Term.inst]
        rw [k.unsk_nonsk]
        rintro b hb rfl
        apply hnew b hb ⟨v, hv, ?_⟩
        rcases hx with h | h | h
        · exact Or.inl (by rw [← h]; rfl)
        · exact Or.inr (Or.inl (by rw [← h]; rfl))
        · exact Or.inr (Or.inr (by rw [← h]; rfl))
      | lit l => rfl
    have es := congrArg Triple.s he
    have ep := congrArg Triple.p he
    have eo := congrArg Triple.o he
    simp only [Triple.inst] at es ep eo
    have : v.inst (fun b => k.unsk (M b)) = u := by
      obtain ⟨us, up, uo⟩ := u
      simp only [Triple.inst]
      rw [comp _ (Or.inl rfl), comp _ (Or.inr (Or.inl rfl)), comp _ (Or.inr (Or.inr rfl)),
        es, ep, eo, k.unsk_inst_G hu _ (Or.inl rfl), k.unsk_inst_G hu _ (Or.inr (Or.inl rfl)),
        k.unsk_inst_G hu _ (Or.inr (Or.inr rfl))]
    rw [this]; exact hu
  · intro h; exact simpleEntails_trans (k.sk_entails hG) h

/-- Section 6, property 3: "For any graph H, if sk(G) simply entails H then there is a graph
    H' such that G entails H' and H=sk(H')", with H' = ks(H).  Proved when the blank nodes
    of H are distinct from those of G (see Observations: without this the claim fails as
    literally stated, since sk(H') replaces every blank node of G in H'). -/
theorem entails_skolem_image (hG : G.NoBNodePred) (H : Graph) (hH : H.NoBNodePred)
    (hdisj : ∀ b, G.bnodes b → ¬ H.bnodes b) (h : SimpleEntails (k.apply G) H) :
    ∃ H', SimpleEntails G H' ∧ H = k.apply H' := by
  classical
  obtain ⟨M, hM⟩ := interpolation_only_if h
  refine ⟨k.ks H, ?_, ?_⟩
  · -- the instance mapping N of the proof
    let N : Nat → Term := fun b => if G.bnodes b then .bnode b else k.unsk (M b)
    have comp : ∀ v, H v → ∀ x : Term, (x = v.s ∨ x = v.p ∨ x = v.o) →
        (k.unsk x).inst N = k.unsk (x.inst M) := by
      intro v hv x hx
      cases x with
      | bnode b =>
        have hb : ¬ G.bnodes b := fun hg => hdisj b hg ⟨v, hv, by
          rcases hx with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr h.symm)⟩
        simp [unsk, Term.inst, N, hb]
      | iri i =>
        by_cases hs : ∃ c, G.bnodes c ∧ k.sk c = i
        · obtain ⟨c, hc, rfl⟩ := hs
          rw [k.unsk_sk hc]; simp [Term.inst, N, hc, k.unsk_sk hc]
        · have hn : ∀ c, G.bnodes c → k.sk c ≠ i := fun c hc e => hs ⟨c, hc, e⟩
          rw [k.unsk_nonsk hn]; simp [Term.inst, k.unsk_nonsk hn]
      | lit l => rfl
    have hH' : (k.ks H).NoBNodePred := by
      rintro t ⟨v, hv, rfl⟩ b hb
      simp only [Triple.mapT] at hb
      obtain ⟨u, hu, he⟩ := hM _ ⟨v, hv, rfl⟩
      have ep := congrArg Triple.p he
      simp only [Triple.inst] at ep
      cases hp : v.p with
      | bnode c => exact hH v hv c hp
      | lit l => rw [hp] at hb; cases hb
      | iri i =>
        rw [hp] at hb ep
        -- u.p is not a blank node, so u.p = iri i occurs in G and i is not a skolem IRI
        cases hup : u.p with
        | bnode c => exact hG u hu c hup
        | lit l => rw [hup] at ep; cases ep
        | iri j =>
          rw [hup] at ep
          simp only [Term.inst] at ep
          cases ep
          rw [k.unsk_nonsk] at hb
          · cases hb
          · rintro c hc rfl
            exact k.fresh c hc ⟨u, hu, Or.inr (Or.inl (by rw [hup]; rfl))⟩
    apply (interpolation G _ hH').2
    refine ⟨N, ?_⟩
    rintro t ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨u, hu, he⟩ := hM _ ⟨v, hv, rfl⟩
    have es := congrArg Triple.s he
    have ep := congrArg Triple.p he
    have eo := congrArg Triple.o he
    simp only [Triple.inst] at es ep eo
    have : (v.mapT k.unsk).inst N = u := by
      obtain ⟨us, up, uo⟩ := u
      simp only [Triple.inst, Triple.mapT]
      rw [comp v hv _ (Or.inl rfl), comp v hv _ (Or.inr (Or.inl rfl)),
        comp v hv _ (Or.inr (Or.inr rfl)), es, ep, eo,
        k.unsk_inst_G hu _ (Or.inl rfl), k.unsk_inst_G hu _ (Or.inr (Or.inl rfl)),
        k.unsk_inst_G hu _ (Or.inr (Or.inr rfl))]
    rw [this]; exact hu
  · -- H = sk(ks(H))
    have back : ∀ v, H v → ∀ x : Term, (x = v.s ∨ x = v.p ∨ x = v.o) →
        (k.unsk x).inst k.map = x := by
      intro v hv x hx
      cases x with
      | bnode b =>
        have hb : ¬ G.bnodes b := fun hg => hdisj b hg ⟨v, hv, by
          rcases hx with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr h.symm)⟩
        simp [unsk, Term.inst, k.map_of_not_bnode hb]
      | iri i =>
        by_cases hs : ∃ c, G.bnodes c ∧ k.sk c = i
        · obtain ⟨c, hc, rfl⟩ := hs
          rw [k.unsk_sk hc]; simp [Term.inst, k.map_of_bnode hc]
        · have hn : ∀ c, G.bnodes c → k.sk c ≠ i := fun c hc e => hs ⟨c, hc, e⟩
          rw [k.unsk_nonsk hn]; rfl
      | lit l => rfl
    funext t; apply propext
    constructor
    · intro ht
      refine ⟨t.mapT k.unsk, ⟨t, ht, rfl⟩, ?_⟩
      obtain ⟨ts, tp, to⟩ := t
      simp only [Triple.inst, Triple.mapT]
      rw [back _ ht _ (Or.inl rfl), back _ ht _ (Or.inr (Or.inl rfl)),
        back _ ht _ (Or.inr (Or.inr rfl))]
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      have : (v.mapT k.unsk).inst k.map = v := by
        obtain ⟨vs, vp, vo⟩ := v
        simp only [Triple.inst, Triple.mapT]
        rw [back _ hv _ (Or.inl rfl), back _ hv _ (Or.inr (Or.inl rfl)),
          back _ hv _ (Or.inr (Or.inr rfl))]
      rw [this]; exact hv

end Skolemization

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
