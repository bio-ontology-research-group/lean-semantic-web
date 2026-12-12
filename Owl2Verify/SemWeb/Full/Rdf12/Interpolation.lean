import Owl2Verify.SemWeb.Full.Rdf12.Semantics

/-!
  Owl2Verify.SemWeb.Full.Rdf12.Interpolation: Part III of the Lean translation of RDF 1.2
  Semantics (CRD 10 December 2026).  Section 5.3 "Properties of simple entailment and
  satisfiability" (non-normative) with the proofs of Appendix B, and Section 6 "Skolemization".
  Completion pass, December 2026.

  Two representation conditions appear in the hypotheses of the results below; both are explained
  in the coverage file:
  * `Graph.IsNorm`: every language tag is written in lower case.  RDF 1.2 makes `"chat"@fr` and
    `"chat"@FR` one literal; the Lean type `Literal` keeps the tag as written, so a syntactic
    statement such as "a subgraph of G is an instance of E" is only meaningful on one
    representative per literal.  Every RDF 1.2 graph has exactly one such representation.
  * `Graph.PredBnodeFree`: no blank node in predicate position (also inside triple terms).  This
    holds for every RDF graph (`Graph.IsRdf.predBnodeFree`).  For generalized graphs the claim "a
    graph is simply entailed by any of its instances" is false (`instance_not_entails_generalized`,
    review finding NRDF-20 / Observation 9).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

/-! ## Blank nodes in predicate position -/

/-- No blank node occurs in predicate position, at any depth. -/
def Term.PredBnodeFree : Term → Prop
  | .tt s p o => s.PredBnodeFree ∧ (∀ b, p ≠ .bnode b) ∧ p.PredBnodeFree ∧ o.PredBnodeFree
  | _ => True

def Triple.PredBnodeFree (t : Triple) : Prop :=
  t.s.PredBnodeFree ∧ (∀ b, t.p ≠ .bnode b) ∧ t.p.PredBnodeFree ∧ t.o.PredBnodeFree

def Graph.PredBnodeFree (G : Graph) : Prop := ∀ t, G t → t.PredBnodeFree

theorem Term.predBnodeFree_of_basic {t : Term} (h : t.IsBasic = true) : t.PredBnodeFree := by
  cases t with
  | tt _ _ _ => simp [Term.IsBasic] at h
  | _ => trivial

theorem Triple.IsRdf.predBnodeFree {t : Triple} (h : t.IsRdf) : t.PredBnodeFree := by
  induction h with
  | basic hs hp ho =>
    refine ⟨Term.predBnodeFree_of_basic (Term.isBasic_of_iriOrBnode hs), ?_, ?_,
      Term.predBnodeFree_of_basic ho⟩
    · intro b hb; subst hb; simp [Term.isIri] at hp
    · rename_i p _; cases p <;> simp_all [Term.isIri, Term.PredBnodeFree]
  | nested hs hp _ ih =>
    refine ⟨Term.predBnodeFree_of_basic (Term.isBasic_of_iriOrBnode hs), ?_, ?_, ih⟩
    · intro b hb; subst hb; simp [Term.isIri] at hp
    · rename_i p _ _ _ _; cases p <;> simp_all [Term.isIri, Term.PredBnodeFree]

/-- Every RDF graph is free of blank nodes in predicate position. -/
theorem Graph.IsRdf.predBnodeFree {G : Graph} (h : G.IsRdf) : G.PredBnodeFree :=
  fun t ht => (h t ht).predBnodeFree

/-! ## "A graph is simply entailed by any of its instances" (5.3, proof in Appendix B) -/

section Instances
variable (I : SimpleInterp) (A : BNode → I.U) (M : BNode → Option Term)

open Classical in
/-- Appendix B proof: "For blank nodes n in G which are not in H define A(n)=I(M(n))".  The new
assignment gives each blank node the denotation of its image, when that exists in IR. -/
noncomputable def instA : BNode → I.U :=
  fun b => if h : ∃ u, I.Den A ((Term.bnode b).inst M) u ∧ I.IR u then h.choose else A b

theorem instA_IR (hA : ∀ b, I.IR (A b)) (b : BNode) : I.IR (instA I A M b) := by
  unfold instA
  split
  · rename_i h; exact h.choose_spec.2
  · exact hA b

theorem den_of_den_inst : ∀ t : Term, t.PredBnodeFree → ∀ u, I.Den A (t.inst M) u →
    ((∃ b, t = .bnode b) → I.IR u) → I.Den (instA I A M) t u := by
  intro t
  induction t with
  | iri i =>
    intro _ u h _
    have h' : I.Den A (.iri i) u := h
    cases h'; exact .iri
  | lit l =>
    intro _ u h _
    have h' : I.Den A (.lit l) u := h
    cases h' with | lit h => exact .lit h
  | bnode b =>
    intro _ u h hIR
    have hex : ∃ u, I.Den A ((Term.bnode b).inst M) u ∧ I.IR u := ⟨u, h, hIR ⟨b, rfl⟩⟩
    have e : instA I A M b = u := by
      unfold instA
      rw [dif_pos hex]
      exact SimpleInterp.den_unique hex.choose_spec.1 h
    rw [← e]; exact .bnode
  | tt s p o ihs ihp iho =>
    intro hpbf u h _
    obtain ⟨hs, hpb, hp, ho⟩ := hpbf
    have h' : I.Den A (.tt (s.inst M) (p.inst M) (o.inst M)) u := h
    cases h' with
    | tt a b c hx hy hz =>
      exact .tt (ihs hs _ a (fun _ => hx))
        (ihp hp _ b (fun ⟨b', hb'⟩ => absurd hb' (hpb b'))) (iho ho _ c (fun _ => hz)) hx hy hz

end Instances

/-- Semantics 5.3: "A graph is simply entailed by any of its instances" -- for graphs without
blank nodes in predicate position (all RDF graphs).  Appendix B's proof. -/
theorem instance_entails {G : Graph} (hG : G.PredBnodeFree) (M : BNode → Option Term) :
    SimpleEntails (G.image (Triple.inst M)) G := by
  rintro I ⟨A, hA, hH⟩
  refine ⟨instA I A M, instA_IR I A M hA, fun t ht => ?_⟩
  obtain ⟨hs, hpb, hp, ho⟩ := hG t ht
  obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := hH (Triple.inst M t) ⟨t, ht, rfl⟩
  obtain ⟨_, hx, hz⟩ := I.IEXT_prop _ _ _ h5
  exact ⟨x, y, z, den_of_den_inst I A M _ hs x h1 (fun _ => hx),
    den_of_den_inst I A M _ hp y h2 (fun ⟨b, hb⟩ => absurd hb (hpb b)),
    den_of_den_inst I A M _ ho z h3 (fun _ => hz), h4, h5⟩

theorem Graph.IsInstance.entails {H G : Graph} (h : H.IsInstance G) (hG : G.PredBnodeFree) :
    SimpleEntails H G := by
  obtain ⟨M, rfl⟩ := h
  exact instance_entails hG M

/-! ### Generalized graphs: the claim fails (review NRDF-20, Observation 9) -/

/-- A simple interpretation where `ex:p` denotes a property that is not a resource. -/
def ipNotIrModel : SimpleInterp where
  U := Bool
  IR := fun u => u = false
  IP := fun u => u = true
  IEXT := fun y a b => y = true ∧ a = false ∧ b = false
  IS := fun i => if i = ⟨"http://example.org/p"⟩ then true else false
  IL := fun _ => some false
  IT := fun _ _ _ => false
  nonempty := ⟨false, rfl⟩
  IEXT_prop := fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩
  IS_mem := fun i => by
    show ((if i = ⟨"http://example.org/p"⟩ then true else false) = false) ∨
      ((if i = ⟨"http://example.org/p"⟩ then true else false) = true)
    split <;> decide
  IL_mem := fun _ _ h => by cases h; rfl
  IL_eqv := fun _ _ _ => rfl
  IT_mem := fun _ _ _ _ _ _ => rfl
  IT_inj := fun _ _ _ _ _ _ hx hy hz hx' hy' hz' _ =>
    ⟨Eq.trans hx (Eq.symm hx'), Eq.trans hy (Eq.symm hy'), Eq.trans hz (Eq.symm hz')⟩

/-- The generalized graph `ex:a _:0 ex:c` (blank node in predicate position). -/
def gBnPred : Graph := Triple.single ⟨exI "a", .bnode ⟨0⟩, exI "c"⟩

/-- Its instance with `_:0` replaced by `ex:p`. -/
def instMp : BNode → Option Term := fun _ => some (exI "p")

/-- Observation 9 / NRDF-20, formalised: for generalized RDF, "A graph is simply entailed by any of
its instances" (5.3) is false.  `ex:a ex:p ex:c` is an instance of `ex:a _:0 ex:c` but does not
simply entail it: an IRI may denote a property outside IR, blank nodes only range over IR.  (Section
4 says the definitions "apply unchanged to generalized RDF triples"; 5.3 is non-normative.) -/
theorem instance_not_entails_generalized :
    Graph.IsInstance (gBnPred.image (Triple.inst instMp)) gBnPred ∧
    ¬ SimpleEntails (gBnPred.image (Triple.inst instMp)) gBnPred := by
  refine ⟨⟨instMp, rfl⟩, fun h => ?_⟩
  have hS : ipNotIrModel.Satisfies (gBnPred.image (Triple.inst instMp)) := by
    refine ⟨fun _ => false, fun _ => rfl, ?_⟩
    rintro t ⟨t0, ht0, rfl⟩
    have e : t0 = ⟨exI "a", .bnode ⟨0⟩, exI "c"⟩ := ht0
    subst e
    refine ⟨false, true, false, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · have : ipNotIrModel.IS ⟨"http://example.org/a"⟩ = false := by
        simp [ipNotIrModel]
      rw [← this]; exact .iri
    · have : ipNotIrModel.IS ⟨"http://example.org/p"⟩ = true := by simp [ipNotIrModel]
      rw [← this]; exact .iri
    · have : ipNotIrModel.IS ⟨"http://example.org/c"⟩ = false := by
        simp [ipNotIrModel]
      rw [← this]; exact .iri
  obtain ⟨A, hA, hG⟩ := h ipNotIrModel hS
  obtain ⟨x, y, z, _, hy, _, hp, _⟩ := hG _ rfl
  have hy' : ipNotIrModel.Den A (.bnode ⟨0⟩) y := hy
  cases hy'
  have h1 : A ⟨0⟩ = false := hA ⟨0⟩
  have h2 : A ⟨0⟩ = true := hp
  rw [h1] at h2; cases h2

/-! ## The Herbrand interpretation of Appendix B and the interpolation lemma -/

/-- Deep occurrence of a term in a graph (through every position, also of subject triple terms;
for RDF graphs the same as "appears", see Observation 8). -/
def Graph.Occ (G : Graph) (x : Term) : Prop :=
  ∃ t, G t ∧ (Term.Occurs x t.s ∨ Term.Occurs x t.p ∨ Term.Occurs x t.o)

/-- Appendix B: "IP is the set of all n such that some triple <a n b> appears in G" (asserted, or
as a triple term). -/
def Graph.PredOcc (G : Graph) (p : Term) : Prop :=
  (∃ t, G t ∧ t.p = p) ∨ ∃ s o, G.Occ (.tt s p o)

/-- Lower-case language tags throughout (one representative per RDF 1.2 literal). -/
def Graph.IsNorm (G : Graph) : Prop :=
  ∀ t, G t → t.s.norm = t.s ∧ t.p.norm = t.p ∧ t.o.norm = t.o

theorem Term.Occurs.trans {x y z : Term} (h1 : Term.Occurs x y) (h2 : Term.Occurs y z) :
    Term.Occurs x z := by
  induction h2 with
  | refl => exact h1
  | subS _ ih => exact .subS ih
  | subP _ ih => exact .subP ih
  | subO _ ih => exact .subO ih

theorem Term.Occurs.norm {x t : Term} (h : Term.Occurs x t) (hn : t.norm = t) : x.norm = x := by
  induction h with
  | refl => exact hn
  | subS _ ih => simp only [Term.norm, Term.tt.injEq] at hn; exact ih hn.1
  | subP _ ih => simp only [Term.norm, Term.tt.injEq] at hn; exact ih hn.2.1
  | subO _ ih => simp only [Term.norm, Term.tt.injEq] at hn; exact ih hn.2.2

theorem Graph.Occ.sub {G : Graph} {x y : Term} (hy : G.Occ y) (h : Term.Occurs x y) : G.Occ x := by
  obtain ⟨t, ht, h'⟩ := hy
  exact ⟨t, ht, h'.elim (fun h' => .inl (h.trans h')) (fun h' => h'.elim
    (fun h' => .inr (.inl (h.trans h'))) (fun h' => .inr (.inr (h.trans h'))))⟩

theorem Graph.Occ.norm {G : Graph} (hG : G.IsNorm) {x : Term} (h : G.Occ x) : x.norm = x := by
  obtain ⟨t, ht, h'⟩ := h
  obtain ⟨n1, n2, n3⟩ := hG t ht
  rcases h' with h' | h' | h'
  · exact h'.norm n1
  · exact h'.norm n2
  · exact h'.norm n3

/-- The universe of the Herbrand interpretation: terms of the graph, `IT`-tuples, and one extra
element `dummy` (the text's "For IRIs which do not occur in G, assign them values in IR at
random"; it also keeps IR non-empty when G is empty). -/
inductive HU where
  | dummy
  | tm (t : Term)
  | tup (a b c : HU)

/-- The denotation of a term of G in the Herbrand interpretation: "I(n)=n for each name n,
IT(s,p,o)=<s,p,o>", "the triple terms appearing in G denote themselves". -/
def HU.enc : Term → HU
  | .tt s p o => .tup (HU.enc s) (HU.enc p) (HU.enc o)
  | t => .tm t

def HU.dec : HU → Term
  | .dummy => .bnode ⟨0⟩
  | .tm t => t
  | .tup a b c => .tt (HU.dec a) (HU.dec b) (HU.dec c)

theorem HU.dec_enc (t : Term) : HU.dec (HU.enc t) = t := by
  induction t with
  | tt s p o ihs ihp iho => simp [HU.enc, HU.dec, ihs, ihp, iho]
  | _ => rfl

theorem HU.enc_ne_dummy (t : Term) : HU.enc t ≠ .dummy := by
  cases t <;> simp [HU.enc]

theorem HU.enc_tm {t x : Term} (h : HU.tm x = HU.enc t) : t = x := by
  cases t <;> simp_all [HU.enc]

theorem HU.enc_tup {t : Term} {a b c : HU} (h : HU.tup a b c = HU.enc t) :
    ∃ s p o, t = .tt s p o ∧ a = HU.enc s ∧ b = HU.enc p ∧ c = HU.enc o := by
  cases t with
  | tt s p o =>
    simp only [HU.enc, HU.tup.injEq] at h
    exact ⟨s, p, o, rfl, h.1, h.2.1, h.2.2⟩
  | _ => simp [HU.enc] at h

section Herbrand
variable (G : Graph)

/-- Appendix B: IP. -/
def herbIP (n : HU) : Prop := ∃ p, G.PredOcc p ∧ HU.enc p = n

/-- Appendix B: "IR is the smallest set that contains the names and blank nodes which appear in G
and that contains <s,p,o> whenever s and o are in IR and p is in IP" (plus `dummy`). -/
inductive herbIR : HU → Prop
  | dummy : herbIR .dummy
  | base {x : Term} : G.Occ x → x.IsBasic = true → herbIR (.tm x)
  | tup {a b c : HU} : herbIR a → herbIP G b → herbIR c → herbIR (.tup a b c)

theorem herbIR_occ : ∀ x : Term, G.Occ x → herbIR G (HU.enc x) := by
  intro x
  induction x with
  | iri i => intro h; exact .base h rfl
  | bnode b => intro h; exact .base h rfl
  | lit l => intro h; exact .base h rfl
  | tt s p o ihs _ iho =>
    intro h
    exact .tup (ihs (h.sub (.subS (.refl _)))) ⟨p, .inr ⟨s, o, h⟩, rfl⟩ (iho (h.sub (.subO (.refl _))))

open Classical in
/-- The Herbrand interpretation of Appendix B (10 December 2026 text). -/
noncomputable def herbInterp : SimpleInterp where
  U := HU
  IR := herbIR G
  IP := herbIP G
  IEXT := fun n a b => ∃ t, G t ∧ HU.enc t.s = a ∧ HU.enc t.p = n ∧ HU.enc t.o = b
  IS := fun i => if G.Occ (.iri i) then .tm (.iri i) else .dummy
  IL := fun l => some (if G.Occ (Term.lit l).norm then .tm (Term.lit l).norm else .dummy)
  IT := HU.tup
  nonempty := ⟨.dummy, .dummy⟩
  IEXT_prop := by
    rintro n a b ⟨t, ht, rfl, rfl, rfl⟩
    exact ⟨⟨t.p, .inl ⟨t, ht, rfl⟩, rfl⟩, herbIR_occ G _ ⟨t, ht, .inl (.refl _)⟩,
      herbIR_occ G _ ⟨t, ht, .inr (.inr (.refl _))⟩⟩
  IS_mem := by
    intro i; left
    by_cases h : G.Occ (.iri i)
    · simp only [h, ite_true]; exact .base h rfl
    · simp only [h, ite_false]; exact .dummy
  IL_mem := by
    intro l u h
    cases h
    by_cases h : G.Occ (Term.lit l).norm
    · simp only [h, ite_true]; exact .base h rfl
    · simp only [h, ite_false]; exact .dummy
  IL_eqv := by
    intro a b h
    have : (Term.lit a).norm = (Term.lit b).norm := Term.eqv_lit.2 h
    simp only [this]
  IT_mem := fun _ _ _ ha hb hc => .tup ha hb hc
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩

open Classical in
/-- "With A(b)=b for every blank node b appearing in G". -/
noncomputable def herbA : BNode → HU := fun b => if G.Occ (.bnode b) then .tm (.bnode b) else .dummy

theorem herbA_IR (b : BNode) : herbIR G (herbA G b) := by
  unfold herbA
  by_cases h : G.Occ (.bnode b)
  · simp only [h, ite_true]; exact .base h rfl
  · simp only [h, ite_false]; exact .dummy

open Classical in
theorem herb_den_self (hG : G.IsNorm) : ∀ x : Term, G.Occ x →
    (herbInterp G).Den (herbA G) x (HU.enc x) := by
  intro x
  induction x with
  | iri i =>
    intro h
    have e : (herbInterp G).IS i = HU.enc (.iri i) := by
      show (if G.Occ (.iri i) then HU.tm (.iri i) else .dummy) = _
      rw [if_pos h]; rfl
    rw [← e]; exact .iri
  | bnode b =>
    intro h
    have e : herbA G b = HU.enc (.bnode b) := by
      unfold herbA; rw [if_pos h]; rfl
    rw [← e]; exact .bnode
  | lit l =>
    intro h
    have hn : (Term.lit l).norm = Term.lit l := h.norm hG
    refine .lit ?_
    show some (if G.Occ (Term.lit l).norm then HU.tm (Term.lit l).norm else .dummy) = _
    rw [hn, if_pos h]; rfl
  | tt s p o ihs ihp iho =>
    intro h
    exact .tt (ihs (h.sub (.subS (.refl _)))) (ihp (h.sub (.subP (.refl _))))
      (iho (h.sub (.subO (.refl _)))) (herbIR_occ G _ (h.sub (.subS (.refl _))))
      ⟨p, .inr ⟨s, o, h⟩, rfl⟩ (herbIR_occ G _ (h.sub (.subO (.refl _))))

/-- Appendix B: "With A(b)=b ..., I satisfies G". -/
theorem herb_satisfies (hG : G.IsNorm) : (herbInterp G).Satisfies G := by
  refine ⟨herbA G, herbA_IR G, fun t ht => ?_⟩
  exact ⟨_, _, _, herb_den_self G hG _ ⟨t, ht, .inl (.refl _)⟩,
    herb_den_self G hG _ ⟨t, ht, .inr (.inl (.refl _))⟩,
    herb_den_self G hG _ ⟨t, ht, .inr (.inr (.refl _))⟩,
    ⟨t.p, .inl ⟨t, ht, rfl⟩, rfl⟩, ⟨t, ht, rfl, rfl, rfl⟩⟩

open Classical in
/-- Appendix B: "the triple <[I+A](s) I(p) [I+A](o)> is in G.  But this is an instance of <s p o>
under the instance mapping A": decoding a denotation that is the code of a term of G gives the
instance. -/
theorem herb_back (A : BNode → HU) : ∀ u : Term, u.norm = u → ∀ w, (herbInterp G).Den A u w →
    ∀ g : Term, w = HU.enc g → u.inst (fun b => some (HU.dec (A b))) = g := by
  intro u
  induction u with
  | iri i =>
    intro _ w h g hg
    cases h
    change (if G.Occ (.iri i) then HU.tm (.iri i) else .dummy) = _ at hg
    by_cases hc : G.Occ (.iri i)
    · rw [if_pos hc] at hg; exact (HU.enc_tm hg).symm
    · rw [if_neg hc] at hg; exact absurd hg.symm (HU.enc_ne_dummy g)
  | lit l =>
    intro hn w h g hg
    cases h with
    | lit h =>
      change some (if G.Occ (Term.lit l).norm then HU.tm (Term.lit l).norm else .dummy) = _ at h
      rw [hn] at h
      have h := Option.some.inj h
      by_cases hc : G.Occ (Term.lit l)
      · rw [if_pos hc] at h; rw [← h] at hg; exact (HU.enc_tm hg).symm
      · rw [if_neg hc] at h; rw [← h] at hg; exact absurd hg.symm (HU.enc_ne_dummy g)
  | bnode b =>
    intro _ w h g hg
    cases h
    show HU.dec (A b) = g
    rw [hg, HU.dec_enc]
  | tt s p o ihs ihp iho =>
    intro hn w h g hg
    simp only [Term.norm, Term.tt.injEq] at hn
    cases h with
    | tt a b c _ _ _ =>
      obtain ⟨s', p', o', rfl, e1, e2, e3⟩ := HU.enc_tup hg
      show Term.tt _ _ _ = _
      rw [ihs hn.1 _ a s' e1, ihp hn.2.1 _ b p' e2, iho hn.2.2 _ c o' e3]

end Herbrand

/-- Semantics 5.3 interpolation lemma, "only if" half (Appendix B, Herbrand model): if G simply
entails E then a subgraph of G is an instance of E.  For normalized G and E (lower-case tags). -/
theorem interpolation_only_if {G E : Graph} (hG : G.IsNorm) (hE : E.IsNorm)
    (h : SimpleEntails G E) : ∃ H, H.Subgraph G ∧ Graph.IsInstance H E := by
  obtain ⟨A, _, hA⟩ := h (herbInterp G) (herb_satisfies G hG)
  let M : BNode → Option Term := fun b => some (HU.dec (A b))
  refine ⟨E.image (Triple.inst M), ?_, ⟨M, rfl⟩⟩
  rintro t' ⟨t, ht, rfl⟩
  obtain ⟨x, y, z, h1, h2, h3, _, t'', ht'', e1, e2, e3⟩ := hA t ht
  obtain ⟨n1, n2, n3⟩ := hE t ht
  have k1 := herb_back G A _ n1 _ h1 _ e1.symm
  have k2 := herb_back G A _ n2 _ h2 _ e2.symm
  have k3 := herb_back G A _ n3 _ h3 _ e3.symm
  have : Triple.inst M t = t'' := by
    cases t''; simp only [Triple.inst, M] at *; rw [k1, k2, k3]
  rw [this]; exact ht''

/-- Semantics 5.3 interpolation lemma, "if" half: if a subgraph of G is an instance of E then G
simply entails E (E without blank nodes in predicate position; false otherwise, see
`instance_not_entails_generalized`). -/
theorem interpolation_if {G E : Graph} (hE : E.PredBnodeFree)
    (h : ∃ H, H.Subgraph G ∧ Graph.IsInstance H E) : SimpleEntails G E := by
  obtain ⟨H, hs, hi⟩ := h
  exact SimpleEntails.trans (entails_subgraph hs) (hi.entails hE)

/-- Semantics 5.3: "G simply entails a graph E if and only if a subgraph of G is an instance of E"
(`InterpolationLemma` of Semantics.lean), proved for normalized graphs with E free of blank
nodes in predicate position. -/
theorem interpolation {G E : Graph} (hG : G.IsNorm) (hE : E.IsNorm) (hE' : E.PredBnodeFree) :
    InterpolationLemma G E :=
  ⟨interpolation_only_if hG hE, interpolation_if hE'⟩

/-- The interpolation lemma for RDF graphs (normalized tags). -/
theorem interpolation_rdf {G E : Graph} (hG : G.IsNorm) (hE : E.IsNorm) (hR : E.IsRdf) :
    InterpolationLemma G E :=
  interpolation hG hE hR.predBnodeFree

/-! ## Consequences of interpolation (5.3, proofs in Appendix B) -/

/-- 5.3: "The empty graph ... does not simply entail any graph except itself." -/
theorem empty_entails_iff {E : Graph} (hE : E.IsNorm) :
    SimpleEntails Graph.empty E ↔ ∀ t, ¬ E t := by
  constructor
  · intro h t ht
    obtain ⟨H, hs, M, rfl⟩ := interpolation_only_if (G := Graph.empty) (fun _ h => h.elim) hE h
    exact hs _ ⟨t, ht, rfl⟩
  · intro h I ⟨A, hA, _⟩
    exact ⟨A, hA, fun t ht => absurd ht (h t)⟩

/-- Instance mappings preserve IRI occurrences. -/
theorem Term.Occurs.inst_iri {i : Iri} {t : Term} (M : BNode → Option Term)
    (h : Term.Occurs (.iri i) t) : Term.Occurs (.iri i) (t.inst M) := by
  induction h with
  | refl => exact .refl _
  | subS _ ih => exact .subS ih
  | subP _ ih => exact .subP ih
  | subO _ ih => exact .subO ih

/-- 5.3: "If E contains an IRI which does not occur anywhere in S, then S does not simply entail E."
(Appendix B: "every IRI in E must occur in that subgraph, so must occur in S".) -/
theorem unknown_iri_not_entailed {S E : Graph} (hS : S.IsNorm) (hE : E.IsNorm) (i : Iri)
    (hi : E.Occ (.iri i)) (hn : ¬ S.Occ (.iri i)) : ¬ SimpleEntails S E := by
  intro h
  obtain ⟨H, hs, M, rfl⟩ := interpolation_only_if hS hE h
  obtain ⟨t, ht, ho⟩ := hi
  apply hn
  refine ⟨Triple.inst M t, hs _ ⟨t, ht, rfl⟩, ?_⟩
  rcases ho with ho | ho | ho
  · exact .inl (ho.inst_iri M)
  · exact .inr (.inl (ho.inst_iri M))
  · exact .inr (.inr (ho.inst_iri M))

/-- A graph is finite when it is the set of members of a list. -/
def Graph.Finite (G : Graph) : Prop := ∃ L : List Triple, ∀ t, G t ↔ t ∈ L

/-- 5.3: "If S entails a finite graph E, then some finite subset S' of S entails E" (compactness),
for normalized S, E and E free of blank nodes in predicate position. -/
theorem compactness {S E : Graph} (hS : S.IsNorm) (hE : E.IsNorm) (hE' : E.PredBnodeFree)
    (hfin : E.Finite) (h : SimpleEntails S E) :
    ∃ S', S'.Subgraph S ∧ S'.Finite ∧ SimpleEntails S' E := by
  obtain ⟨H, hs, M, rfl⟩ := interpolation_only_if hS hE h
  obtain ⟨L, hL⟩ := hfin
  refine ⟨E.image (Triple.inst M), hs, ⟨L.map (Triple.inst M), fun t => ?_⟩,
    instance_entails hE' M⟩
  constructor
  · rintro ⟨t0, ht0, rfl⟩; exact List.mem_map.2 ⟨t0, (hL t0).1 ht0, rfl⟩
  · intro hm
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 hm
    exact ⟨t0, (hL t0).2 ht0, rfl⟩

/-- 5.3: "A graph simply entails all its subgraphs" and "If S is a subgraph of S' and S simply
entails E, then S' simply entails E" are `entails_subgraph` and `entails_mono` (Semantics.lean). -/
example {S S' E : Graph} (h : S.Subgraph S') (hE : SimpleEntails S E) : SimpleEntails S' E :=
  entails_mono h hE

/-! ## Instances of instances (Section 4) -/

/-- Composition of two instance mappings. -/
def instComp (M1 M2 : BNode → Option Term) : BNode → Option Term :=
  fun b => match M1 b with
    | some u => some (u.inst M2)
    | none => M2 b

theorem Term.inst_comp (M1 M2 : BNode → Option Term) (t : Term) :
    (t.inst M1).inst M2 = t.inst (instComp M1 M2) := by
  induction t with
  | bnode b =>
    simp only [Term.inst, instComp]
    cases M1 b <;> rfl
  | tt s p o ihs ihp iho => simp [Term.inst, ihs, ihp, iho]
  | _ => rfl

/-- Semantics 4: "an instance of an instance of G is an instance of G". -/
theorem Graph.IsInstance.trans {H K G : Graph} (h1 : H.IsInstance K) (h2 : K.IsInstance G) :
    H.IsInstance G := by
  obtain ⟨M2, rfl⟩ := h1
  obtain ⟨M1, rfl⟩ := h2
  refine ⟨instComp M1 M2, ?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨_, ⟨t0, ht0, rfl⟩, rfl⟩
    refine ⟨t0, ht0, ?_⟩
    simp [Triple.inst, Term.inst_comp]
  · rintro ⟨t0, ht0, rfl⟩
    refine ⟨Triple.inst M1 t0, ⟨t0, ht0, rfl⟩, ?_⟩
    simp [Triple.inst, Term.inst_comp]

/-- Semantics 4: "if H is an instance of G then every triple in H is an instance of at least one
triple in G". -/
theorem Graph.IsInstance.triple {H G : Graph} (h : H.IsInstance G) {t : Triple} (ht : H t) :
    ∃ M t0, G t0 ∧ t = Triple.inst M t0 := by
  obtain ⟨M, rfl⟩ := h
  obtain ⟨t0, ht0, rfl⟩ := ht
  exact ⟨M, t0, ht0, rfl⟩

/-! ## 6. Skolemization -/

/-- Skolemization is the instance mapping that sends every blank node to its Skolem IRI. -/
theorem Term.skolem_eq_inst (sk : BNode → Iri) (t : Term) :
    t.skolem sk = t.inst (fun b => some (.iri (sk b))) := by
  induction t with
  | tt s p o ihs ihp iho => simp [Term.skolem, Term.inst, ihs, ihp, iho]
  | _ => rfl

theorem Graph.skolem_eq_image (sk : BNode → Iri) (G : Graph) :
    G.skolem sk = G.image (Triple.inst (fun b => some (.iri (sk b)))) := by
  funext t
  apply propext
  constructor
  · rintro ⟨t0, ht0, rfl⟩
    exact ⟨t0, ht0, by simp [Triple.skolem, Triple.inst, Term.skolem_eq_inst]⟩
  · rintro ⟨t0, ht0, rfl⟩
    exact ⟨t0, ht0, by simp [Triple.skolem, Triple.inst, Term.skolem_eq_inst]⟩

/-- Semantics 6, property 1: "sk(G) simply entails G (since sk(G) is an instance of G.)"; also
Concepts Appendix B "This transformation produces a new graph which entails the original one".
For graphs without blank nodes in predicate position (all RDF graphs). -/
theorem skolem_entails {G : Graph} (hG : G.PredBnodeFree) (sk : BNode → Iri) :
    SimpleEntails (G.skolem sk) G := by
  rw [Graph.skolem_eq_image]; exact instance_entails hG _

/-- Semantics 6, property 1, read for generalized graphs (Semantics 4 and Appendix A apply the
definitions to generalized graphs): with `_:0 ↦ ex:p`, `sk({ex:a _:0 ex:c})` does not entail
`{ex:a _:0 ex:c}` (review NRDF-3/NRDF-20).  This does not bear on Concepts Appendix B, whose
sentence "This transformation produces a new graph which entails the original one" is about RDF
graphs, where no blank node is a predicate; there `skolem_entails` proves it (review XRDF-8). -/
theorem skolem_entails_fails_generalized :
    ¬ SimpleEntails (gBnPred.skolem (fun _ => ⟨"http://example.org/p"⟩)) gBnPred := by
  rw [Graph.skolem_eq_image]
  exact instance_not_entails_generalized.2

theorem Term.Occurs.skolem_bnode {b : BNode} {t : Term} (sk : BNode → Iri)
    (h : Term.Occurs (.bnode b) t) : Term.Occurs (.iri (sk b)) (t.skolem sk) := by
  induction h with
  | refl => exact .refl _
  | subS _ ih => exact .subS ih
  | subP _ ih => exact .subP ih
  | subO _ ih => exact .subO ih

theorem Term.skolem_norm (sk : BNode → Iri) {t : Term} (h : t.norm = t) :
    (t.skolem sk).norm = t.skolem sk := by
  induction t with
  | tt s p o ihs ihp iho =>
    simp only [Term.norm, Term.tt.injEq] at h
    simp only [Term.skolem, Term.norm, ihs h.1, ihp h.2.1, iho h.2.2]
  | iri _ => rfl
  | bnode _ => rfl
  | lit _ => exact h

/-- Semantics 6, property 2: "G does not simply entail sk(G) (since sk(G) contains IRIs not in G.)"
-- for a normalized G with a blank node `b` whose Skolem IRI does not occur in G. -/
theorem not_entails_skolem {G : Graph} (hG : G.IsNorm) (sk : BNode → Iri) (b : BNode)
    (hb : G.Occ (.bnode b)) (hnew : ¬ G.Occ (.iri (sk b))) : ¬ SimpleEntails G (G.skolem sk) := by
  apply unknown_iri_not_entailed hG ?_ (sk b) ?_ hnew
  · rintro t ⟨t0, ht0, rfl⟩
    obtain ⟨n1, n2, n3⟩ := hG t0 ht0
    exact ⟨Term.skolem_norm sk n1, Term.skolem_norm sk n2, Term.skolem_norm sk n3⟩
  · obtain ⟨t, ht, ho⟩ := hb
    refine ⟨t.skolem sk, ⟨t, ht, rfl⟩, ?_⟩
    rcases ho with ho | ho | ho
    · exact .inl (ho.skolem_bnode sk)
    · exact .inr (.inl (ho.skolem_bnode sk))
    · exact .inr (.inr (ho.skolem_bnode sk))

end Owl2Verify.SemWeb.Full.Rdf12
