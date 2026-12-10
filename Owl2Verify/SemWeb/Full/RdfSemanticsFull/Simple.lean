import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Syntax

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Simple

  RDF 1.1 Semantics, part 2 of 5: Section 3 (semantic extensions and entailment regimes),
  Section 5 (simple interpretations, blank nodes, shared blank nodes), Section 5.2 (simple
  entailment), Section 5.3 (properties of simple entailment, with the proofs of Appendix C),
  and Section 6 (skolemization).
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Section 5: simple interpretations -/

/-- Section 5, "Definition of a simple interpretation":
    1. a non-empty set IR of resources (the universe of I);
    2. a set IP, the set of properties of I;
    3. a mapping IEXT from IP into the powerset of IR × IR;
    4. a mapping IS from IRIs into (IR ∪ IP);
    5. a partial mapping IL from literals into IR.
    `U` is an ambient type holding IR and IP (the document leaves the relation between IR
    and IP open: "The sets IP and IP may overlap, indeed IP can be a subset of IR"). `IEXT p x y`
    means <x,y> ∈ IEXT(p); `IEXT_dom` says IEXT is a map *from IP* into pairs over IR. -/
structure SimpleInterp where
  U : Type
  IR : U → Prop
  IP : U → Prop
  IEXT : U → U → U → Prop
  IS : Iri → U
  IL : Literal → Option U
  IR_nonempty : ∃ x, IR x
  IEXT_dom : ∀ p x y, IEXT p x y → IP p ∧ IR x ∧ IR y
  IS_range : ∀ i, IR (IS i) ∨ IP (IS i)
  IL_range : ∀ l x, IL l = some x → IR x

namespace SimpleInterp

variable (I : SimpleInterp)

/-- Section 5, "Semantic conditions for ground graphs": "if E is a literal then
    I(E) = IL(E); if E is an IRI then I(E) = IS(E)".  Blank nodes get no denotation from I
    (Section 5.1: "Blank nodes themselves differ from other nodes in not being assigned a
    denotation by a simple interpretation"). -/
def den : Term → Option I.U
  | .iri i => some (I.IS i)
  | .lit l => I.IL l
  | .bnode _ => none

/-- Section 5.1: "[I+A](x)=I(x) when x is a name and [I+A](x)=A(x) when x is a blank
    node". -/
def plus (A : Nat → I.U) : Term → Option I.U
  | .bnode b => some (A b)
  | t => I.den t

/-- Section 5: "if E is a ground triple s p o. then I(E) = true if I(p) is in IP and the
    pair <I(s),I(o)> is in IEXT(I(p)), otherwise I(E) = false", for a given valuation of
    terms (I itself on ground triples, [I+A] in general).  An undefined denotation makes
    the triple false ("If IL(E) is undefined for some literal E then ... any triple
    containing it will be false"). -/
def TrueUnder (v : Term → Option I.U) (t : Triple) : Prop :=
  ∃ s p o, v t.s = some s ∧ v t.p = some p ∧ v t.o = some o ∧ I.IP p ∧ I.IEXT p s o

/-- Section 5: "if E is a ground RDF graph then I(E) = false if I(E') = false for some
    triple E' in E, otherwise I(E) = true" (for ground graphs). -/
def TrueGround (G : Graph) : Prop := ∀ t, G t → I.TrueUnder I.den t

/-- Section 5.1, "Semantic condition for blank nodes": "If E is an RDF graph then
    I(E) = true if [I+A](E) = true for some mapping A from the set of blank nodes in E to
    IR, otherwise I(E) = false".  A is taken total on all blank nodes with values in IR;
    `sat_iff_restricted` shows this agrees with maps defined only on the blank nodes of E. -/
def Sat (G : Graph) : Prop :=
  ∃ A : Nat → I.U, (∀ b, I.IR (A b)) ∧ ∀ t, G t → I.TrueUnder (I.plus A) t

open Classical in
/-- The valuation [I+A] for A defined only on the blank nodes of G. -/
noncomputable def restrictedVal (G : Graph) (A : (b : Nat) → G.bnodes b → I.U) : Term → Option I.U
  | .bnode b => if h : G.bnodes b then some (A b h) else none
  | x => I.den x

/-- The literal reading of Section 5.1: A defined only on the blank nodes in E. -/
def SatRestricted (G : Graph) : Prop :=
  ∃ A : (b : Nat) → G.bnodes b → I.U, (∀ b h, I.IR (A b h)) ∧
    ∀ t, G t → I.TrueUnder (I.restrictedVal G A) t

theorem restrictedVal_eq (G : Graph) (A : (b : Nat) → G.bnodes b → I.U) (A' : Nat → I.U)
    (hA : ∀ b h, A b h = A' b) (x : Term) (hx : ∀ b, x = .bnode b → G.bnodes b) :
    I.restrictedVal G A x = I.plus A' x := by
  cases x with
  | bnode b => simp [restrictedVal, plus, hx b rfl, hA]
  | _ => rfl

theorem sat_iff_restricted (G : Graph) : I.Sat G ↔ I.SatRestricted G := by
  classical
  have trans : ∀ (A : (b : Nat) → G.bnodes b → I.U) (A' : Nat → I.U), (∀ b h, A b h = A' b) →
      ∀ t, G t → (I.TrueUnder (I.restrictedVal G A) t ↔ I.TrueUnder (I.plus A') t) := by
    intro A A' hA t ht
    simp only [TrueUnder]
    rw [I.restrictedVal_eq G A A' hA _ (fun b e => ⟨t, ht, Or.inl e⟩),
      I.restrictedVal_eq G A A' hA _ (fun b e => ⟨t, ht, Or.inr (Or.inl e)⟩),
      I.restrictedVal_eq G A A' hA _ (fun b e => ⟨t, ht, Or.inr (Or.inr e)⟩)]
  constructor
  · rintro ⟨A, hA, hG⟩
    exact ⟨fun b _ => A b, fun b _ => hA b,
      fun t ht => (trans _ A (fun _ _ => rfl) t ht).2 (hG t ht)⟩
  · rintro ⟨A, hA, hG⟩
    obtain ⟨r, hr⟩ := I.IR_nonempty
    refine ⟨fun b => if h : G.bnodes b then A b h else r, ?_, ?_⟩
    · intro b; by_cases h : G.bnodes b <;> simp [h, hA, hr]
    · intro t ht
      exact (trans A _ (fun b h => by simp [h]) t ht).1 (hG t ht)

/-- On a ground triple, [I+A] and I agree. -/
theorem trueUnder_ground (A : Nat → I.U) {t : Triple} (ht : t.Ground) :
    I.TrueUnder (I.plus A) t ↔ I.TrueUnder I.den t := by
  obtain ⟨s, p, o⟩ := t
  have key : ∀ x : Term, (∀ b, x ≠ .bnode b) → I.plus A x = I.den x := by
    intro x hx; cases x with
    | bnode b => exact absurd rfl (hx b)
    | _ => rfl
  simp only [TrueUnder]
  rw [key s (fun b e => ht b (Or.inl e)), key p (fun b e => ht b (Or.inr (Or.inl e))),
    key o (fun b e => ht b (Or.inr (Or.inr e)))]

/-- For ground graphs the blank-node condition of 5.1 agrees with the ground conditions
    of Section 5. -/
theorem sat_ground_iff {G : Graph} (hG : G.Ground) : I.Sat G ↔ I.TrueGround G := by
  have hgt : ∀ t, G t → t.Ground := fun t ht b hb => hG b ⟨t, ht, hb⟩
  constructor
  · rintro ⟨A, _, h⟩ t ht; exact (I.trueUnder_ground A (hgt t ht)).1 (h t ht)
  · intro h
    obtain ⟨r, hr⟩ := I.IR_nonempty
    exact ⟨fun _ => r, fun _ => hr, fun t ht => (I.trueUnder_ground _ (hgt t ht)).2 (h t ht)⟩

/-- Section 5: "The final condition implies that the empty graph (the empty set of
    triples) is always true." -/
theorem sat_empty : I.Sat emptyGraph := by
  obtain ⟨r, hr⟩ := I.IR_nonempty
  exact ⟨fun _ => r, fun _ => hr, fun _ h => h.elim⟩

/-- Section 5: "If IL(E) is undefined for some literal E then E has no semantic value, so
    any triple containing it will be false". -/
theorem false_of_undefined_literal (v : Term → Option I.U) (t : Triple) (x : Term)
    (hx : x = t.s ∨ x = t.p ∨ x = t.o) (hv : v x = none) : ¬ I.TrueUnder v t := by
  rintro ⟨s, p, o, hs, hp, ho, _⟩
  rcases hx with rfl | rfl | rfl <;> simp_all

/-- Section 5: "Because of the domain conditions on IEXT, the denotation of the subject
    and object of any true triple will be in IR". -/
theorem true_triple_IR (v : Term → Option I.U) (t : Triple) (h : I.TrueUnder v t) :
    ∃ s o, v t.s = some s ∧ v t.o = some o ∧ I.IR s ∧ I.IR o := by
  obtain ⟨s, p, o, hs, _, ho, _, hext⟩ := h
  exact ⟨s, o, hs, ho, (I.IEXT_dom _ _ _ hext).2.1, (I.IEXT_dom _ _ _ hext).2.2⟩

end SimpleInterp

/-! ## Section 3: semantic extensions and entailment regimes -/

/-- Section 3: "A particular such set of semantic assumptions is called a semantic
    extension. Each semantic extension defines an entailment regime".  Section 5: "All
    semantic extensions ... MUST conform to these minimal truth conditions ... they MUST
    NOT modify or negate them".  A semantic extension is modelled as a class of structures
    `κ`, each with an underlying simple interpretation (its truth conditions are those of
    Section 5), together with the syntactic conditions it may impose ("Semantic extensions
    MAY impose special syntactic conditions or restrictions upon RDF graphs"). -/
structure SemanticExtension where
  κ : Type 1
  toSimple : κ → SimpleInterp
  wf : Graph → Prop

/-- The entailment regime of a semantic extension. -/
def SemanticExtension.Entails (X : SemanticExtension) (S E : Graph) : Prop :=
  ∀ k : X.κ, (X.toSimple k).Sat S → (X.toSimple k).Sat E

/-! ## Section 5.2: simple entailment -/

/-- Section 5.2: "I (simply) satisfies E when I(E)=true". -/
def SimpleInterp.Satisfies (I : SimpleInterp) (E : Graph) : Prop := I.Sat E

/-- Section 5.2: "E is (simply) satisfiable when a simple interpretation exists which
    satisfies it". -/
def SimplySatisfiable (E : Graph) : Prop := ∃ I : SimpleInterp, I.Sat E

/-- Section 5.2: "a graph G simply entails a graph E when every interpretation which
    satisfies G also satisfies E". -/
def SimpleEntails (G E : Graph) : Prop := ∀ I : SimpleInterp, I.Sat G → I.Sat E

/-- Section 5.2: "If two graphs E and F each entail the other then they are logically
    equivalent." -/
def SimpleEquivalent (E F : Graph) : Prop := SimpleEntails E F ∧ SimpleEntails F E

/-- Section 5.2: "Any process which constructs a graph E from some other graph S is
    (simply) valid if S simply entails E in every case, otherwise invalid." -/
def ValidProcess (proc : Graph → Graph) : Prop := ∀ S, SimpleEntails S (proc S)

/-- The simple semantic extension (the class of all simple interpretations). -/
def simpleExtension : SemanticExtension := ⟨SimpleInterp, id, fun _ => True⟩

/-- Section 3: "All entailment regimes MUST be monotonic extensions of the simple entailment
    regime ... if A simply entails B then A also entails B under any extended notion of
    entailment, provided that any syntactic conditions of the extension are also
    satisfied." -/
def SemanticExtension.MonotonicExt (X : SemanticExtension) : Prop :=
  ∀ A B, X.wf A → X.wf B → SimpleEntails A B → X.Entails A B

/-- Every semantic extension in the sense of Section 5 (a class of simple interpretations
    with the Section 5 truth conditions) satisfies the Section 3 MUST. -/
theorem SemanticExtension.monotonic (X : SemanticExtension) : X.MonotonicExt :=
  fun _ _ _ _ h _ hS => h _ hS

theorem simpleEntails_refl (G : Graph) : SimpleEntails G G := fun _ h => h

theorem simpleEntails_trans {A B C : Graph} (h1 : SimpleEntails A B) (h2 : SimpleEntails B C) :
    SimpleEntails A C := fun I h => h2 I (h1 I h)

/-! ## Section 5.3 (and Appendix C): properties of simple entailment -/

/-- The one-point interpretation of Appendix C ("Consider the simple interpretation with
    universe {x}, IEXT(x)= <x,x > and I(aaa)=x for any IRI aaa"); IL maps every literal to x. -/
def onePoint : SimpleInterp where
  U := Unit
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun _ _ _ => True
  IS := fun _ => ()
  IL := fun _ => some ()
  IR_nonempty := ⟨(), trivial⟩
  IEXT_dom := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩
  IS_range := fun _ => Or.inl trivial
  IL_range := fun _ _ _ => trivial

/-- Section 5.3: "Every graph is simply satisfiable." -/
theorem every_graph_satisfiable (G : Graph) : SimplySatisfiable G := by
  refine ⟨onePoint, fun _ => (), fun _ => trivial, ?_⟩
  intro t _
  have h : ∀ x : Term, onePoint.plus (fun _ => ()) x = some () := by
    intro x; cases x <;> rfl
  exact ⟨(), (), (), h _, h _, h _, trivial, trivial⟩

/-- The Herbrand interpretation of a graph (Appendix C, proof of interpolation): terms
    denote themselves, every term is a property, and <a,b> ∈ IEXT(n) just when <a n b> is in
    the graph.  (The universe is all terms, so the empty graph needs no special case.) -/
def herbrand (G : Graph) : SimpleInterp where
  U := Term
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun p x y => G ⟨x, p, y⟩
  IS := Term.iri
  IL := fun l => some (.lit l)
  IR_nonempty := ⟨.bnode 0, trivial⟩
  IEXT_dom := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩
  IS_range := fun _ => Or.inl trivial
  IL_range := fun _ _ _ => trivial

theorem herbrand_plus (G : Graph) (A : Nat → (herbrand G).U) (x : Term) :
    (herbrand G).plus A x = some (x.inst A) := by
  cases x <;> rfl

theorem herbrand_sat (G : Graph) : (herbrand G).Sat G := by
  refine ⟨Term.bnode, fun _ => trivial, ?_⟩
  intro t ht
  refine ⟨t.s, t.p, t.o, ?_, ?_, ?_, trivial, ?_⟩
  · exact (herbrand_plus G _ _).trans (congrArg some (Term.inst_id _))
  · exact (herbrand_plus G _ _).trans (congrArg some (Term.inst_id _))
  · exact (herbrand_plus G _ _).trans (congrArg some (Term.inst_id _))
  · exact ht

/-- No blank node occurs in predicate position (true of every RDF graph, not of every
    generalized RDF graph). -/
def Graph.NoBNodePred (G : Graph) : Prop := ∀ t, G t → ∀ b, t.p ≠ .bnode b

theorem Graph.isRdf_noBNodePred {G : Graph} (h : G.IsRdf) : G.NoBNodePred := by
  intro t ht b hb
  obtain ⟨_, i, hi⟩ := h t ht
  rw [hb] at hi; cases hi

/-- If an instance t[M] is true under [I+A], then t is true under [I+A'] where A' sends a
    blank node to the denotation of its image (when that is in IR), provided t has no blank
    node in predicate position. -/
theorem plus_inst (I : SimpleInterp) (A : Nat → I.U) (M : Nat → Term) (r : I.U) (hr : I.IR r) :
    let A' : Nat → I.U := fun b =>
      match I.plus A (M b) with
      | some u => @ite _ (I.IR u) (Classical.propDecidable _) u r
      | none => r
    (∀ b, I.IR (A' b)) ∧
    ∀ t : Triple, (∀ b, t.p ≠ .bnode b) →
      I.TrueUnder (I.plus A) (t.inst M) → I.TrueUnder (I.plus A') t := by
  classical
  intro A'
  constructor
  · intro b
    show I.IR (match I.plus A (M b) with
      | some u => @ite _ (I.IR u) (Classical.propDecidable _) u r
      | none => r)
    cases I.plus A (M b) with
    | none => exact hr
    | some u => by_cases h : I.IR u <;> simp [h, hr]
  · intro t hpt ht
    obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := ht
    have hIR := I.IEXT_dom _ _ _ hext
    have key : ∀ x : Term, ∀ u, I.IR u → I.plus A (x.inst M) = some u → I.plus A' x = some u := by
      intro x u hu hxu; cases x with
      | bnode b =>
        simp only [Term.inst] at hxu
        have e : A' b = u := by simp only [A']; rw [hxu]; simp [hu]
        show some (A' b) = some u
        rw [e]
      | _ => exact hxu
    have keyp : I.plus A (t.p.inst M) = some p → I.plus A' t.p = some p := by
      intro h; cases hq : t.p with
      | bnode b => exact absurd hq (hpt b)
      | _ => rw [hq] at h; exact h
    exact ⟨s, p, o, key _ _ hIR.2.1 hs, keyp hp, key _ _ hIR.2.2 ho, hip, hext⟩

/-- Section 5.3: "A graph is simply entailed by any of its instances" (Appendix C proof),
    for graphs without blank nodes in predicate position (all RDF graphs). -/
theorem instance_entails {G H : Graph} (hG : G.NoBNodePred) (h : H.InstanceOf G) :
    SimpleEntails H G := by
  obtain ⟨M, rfl⟩ := h
  rintro I ⟨A, hA, hH⟩
  obtain ⟨r, hr⟩ := I.IR_nonempty
  obtain ⟨hA', hT⟩ := plus_inst I A M r hr
  exact ⟨_, hA', fun t ht => hT t (hG t ht) (hH _ ⟨t, ht, rfl⟩)⟩

/-- Section 5.3: "A graph simply entails all its subgraphs." -/
theorem entails_subgraph {G H : Graph} (h : H.Subgraph G) : SimpleEntails G H := by
  rintro I ⟨A, hA, hG⟩; exact ⟨A, hA, fun t ht => hG t (h t ht)⟩

/-- Section 5.3, interpolation lemma: "G simply entails a graph E if and only if a subgraph
    of G is an instance of E."  The "if" direction needs E free of blank nodes in
    predicate position (`interpolation_generalized_fails` shows why). -/
theorem interpolation (G E : Graph) (hE : E.NoBNodePred) :
    SimpleEntails G E ↔ ∃ M : Nat → Term, (E.inst M).Subgraph G := by
  constructor
  · intro h
    obtain ⟨A, _, hE'⟩ := h (herbrand G) (herbrand_sat G)
    refine ⟨A, ?_⟩
    rintro t ⟨u, hu, rfl⟩
    obtain ⟨s, p, o, hs, hp, ho, _, hext⟩ := hE' u hu
    rw [herbrand_plus] at hs hp ho
    cases hs; cases hp; cases ho
    exact hext
  · rintro ⟨M, hM⟩
    exact simpleEntails_trans (entails_subgraph hM) (instance_entails hE ⟨M, rfl⟩)

/-- The "only if" half of interpolation holds for all generalized graphs. -/
theorem interpolation_only_if {G E : Graph} (h : SimpleEntails G E) :
    ∃ M : Nat → Term, (E.inst M).Subgraph G := by
  obtain ⟨A, _, hE'⟩ := h (herbrand G) (herbrand_sat G)
  refine ⟨A, ?_⟩
  rintro t ⟨u, hu, rfl⟩
  obtain ⟨s, p, o, hs, hp, ho, _, hext⟩ := hE' u hu
  rw [herbrand_plus] at hs hp ho
  cases hs; cases hp; cases ho
  exact hext

/-- Countermodel for the generalized reading: IR = {true}, IP = {false}, `ex:p` denotes the
    property `false` which is not a resource. -/
def genCounter : SimpleInterp where
  U := Bool
  IR := fun x => x = true
  IP := fun x => x = false
  IEXT := fun p x y => p = false ∧ x = true ∧ y = true
  IS := fun i => if i = .other "ex:p" then false else true
  IL := fun _ => some true
  IR_nonempty := ⟨true, rfl⟩
  IEXT_dom := fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩
  IS_range := fun i => by by_cases h : i = .other "ex:p" <;> simp [h]
  IL_range := fun _ _ h => by cases h; rfl

/-- Section 4 says "All the definitions in this document apply unchanged to generalized
    RDF triples, graphs, and datasets", but for generalized graphs "A graph is simply
    entailed by any of its instances" and the "if" half of interpolation fail:
    `ex:a ex:p ex:c` is an instance of `ex:a _:b ex:c` but does not simply entail it,
    because blank nodes range over IR while an IRI may denote a property outside IR. -/
theorem interpolation_generalized_fails :
    (ofList [⟨exI "ex:a", exI "ex:p", exI "ex:c"⟩]).InstanceOf
        (ofList [⟨exI "ex:a", .bnode 0, exI "ex:c"⟩]) ∧
      ¬ SimpleEntails (ofList [⟨exI "ex:a", exI "ex:p", exI "ex:c"⟩])
        (ofList [⟨exI "ex:a", .bnode 0, exI "ex:c"⟩]) := by
  constructor
  · refine ⟨fun _ => exI "ex:p", ?_⟩
    funext t; apply propext
    simp only [ofList, Graph.inst, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl; exact ⟨_, rfl, rfl⟩
    · rintro ⟨u, rfl, rfl⟩; rfl
  · intro h
    have hs : genCounter.Sat (ofList [⟨exI "ex:a", exI "ex:p", exI "ex:c"⟩]) := by
      refine ⟨fun _ => true, fun _ => rfl, ?_⟩
      intro t ht
      simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact ⟨true, false, true, by simp [SimpleInterp.plus, SimpleInterp.den, genCounter],
        by simp [SimpleInterp.plus, SimpleInterp.den, genCounter],
        by simp [SimpleInterp.plus, SimpleInterp.den, genCounter], rfl, rfl, rfl, rfl⟩
    obtain ⟨A, hA, hG⟩ := h _ hs
    obtain ⟨s, p, o, _, hp, _, hip, _⟩ := hG ⟨exI "ex:a", .bnode 0, exI "ex:c"⟩ (by simp [ofList])
    simp only [SimpleInterp.plus] at hp
    cases hp
    have h1 : A 0 = true := hA 0
    have h2 : A 0 = false := hip
    rw [h1] at h2; cases h2

/-- Section 5.3: "The empty graph is simply entailed by any graph". -/
theorem empty_entailed (G : Graph) : SimpleEntails G emptyGraph := fun I _ => I.sat_empty

/-- Section 5.3: the empty graph "does not simply entail any graph except itself"
    (Appendix C: "If G contains a triple <a b c>, then any simple interpretation I with
    IEXT(I(b))={ } makes G false"). -/
theorem empty_entails_only_empty (G : Graph) (h : SimpleEntails emptyGraph G) :
    ∀ t, ¬ G t := by
  intro t ht
  obtain ⟨M, hM⟩ := interpolation_only_if h
  exact hM _ ⟨t, ht, rfl⟩

/-- Section 5.3: "If S is a subgraph of S' and S simply entails E, then S' simply entails
    E." -/
theorem entails_mono {S S' E : Graph} (hs : S.Subgraph S') (h : SimpleEntails S E) :
    SimpleEntails S' E := simpleEntails_trans (entails_subgraph hs) h

/-- Section 5.3, compactness: "If S entails a finite graph E, then some finite subset S'
    of S entails E." -/
theorem compactness (S : Graph) (E : List Triple) (hE : (ofList E).NoBNodePred)
    (h : SimpleEntails S (ofList E)) :
    ∃ S' : List Triple, (∀ t ∈ S', S t) ∧ SimpleEntails (ofList S') (ofList E) := by
  obtain ⟨M, hM⟩ := interpolation_only_if h
  refine ⟨E.map (Triple.inst M), ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hM _ ⟨u, hu, rfl⟩
  · apply (interpolation _ _ hE).2
    refine ⟨M, ?_⟩
    rintro t ⟨u, hu, rfl⟩
    exact List.mem_map.2 ⟨u, hu, rfl⟩

theorem Term.names_inst {x : Term} {i : Iri} (M : Nat → Term) (h : x.names (.iri i)) :
    (x.inst M).names (.iri i) := by
  cases x with
  | bnode b => exact h.elim
  | _ => exact h

/-- Section 5.3: "If E contains an IRI which does not occur anywhere in S, then S does not
    simply entail E." -/
theorem new_iri_not_entailed {S E : Graph} {i : Iri} (hE : E.hasIri i) (hS : ¬ S.hasIri i) :
    ¬ SimpleEntails S E := by
  intro h
  obtain ⟨M, hM⟩ := interpolation_only_if h
  obtain ⟨t, ht, hn⟩ := hE
  apply hS
  refine ⟨t.inst M, hM _ ⟨t, ht, rfl⟩, ?_⟩
  rcases hn with hn | hn | hn
  · exact Or.inl (Term.names_inst M hn)
  · exact Or.inr (Or.inl (Term.names_inst M hn))
  · exact Or.inr (Or.inr (Term.names_inst M hn))

/-- Section 5.3: "If E is a lean graph and E' is a proper instance of E, then E does not
    simply entail E'."  Stated, not proved here (see the coverage file). -/
def LeanProperInstanceClaim : Prop :=
  ∀ E E' : Graph, E.Lean → E'.ProperInstanceOf E → ¬ SimpleEntails E E'

/-- Section 5.3: "When E is a ground graph, it is simply a matter of checking the subset
    relationship on sets of triples." -/
theorem ground_entails_iff (G E : Graph) (hE : E.Ground) :
    SimpleEntails G E ↔ E.Subgraph G := by
  have hg : ∀ t, E t → t.Ground := fun t ht b hb => hE b ⟨t, ht, hb⟩
  have hnp : E.NoBNodePred := fun t ht b hb => hg t ht b (Or.inr (Or.inl hb))
  rw [interpolation G E hnp]
  constructor
  · rintro ⟨M, hM⟩ t ht
    have := hM _ ⟨t, ht, rfl⟩
    rwa [Triple.inst_ground (hg t ht)] at this
  · intro h; exact ⟨Term.bnode, fun t ⟨u, hu, e⟩ => by rw [e, Triple.inst_ground (hg u hu)]; exact h u hu⟩

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
