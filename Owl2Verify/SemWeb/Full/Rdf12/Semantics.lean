import Owl2Verify.SemWeb.Full.Rdf12.Concepts

/-!
  Owl2Verify.SemWeb.Full.Rdf12.Semantics: Part II of the Lean translation of the new parts of
  "RDF 1.2 Semantics" (CRD 10 December 2026, https://www.w3.org/TR/rdf12-semantics/; first
  written against the CRD of 24 September 2026, whose Appendix B proofs are kept below as
  `appBInterp` / `appB_model_fails`).
  See `Rdf12/Concepts.lean` for conventions; coverage table: audit/semweb/coverage/rdf12.md.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

/-! # Part II. RDF 1.2 Semantics -/

/-! ## 4. Notation and terminology -/

/-- Semantics 4: "A name is any IRI or literal." -/
def Term.IsName : Term → Prop
  | .iri _ => True
  | .lit _ => True
  | _ => False

/-- Semantics 4: "A vocabulary is a set of names." -/
def IsVocabulary (V : Term → Prop) : Prop := ∀ t, V t → t.IsName

/-- Semantics 4: "The empty graph is the empty set of triples." -/
def Graph.empty : Graph := fun _ => False

/-- Semantics 4: "A subgraph of an RDF graph is a subset of the triples in the graph." -/
def Graph.Subgraph (H G : Graph) : Prop := ∀ t, H t → G t

/-- Semantics 4: "A proper subgraph is a proper subset of the triples in the graph." -/
def Graph.ProperSubgraph (H G : Graph) : Prop := H.Subgraph G ∧ ¬ G.Subgraph H

/-- Semantics 4: "A triple is identified with the singleton set containing it". -/
def Triple.single (t : Triple) : Graph := fun t' => t' = t

/-- Semantics 4 (new in 1.2): the substitution mapping `t[x/y]`: "If t = x then t[x/y] = y.
Otherwise, if t = (s,p,o) then t[x/y] = (s[x/y], p[x/y], o[x/y]).  Otherwise t[x/y] = t."  The
side condition "either y is not a triple term or x does not appear in y" is
`SubstOk`. -/
def Term.subst (x y : Term) : Term → Term
  | .iri i => if Term.iri i = x then y else .iri i
  | .bnode b => if Term.bnode b = x then y else .bnode b
  | .lit l => if Term.lit l = x then y else .lit l
  | .tt s p o => if Term.tt s p o = x then y else .tt (Term.subst x y s) (Term.subst x y p) (Term.subst x y o)

/-- "where either y is not a triple term or x does not appear in y": appearance of a term in a
term. -/
inductive Term.Occurs : Term → Term → Prop
  | refl (t : Term) : Term.Occurs t t
  | subS {x s p o : Term} : Term.Occurs x s → Term.Occurs x (.tt s p o)
  | subP {x s p o : Term} : Term.Occurs x p → Term.Occurs x (.tt s p o)
  | subO {x s p o : Term} : Term.Occurs x o → Term.Occurs x (.tt s p o)

def Term.SubstOk (x y : Term) : Prop := (∀ a b c, y ≠ .tt a b c) ∨ ¬ Term.Occurs x y

/-- Semantics 4: "(s,p,o)[x/y] as (s[x/y], p[x/y], o[x/y])". -/
def Triple.subst (x y : Term) (t : Triple) : Triple := ⟨Term.subst x y t.s, Term.subst x y t.p, Term.subst x y t.o⟩

/-- Semantics 4: "G[x/y] as the result of applying [x/y] to each triple t in G." -/
def Graph.subst (x y : Term) (G : Graph) : Graph := fun t' => ∃ t, G t ∧ t.subst x y = t'

/-- Example: `ex:a ex:p "1"[ "1" / _:n ]` -/
example : Term.subst (exI "o") (.bnode ⟨0⟩) (Term.tt (exI "a") (exI "p") (exI "o"))
    = .tt (exI "a") (exI "p") (.bnode ⟨0⟩) := by decide +kernel

/-- Semantics 4: replacing an inner triple term (the use made by pattern rdfs14). -/
example : Term.subst (.tt (exI "c") (exI "d") (exI "e")) (.bnode ⟨0⟩)
    (Term.tt (exI "a") (exI "p") (.tt (exI "c") (exI "d") (exI "e"))) = .tt (exI "a") (exI "p") (.bnode ⟨0⟩) := by
  decide +kernel

/-- Semantics 4: "Suppose that M is a functional mapping from a set of blank nodes to some set
of RDF terms."  Partial: unmapped blank nodes stay. -/
def Term.inst (M : BNode → Option Term) : Term → Term
  | .bnode b => (M b).getD (.bnode b)
  | .tt s p o => .tt (s.inst M) (p.inst M) (o.inst M)
  | t => t

def Triple.inst (M : BNode → Option Term) (t : Triple) : Triple :=
  ⟨t.s.inst M, t.p.inst M, t.o.inst M⟩

def Graph.image (f : Triple → Triple) (G : Graph) : Graph := fun t' => ∃ t, G t ∧ f t = t'

/-- Semantics 4: "Any graph obtained from a graph G by replacing some or all of the blank nodes
N appearing in G by M(N) is an instance of G." -/
def Graph.IsInstance (H G : Graph) : Prop := ∃ M, H = G.image (Triple.inst M)

/-- A blank node appears in the graph. -/
def Graph.HasBNode (G : Graph) (b : BNode) : Prop := G.TermAppears (.bnode b)

/-- Semantics 4: "A proper instance of a graph is an instance in which a blank node has been
mapped into something other than a blank node, or two blank nodes in the graph have been mapped
into the same blank node." -/
def Graph.IsProperInstance (H G : Graph) : Prop :=
  ∃ M, H = G.image (Triple.inst M) ∧
    ((∃ b, G.HasBNode b ∧ ∀ b', (Term.bnode b).inst M ≠ .bnode b') ∨
     (∃ b1 b2, b1 ≠ b2 ∧ G.HasBNode b1 ∧ G.HasBNode b2 ∧ (Term.bnode b1).inst M = (Term.bnode b2).inst M))

/-- Semantics 4: "Any graph is an instance of itself". -/
theorem Graph.instance_refl (G : Graph) : G.IsInstance G := by
  refine ⟨fun _ => none, ?_⟩
  funext t
  apply propext
  constructor
  · intro h
    refine ⟨t, h, ?_⟩
    have h1 : ∀ u : Term, u.inst (fun _ => none) = u := by
      intro u
      induction u with
      | iri _ => rfl
      | bnode _ => rfl
      | lit _ => rfl
      | tt s p o ihs ihp iho => simp [Term.inst, ihs, ihp, iho]
    simp [Triple.inst, h1]
  · rintro ⟨t', h, rfl⟩
    have h1 : ∀ u : Term, u.inst (fun _ => none) = u := by
      intro u
      induction u with
      | iri _ => rfl
      | bnode _ => rfl
      | lit _ => rfl
      | tt s p o ihs ihp iho => simp [Term.inst, ihs, ihp, iho]
    simpa [Triple.inst, h1] using h

/-- Semantics 4: "An RDF graph is lean if it has no instance which is a proper subgraph of
itself." -/
def Graph.Lean (G : Graph) : Prop := ¬ ∃ H, Graph.IsInstance H G ∧ H.ProperSubgraph G

/-- Semantics 4, Example 1 (not lean): `ex:a ex:p _:x . _:y ex:p _:x .` -/
def ex1 : Graph := fun t => t = ⟨exI "a", exI "p", .bnode ⟨0⟩⟩ ∨ t = ⟨.bnode ⟨1⟩, exI "p", .bnode ⟨0⟩⟩
/-- Semantics 4, Example 2 (lean): `ex:a ex:p _:x . _:x ex:p _:x .` -/
def ex2 : Graph := fun t => t = ⟨exI "a", exI "p", .bnode ⟨0⟩⟩ ∨ t = ⟨.bnode ⟨0⟩, exI "p", .bnode ⟨0⟩⟩

theorem ex1_not_lean : ¬ ex1.Lean := by
  intro h
  apply h
  -- map _:y (id 1) to ex:a
  refine ⟨ex1.image (Triple.inst (fun b => if b.id = 1 then some (exI "a") else none)), ⟨_, rfl⟩, ?_, ?_⟩
  · rintro t ⟨t', ht', rfl⟩
    rcases ht' with rfl | rfl
    · left; rfl
    · left; rfl
  · intro hsub
    have := hsub ⟨.bnode ⟨1⟩, exI "p", .bnode ⟨0⟩⟩ (Or.inr rfl)
    obtain ⟨t', ht', he⟩ := this
    rcases ht' with rfl | rfl <;> simp [Triple.inst, Term.inst, exI] at he

theorem ex2_lean : ex2.Lean := by
  rintro ⟨H, ⟨M, hH⟩, hsub, hnsub⟩
  subst hH
  apply hnsub
  have h1 := hsub (Triple.inst M ⟨.bnode ⟨0⟩, exI "p", .bnode ⟨0⟩⟩) ⟨_, Or.inr rfl, rfl⟩
  rcases h1 with h1 | h1
  · exfalso
    have h1' := congrArg Triple.o h1
    have h1'' := congrArg Triple.s h1
    simp [Triple.inst, Term.inst, exI] at h1' h1''
    rw [h1''] at h1'
    simp at h1'
  · have hMx : (M ⟨0⟩).getD (.bnode ⟨0⟩) = .bnode ⟨0⟩ := by
      have := congrArg Triple.s h1
      simpa [Triple.inst, Term.inst] using this
    intro t ht
    refine ⟨t, ht, ?_⟩
    rcases ht with rfl | rfl
    · simp [Triple.inst, Term.inst, hMx, exI]
    · simp [Triple.inst, Term.inst, hMx, exI]

/-! ### 4.1 Shared blank nodes, unions, and merges -/

/-- Semantics 4.1: union of graphs. -/
def Graph.union (G H : Graph) : Graph := fun t => G t ∨ H t

/-- A graph's blank-node renaming (an injective map `BNode → BNode`) applied to a graph. -/
def Graph.rename (f : BNode → BNode) (G : Graph) : Graph :=
  G.image (Triple.inst (fun b => some (.bnode (f b))))

/-- Semantics 4.1: "A related operation, called merging, takes the union after forcing any
shared blank nodes, which occur in more than one graph, to be distinct in each graph."
MODELLING: `Merge G H M` holds when `M` is the union of renamed (injectively) copies of `G`
and `H` that have no blank node in common.  (This standardizes apart ALL blank nodes of the
second graph, not only the shared ones; the results agree up to isomorphism.) -/
def Graph.IsMerge (G H M : Graph) : Prop :=
  ∃ f g : BNode → BNode, Function.Injective f ∧ Function.Injective g ∧
    (∀ b, ¬ ((G.rename f).HasBNode b ∧ (H.rename g).HasBNode b)) ∧
    M = (G.rename f).union (H.rename g)

/-! ## 5. Simple interpretations -/

/-- Semantics 5: "A simple interpretation I is a structure consisting of: 1. A non-empty set IR,
the resources of I. 2. A set IP, the properties of I. 3. A mapping IEXT from IP into the powerset
of IR x IR. 4. A mapping IS from IRIs into (IR union IP). 5. A partial mapping IL from literals
into IR. 6. An injective mapping IT from IR x IP x IR into IR, the denotation mapping for triples
in I." (6 is new in RDF 1.2.)

MODELLING: a common carrier `U` with predicates `IR`, `IP` (so that IR and IP may overlap, as
the text says: "The sets IP and IR may overlap, indeed IP can be a subset of IR").  `IEXT x a b`
means `<a, b> ∈ IEXT(x)`; the partial mapping IEXT is total on `U` with empty extension outside
`IP` (field `IEXT_prop`).  `IL` is `Option`-valued.  `IT` is a total function on `U` whose values
outside `IR × IP × IR` are irrelevant.  `IL_eqv` is a REPRESENTATION field, not a reading of the
text: in RDF 1.2 `"chat"@fr` and `"chat"@FR` are one literal (Concepts 3.4), and IL is a mapping on
literals; the Lean type `Literal` keeps the tag as written, so two Lean values can stand for the
same RDF literal, and `IL_eqv` makes IL a function on RDF literals.  (Review NRDF-23: this is not
a gap in the specification.) -/
structure SimpleInterp where
  U : Type
  IR : U → Prop
  IP : U → Prop
  IEXT : U → U → U → Prop
  IS : Iri → U
  IL : Literal → Option U
  IT : U → U → U → U
  nonempty : ∃ x, IR x
  IEXT_prop : ∀ x a b, IEXT x a b → IP x ∧ IR a ∧ IR b
  IS_mem : ∀ i, IR (IS i) ∨ IP (IS i)
  IL_mem : ∀ l u, IL l = some u → IR u
  IL_eqv : ∀ a b, a.eqv b → IL a = IL b
  IT_mem : ∀ x y z, IR x → IP y → IR z → IR (IT x y z)
  IT_inj : ∀ x y z x' y' z', IR x → IP y → IR z → IR x' → IP y' → IR z' →
    IT x y z = IT x' y' z' → x = x' ∧ y = y' ∧ z = z'

/-- Semantics 5, "Semantic conditions for ground graphs", for terms: `GDen I E u` is `I(E) = u`:
"if E is a literal, I(E) = IL(E); if E is an IRI, I(E) = IS(E); if E is a ground triple term,
I(E) = IT(I(E.s), I(E.p), I(E.o))". -/
inductive SimpleInterp.GDen (I : SimpleInterp) : Term → I.U → Prop
  | lit {l u} : I.IL l = some u → GDen I (.lit l) u
  | iri {i} : GDen I (.iri i) (I.IS i)
  | tt {s p o x y z} : GDen I s x → GDen I p y → GDen I o z → I.IR x → I.IP y → I.IR z →
      GDen I (.tt s p o) (I.IT x y z)

/-- Semantics 5.1: "[I+A](x) = I(x) when x is a name; = A(x) when x is a blank node;
= IT([I+A](x.s), [I+A](x.p), [I+A](x.o)) when x is a triple term."  `A` maps blank nodes into
IR. -/
inductive SimpleInterp.Den (I : SimpleInterp) (A : BNode → I.U) : Term → I.U → Prop
  | lit {l u} : I.IL l = some u → Den I A (.lit l) u
  | iri {i} : Den I A (.iri i) (I.IS i)
  | bnode {b} : Den I A (.bnode b) (A b)
  | tt {s p o x y z} : Den I A s x → Den I A p y → Den I A o z → I.IR x → I.IP y → I.IR z →
      Den I A (.tt s p o) (I.IT x y z)

/-- Semantics 5: ground triples: "I(E) = true if I(p) is in IP and the pair <I(s),I(o)> is in
IEXT(I(p)), otherwise false". -/
def SimpleInterp.GTrue (I : SimpleInterp) (t : Triple) : Prop :=
  ∃ x y z, I.GDen t.s x ∧ I.GDen t.p y ∧ I.GDen t.o z ∧ I.IP y ∧ I.IEXT y x z

/-- Semantics 5: "if E is a ground RDF graph, then I(E) = false if I(E') = false for some triple
E' in E, otherwise I(E) = true." -/
def SimpleInterp.GGraphTrue (I : SimpleInterp) (G : Graph) : Prop := ∀ t, G t → I.GTrue t

/-- Semantics 5.1: truth of a triple under `[I+A]`. -/
def SimpleInterp.TrueUnder (I : SimpleInterp) (A : BNode → I.U) (t : Triple) : Prop :=
  ∃ x y z, I.Den A t.s x ∧ I.Den A t.p y ∧ I.Den A t.o z ∧ I.IP y ∧ I.IEXT y x z

/-- Semantics 5.1: graph true under `[I+A]`. -/
def SimpleInterp.GraphTrueUnder (I : SimpleInterp) (A : BNode → I.U) (G : Graph) : Prop :=
  ∀ t, G t → I.TrueUnder A t

/-- Semantics 5.1, "Semantic condition for blank nodes": "I(E) = true if [I+A](E) = true for some
mapping A from the set of blank nodes appearing in E to IR" (wording of the 10 December 2026 draft;
the 24 September draft said "blank nodes in E").  `A` is total on all blank nodes; its values on
blank nodes not appearing in E play no role, so this is the same condition. -/
def SimpleInterp.Satisfies (I : SimpleInterp) (G : Graph) : Prop :=
  ∃ A : BNode → I.U, (∀ b, I.IR (A b)) ∧ I.GraphTrueUnder A G

/-- Semantics 5.2: "G is (simply) satisfiable when a simple interpretation exists which satisfies
it". -/
def Satisfiable (G : Graph) : Prop := ∃ I : SimpleInterp, I.Satisfies G

/-- Semantics 5.2: "G simply entails E when every interpretation which satisfies G also
satisfies E". -/
def SimpleEntails (G E : Graph) : Prop := ∀ I : SimpleInterp, I.Satisfies G → I.Satisfies E

/-- Semantics 5.2: logical equivalence: "each entails the other". -/
def SimpleEquiv (G E : Graph) : Prop := SimpleEntails G E ∧ SimpleEntails E G

/-- Semantics 5.2: "If there are no (simple) interpretations that satisfy a graph then that
graph is inconsistent." -/
def Inconsistent (G : Graph) : Prop := ¬ Satisfiable G

/-- Semantics 5.2: "a process which constructs a graph E from some other graph S is valid if S
simply entails E in every case." -/
def ValidProcess (f : Graph → Graph) : Prop := ∀ S, SimpleEntails S (f S)

theorem SimpleEntails.refl (G : Graph) : SimpleEntails G G := fun _ h => h
theorem SimpleEntails.trans {G H E : Graph} (h1 : SimpleEntails G H) (h2 : SimpleEntails H E) :
    SimpleEntails G E := fun I h => h2 I (h1 I h)

/-- On ground terms, `[I+A]` and `I` agree (Semantics 5.1 "Extend this mapping ... using the
rules given above for ground graphs"). -/
theorem SimpleInterp.den_of_gden {I : SimpleInterp} {t : Term} {u : I.U} (A : BNode → I.U)
    (h : I.GDen t u) : I.Den A t u := by
  induction h with
  | lit h => exact .lit h
  | iri => exact .iri
  | tt _ _ _ hx hy hz ihs ihp iho => exact .tt ihs ihp iho hx hy hz

theorem SimpleInterp.gden_of_den {I : SimpleInterp} {t : Term} {u : I.U} (A : BNode → I.U)
    (hg : t.Ground = true) (h : I.Den A t u) : I.GDen t u := by
  induction h with
  | lit h => exact .lit h
  | iri => exact .iri
  | bnode => simp [Term.Ground] at hg
  | tt _ _ _ hx hy hz ihs ihp iho =>
    simp only [Term.Ground, Bool.and_eq_true] at hg
    exact .tt (ihs hg.1.1) (ihp hg.1.2) (iho hg.2) hx hy hz

/-- Denotations are unique: an interpretation is a function on terms. -/
theorem SimpleInterp.den_unique {I : SimpleInterp} {A : BNode → I.U} {t : Term} {u v : I.U}
    (h1 : I.Den A t u) (h2 : I.Den A t v) : u = v := by
  induction h1 generalizing v with
  | lit h => cases h2 with | lit h' => rw [h] at h'; exact Option.some.inj h'
  | iri => cases h2; rfl
  | bnode => cases h2; rfl
  | tt _ _ _ _ _ _ ihs ihp iho =>
    cases h2 with
    | tt a b c _ _ _ => rw [ihs a, ihp b, iho c]

/-- Ground graphs are satisfied under `I` iff true in the ground sense (for a ground graph the
blank-node mapping is irrelevant). -/
theorem SimpleInterp.satisfies_ground {I : SimpleInterp} {G : Graph} (hG : G.Ground) :
    I.Satisfies G ↔ I.GGraphTrue G := by
  constructor
  · rintro ⟨A, _, h⟩ t ht
    obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h t ht
    have := hG t ht
    simp only [Triple.Ground, Bool.and_eq_true] at this
    exact ⟨x, y, z, I.gden_of_den A this.1.1 h1, I.gden_of_den A this.1.2 h2,
      I.gden_of_den A this.2 h3, h4, h5⟩
  · intro h
    obtain ⟨a, ha⟩ := I.nonempty
    refine ⟨fun _ => a, fun _ => ha, fun t ht => ?_⟩
    obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h t ht
    exact ⟨x, y, z, I.den_of_gden _ h1, I.den_of_gden _ h2, I.den_of_gden _ h3, h4, h5⟩


/-! ### 5.3 Properties of simple entailment and satisfiability (new in 1.2: propositions, facts) -/

/-- Semantics 5.3: "The set of propositions in an interpretation I is IPR(I) = { IT(x,y,z) | x is
in IR, y is in IP, z is in IR }." -/
def SimpleInterp.IPR (I : SimpleInterp) (u : I.U) : Prop :=
  ∃ x y z, I.IR x ∧ I.IP y ∧ I.IR z ∧ u = I.IT x y z

/-- Semantics 5.3: "The set F of facts in an interpretation I is F(I) = { IT(x,y,z) | <x,z> is in
IEXT(y) }." -/
def SimpleInterp.F (I : SimpleInterp) (u : I.U) : Prop :=
  ∃ x y z, I.IEXT y x z ∧ u = I.IT x y z

/-- Semantics 5.3: "Given a blank node mapping A, the set of all facts asserted by a graph G in
an interpretation I is FEXT(G,I,A) = { IT([I+A](s), I(p), [I+A](o)) | s p o. is in G }."  The
denotations must exist and lie in the domain of `IT`; where they do not, no element is
produced (see Observations). -/
def SimpleInterp.FEXT (I : SimpleInterp) (G : Graph) (A : BNode → I.U) (u : I.U) : Prop :=
  ∃ t, G t ∧ ∃ x y z, I.Den A t.s x ∧ I.Den A t.p y ∧ I.Den A t.o z ∧ I.IR x ∧ I.IP y ∧ I.IR z ∧
    u = I.IT x y z

/-- Facts are propositions. -/
theorem SimpleInterp.F_subset_IPR (I : SimpleInterp) {u : I.U} (h : I.F u) : I.IPR u := by
  obtain ⟨x, y, z, h1, rfl⟩ := h
  obtain ⟨h2, h3, h4⟩ := I.IEXT_prop _ _ _ h1
  exact ⟨x, y, z, h3, h2, h4, rfl⟩

/-- Semantics 5.3: "An interpretation I (simply) satisfies a graph G if and only if there exists
a blank node mapping A such that the facts asserted by the graph in the interpretation
FEXT(G,I,A) are a subset of the facts of the interpretation F(I)."  READING: every triple of `G`
asserts a fact (its `IT` value is defined) and that fact is in `F(I)`; this is the reading under
which the sentence is equivalent to the definition of Section 5.1 (`satisfies_iff_facts`). -/
def SimpleInterp.SatisfiesFacts (I : SimpleInterp) (G : Graph) : Prop :=
  ∃ A : BNode → I.U, (∀ b, I.IR (A b)) ∧
    ∀ t, G t → ∃ x y z, I.Den A t.s x ∧ I.Den A t.p y ∧ I.Den A t.o z ∧ I.IR x ∧ I.IP y ∧ I.IR z ∧
      I.F (I.IT x y z)

/-- The 5.3 characterisation of satisfaction agrees with the 5.1 definition (uses the
injectivity of `IT`, new in 1.2). -/
theorem SimpleInterp.satisfies_iff_facts (I : SimpleInterp) (G : Graph) :
    I.Satisfies G ↔ I.SatisfiesFacts G := by
  constructor
  · rintro ⟨A, hA, h⟩
    refine ⟨A, hA, fun t ht => ?_⟩
    obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h t ht
    obtain ⟨_, hx, hz⟩ := I.IEXT_prop _ _ _ h5
    exact ⟨x, y, z, h1, h2, h3, hx, h4, hz, x, y, z, h5, rfl⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨A, hA, fun t ht => ?_⟩
    obtain ⟨x, y, z, h1, h2, h3, hx, hy, hz, x', y', z', h5, he⟩ := h t ht
    obtain ⟨_, hx', hz'⟩ := I.IEXT_prop _ _ _ h5
    have hy' : I.IP y' := (I.IEXT_prop _ _ _ h5).1
    obtain ⟨rfl, rfl, rfl⟩ := I.IT_inj _ _ _ _ _ _ hx hy hz hx' hy' hz' he
    exact ⟨x, y, z, h1, h2, h3, hy, h5⟩

/-- Semantics 5.3 / Appendix B: "The empty graph is simply entailed by any graph." -/
theorem entails_empty (G : Graph) : SimpleEntails G Graph.empty := by
  intro I ⟨A, hA, _⟩
  exact ⟨A, hA, fun t ht => ht.elim⟩

/-- Semantics 5.3 / Appendix B: "A graph simply entails all its subgraphs." -/
theorem entails_subgraph {H G : Graph} (h : H.Subgraph G) : SimpleEntails G H := by
  intro I ⟨A, hA, hG⟩
  exact ⟨A, hA, fun t ht => hG t (h t ht)⟩

/-- Semantics 5.3: "If S is a subgraph of S' and S simply entails E, then S' simply entails E"
(monotonicity). -/
theorem entails_mono {S S' E : Graph} (h : S.Subgraph S') (hE : SimpleEntails S E) :
    SimpleEntails S' E :=
  SimpleEntails.trans (entails_subgraph h) hE

/-- Semantics 5.3 / Appendix B: the empty graph "does not simply entail any graph except
itself" -- the part that a nonempty graph is not entailed: a triple with `IEXT = {}`.  Here: the
empty graph does not entail the one-triple ground graph `ex:a ex:p ex:b`. -/
def IntrivialModel : SimpleInterp where
  U := Unit
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun _ _ _ => False
  IS := fun _ => ()
  IL := fun _ => some ()
  IT := fun _ _ _ => ()
  nonempty := ⟨(), trivial⟩
  IEXT_prop := fun _ _ _ h => h.elim
  IS_mem := fun _ => Or.inl trivial
  IL_mem := fun _ _ _ => trivial
  IL_eqv := fun _ _ _ => rfl
  IT_mem := fun _ _ _ _ _ _ => trivial
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem empty_not_entails_triple : ¬ SimpleEntails Graph.empty (Triple.single ⟨exI "a", exI "p", exI "b"⟩) := by
  intro h
  obtain ⟨A, _, hA⟩ := h IntrivialModel ⟨fun _ => (), fun _ => trivial, fun t ht => ht.elim⟩
  obtain ⟨x, y, z, _, _, _, _, hx⟩ := hA _ rfl
  exact hx

/-! #### Satisfiability: every graph is simply satisfiable (Semantics 5.3) -/

/-- Trees: the domain of the satisfying interpretation used below. -/
inductive Tree | star | tup (a b c : Tree)
  deriving DecidableEq

/-- A simple interpretation satisfying every (generalized) graph.  IR = IP = everything,
IEXT(x) = everything, `IT` = the tuple constructor. -/
def treeInterp : SimpleInterp where
  U := Tree
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun _ _ _ => True
  IS := fun _ => .star
  IL := fun _ => some .star
  IT := Tree.tup
  nonempty := ⟨.star, trivial⟩
  IEXT_prop := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩
  IS_mem := fun _ => Or.inl trivial
  IL_mem := fun _ _ _ => trivial
  IL_eqv := fun _ _ _ => rfl
  IT_mem := fun _ _ _ _ _ _ => trivial
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩

theorem treeInterp_den (t : Term) : ∃ u, treeInterp.Den (fun _ => Tree.star) t u := by
  induction t with
  | iri i => exact ⟨_, .iri⟩
  | bnode b => exact ⟨_, .bnode⟩
  | lit l => exact ⟨_, .lit rfl⟩
  | tt s p o ihs ihp iho =>
    obtain ⟨x, hx⟩ := ihs
    obtain ⟨y, hy⟩ := ihp
    obtain ⟨z, hz⟩ := iho
    exact ⟨_, .tt hx hy hz trivial trivial trivial⟩

/-- Semantics 5.3: "Every graph is simply satisfiable."  (Appendix B proves this; the proof
there contains an error for triple-term objects, see `appB_model_fails`; this is a corrected
model.) -/
theorem every_graph_satisfiable (G : Graph) : Satisfiable G := by
  refine ⟨treeInterp, fun _ => Tree.star, fun _ => trivial, fun t _ => ?_⟩
  obtain ⟨x, hx⟩ := treeInterp_den t.s
  obtain ⟨y, hy⟩ := treeInterp_den t.p
  obtain ⟨z, hz⟩ := treeInterp_den t.o
  exact ⟨x, y, z, hx, hy, hz, trivial, trivial⟩

/-- Semantics Appendix B as it stood in the CRD of 24 September 2026, proof of "Every graph is simply
satisfiable", read literally: "the simple interpretation with universe {x} union all (abstract) triple terms which can be
formed from x, IEXT(x) = <x,x>, IS(aaa) = x, IL(aaa) = x, IT(yyy,x,zzz) = <yyy,x,zzz>".
Here `x = .star`, `IEXT(x) = {<x,x>}`, `IP = {x}`, `IT = tup`. -/
def appBInterp : SimpleInterp where
  U := Tree
  IR := fun _ => True
  IP := fun y => y = .star
  IEXT := fun y a b => y = .star ∧ a = .star ∧ b = .star
  IS := fun _ => .star
  IL := fun _ => some .star
  IT := Tree.tup
  nonempty := ⟨.star, trivial⟩
  IEXT_prop := fun _ _ _ h => ⟨h.1, trivial, trivial⟩
  IS_mem := fun _ => Or.inl trivial
  IL_mem := fun _ _ _ => trivial
  IL_eqv := fun _ _ _ => rfl
  IT_mem := fun _ _ _ _ _ _ => trivial
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩

/-- The graph `ex:a ex:p <<( ex:a ex:p ex:a )>>`. -/
def gTT : Graph := Triple.single
  ⟨.iri ⟨"a"⟩, .iri ⟨"p"⟩, .tt (.iri ⟨"a"⟩) (.iri ⟨"p"⟩) (.iri ⟨"a"⟩)⟩

/-- Observation 2: the interpretation described in the proof of "Every graph is simply
satisfiable" (Appendix B of the 24 September 2026 draft) does NOT satisfy the graph `a p <<(a p a)>>`:
the object denotes the triple `<x,x,x>`, which is not `x`, so the pair is not in
`IEXT(x) = {<x,x>}`.  The statement is true (`every_graph_satisfiable`), the proof as written was
not.  Already reported (w3c/rdf-semantics #205); the 10 December 2026 draft repairs it with
`IEXT(x) = IR x IR` (`appBInterp2`, `appB_model_new_satisfies`). -/
theorem appB_model_fails : ¬ appBInterp.Satisfies gTT := by
  rintro ⟨A, _, h⟩
  obtain ⟨x, y, z, hx, hy, hz, hp, hext⟩ := h _ rfl
  cases hz with
  | tt _ _ _ _ _ _ =>
    obtain ⟨_, _, h3⟩ := hext
    cases h3

/-- Semantics Appendix B, 10 December 2026 draft: "the simple interpretation with universe {x}
union all (abstract) triple terms which can be formed from x, IEXT(x)= IR x IR, IS(aaa)=x,
IL(aaa) = x, IT(yyy,x,zzz) = <yyy,x,zzz>".  IP = {x}. -/
def appBInterp2 : SimpleInterp where
  U := Tree
  IR := fun _ => True
  IP := fun y => y = .star
  IEXT := fun y _ _ => y = .star
  IS := fun _ => .star
  IL := fun _ => some .star
  IT := Tree.tup
  nonempty := ⟨.star, trivial⟩
  IEXT_prop := fun _ _ _ h => ⟨h, trivial, trivial⟩
  IS_mem := fun _ => Or.inl trivial
  IL_mem := fun _ _ _ => trivial
  IL_eqv := fun _ _ _ => rfl
  IT_mem := fun _ _ _ _ _ _ => trivial
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩

theorem appBInterp2_basic {t : Term} (h : t.IsBasic = true) :
    ∃ u, appBInterp2.Den (fun _ => Tree.star) t u := by
  cases t with
  | iri _ => exact ⟨_, .iri⟩
  | bnode _ => exact ⟨_, .bnode⟩
  | lit _ => exact ⟨_, .lit rfl⟩
  | tt _ _ _ => simp [Term.IsBasic] at h

theorem appBInterp2_pred {p : Term} (h : p.isIri = true) :
    appBInterp2.Den (fun _ => Tree.star) p Tree.star := by
  cases p with
  | iri _ => exact .iri
  | _ => simp [Term.isIri] at h

theorem appBInterp2_triple {t : Triple} (h : t.IsRdf) :
    ∃ x z, appBInterp2.Den (fun _ => Tree.star) t.s x ∧
      appBInterp2.Den (fun _ => Tree.star) t.p Tree.star ∧ appBInterp2.Den (fun _ => Tree.star) t.o z := by
  induction h with
  | basic hs hp ho =>
    obtain ⟨x, hx⟩ := appBInterp2_basic (Term.isBasic_of_iriOrBnode hs)
    obtain ⟨z, hz⟩ := appBInterp2_basic ho
    exact ⟨x, z, hx, appBInterp2_pred hp, hz⟩
  | nested hs hp _ ih =>
    obtain ⟨x, hx⟩ := appBInterp2_basic (Term.isBasic_of_iriOrBnode hs)
    obtain ⟨a, c, ha, hb, hc⟩ := ih
    exact ⟨x, _, hx, appBInterp2_pred hp, .tt ha hb hc trivial rfl trivial⟩

/-- Appendix B (10 December 2026 draft): "This interpretation satisfies every RDF graph."  Proved
for RDF graphs (predicates are IRIs, also inside triple terms).  For generalized graphs with a
triple term or literal in predicate position the claim does not apply (IP = {x}). -/
theorem appB_model_new_satisfies (G : Graph) (hG : G.IsRdf) : appBInterp2.Satisfies G := by
  refine ⟨fun _ => Tree.star, fun _ => trivial, fun t ht => ?_⟩
  obtain ⟨x, z, hx, hy, hz⟩ := appBInterp2_triple (hG t ht)
  exact ⟨x, Tree.star, z, hx, hy, hz, rfl, rfl⟩

/-! ## 7. Literals and datatypes -/

/-- Semantics 7 parameters: the datatypes ("The exact mechanism by which an IRI identifies a
datatype is considered to be external to the semantics"), their lexical-to-value mappings `L2V`,
the value type, the BCP47 well-formedness, and the XML 1.1 `Char` production used for the
ill-typed `xsd:string` literals.  PARAMETER STRUCTURE -- no fields invent behaviour. -/
structure DtEnv where
  Val : Type
  Dty : Type
  /-- which datatype (if any) an IRI identifies -/
  identifies : Iri → Option Dty
  /-- L2V: "The function L2V maps datatypes to their lexical-to-value mapping." -/
  L2V : Dty → RdfString → Option Val
  lang : LangSyntax
  xmlChar : Char → Prop
  /-- xsd:string is identified -/
  str_ident : ∃ d, identifies xsdString = some d
  /-- Semantics 7.1: "The only ill-typed literals of type xsd:string are those containing a
  Unicode code point which does not match the Char production in XML 1.1". -/
  str_lex : ∀ d, identifies xsdString = some d → ∀ s, (L2V d s).isSome ↔ ∀ c ∈ s.toList, xmlChar c

/-- Semantics 7.1: "Let D be a set of IRIs identifying datatypes.  A (simple) D-interpretation is
a simple interpretation which satisfies the following conditions: [langString] [dirLangString]
[every other IRI aaa in D]".  The `emb`/`embDty`/`lsVal`/`dlsVal` fields embed values, datatypes,
pairs and 3-tuples into the domain (the text treats them as elements of IR). -/
structure DInterp (env : DtEnv) (D : Iri → Prop) extends SimpleInterp where
  emb : env.Val → U
  embDty : env.Dty → U
  lsVal : RdfString → RdfString → U
  dlsVal : RdfString → RdfString → BaseDir → U
  emb_IR : ∀ v, IR (emb v)
  embDty_IR : ∀ d, IR (embDty d)
  lsVal_IR : ∀ s t, IR (lsVal s t)
  dlsVal_IR : ∀ s t b, IR (dlsVal s t b)
  lsVal_inj : ∀ s t s' t', lsVal s t = lsVal s' t' → s = s' ∧ t = t'
  dlsVal_inj : ∀ s t b s' t' b', dlsVal s t b = dlsVal s' t' b' → s = s' ∧ t = t' ∧ b = b'
  /-- Completion pass (December 2026): the embedded values are the values themselves ("A literal
  with datatype d denotes the value obtained by applying this mapping"), so distinct values are
  distinct elements, and a datatype value, a pair (rdf:langString) and a 3-tuple
  (rdf:dirLangString) are never the same element.  Needed for the unsatisfiable graphs of 8.1.1
  and 9.2.1 (disjoint value spaces). -/
  emb_inj : ∀ v w, emb v = emb w → v = w
  emb_ne_lsVal : ∀ v s t, emb v ≠ lsVal s t
  emb_ne_dlsVal : ∀ v s t b, emb v ≠ dlsVal s t b
  lsVal_ne_dlsVal : ∀ s t s' t' b, lsVal s t ≠ dlsVal s' t' b
  /-- "If rdf:langString is in D, then for every language-tagged string E with lexical form sss
  and language tag ttt, IL(E) = <sss, ttt'>, where ttt' is ttt converted to lower case using
  US-ASCII rules". -/
  d_lang : D rdfLangString → ∀ l t, l.dt = rdfLangString → l.lang = some t → l.dir = none →
    IL l = some (lsVal l.lex (asciiLower t))
  /-- "If rdf:dirLangString is in D, then for every directional language-tagged string E ...
  IL(E) = <sss, ttt', bbb>" (new in 1.2). -/
  d_dir : D rdfDirLangString → ∀ l t b, l.dt = rdfDirLangString → l.lang = some t → l.dir = some b →
    IL l = some (dlsVal l.lex (asciiLower t) b)
  /-- "For every other IRI aaa in D, I(aaa) is the datatype identified by aaa, and for every
  literal "sss"^^aaa, IL("sss"^^aaa) = L2V(I(aaa))(sss)". -/
  d_other : ∀ aaa, D aaa → aaa ≠ rdfLangString → aaa ≠ rdfDirLangString →
    ∃ d, env.identifies aaa = some d ∧ IS aaa = embDty d ∧
      ∀ s, IL ⟨s, aaa, none, none⟩ = (env.L2V d s).map emb

/-- The value space of the datatype identified by `aaa`, as a set of domain elements: for
`rdf:langString` "the set of all pairs of a string with a language tag", for
`rdf:dirLangString` "the set of all 3-tuples" (Semantics 7, new in 1.2), otherwise the range of
L2V.  Language tags are the well-formed ones, lower-cased (Concepts 3.4: tags differing only by
case are the same tag). -/
def DInterp.ValueSpace {env : DtEnv} {D : Iri → Prop} (I : DInterp env D) (aaa : Iri)
    (u : I.U) : Prop :=
  if aaa = rdfLangString then ∃ s t, env.lang.wellFormed t ∧ u = I.lsVal s (asciiLower t)
  else if aaa = rdfDirLangString then ∃ s t b, env.lang.wellFormed t ∧ u = I.dlsVal s (asciiLower t) b
  else ∃ d, env.identifies aaa = some d ∧ ∃ s v, env.L2V d s = some v ∧ u = I.emb v

/-- Semantics 7.2: "A graph S (simply) D-entails G when every D-interpretation which satisfies S
also D-satisfies G." -/
def DEntails (env : DtEnv) (D : Iri → Prop) (S G : Graph) : Prop :=
  ∀ I : DInterp env D, I.toSimpleInterp.Satisfies S → I.toSimpleInterp.Satisfies G

/-- Semantics 7.2: "A graph is (simply) D-satisfiable when it has the value true in some
D-interpretation". -/
def DSatisfiable (env : DtEnv) (D : Iri → Prop) (G : Graph) : Prop :=
  ∃ I : DInterp env D, I.toSimpleInterp.Satisfies G

/-- Semantics 7.2: "A D-unsatisfiable graph D-entails any graph." -/
theorem dEntails_of_unsat {env : DtEnv} {D : Iri → Prop} {S : Graph}
    (h : ¬ DSatisfiable env D S) (G : Graph) : DEntails env D S G :=
  fun I hI => absurd ⟨I, hI⟩ h

/-- Semantics 7.2: "Simple entailment is {}-entailment ... so if S D-entails G then S simply
entails G" is stated; the direction that is true is the converse of the text's phrase `if S
D-entails G then S simply entails G`: simple entailment implies D-entailment (more
interpretations -> fewer entailments).  (See RS-5 in the earlier audit.) -/
theorem simple_entails_dEntails {env : DtEnv} {D : Iri → Prop} {S G : Graph}
    (h : SimpleEntails S G) : DEntails env D S G :=
  fun I hI => h I.toSimpleInterp hI


/-- Semantics 7.2 (correct direction): "The more datatypes are recognized, the stronger is the
entailment": for `D ⊆ E`, every E-interpretation is a D-interpretation. -/
def DInterp.mono {env : DtEnv} {D E : Iri → Prop} (h : ∀ i, D i → E i) (I : DInterp env E) :
    DInterp env D :=
  { I.toSimpleInterp with
    emb := I.emb, embDty := I.embDty, lsVal := I.lsVal, dlsVal := I.dlsVal
    emb_IR := I.emb_IR, embDty_IR := I.embDty_IR, lsVal_IR := I.lsVal_IR
    dlsVal_IR := I.dlsVal_IR, lsVal_inj := I.lsVal_inj, dlsVal_inj := I.dlsVal_inj
    emb_inj := I.emb_inj, emb_ne_lsVal := I.emb_ne_lsVal, emb_ne_dlsVal := I.emb_ne_dlsVal
    lsVal_ne_dlsVal := I.lsVal_ne_dlsVal
    d_lang := fun hd => I.d_lang (h _ hd)
    d_dir := fun hd => I.d_dir (h _ hd)
    d_other := fun aaa hd h1 h2 => I.d_other aaa (h _ hd) h1 h2 }

/-- Semantics 7.2: if `D ⊆ E` and `S` D-entails `G`, then `S` E-entails `G`. -/
theorem dEntails_mono {env : DtEnv} {D E : Iri → Prop} (h : ∀ i, D i → E i) {S G : Graph}
    (hS : DEntails env D S G) : DEntails env E S G :=
  fun I hI => hS (I.mono h) hI

/-! #### Re-statement of RS-5a of the earlier audit against this model -/

def identDec (i : Iri) : Option Bool :=
  if i = xsdString then some false else if i = xsdDecimal then some true else none

def l2vDec : Bool → RdfString → Option Nat
  | false, _ => some 0
  | true, s => if s = "20.0000" ∨ s = "20.0" then some 0 else none

/-- A concrete datatype environment: `false` is xsd:string (every string is lexically valid),
`true` is xsd:decimal restricted to the two lexical forms "20.0000" and "20.0", both of value 0. -/
def envDec : DtEnv where
  Val := Nat
  Dty := Bool
  identifies := identDec
  L2V := l2vDec
  lang := ⟨fun _ => True⟩
  xmlChar := fun _ => True
  str_ident := ⟨false, by decide +kernel⟩
  str_lex := by
    intro d hd s
    have : d = false := by
      have h : identDec xsdString = some d := hd
      have h0 : identDec xsdString = some false := by decide +kernel
      exact (Option.some.inj (h.symm.trans h0))
    subst this
    simp [l2vDec]

def decD : Iri → Prop := fun i => i = xsdDecimal
def litDec (s : String) : Term := .lit ⟨s, xsdDecimal, none, none⟩
def S5 : Graph := Triple.single ⟨exI "a", exI "p", litDec "20.0000"⟩
def G5 : Graph := Triple.single ⟨exI "a", exI "p", litDec "20.0"⟩

theorem identDec_dec : identDec xsdDecimal = some true := by decide +kernel
theorem l2vDec1 : l2vDec true "20.0000" = some 0 := by decide +kernel
theorem l2vDec2 : l2vDec true "20.0" = some 0 := by decide +kernel

theorem rs5_dentails : DEntails envDec decD S5 G5 := by
  intro I ⟨A, hA, h⟩
  obtain ⟨x, y, z, hx, hy, hz, hp, hext⟩ := h _ rfl
  have hne1 : xsdDecimal ≠ rdfLangString := by decide +kernel
  have hne2 : xsdDecimal ≠ rdfDirLangString := by decide +kernel
  obtain ⟨d, hd, _, hl⟩ := I.d_other xsdDecimal rfl hne1 hne2
  have hd' : d = true := by
    have h : identDec xsdDecimal = some d := hd
    exact Option.some.inj (h.symm.trans identDec_dec)
  subst hd'
  have e1 : I.IL ⟨"20.0000", xsdDecimal, none, none⟩ = some (I.emb (0 : Nat)) := by
    rw [hl "20.0000"]; show Option.map I.emb (l2vDec true "20.0000") = _; rw [l2vDec1]; rfl
  have e2 : I.IL ⟨"20.0", xsdDecimal, none, none⟩ = some (I.emb (0 : Nat)) := by
    rw [hl "20.0"]; show Option.map I.emb (l2vDec true "20.0") = _; rw [l2vDec2]; rfl
  have hz' : I.toSimpleInterp.Den A (litDec "20.0000") z := hz
  have hzz : z = I.emb (0 : Nat) := by
    cases hz' with
    | lit h => rw [e1] at h; exact (Option.some.inj h).symm
  refine ⟨A, hA, fun t ht => ?_⟩
  have ht' : t = ⟨exI "a", exI "p", litDec "20.0"⟩ := ht
  subst ht'
  exact ⟨x, y, I.emb (0 : Nat), hx, hy, .lit e2, hp, hzz ▸ hext⟩

/-- A simple interpretation in which the literal `"20.0"^^xsd:decimal` has no denotation. -/
def modelDec : SimpleInterp :=
  { treeInterp with
    IL := fun l => if l.lex = "20.0000" then some Tree.star else none
    IL_mem := fun l u h => by trivial
    IL_eqv := fun a b h => by simp [h.1] }

theorem rs5_not_simple : ¬ SimpleEntails S5 G5 := by
  intro h
  have hS : modelDec.Satisfies S5 := by
    refine ⟨fun _ => Tree.star, fun _ => trivial, fun t ht => ?_⟩
    have ht' : t = ⟨exI "a", exI "p", litDec "20.0000"⟩ := ht
    subst ht'
    exact ⟨Tree.star, Tree.star, Tree.star, SimpleInterp.Den.iri, SimpleInterp.Den.iri,
      SimpleInterp.Den.lit (by simp [modelDec]), trivial, trivial⟩
  obtain ⟨A, _, hG⟩ := h modelDec hS
  obtain ⟨x, y, z, _, _, hz, _⟩ := hG _ rfl
  have hz' : modelDec.Den A (litDec "20.0") z := hz
  cases hz' with
  | lit h => simp [modelDec] at h

/-- RS-5a of the earlier audit, against this model: with D = {xsd:decimal}, `S` D-entails `G`
but does not simply entail it, contradicting the sentence of Semantics 7.2 "if S D-entails G
then S simply entails G". -/
theorem rs5a : DEntails envDec decD S5 G5 ∧ ¬ SimpleEntails S5 G5 := ⟨rs5_dentails, rs5_not_simple⟩


/-! ## 8. RDF Interpretations -/

/-- Helper: IRIs of the form `rdf:xxx`, `rdfs:xxx`, `xsd:xxx` written as in the specification. -/
def curie (s : String) : Iri :=
  if s.startsWith "rdfs:" then rdfsI (s.drop 5).toString
  else if s.startsWith "rdf:" then rdfI (s.drop 4).toString
  else if s.startsWith "xsd:" then xsdI (s.drop 4).toString
  else ⟨s⟩

def axTriple (a : String × String × String) : Triple :=
  ⟨.iri (curie a.1), .iri (curie a.2.1), .iri (curie a.2.2)⟩

/-- The container membership property IRI `rdf:_n`. -/
def rdfNI (n : Nat) : Iri := rdfI ("_" ++ toString n)

/-- Semantics 8, "RDF axioms" (finite part; `rdf:reifies` is new in 1.2). -/
def rdfAxList : List (String × String × String) :=
  [("rdf:type", "rdf:type", "rdf:Property"),
   ("rdf:subject", "rdf:type", "rdf:Property"),
   ("rdf:predicate", "rdf:type", "rdf:Property"),
   ("rdf:object", "rdf:type", "rdf:Property"),
   ("rdf:reifies", "rdf:type", "rdf:Property"),
   ("rdf:first", "rdf:type", "rdf:Property"),
   ("rdf:rest", "rdf:type", "rdf:Property"),
   ("rdf:value", "rdf:type", "rdf:Property"),
   ("rdf:nil", "rdf:type", "rdf:List")]

/-- Semantics 8, "RDF axioms": the finite list and the infinite family `rdf:_n rdf:type
rdf:Property` (n >= 1). -/
def rdfAxioms : Graph := fun t =>
  (∃ a ∈ rdfAxList, t = axTriple a) ∨ ∃ n, 1 ≤ n ∧ t = ⟨.iri (rdfNI n), .iri rdfType, .iri rdfProperty⟩

/-- Semantics 8: "An RDF interpretation recognizing D is a D-interpretation I where D includes
rdf:langString, rdf:dirLangString, and xsd:string, and which satisfies [RDF semantic conditions]
and satisfies every triple in the infinite set [RDF axioms]." -/
structure RdfInterp (env : DtEnv) (D : Iri → Prop) extends DInterp env D where
  rdfD : D rdfLangString ∧ D rdfDirLangString ∧ D xsdString
  /-- "x is in IP if and only if <x, I(rdf:Property)> is in IEXT(I(rdf:type))" -/
  rdf_prop : ∀ x, IP x ↔ IEXT (IS rdfType) x (IS rdfProperty)
  /-- "For every IRI aaa in D, <x, I(aaa)> is in IEXT(I(rdf:type)) if and only if x is in the
  value space of I(aaa)" -/
  rdf_vs : ∀ aaa, D aaa → ∀ x, IEXT (IS rdfType) x (IS aaa) ↔ toDInterp.ValueSpace aaa x
  rdf_axioms : toSimpleInterp.Satisfies rdfAxioms

/-- Semantics 8.1: "S RDF entails E recognizing D when every RDF interpretation recognizing D
which satisfies S also satisfies E." -/
def RdfEntails (env : DtEnv) (D : Iri → Prop) (S E : Graph) : Prop :=
  ∀ I : RdfInterp env D, I.toSimpleInterp.Satisfies S → I.toSimpleInterp.Satisfies E

/-- Semantics 8.1: "E is RDF unsatisfiable (recognizing D) when it has no satisfying RDF
interpretation (recognizing D)." -/
def RdfUnsat (env : DtEnv) (D : Iri → Prop) (E : Graph) : Prop :=
  ∀ I : RdfInterp env D, ¬ I.toSimpleInterp.Satisfies E

/-- Semantics 8: the three datatype IRIs every RDF interpretation recognises; "When D is
{rdf:langString, rdf:dirLangString, xsd:string} then we simply say S RDF entails E." -/
def rdfD : Iri → Prop := fun i => i = rdfLangString ∨ i = rdfDirLangString ∨ i = xsdString

/-! ## 9. RDFS Interpretations -/

/-- Semantics 9, "RDFS axiomatic triples" (finite part; new in 1.2: the `rdf:reifies` domain and
range triples and the `rdfs:Proposition` subclass triple). -/
def rdfsAxList : List (String × String × String) :=
  [("rdf:type", "rdfs:domain", "rdfs:Resource"),
   ("rdf:reifies", "rdfs:domain", "rdfs:Resource"),
   ("rdfs:domain", "rdfs:domain", "rdf:Property"),
   ("rdfs:range", "rdfs:domain", "rdf:Property"),
   ("rdfs:subPropertyOf", "rdfs:domain", "rdf:Property"),
   ("rdfs:subClassOf", "rdfs:domain", "rdfs:Class"),
   ("rdf:subject", "rdfs:domain", "rdf:Statement"),
   ("rdf:predicate", "rdfs:domain", "rdf:Statement"),
   ("rdf:object", "rdfs:domain", "rdf:Statement"),
   ("rdfs:member", "rdfs:domain", "rdfs:Resource"),
   ("rdf:first", "rdfs:domain", "rdf:List"),
   ("rdf:rest", "rdfs:domain", "rdf:List"),
   ("rdfs:seeAlso", "rdfs:domain", "rdfs:Resource"),
   ("rdfs:isDefinedBy", "rdfs:domain", "rdfs:Resource"),
   ("rdfs:comment", "rdfs:domain", "rdfs:Resource"),
   ("rdfs:label", "rdfs:domain", "rdfs:Resource"),
   ("rdf:value", "rdfs:domain", "rdfs:Resource"),
   ("rdf:type", "rdfs:range", "rdfs:Class"),
   ("rdf:reifies", "rdfs:range", "rdfs:Proposition"),
   ("rdfs:domain", "rdfs:range", "rdfs:Class"),
   ("rdfs:range", "rdfs:range", "rdfs:Class"),
   ("rdfs:subPropertyOf", "rdfs:range", "rdf:Property"),
   ("rdfs:subClassOf", "rdfs:range", "rdfs:Class"),
   ("rdf:subject", "rdfs:range", "rdfs:Resource"),
   ("rdf:predicate", "rdfs:range", "rdfs:Resource"),
   ("rdf:object", "rdfs:range", "rdfs:Resource"),
   ("rdfs:member", "rdfs:range", "rdfs:Resource"),
   ("rdf:first", "rdfs:range", "rdfs:Resource"),
   ("rdf:rest", "rdfs:range", "rdf:List"),
   ("rdfs:seeAlso", "rdfs:range", "rdfs:Resource"),
   ("rdfs:isDefinedBy", "rdfs:range", "rdfs:Resource"),
   ("rdfs:comment", "rdfs:range", "rdfs:Literal"),
   ("rdfs:label", "rdfs:range", "rdfs:Literal"),
   ("rdf:value", "rdfs:range", "rdfs:Resource"),
   ("rdf:Alt", "rdfs:subClassOf", "rdfs:Container"),
   ("rdf:Bag", "rdfs:subClassOf", "rdfs:Container"),
   ("rdf:Seq", "rdfs:subClassOf", "rdfs:Container"),
   ("rdfs:ContainerMembershipProperty", "rdfs:subClassOf", "rdf:Property"),
   ("rdfs:Proposition", "rdfs:subClassOf", "rdfs:Resource"),
   ("rdfs:isDefinedBy", "rdfs:subPropertyOf", "rdfs:seeAlso"),
   ("rdfs:Datatype", "rdfs:subClassOf", "rdfs:Class")]

/-- Semantics 9, RDFS axiomatic triples: the finite list and, for every n >= 1,
`rdf:_n rdf:type rdfs:ContainerMembershipProperty`, `rdf:_n rdfs:domain rdfs:Resource`,
`rdf:_n rdfs:range rdfs:Resource`. -/
def rdfsAxioms : Graph := fun t =>
  (∃ a ∈ rdfsAxList, t = axTriple a) ∨
  ∃ n, 1 ≤ n ∧ (t = ⟨.iri (rdfNI n), .iri rdfType, .iri (curie "rdfs:ContainerMembershipProperty")⟩ ∨
    t = ⟨.iri (rdfNI n), .iri (curie "rdfs:domain"), .iri (curie "rdfs:Resource")⟩ ∨
    t = ⟨.iri (rdfNI n), .iri (curie "rdfs:range"), .iri (curie "rdfs:Resource")⟩)

/-- Semantics 9: "An RDFS interpretation (recognizing D) is an RDF interpretation (recognizing D)
I which satisfies the semantic conditions in the following table, and all the triples in the
subsequent table of RDFS axiomatic triples."  `ICEXT(y) = { x : <x,y> in IEXT(I(rdf:type)) }`,
`IC = ICEXT(I(rdfs:Class))`, `LV = ICEXT(I(rdfs:Literal))`. -/
structure RdfsInterp (env : DtEnv) (D : Iri → Prop) extends RdfInterp env D where
  /-- "ICEXT(I(rdfs:Resource)) = IR" -/
  s_resource : ∀ x, IEXT (IS rdfType) x (IS (curie "rdfs:Resource")) ↔ IR x
  /-- "ICEXT(I(rdf:langString)) is the set {I(E) : E a language-tagged string}" -/
  s_langString : ∀ x, IEXT (IS rdfType) x (IS rdfLangString) ↔
    ∃ l t, l.dt = rdfLangString ∧ l.lang = some t ∧ l.dir = none ∧ IL l = some x
  /-- "ICEXT(I(rdf:dirLangString)) is the set {I(E) : E a directional language-tagged string}"
  (new in 1.2) -/
  s_dirLangString : ∀ x, IEXT (IS rdfType) x (IS rdfDirLangString) ↔
    ∃ l t b, l.dt = rdfDirLangString ∧ l.lang = some t ∧ l.dir = some b ∧ IL l = some x
  /-- "for every other IRI aaa in D, ICEXT(I(aaa)) is the value space of I(aaa)" -/
  s_other : ∀ aaa, D aaa → aaa ≠ rdfLangString → aaa ≠ rdfDirLangString → ∀ x,
    IEXT (IS rdfType) x (IS aaa) ↔ toDInterp.ValueSpace aaa x
  /-- "for every IRI aaa in D, I(aaa) is in ICEXT(I(rdfs:Datatype))" -/
  s_datatype : ∀ aaa, D aaa → IEXT (IS rdfType) (IS aaa) (IS (curie "rdfs:Datatype"))
  /-- rdfs:domain -/
  s_domain : ∀ x y u v, IEXT (IS (curie "rdfs:domain")) x y → IEXT x u v → IEXT (IS rdfType) u y
  /-- rdfs:range -/
  s_range : ∀ x y u v, IEXT (IS (curie "rdfs:range")) x y → IEXT x u v → IEXT (IS rdfType) v y
  /-- "IEXT(I(rdfs:subPropertyOf)) is transitive and reflexive on IP" -/
  s_sp_refl : ∀ x, IP x → IEXT (IS (curie "rdfs:subPropertyOf")) x x
  s_sp_trans : ∀ x y z, IEXT (IS (curie "rdfs:subPropertyOf")) x y →
    IEXT (IS (curie "rdfs:subPropertyOf")) y z → IEXT (IS (curie "rdfs:subPropertyOf")) x z
  /-- "If <x,y> is in IEXT(I(rdfs:subPropertyOf)) then x and y are in IP and IEXT(x) is a
  subset of IEXT(y)" -/
  s_sp_sub : ∀ x y, IEXT (IS (curie "rdfs:subPropertyOf")) x y →
    IP x ∧ IP y ∧ ∀ u v, IEXT x u v → IEXT y u v
  /-- "If x is in IC then <x, I(rdfs:Resource)> is in IEXT(I(rdfs:subClassOf))" -/
  s_class_resource : ∀ x, IEXT (IS rdfType) x (IS (curie "rdfs:Class")) →
    IEXT (IS (curie "rdfs:subClassOf")) x (IS (curie "rdfs:Resource"))
  /-- "IEXT(I(rdfs:subClassOf)) is transitive and reflexive on IC" -/
  s_sc_refl : ∀ x, IEXT (IS rdfType) x (IS (curie "rdfs:Class")) →
    IEXT (IS (curie "rdfs:subClassOf")) x x
  s_sc_trans : ∀ x y z, IEXT (IS (curie "rdfs:subClassOf")) x y →
    IEXT (IS (curie "rdfs:subClassOf")) y z → IEXT (IS (curie "rdfs:subClassOf")) x z
  /-- "If <x,y> is in IEXT(I(rdfs:subClassOf)) then x and y are in IC and ICEXT(x) is a subset
  of ICEXT(y)" -/
  s_sc_sub : ∀ x y, IEXT (IS (curie "rdfs:subClassOf")) x y →
    IEXT (IS rdfType) x (IS (curie "rdfs:Class")) ∧ IEXT (IS rdfType) y (IS (curie "rdfs:Class")) ∧
    ∀ u, IEXT (IS rdfType) u x → IEXT (IS rdfType) u y
  /-- "If x is in ICEXT(I(rdfs:ContainerMembershipProperty)) then <x, I(rdfs:member)> is in
  IEXT(I(rdfs:subPropertyOf))" -/
  s_cmp : ∀ x, IEXT (IS rdfType) x (IS (curie "rdfs:ContainerMembershipProperty")) →
    IEXT (IS (curie "rdfs:subPropertyOf")) x (IS (curie "rdfs:member"))
  /-- "If x is in ICEXT(I(rdfs:Datatype)) then <x, I(rdfs:Literal)> is in
  IEXT(I(rdfs:subClassOf))" -/
  s_dt_lit : ∀ x, IEXT (IS rdfType) x (IS (curie "rdfs:Datatype")) →
    IEXT (IS (curie "rdfs:subClassOf")) x (IS (curie "rdfs:Literal"))
  /-- New in 1.2: "If exist x,y,z such that IT(x,z,y) = r then <r, I(rdfs:Proposition)> is in
  IEXT(I(rdf:type))" (restricted to the domain of `IT`) -/
  s_prop : ∀ x y z, IR x → IP z → IR y →
    IEXT (IS rdfType) (IT x z y) (IS (curie "rdfs:Proposition"))
  s_axioms : toSimpleInterp.Satisfies rdfsAxioms

/-- Semantics 9.2: "S RDFS entails E recognizing D when every RDFS interpretation recognizing D
which satisfies S also satisfies E." -/
def RdfsEntails (env : DtEnv) (D : Iri → Prop) (S E : Graph) : Prop :=
  ∀ I : RdfsInterp env D, I.toSimpleInterp.Satisfies S → I.toSimpleInterp.Satisfies E

/-- Semantics 9: the set `IC` of classes and `ICEXT`, as defined in the text. -/
def RdfsInterp.ICEXT {env : DtEnv} {D : Iri → Prop} (I : RdfsInterp env D) (y x : I.U) : Prop :=
  I.IEXT (I.IS rdfType) x y

/-- Semantics 9: the extension of rdfs:Proposition contains exactly the propositions that the
condition `s_prop` forces, namely all of `IPR`.  (The text says the extension "is exactly the set
of propositions"; the condition only gives the inclusion `IPR ⊆ ICEXT(rdfs:Proposition)`.) -/
theorem RdfsInterp.IPR_subset_Proposition {env : DtEnv} {D : Iri → Prop} (I : RdfsInterp env D)
    {u : I.U} (h : I.IPR u) : I.ICEXT (I.IS (curie "rdfs:Proposition")) u := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := h
  exact I.s_prop x z y hx hy hz

/-- Every RDF interpretation is a D-interpretation; every RDFS interpretation is an RDF
interpretation; hence RDFS entailment is at least as strong as RDF entailment, and RDF
entailment at least as strong as D-entailment.  (The text states the reverse inclusions: RS-5.) -/
theorem rdf_entails_of_dEntails {env : DtEnv} {D : Iri → Prop} {S E : Graph}
    (h : DEntails env D S E) : RdfEntails env D S E :=
  fun I hI => h I.toDInterp hI

theorem rdfs_entails_of_rdf {env : DtEnv} {D : Iri → Prop} {S E : Graph}
    (h : RdfEntails env D S E) : RdfsEntails env D S E :=
  fun I hI => h I.toRdfInterp hI


/-! ## 8.1.1 / 9.2.1 Patterns of entailment: helper lemmas -/

theorem SimpleInterp.Den.iri_inv {I : SimpleInterp} {A : BNode → I.U} {i : Iri} {u : I.U}
    (h : I.Den A (.iri i) u) : u = I.IS i := by cases h; rfl

/-- A triple with an IRI predicate is true iff its parts denote and the pair is in the extension. -/
theorem SimpleInterp.trueUnder_iri {I : SimpleInterp} {A : BNode → I.U} {s o : Term} {p : Iri} :
    I.TrueUnder A ⟨s, .iri p, o⟩ ↔
      ∃ x z, I.Den A s x ∧ I.Den A o z ∧ I.IP (I.IS p) ∧ I.IEXT (I.IS p) x z := by
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, h4, h5⟩
    have : y = I.IS p := h2.iri_inv
    subst this
    exact ⟨x, z, h1, h3, h4, h5⟩
  · rintro ⟨x, z, h1, h3, h4, h5⟩
    exact ⟨x, I.IS p, z, h1, .iri, h3, h4, h5⟩

/-- Facts true in a satisfied graph: an axiom triple with IRI components holds. -/
theorem SimpleInterp.sat_axiom {I : SimpleInterp} {G : Graph} (hs : I.Satisfies G) {a b c : Iri}
    (h : G ⟨.iri a, .iri b, .iri c⟩) : I.IP (I.IS b) ∧ I.IEXT (I.IS b) (I.IS a) (I.IS c) := by
  obtain ⟨A, _, hA⟩ := hs
  obtain ⟨x, z, h1, h2, h3, h4⟩ := (SimpleInterp.trueUnder_iri (I := I) (A := A)).1 (hA _ h)
  have := h1.iri_inv; have := h2.iri_inv
  subst_vars
  exact ⟨h3, h4⟩

theorem rdfType_axiom : rdfAxioms ⟨.iri rdfType, .iri rdfType, .iri rdfProperty⟩ :=
  Or.inl ⟨("rdf:type", "rdf:type", "rdf:Property"), by simp [rdfAxList], by decide +kernel⟩

/-- In an RDF interpretation `rdf:type` denotes a property. -/
theorem RdfInterp.ip_type {env : DtEnv} {D : Iri → Prop} (I : RdfInterp env D) :
    I.IP (I.IS rdfType) :=
  (I.toSimpleInterp.sat_axiom I.rdf_axioms rdfType_axiom).1

/-- In an RDF interpretation every property is a resource (IEXT_prop applied to
"x is in IP iff <x, I(rdf:Property)> is in IEXT(I(rdf:type))"). -/
theorem RdfInterp.ip_ir {env : DtEnv} {D : Iri → Prop} (I : RdfInterp env D) {x : I.U}
    (h : I.IP x) : I.IR x :=
  (I.IEXT_prop _ _ _ ((I.rdf_prop x).1 h)).2.1

/-- Every term occurring in a term that denotes also denotes. -/
theorem SimpleInterp.occurs_den {I : SimpleInterp} {A : BNode → I.U} {X t : Term}
    (ho : Term.Occurs X t) {w : I.U} (h : I.Den A t w) : ∃ u, I.Den A X u := by
  induction ho generalizing w with
  | refl => exact ⟨w, h⟩
  | subS _ ih => cases h with | tt a _ _ _ _ _ => exact ih a
  | subP _ ih => cases h with | tt _ b _ _ _ _ => exact ih b
  | subO _ ih => cases h with | tt _ _ c _ _ _ => exact ih c

/-- Substitution lemma (new in 1.2: the substitution mapping `t[x/y]` of Semantics 4 is used by
the patterns rdfD1 and rdfs14).  If `X` denotes `u` and blank node `n` is mapped to `u`, then
`t` and `t[X/_:n]` denote the same, provided `_:n` does not occur in `t`. -/
theorem SimpleInterp.den_subst_iff (I : SimpleInterp) (A A' : BNode → I.U) (X : Term) (n : BNode)
    (u : I.U) (hX : I.Den A X u) (hn : A' n = u) (hA : ∀ b, b ≠ n → A' b = A b) :
    ∀ (t : Term), ¬ Term.Occurs (.bnode n) t → ∀ w,
      (I.Den A t w ↔ I.Den A' (Term.subst X (.bnode n) t) w) := by
  have hXcase : ∀ w, I.Den A X w ↔ I.Den A' (.bnode n) w := by
    intro w
    constructor
    · intro hw
      have := SimpleInterp.den_unique hX hw
      subst this
      rw [← hn]; exact .bnode
    · intro hw
      cases hw
      rw [hn]; exact hX
  intro t
  induction t with
  | iri i =>
    intro _ w
    by_cases h : Term.iri i = X
    · subst h; simp only [Term.subst, ite_true]; exact hXcase w
    · simp only [Term.subst, h, ite_false]
      constructor <;> intro hh <;> cases hh <;> constructor
  | bnode b =>
    intro hno w
    by_cases h : Term.bnode b = X
    · subst h; simp only [Term.subst, ite_true]; exact hXcase w
    · simp only [Term.subst, h, ite_false]
      have hb : b ≠ n := fun hb => hno (hb ▸ Term.Occurs.refl _)
      constructor
      · intro hh; cases hh; rw [← hA b hb]; exact .bnode
      · intro hh; cases hh; rw [hA b hb]; exact .bnode
  | lit l =>
    intro _ w
    by_cases h : Term.lit l = X
    · subst h; simp only [Term.subst, ite_true]; exact hXcase w
    · simp only [Term.subst, h, ite_false]
      constructor <;> intro hh <;> cases hh <;> constructor <;> assumption
  | tt s p o ihs ihp iho =>
    intro hno w
    by_cases h : Term.tt s p o = X
    · subst h; simp only [Term.subst, ite_true]; exact hXcase w
    · simp only [Term.subst, h, ite_false]
      have h1 := ihs (fun h => hno (Term.Occurs.subS h))
      have h2 := ihp (fun h => hno (Term.Occurs.subP h))
      have h3 := iho (fun h => hno (Term.Occurs.subO h))
      constructor
      · intro hh; cases hh with
        | tt a b c hx hy hz => exact .tt ((h1 _).1 a) ((h2 _).1 b) ((h3 _).1 c) hx hy hz
      · intro hh; cases hh with
        | tt a b c hx hy hz => exact .tt ((h1 _).2 a) ((h2 _).2 b) ((h3 _).2 c) hx hy hz

/-- A triple whose parts all denote, with IR / IP in the right places, as obtained from truth. -/
theorem SimpleInterp.trueUnder_den {I : SimpleInterp} {A : BNode → I.U} {t : Triple}
    (h : I.TrueUnder A t) :
    ∃ x y z, I.Den A t.s x ∧ I.Den A t.p y ∧ I.Den A t.o z ∧ I.IR x ∧ I.IP y ∧ I.IR z := by
  obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨_, hx, hz⟩ := I.IEXT_prop _ _ _ h5
  exact ⟨x, y, z, h1, h2, h3, hx, h4, hz⟩

/-! ### Soundness of the entailment patterns (RDF and RDFS) -/

section Patterns
variable {env : DtEnv} {D : Iri → Prop}

/-- Pattern rdfD2: "xxx aaa yyy ." RDF entails "aaa rdf:type rdf:Property ." -/
theorem rdfD2_sound (I : RdfInterp env D) (A : BNode → I.U) (x aaa y : Term)
    (h : I.TrueUnder A ⟨x, aaa, y⟩) : I.TrueUnder A ⟨aaa, .iri rdfType, .iri rdfProperty⟩ := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5⟩ := h
  refine SimpleInterp.trueUnder_iri.2 ⟨v, _, h2, .iri, I.ip_type, ?_⟩
  exact (I.rdf_prop v).1 h4

theorem rdfD2_entails (S : Graph) (x aaa y : Term) (h : S ⟨x, aaa, y⟩) :
    RdfEntails env D S (Triple.single ⟨aaa, .iri rdfType, .iri rdfProperty⟩) := by
  rintro I ⟨A, hA, hS⟩
  exact ⟨A, hA, fun t ht => by subst ht; exact rdfD2_sound I A x aaa y (hS _ h)⟩


/-- Common wrapper: a pattern with a single-triple conclusion whose truth under every satisfying
blank-node assignment follows from the premises. -/
theorem lift_single (S : Graph) (c : Triple)
    (core : ∀ (I : RdfsInterp env D) (A : BNode → I.U), (∀ t, S t → I.TrueUnder A t) → I.TrueUnder A c) :
    RdfsEntails env D S (Triple.single c) := by
  rintro I ⟨A, hA, hS⟩
  exact ⟨A, hA, fun t ht => by subst ht; exact core I A hS⟩

def rdfsDomain : Iri := curie "rdfs:domain"
def rdfsRange : Iri := curie "rdfs:range"
def rdfsSubPropertyOf : Iri := curie "rdfs:subPropertyOf"
def rdfsSubClassOf : Iri := curie "rdfs:subClassOf"
def rdfsResource : Iri := curie "rdfs:Resource"
def rdfsClass : Iri := curie "rdfs:Class"
def rdfsDatatype : Iri := curie "rdfs:Datatype"
def rdfsLiteral : Iri := curie "rdfs:Literal"
def rdfsProposition : Iri := curie "rdfs:Proposition"
def rdfsMember : Iri := curie "rdfs:member"
def rdfsCMP : Iri := curie "rdfs:ContainerMembershipProperty"

/-- rdfs2: "aaa rdfs:domain xxx . yyy aaa zzz ." RDFS entails "yyy rdf:type xxx ." -/
theorem rdfs2 (S : Graph) (aaa xxx yyy zzz : Term) (h1 : S ⟨aaa, .iri rdfsDomain, xxx⟩)
    (h2 : S ⟨yyy, aaa, zzz⟩) : RdfsEntails env D S (Triple.single ⟨yyy, .iri rdfType, xxx⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, y, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨u, x', v, d3, d4, _, hp, e2⟩ := hS _ h2
    have := SimpleInterp.den_unique d1 d4
    subst this
    exact SimpleInterp.trueUnder_iri.2 ⟨u, y, d3, d2, I.ip_type, I.s_domain x y u v e1 e2⟩

/-- rdfs3: "aaa rdfs:range xxx . yyy aaa zzz ." RDFS entails "zzz rdf:type xxx ." -/
theorem rdfs3 (S : Graph) (aaa xxx yyy zzz : Term) (h1 : S ⟨aaa, .iri rdfsRange, xxx⟩)
    (h2 : S ⟨yyy, aaa, zzz⟩) : RdfsEntails env D S (Triple.single ⟨zzz, .iri rdfType, xxx⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, y, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨u, x', v, d3, d4, d5, hp, e2⟩ := hS _ h2
    have := SimpleInterp.den_unique d1 d4
    subst this
    exact SimpleInterp.trueUnder_iri.2 ⟨v, y, d5, d2, I.ip_type, I.s_range x y u v e1 e2⟩

/-- rdfs5: subPropertyOf is transitive. -/
theorem rdfs5 (S : Graph) (xxx yyy zzz : Term) (h1 : S ⟨xxx, .iri rdfsSubPropertyOf, yyy⟩)
    (h2 : S ⟨yyy, .iri rdfsSubPropertyOf, zzz⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubPropertyOf, zzz⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, y, d1, d2, hp, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨y', z, d3, d4, _, e2⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h2)
    have := SimpleInterp.den_unique d2 d3
    subst this
    exact SimpleInterp.trueUnder_iri.2 ⟨x, z, d1, d4, hp, I.s_sp_trans x y z e1 e2⟩

/-- rdfs6: "xxx rdf:type rdf:Property ." RDFS entails "xxx rdfs:subPropertyOf xxx ." -/
theorem rdfs6 (S : Graph) (xxx : Term) (h1 : S ⟨xxx, .iri rdfType, .iri rdfProperty⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubPropertyOf, xxx⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, z, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    have hx : I.IP x := (I.rdf_prop x).2 (by have := d2.iri_inv; subst this; exact e1)
    have e := I.s_sp_refl x hx
    exact SimpleInterp.trueUnder_iri.2 ⟨x, x, d1, d1, (I.IEXT_prop _ _ _ e).1, e⟩

/-- rdfs7: "aaa rdfs:subPropertyOf bbb . xxx aaa yyy ." RDFS entails "xxx bbb yyy ." -/
theorem rdfs7 (S : Graph) (aaa bbb xxx yyy : Term) (h1 : S ⟨aaa, .iri rdfsSubPropertyOf, bbb⟩)
    (h2 : S ⟨xxx, aaa, yyy⟩) : RdfsEntails env D S (Triple.single ⟨xxx, bbb, yyy⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨a, b, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨u, a', v, d3, d4, d5, _, e2⟩ := hS _ h2
    have := SimpleInterp.den_unique d1 d4
    subst this
    obtain ⟨_, hb, hsub⟩ := I.s_sp_sub a b e1
    exact ⟨u, b, v, d3, d2, d5, hb, hsub u v e2⟩

/-- rdfs8: "xxx rdf:type rdfs:Class ." RDFS entails "xxx rdfs:subClassOf rdfs:Resource ." -/
theorem rdfs8 (S : Graph) (xxx : Term) (h1 : S ⟨xxx, .iri rdfType, .iri rdfsClass⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubClassOf, .iri rdfsResource⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, z, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    have := d2.iri_inv; subst this
    have e := I.s_class_resource x e1
    exact SimpleInterp.trueUnder_iri.2 ⟨x, _, d1, .iri, (I.IEXT_prop _ _ _ e).1, e⟩

/-- rdfs9: "xxx rdfs:subClassOf yyy . zzz rdf:type xxx ." RDFS entails "zzz rdf:type yyy ." -/
theorem rdfs9 (S : Graph) (xxx yyy zzz : Term) (h1 : S ⟨xxx, .iri rdfsSubClassOf, yyy⟩)
    (h2 : S ⟨zzz, .iri rdfType, xxx⟩) : RdfsEntails env D S (Triple.single ⟨zzz, .iri rdfType, yyy⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, y, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨u, x', d3, d4, _, e2⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h2)
    have := SimpleInterp.den_unique d1 d4
    subst this
    exact SimpleInterp.trueUnder_iri.2 ⟨u, y, d3, d2, I.ip_type, (I.s_sc_sub x y e1).2.2 u e2⟩

/-- rdfs10: "xxx rdf:type rdfs:Class ." RDFS entails "xxx rdfs:subClassOf xxx ." -/
theorem rdfs10 (S : Graph) (xxx : Term) (h1 : S ⟨xxx, .iri rdfType, .iri rdfsClass⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubClassOf, xxx⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, z, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    have := d2.iri_inv; subst this
    have e := I.s_sc_refl x e1
    exact SimpleInterp.trueUnder_iri.2 ⟨x, x, d1, d1, (I.IEXT_prop _ _ _ e).1, e⟩

/-- rdfs11: subClassOf is transitive. -/
theorem rdfs11 (S : Graph) (xxx yyy zzz : Term) (h1 : S ⟨xxx, .iri rdfsSubClassOf, yyy⟩)
    (h2 : S ⟨yyy, .iri rdfsSubClassOf, zzz⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubClassOf, zzz⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, y, d1, d2, hp, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨y', z, d3, d4, _, e2⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h2)
    have := SimpleInterp.den_unique d2 d3
    subst this
    exact SimpleInterp.trueUnder_iri.2 ⟨x, z, d1, d4, hp, I.s_sc_trans x y z e1 e2⟩

/-- rdfs12: "xxx rdf:type rdfs:ContainerMembershipProperty ." RDFS entails
"xxx rdfs:subPropertyOf rdfs:member ." -/
theorem rdfs12 (S : Graph) (xxx : Term) (h1 : S ⟨xxx, .iri rdfType, .iri rdfsCMP⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubPropertyOf, .iri rdfsMember⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, z, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    have := d2.iri_inv; subst this
    have e := I.s_cmp x e1
    exact SimpleInterp.trueUnder_iri.2 ⟨x, _, d1, .iri, (I.IEXT_prop _ _ _ e).1, e⟩

/-- rdfs13: "xxx rdf:type rdfs:Datatype ." RDFS entails "xxx rdfs:subClassOf rdfs:Literal ." -/
theorem rdfs13 (S : Graph) (xxx : Term) (h1 : S ⟨xxx, .iri rdfType, .iri rdfsDatatype⟩) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfsSubClassOf, .iri rdfsLiteral⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, z, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    have := d2.iri_inv; subst this
    have e := I.s_dt_lit x e1
    exact SimpleInterp.trueUnder_iri.2 ⟨x, _, d1, .iri, (I.IEXT_prop _ _ _ e).1, e⟩

/-- rdfs1: "any IRI aaa in D" RDFS entails "aaa rdf:type rdfs:Datatype ." (empty premise). -/
theorem rdfs1 (S : Graph) (aaa : Iri) (h : D aaa) :
    RdfsEntails env D S (Triple.single ⟨.iri aaa, .iri rdfType, .iri rdfsDatatype⟩) :=
  lift_single _ _ fun I A _ =>
    SimpleInterp.trueUnder_iri.2 ⟨_, _, .iri, .iri, I.ip_type, I.s_datatype aaa h⟩

/-- Every term appearing in a true triple denotes (in IR) in an RDF interpretation. -/
theorem appears_den_IR {I : RdfInterp env D} {A : BNode → I.U} :
    ∀ {x : Term} {t : Triple}, t.Appears x →
      (∃ a b c, I.Den A t.s a ∧ I.Den A t.p b ∧ I.Den A t.o c ∧ I.IR a ∧ I.IP b ∧ I.IR c) →
      ∃ u, I.Den A x u ∧ I.IR u := by
  intro x t h
  induction h with
  | subj => rintro ⟨a, b, c, h1, _, _, h4, _, _⟩; exact ⟨a, h1, h4⟩
  | pred => rintro ⟨a, b, c, _, h2, _, _, h5, _⟩; exact ⟨b, h2, I.ip_ir h5⟩
  | obj => rintro ⟨a, b, c, _, _, h3, _, _, h6⟩; exact ⟨c, h3, h6⟩
  | nested _ ih =>
    rintro ⟨a, b, c, _, _, h3, _, _, _⟩
    cases h3 with
    | tt h1 h2 h3 hx hy hz => exact ih ⟨_, _, _, h1, h2, h3, hx, hy, hz⟩

/-- rdfs4: "Any triple ttt such that xxx appears in ttt" RDFS entails "xxx rdf:type rdfs:Resource ." -/
theorem rdfs4 (S : Graph) (ttt : Triple) (xxx : Term) (hS : S ttt) (hx : ttt.Appears xxx) :
    RdfsEntails env D S (Triple.single ⟨xxx, .iri rdfType, .iri rdfsResource⟩) :=
  lift_single _ _ fun I _ h => by
    obtain ⟨u, hu, hir⟩ := appears_den_IR (I := I.toRdfInterp) hx (I.trueUnder_den (h _ hS))
    exact SimpleInterp.trueUnder_iri.2 ⟨u, _, hu, .iri, I.ip_type, (I.s_resource u).2 hir⟩

/-- RDF-level wrapper for single-triple conclusions. -/
theorem lift_single_rdf (S : Graph) (c : Triple)
    (core : ∀ (I : RdfInterp env D) (A : BNode → I.U), (∀ t, S t → I.TrueUnder A t) → I.TrueUnder A c) :
    RdfEntails env D S (Triple.single c) := by
  rintro I ⟨A, hA, hS⟩
  exact ⟨A, hA, fun t ht => by subst ht; exact core I A hS⟩

/-- A well-formed literal with a recognised datatype IRI denotes (if at all) a member of that
datatype's value space (the semantic condition behind rdfD1 and GrdfD1). -/
theorem lit_in_valueSpace (I : RdfInterp env D) (l : Literal) (hwf : l.WellFormed env.lang)
    (hD : D l.dt) {u : I.U} (hIL : I.IL l = some u) : I.toDInterp.ValueSpace l.dt u := by
  obtain ⟨wf1, wf2, wf3, wf4⟩ := hwf
  by_cases h1 : l.dt = rdfLangString
  · obtain ⟨t, ht, _, hw⟩ := wf1 (Or.inl h1)
    have hdir : l.dir = none := wf4 (by rw [h1]; decide +kernel)
    have hD' : D rdfLangString := by rw [← h1]; exact hD
    have e := I.d_lang hD' l t h1 ht hdir
    rw [e] at hIL
    have hu := Option.some.inj hIL
    subst hu
    rw [h1]
    simp only [DInterp.ValueSpace, ite_true]
    exact ⟨l.lex, t, hw, rfl⟩
  · by_cases h2 : l.dt = rdfDirLangString
    · obtain ⟨t, ht, _, hw⟩ := wf1 (Or.inr h2)
      obtain ⟨b, hb⟩ := wf3 h2
      have hD' : D rdfDirLangString := by rw [← h2]; exact hD
      have e := I.d_dir hD' l t b h2 ht hb
      rw [e] at hIL
      have hu := Option.some.inj hIL
      subst hu
      have hne : rdfDirLangString ≠ rdfLangString := by decide +kernel
      rw [h2]
      simp only [DInterp.ValueSpace, hne, ite_false, ite_true]
      exact ⟨l.lex, t, b, hw, rfl⟩
    · have hl : l.lang = none := wf2 (by rintro (h | h) <;> contradiction)
      have hd : l.dir = none := wf4 h2
      obtain ⟨d, hid, _, hl2⟩ := I.d_other l.dt hD h1 h2
      have e : (⟨l.lex, l.dt, none, none⟩ : Literal) = l := by
        cases l; simp_all
      have hIL' : I.IL ⟨l.lex, l.dt, none, none⟩ = some u := by rw [e]; exact hIL
      rw [hl2] at hIL'
      obtain ⟨v, hv, hvu⟩ := Option.map_eq_some_iff.1 hIL'
      simp only [DInterp.ValueSpace, h1, h2, ite_false]
      exact ⟨d, hid, l.lex, v, hv, hvu.symm⟩

/-- GrdfD1 (Appendix A, generalized RDF): "Any triple ttt such that "sss"^^ddd appears in ttt,
for ddd in D" RDF entails `"sss"^^ddd rdf:type ddd .` (well-formed literals; an ill-typed
literal makes the premise unsatisfiable). -/
theorem GrdfD1 (S : Graph) (ttt : Triple) (l : Literal) (hS : S ttt) (hx : ttt.Appears (.lit l))
    (hD : D l.dt) (hwf : l.WellFormed env.lang) :
    RdfEntails env D S (Triple.single ⟨.lit l, .iri rdfType, .iri l.dt⟩) :=
  lift_single_rdf _ _ fun I A h => by
    obtain ⟨u, hu, _⟩ := appears_den_IR (I := I) hx (I.trueUnder_den (h _ hS))
    cases hu with
    | lit hl =>
      exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .lit hl, .iri, I.ip_type,
        (I.rdf_vs l.dt hD _).2 (lit_in_valueSpace I l hwf hD hl)⟩

/-- Substitution of a denoting term by a fresh blank node preserves truth. -/
theorem subst_true (I : SimpleInterp) (A : BNode → I.U) (t : Triple) (X : Term) (n : BNode)
    (ht : I.TrueUnder A t)
    (hocc : Term.Occurs X t.s ∨ Term.Occurs X t.p ∨ Term.Occurs X t.o)
    (hn1 : ¬ Term.Occurs (.bnode n) t.s) (hn2 : ¬ Term.Occurs (.bnode n) t.p)
    (hn3 : ¬ Term.Occurs (.bnode n) t.o) :
    ∃ u, I.Den A X u ∧ ∀ A' : BNode → I.U, A' n = u → (∀ b, b ≠ n → A' b = A b) →
      I.TrueUnder A' (Triple.subst X (.bnode n) t) := by
  obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := ht
  have : ∃ u, I.Den A X u := by
    rcases hocc with h | h | h
    · exact I.occurs_den h h1
    · exact I.occurs_den h h2
    · exact I.occurs_den h h3
  obtain ⟨u, hu⟩ := this
  refine ⟨u, hu, fun A' hA' hA => ?_⟩
  exact ⟨x, y, z, (I.den_subst_iff A A' X n u hu hA' hA _ hn1 x).1 h1,
    (I.den_subst_iff A A' X n u hu hA' hA _ hn2 y).1 h2,
    (I.den_subst_iff A A' X n u hu hA' hA _ hn3 z).1 h3, h4, h5⟩

/-- Update of a blank-node assignment. -/
def updA {α : Type} (A : BNode → α) (n : BNode) (u : α) : BNode → α :=
  fun b => if b = n then u else A b

/-- rdfD1: "Any triple ttt such that "sss"^^ddd appears in ttt, for ddd in D" RDF entails
`ttt["sss"^^ddd/_:nnn]` and `_:nnn rdf:type ddd .` -/
theorem rdfD1 (S : Graph) (ttt : Triple) (l : Literal) (n : BNode) (hS : S ttt)
    (hocc : Term.Occurs (.lit l) ttt.s ∨ Term.Occurs (.lit l) ttt.p ∨ Term.Occurs (.lit l) ttt.o)
    (hD : D l.dt) (hwf : l.WellFormed env.lang)
    (hn1 : ¬ Term.Occurs (.bnode n) ttt.s) (hn2 : ¬ Term.Occurs (.bnode n) ttt.p)
    (hn3 : ¬ Term.Occurs (.bnode n) ttt.o) :
    RdfEntails env D S (fun t => t = Triple.subst (.lit l) (.bnode n) ttt ∨
      t = ⟨.bnode n, .iri rdfType, .iri l.dt⟩) := by
  rintro I ⟨A, hA, hS'⟩
  obtain ⟨u, hu, hres⟩ := subst_true I.toSimpleInterp A ttt (.lit l) n (hS' _ hS) hocc hn1 hn2 hn3
  have hl : I.IL l = some u := by cases hu; assumption
  have hIR : I.IR u := I.IL_mem _ _ hl
  have hA' : ∀ b, I.IR (updA A n u b) := by
    intro b; unfold updA; split
    · exact hIR
    · exact hA b
  refine ⟨updA A n u, hA', ?_⟩
  rintro t (rfl | rfl)
  · exact hres (updA A n u) (by simp [updA]) (fun b hb => by simp [updA, hb])
  · exact SimpleInterp.trueUnder_iri.2 ⟨u, _, by simpa [updA] using SimpleInterp.Den.bnode (I := I.toSimpleInterp) (A := updA A n u) (b := n),
      .iri, I.ip_type, (I.rdf_vs l.dt hD _).2 (lit_in_valueSpace I l hwf hD hl)⟩

/-- rdfD1a: "for ddd in D with non-empty value space" any graph RDF entails `_:nnn rdf:type ddd .` -/
theorem rdfD1a (S : Graph) (ddd : Iri) (n : BNode) (hD : D ddd)
    (hne : ∀ I : RdfInterp env D, ∃ x, I.toDInterp.ValueSpace ddd x) :
    RdfEntails env D S (Triple.single ⟨.bnode n, .iri rdfType, .iri ddd⟩) := by
  rintro I ⟨_, _, _⟩
  obtain ⟨x, hx⟩ := hne I
  have hxr : I.IR x := by
    have := (I.rdf_vs ddd hD x).2 hx
    exact (I.IEXT_prop _ _ _ this).2.1
  refine ⟨fun _ => x, fun _ => hxr, ?_⟩
  rintro t rfl
  exact SimpleInterp.trueUnder_iri.2 ⟨x, _, .bnode, .iri, I.ip_type, (I.rdf_vs ddd hD x).2 hx⟩

/-- rdfs14 (new in 1.2): "Any triple ttt such that <<(aaa bbb ccc)>> appears in ttt" RDFS entails
`ttt[<<(aaa bbb ccc)>>/_:nnn]` and `_:nnn rdf:type rdfs:Proposition .` -/
theorem rdfs14 (S : Graph) (ttt : Triple) (aaa bbb ccc : Term) (n : BNode) (hS : S ttt)
    (hocc : Term.Occurs (.tt aaa bbb ccc) ttt.s ∨ Term.Occurs (.tt aaa bbb ccc) ttt.p ∨
      Term.Occurs (.tt aaa bbb ccc) ttt.o)
    (hn1 : ¬ Term.Occurs (.bnode n) ttt.s) (hn2 : ¬ Term.Occurs (.bnode n) ttt.p)
    (hn3 : ¬ Term.Occurs (.bnode n) ttt.o) :
    RdfsEntails env D S (fun t => t = Triple.subst (.tt aaa bbb ccc) (.bnode n) ttt ∨
      t = ⟨.bnode n, .iri rdfType, .iri rdfsProposition⟩) := by
  rintro I ⟨A, hA, hS'⟩
  obtain ⟨u, hu, hres⟩ := subst_true I.toSimpleInterp A ttt (.tt aaa bbb ccc) n (hS' _ hS) hocc hn1 hn2 hn3
  have hden : ∃ x y z, I.IR x ∧ I.IP y ∧ I.IR z ∧ u = I.IT x y z := by
    cases hu with
    | tt _ _ _ hx hy hz => exact ⟨_, _, _, hx, hy, hz, rfl⟩
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hden
  have hIR : I.IR (I.IT x y z) := I.IT_mem _ _ _ hx hy hz
  have hA' : ∀ b, I.IR (updA A n (I.IT x y z) b) := by
    intro b; unfold updA; split
    · exact hIR
    · exact hA b
  refine ⟨updA A n (I.IT x y z), hA', ?_⟩
  rintro t (rfl | rfl)
  · exact hres (updA A n _) (by simp [updA]) (fun b hb => by simp [updA, hb])
  · exact SimpleInterp.trueUnder_iri.2 ⟨_, _, by simpa [updA] using SimpleInterp.Den.bnode (I := I.toSimpleInterp) (A := updA A n (I.IT x y z)) (b := n),
      .iri, I.ip_type, I.s_prop x z y hx hy hz⟩

/-- rdfs14a: "(for every S, even empty)" RDFS entails `_:nnn rdf:type rdfs:Proposition .` -/
theorem rdfs14a (S : Graph) (n : BNode) :
    RdfsEntails env D S (Triple.single ⟨.bnode n, .iri rdfType, .iri rdfsProposition⟩) := by
  rintro I _
  obtain ⟨a, ha⟩ := I.nonempty
  have hy := I.ip_type
  have hIR : I.IR (I.IT a (I.IS rdfType) a) := I.IT_mem _ _ _ ha hy ha
  refine ⟨fun _ => I.IT a (I.IS rdfType) a, fun _ => hIR, ?_⟩
  rintro t rfl
  exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .bnode, .iri, hy, I.s_prop a a (I.IS rdfType) ha hy ha⟩

/-- Grdfs14 (Appendix A, generalized): "yyy rdf:type rdf:Property . xxx rdf:type rdfs:Resource .
zzz rdf:type rdfs:Resource ." RDFS entails `<<(xxx yyy zzz)>> rdf:type rdfs:Proposition .` -/
theorem Grdfs14 (S : Graph) (xxx yyy zzz : Term) (h1 : S ⟨yyy, .iri rdfType, .iri rdfProperty⟩)
    (h2 : S ⟨xxx, .iri rdfType, .iri rdfsResource⟩) (h3 : S ⟨zzz, .iri rdfType, .iri rdfsResource⟩) :
    RdfsEntails env D S (Triple.single ⟨.tt xxx yyy zzz, .iri rdfType, .iri rdfsProposition⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨y, p, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h1)
    obtain ⟨x, r, d3, d4, _, e2⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h2)
    obtain ⟨z, r', d5, d6, _, e3⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h3)
    have := d2.iri_inv; subst this
    have := d4.iri_inv; subst this
    have := d6.iri_inv; subst this
    have hy : I.IP y := (I.rdf_prop y).2 e1
    have hx : I.IR x := (I.s_resource x).1 e2
    have hz : I.IR z := (I.s_resource z).1 e3
    exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .tt d3 d1 d5 hx hy hz, .iri, I.ip_type,
      I.s_prop x z y hx hy hz⟩

/-- Semantics 8.1.1 example for rdfD1: `ex:a ex:p "123"^^xsd:integer .` RDF entails (recognizing
{xsd:integer}) `ex:a ex:p _:x . _:x rdf:type xsd:integer .` -- the substitution part. -/
example : Triple.subst (.lit ⟨"123", xsdInteger, none, none⟩) (.bnode ⟨0⟩)
      ⟨exI "a", exI "p", .lit ⟨"123", xsdInteger, none, none⟩⟩ = ⟨exI "a", exI "p", .bnode ⟨0⟩⟩ := by
  decide +kernel

/-- Semantics 9.2.1 example for rdfs14: the substitution of the inner triple term. -/
example : Triple.subst (.tt (exI "e") (exI "f") (exI "g")) (.bnode ⟨1⟩)
      ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.tt (exI "e") (exI "f") (exI "g"))⟩
    = ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.bnode ⟨1⟩)⟩ := by
  decide +kernel

/-- A ground term has no blank node occurring in it. -/
theorem Term.not_occurs_bnode_of_ground {X t : Term} (h : Term.Occurs X t) (hX : X.Ground = false) :
    t.Ground = false := by
  induction h with
  | refl => exact hX
  | subS _ ih => simp [Term.Ground, ih]
  | subP _ ih => simp [Term.Ground, ih]
  | subO _ ih => simp [Term.Ground, ih]

/-- The rdfs14 example, applied to the inner triple term (first step of the example in 9.2.1):
`ex:a ex:b <<( ex:c ex:d <<(ex:e ex:f ex:g)>> )>>` RDFS entails
`ex:a ex:b <<( ex:c ex:d _:b1 )>> . _:b1 rdf:type rdfs:Proposition .` -/
theorem rdfs14_example (S : Graph)
    (hS : S ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.tt (exI "e") (exI "f") (exI "g"))⟩) :
    RdfsEntails env D S (fun t => t = ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.bnode ⟨1⟩)⟩ ∨
      t = ⟨.bnode ⟨1⟩, .iri rdfType, .iri rdfsProposition⟩) := by
  have := rdfs14 (env := env) (D := D) S
    ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.tt (exI "e") (exI "f") (exI "g"))⟩
    (exI "e") (exI "f") (exI "g") ⟨1⟩ hS
    (Or.inr (Or.inr (Term.Occurs.subO (Term.Occurs.refl _))))
    (fun h => by have := Term.not_occurs_bnode_of_ground h rfl; simp [Term.Ground, exI] at this)
    (fun h => by have := Term.not_occurs_bnode_of_ground h rfl; simp [Term.Ground, exI] at this)
    (fun h => by have := Term.not_occurs_bnode_of_ground h rfl; simp [Term.Ground, exI] at this)
  have e : Triple.subst (.tt (exI "e") (exI "f") (exI "g")) (.bnode ⟨1⟩)
      ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.tt (exI "e") (exI "f") (exI "g"))⟩
    = ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.bnode ⟨1⟩)⟩ := by decide +kernel
  rw [e] at this
  exact this

end Patterns

/-! ## Reifying triples and triple terms: what the semantics says (Concepts 1.5, Semantics 5, 9) -/

section Reification
variable {env : DtEnv} {D : Iri → Prop}

/-- Semantics 9: "This class [rdfs:Proposition] is also declared as rdfs:range of the rdf:reifies
property.  In other words, the object of a reifying triple always denotes a proposition." -/
theorem reifies_object_proposition (S : Graph) (r X : Term) (h : S ⟨r, .iri rdfReifies, X⟩) :
    RdfsEntails env D S (Triple.single ⟨X, .iri rdfType, .iri rdfsProposition⟩) :=
  lift_single _ _ fun I A hS => by
    obtain ⟨x, z, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (hS _ h)
    have hax : rdfsAxioms ⟨.iri rdfReifies, .iri rdfsRange, .iri rdfsProposition⟩ :=
      Or.inl ⟨("rdf:reifies", "rdfs:range", "rdfs:Proposition"), by simp [rdfsAxList], by decide +kernel⟩
    have e := (I.toSimpleInterp.sat_axiom I.s_axioms hax).2
    exact SimpleInterp.trueUnder_iri.2 ⟨z, _, d2, .iri, I.ip_type, I.s_range _ _ _ _ e e1⟩

/-- Concepts 1.5 "transparent": the components of a triple term denote what they denote in
asserted triples, and the triple term denotes the proposition `IT(...)` of those denotations. -/
theorem tt_den_components {I : SimpleInterp} {A : BNode → I.U} {s p o : Term} {u : I.U}
    (h : I.Den A (.tt s p o) u) :
    ∃ x y z, I.Den A s x ∧ I.Den A p y ∧ I.Den A o z ∧ I.IR x ∧ I.IP y ∧ I.IR z ∧
      u = I.IT x y z := by
  cases h with
  | tt a b c hx hy hz => exact ⟨_, _, _, a, b, c, hx, hy, hz, rfl⟩

/-- New in 1.2 (`IT` injective): two triple terms denote the same proposition iff their
components denote the same things. -/
theorem tt_den_injective {I : SimpleInterp} {A : BNode → I.U} {s p o s' p' o' : Term} {u : I.U}
    (h1 : I.Den A (.tt s p o) u) (h2 : I.Den A (.tt s' p' o') u) :
    ∃ x y z, I.Den A s x ∧ I.Den A s' x ∧ I.Den A p y ∧ I.Den A p' y ∧ I.Den A o z ∧ I.Den A o' z := by
  obtain ⟨x, y, z, a1, a2, a3, hx, hy, hz, rfl⟩ := tt_den_components h1
  obtain ⟨x', y', z', b1, b2, b3, hx', hy', hz', he⟩ := tt_den_components h2
  obtain ⟨rfl, rfl, rfl⟩ := I.IT_inj _ _ _ _ _ _ hx hy hz hx' hy' hz' he
  exact ⟨x, y, z, a1, b1, a2, b2, a3, b3⟩

/-- A model in which `ex:r rdf:reifies <<(ex:a ex:p ex:b)>>` is true and `ex:a ex:p ex:b` is
false. -/
def reifModel : SimpleInterp where
  U := Tree
  IR := fun _ => True
  IP := fun y => y = .star
  IEXT := fun y a b => y = .star ∧ ¬ (a = .star ∧ b = .star)
  IS := fun _ => .star
  IL := fun _ => some .star
  IT := Tree.tup
  nonempty := ⟨.star, trivial⟩
  IEXT_prop := fun _ _ _ h => ⟨h.1, trivial, trivial⟩
  IS_mem := fun _ => Or.inl trivial
  IL_mem := fun _ _ _ => trivial
  IL_eqv := fun _ _ _ => rfl
  IT_mem := fun _ _ _ _ _ _ => trivial
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩

/-- Concepts 1.5: "the proposition denoted by the triple term ... is not claimed to be true.  That
would only be the case if the triple used as a triple term was also an asserted triple": a
reifying triple does not simply entail the triple it reifies. -/
theorem reifying_not_asserting :
    ¬ SimpleEntails (Triple.single ⟨exI "r", .iri rdfReifies, .tt (exI "a") (exI "p") (exI "b")⟩)
      (Triple.single ⟨exI "a", exI "p", exI "b"⟩) := by
  intro h
  have hS : reifModel.Satisfies
      (Triple.single ⟨exI "r", .iri rdfReifies, .tt (exI "a") (exI "p") (exI "b")⟩) := by
    refine ⟨fun _ => .star, fun _ => trivial, fun t ht => ?_⟩
    subst ht
    refine ⟨.star, .star, Tree.tup .star .star .star, .iri, .iri,
      .tt .iri .iri .iri trivial rfl trivial, rfl, rfl, ?_⟩
    rintro ⟨_, h2⟩
    cases h2
  obtain ⟨A, _, hG⟩ := h reifModel hS
  obtain ⟨x, y, z, hx, hy, hz, _, hne⟩ := hG _ rfl
  have hx' : x = .star := (hx : reifModel.Den A (.iri ⟨"http://example.org/a"⟩) x).iri_inv
  have hz' : z = .star := (hz : reifModel.Den A (.iri ⟨"http://example.org/b"⟩) z).iri_inv
  exact (hne : y = .star ∧ ¬ (x = .star ∧ z = .star)).2 ⟨hx', hz'⟩

/-- Semantics 5.3: asserting the triple term's triple, in addition, makes it a fact (Concepts
1.5, Figure 4, triple annotation): the reified proposition is then a fact of any satisfying
interpretation. -/
theorem asserted_triple_is_fact (I : SimpleInterp) (G : Graph) (s p o : Term)
    (hG : G ⟨s, p, o⟩) (hI : I.Satisfies G) :
    ∃ x y z, I.IR x ∧ I.IP y ∧ I.IR z ∧ I.F (I.IT x y z) := by
  obtain ⟨A, _, h⟩ := hI
  obtain ⟨x, y, z, _, _, _, h4, h5⟩ := h _ hG
  obtain ⟨_, hx, hz⟩ := I.IEXT_prop _ _ _ h5
  exact ⟨x, y, z, hx, h4, hz, x, y, z, h5, rfl⟩

end Reification

/-! ## 3. Semantic extensions: monotonicity -/

/-- Semantics 3: "All entailment regimes MUST be monotonic extensions of the simple entailment
regime: if A simply entails B then A also entails B under any extended notion of entailment." -/
def IsMonotonicRegime (R : Graph → Graph → Prop) : Prop := ∀ A B, SimpleEntails A B → R A B

theorem dEntails_monotonicRegime (env : DtEnv) (D : Iri → Prop) :
    IsMonotonicRegime (DEntails env D) := fun _ _ h => simple_entails_dEntails h

theorem rdfEntails_monotonicRegime (env : DtEnv) (D : Iri → Prop) :
    IsMonotonicRegime (RdfEntails env D) :=
  fun _ _ h => rdf_entails_of_dEntails (simple_entails_dEntails h)

theorem rdfsEntails_monotonicRegime (env : DtEnv) (D : Iri → Prop) :
    IsMonotonicRegime (RdfsEntails env D) :=
  fun _ _ h => rdfs_entails_of_rdf (rdf_entails_of_dEntails (simple_entails_dEntails h))

/-! ## 5.3 The interpolation lemma (statement) -/

/-- Semantics 5.3: "G simply entails a graph E if and only if a subgraph of G is an instance of
E."  The direction "subgraph that is an instance of E => entailment" for the identity instance
is `entails_subgraph`; the full lemma is stated here and NOT proved (see coverage file). -/
def InterpolationLemma (G E : Graph) : Prop :=
  SimpleEntails G E ↔ ∃ H, H.Subgraph G ∧ Graph.IsInstance H E

/-! ## 10. RDF Datasets -/

/-- Blank nodes of a dataset (in graphs and as graph names). -/
def Dataset.HasBNode (D : Dataset) (b : BNode) : Prop :=
  D.default.HasBNode b ∨ ∃ n g, D.named n = some g ∧ (g.HasBNode b ∨ n = .bnode b)

/-- Semantics 10, "Definition of RDF dataset merge", steps 2-4, for datasets already
standardized apart (step 1, "Standardize apart any blank nodes that are shared between the
datasets", is the hypothesis `StandardizedApart`): the default graph of the merge is the set of
triples labelled "default"; the named graph for a label is the set of triples with that label. -/
noncomputable def datasetMerge (Ds : List Dataset) : Dataset :=
  open Classical in
  { default := fun t => ∃ d ∈ Ds, d.default t
    named := fun n => if ∃ d ∈ Ds, ∃ g, d.named n = some g then
      some (fun t => ∃ d ∈ Ds, ∃ g, d.named n = some g ∧ g t) else none }

/-- Step 1 of the merge procedure: no blank node occurs in two different datasets. -/
def StandardizedApart (Ds : List Dataset) : Prop :=
  ∀ i j (hi : i < Ds.length) (hj : j < Ds.length), i ≠ j →
    ∀ b, ¬ ((Ds[i]).HasBNode b ∧ (Ds[j]).HasBNode b)

/-- Semantics 10: "RDF datasets MAY be used to express RDF content ... a dataset SHOULD be
understood to have at least the same content as its default graph": the entailment of the default
graph is that of the dataset's content (modelled: dataset content = default graph). -/
def Dataset.content (D : Dataset) : Graph := D.default

/-! ## Appendix C. Well-foundedness of `IT` -/

/-- Semantics Appendix C: "requiring the mapping IT to be well-founded".  The relation relates a
proposition to the components it is built from. -/
def SimpleInterp.WellFoundedIT (I : SimpleInterp) : Prop :=
  WellFounded (fun (a b : I.U) => ∃ x y z, I.IR x ∧ I.IP y ∧ I.IR z ∧ b = I.IT x y z ∧
    (a = x ∨ a = y ∨ a = z))

theorem acc_irrefl' {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a :=
  Acc.recOn h (fun _ _ ih hxx => ih _ hxx hxx)

/-- Semantics Appendix C: the interpretation with `IT(I(:a), I(:b), I(:c)) = I(:c)` is
non-well-founded: such an `IT` makes `z` a component of itself. -/
theorem not_wellFoundedIT_of_selfref (I : SimpleInterp) {x y z : I.U} (hx : I.IR x) (hy : I.IP y)
    (hz : I.IR z) (h : I.IT x y z = z) : ¬ I.WellFoundedIT := by
  intro hwf
  exact acc_irrefl' (hwf.apply z) ⟨x, y, z, hx, hy, hz, h.symm, Or.inr (Or.inr rfl)⟩

/-! ## Appendix A. Entailment rules and the generalized closure (non-normative) -/

/-- Appendix A: the generalized RDF (RDFS) closure of S towards E, as an inductive predicate.
`rdfs = false` gives the RDF closure, `rdfs = true` the RDFS closure.  Steps: (1) axiomatic
triples without container membership IRIs, (2) those with `rdf:_n` for each `rdf:_n` in E, (3) if
none was added, those with `rdf:_1`, (4) GrdfD1 (and rdfs1, rdfs4) with E as antecedent, (5)
Grdfs14, (6) all rules to exhaustion with D = {langString, dirLangString, xsd:string}. -/
inductive GClosure (rdfs : Bool) (S E : Graph) : Triple → Prop
  | src {t} : S t → GClosure rdfs S E t
  | axRdf {a} : a ∈ rdfAxList → GClosure rdfs S E (axTriple a)
  | axRdfs {a} : rdfs = true → a ∈ rdfsAxList → GClosure rdfs S E (axTriple a)
  | axCmpE {n t} : (∃ e, E e ∧ e.Appears (.iri (rdfNI n))) → 1 ≤ n →
      (t = ⟨.iri (rdfNI n), .iri rdfType, .iri rdfProperty⟩ ∨
        (rdfs = true ∧ (t = ⟨.iri (rdfNI n), .iri rdfType, .iri rdfsCMP⟩ ∨
          t = ⟨.iri (rdfNI n), .iri rdfsDomain, .iri rdfsResource⟩ ∨
          t = ⟨.iri (rdfNI n), .iri rdfsRange, .iri rdfsResource⟩))) → GClosure rdfs S E t
  | axCmp1 {t} : (¬ ∃ n e, 1 ≤ n ∧ E e ∧ e.Appears (.iri (rdfNI n))) →
      (t = ⟨.iri (rdfNI 1), .iri rdfType, .iri rdfProperty⟩ ∨
        (rdfs = true ∧ (t = ⟨.iri (rdfNI 1), .iri rdfType, .iri rdfsCMP⟩ ∨
          t = ⟨.iri (rdfNI 1), .iri rdfsDomain, .iri rdfsResource⟩ ∨
          t = ⟨.iri (rdfNI 1), .iri rdfsRange, .iri rdfsResource⟩))) → GClosure rdfs S E t
  | grdfD1E {ttt l} : E ttt → ttt.Appears (.lit l) → rdfD l.dt →
      GClosure rdfs S E ⟨.lit l, .iri rdfType, .iri l.dt⟩
  | grdfD1 {ttt l} : GClosure rdfs S E ttt → ttt.Appears (.lit l) → rdfD l.dt →
      GClosure rdfs S E ⟨.lit l, .iri rdfType, .iri l.dt⟩
  | rdfD1a {n d} : rdfD d → GClosure rdfs S E ⟨.bnode n, .iri rdfType, .iri d⟩
  | rdfD2 {x a y} : GClosure rdfs S E ⟨x, a, y⟩ → GClosure rdfs S E ⟨a, .iri rdfType, .iri rdfProperty⟩
  | rdfs1E {a} : rdfs = true → rdfD a → GClosure rdfs S E ⟨.iri a, .iri rdfType, .iri rdfsDatatype⟩
  | rdfs4E {ttt x} : rdfs = true → E ttt → ttt.Appears x →
      GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfsResource⟩
  | rdfs2 {a x y z} : rdfs = true → GClosure rdfs S E ⟨a, .iri rdfsDomain, x⟩ →
      GClosure rdfs S E ⟨y, a, z⟩ → GClosure rdfs S E ⟨y, .iri rdfType, x⟩
  | rdfs3 {a x y z} : rdfs = true → GClosure rdfs S E ⟨a, .iri rdfsRange, x⟩ →
      GClosure rdfs S E ⟨y, a, z⟩ → GClosure rdfs S E ⟨z, .iri rdfType, x⟩
  | rdfs5 {x y z} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfsSubPropertyOf, y⟩ →
      GClosure rdfs S E ⟨y, .iri rdfsSubPropertyOf, z⟩ → GClosure rdfs S E ⟨x, .iri rdfsSubPropertyOf, z⟩
  | rdfs6 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfProperty⟩ →
      GClosure rdfs S E ⟨x, .iri rdfsSubPropertyOf, x⟩
  | rdfs7 {a b x y} : rdfs = true → GClosure rdfs S E ⟨a, .iri rdfsSubPropertyOf, b⟩ →
      GClosure rdfs S E ⟨x, a, y⟩ → GClosure rdfs S E ⟨x, b, y⟩
  | rdfs8 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfsClass⟩ →
      GClosure rdfs S E ⟨x, .iri rdfsSubClassOf, .iri rdfsResource⟩
  | rdfs9 {x y z} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfsSubClassOf, y⟩ →
      GClosure rdfs S E ⟨z, .iri rdfType, x⟩ → GClosure rdfs S E ⟨z, .iri rdfType, y⟩
  | rdfs10 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfsClass⟩ →
      GClosure rdfs S E ⟨x, .iri rdfsSubClassOf, x⟩
  | rdfs11 {x y z} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfsSubClassOf, y⟩ →
      GClosure rdfs S E ⟨y, .iri rdfsSubClassOf, z⟩ → GClosure rdfs S E ⟨x, .iri rdfsSubClassOf, z⟩
  | rdfs12 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfsCMP⟩ →
      GClosure rdfs S E ⟨x, .iri rdfsSubPropertyOf, .iri rdfsMember⟩
  | rdfs13 {x} : rdfs = true → GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfsDatatype⟩ →
      GClosure rdfs S E ⟨x, .iri rdfsSubClassOf, .iri rdfsLiteral⟩
  | grdfs14 {x y z} : rdfs = true → GClosure rdfs S E ⟨y, .iri rdfType, .iri rdfProperty⟩ →
      GClosure rdfs S E ⟨x, .iri rdfType, .iri rdfsResource⟩ →
      GClosure rdfs S E ⟨z, .iri rdfType, .iri rdfsResource⟩ →
      GClosure rdfs S E ⟨.tt x y z, .iri rdfType, .iri rdfsProposition⟩

/-- Appendix A: "closure simply entails E" in the sense used by the appendix (step 5 of the
first procedure): some instance of E is a subset of the closure. -/
def GClosure.Entails (rdfs : Bool) (S E : Graph) : Prop :=
  ∃ H, Graph.IsInstance H E ∧ H.Subgraph (GClosure rdfs S E)

/-- Appendix A, completeness conjecture (RDF case), as stated: "If S is RDF consistent, then S
RDF entails E just when the generalized RDF closure of S towards E simply entails E."  The CRD
says the rules are "postulated" complete, so this is a conjecture; STATED, NOT PROVED.  (The
earlier audit refutes the analogous RDF 1.1 theorem; see RS-1..RS-3.) -/
def RdfCompletenessConjecture (env : DtEnv) : Prop :=
  ∀ S E : Graph, ¬ RdfUnsat env rdfD S → (RdfEntails env rdfD S E ↔ GClosure.Entails false S E)

end Owl2Verify.SemWeb.Full.Rdf12
