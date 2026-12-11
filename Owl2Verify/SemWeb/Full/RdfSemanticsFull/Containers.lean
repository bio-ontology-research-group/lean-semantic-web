import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Appendices

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Containers

  RDF 1.1 Semantics, part 9 (completion pass, December 2026): Appendix D (informative),
  reification, containers and collections.  Every entailment and non-entailment the appendix
  states is proved for RDFS entailment (hence also for RDF and simple entailment), using a
  family of explicit RDFS interpretations `rdfsModelG R` in which the extensions of the
  properties without RDFS semantic conditions are given by the parameter R.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## A family of RDFS interpretations with free extensions for ordinary properties -/

/-- Extension of a property without special RDFS conditions: rdfs:member and rdfs:seeAlso get
    the full extension (so that every property can be a subproperty of rdfs:member, and
    rdfs:isDefinedBy of rdfs:seeAlso); all others are given by R. -/
def RgG (R : MU → MU → MU → Prop) (p x y : MU) : Prop :=
  if p = .nm .member ∨ p = .nm .seeAlso then True else R p x y

/-- rdfs:subPropertyOf in the model: equality, or inclusion of extensions into an ordinary
    property (a special property's extension is included only in a full extension). -/
def spG (R : MU → MU → MU → Prop) (x y : MU) : Prop :=
  x = y ∨ (¬ specialP y ∧ (specialP x → ∀ u v, RgG R y u v) ∧
    (¬ specialP x → ∀ u v, RgG R x u v → RgG R y u v))

def iextG (R : MU → MU → MU → Prop) (p x y : MU) : Prop :=
  if p = .nm .subPropertyOf then spG R x y
  else if specialP p then iextM p x y
  else RgG R p x y

theorem iextG_type (R : MU → MU → MU → Prop) (x y : MU) :
    iextG R (.nm .type) x y = icext y x := by
  simp only [iextG, if_neg (show MU.nm .type ≠ .nm .subPropertyOf by decide),
    if_pos (show specialP (.nm .type) by decide)]; exact iextM_type x y
theorem iextG_sc (R : MU → MU → MU → Prop) (x y : MU) :
    iextG R (.nm .subClassOf) x y = scM x y := by
  simp only [iextG, if_neg (show MU.nm .subClassOf ≠ .nm .subPropertyOf by decide),
    if_pos (show specialP (.nm .subClassOf) by decide)]; exact iextM_sc x y
theorem iextG_sp (R : MU → MU → MU → Prop) (x y : MU) :
    iextG R (.nm .subPropertyOf) x y = spG R x y := by simp [iextG]
theorem iextG_dom (R : MU → MU → MU → Prop) (x y : MU) :
    iextG R (.nm .domain) x y = domM x y := by
  simp only [iextG, if_neg (show MU.nm .domain ≠ .nm .subPropertyOf by decide),
    if_pos (show specialP (.nm .domain) by decide)]; exact iextM_dom x y
theorem iextG_rng (R : MU → MU → MU → Prop) (x y : MU) :
    iextG R (.nm .range) x y = rngM x y := by
  simp only [iextG, if_neg (show MU.nm .range ≠ .nm .subPropertyOf by decide),
    if_pos (show specialP (.nm .range) by decide)]; exact iextM_rng x y
theorem iextG_other (R : MU → MU → MU → Prop) {p : MU} (h : ¬ specialP p) (x y : MU) :
    iextG R p x y = RgG R p x y := by
  have h1 : p ≠ .nm .subPropertyOf := fun e => h (Or.inr (Or.inr (Or.inl e)))
  simp only [iextG, if_neg h1, if_neg h]

theorem iextG_special (R : MU → MU → MU → Prop) {p : MU} (h : specialP p)
    (h1 : p ≠ .nm .subPropertyOf) (x y : MU) : iextG R p x y = iextM p x y := by
  simp only [iextG, if_neg h1, if_pos h]

theorem RgG_full (R : MU → MU → MU → Prop) {p : MU} (h : p = .nm .member ∨ p = .nm .seeAlso)
    (x y : MU) : RgG R p x y := by
  simp only [RgG, if_pos h]

theorem RgG_R (R : MU → MU → MU → Prop) {p : MU} (h1 : p ≠ .nm .member) (h2 : p ≠ .nm .seeAlso)
    (x y : MU) : RgG R p x y = R p x y := by
  have : ¬ (p = .nm .member ∨ p = .nm .seeAlso) := fun h => h.elim h1 h2
  simp only [RgG, if_neg this]

/-- The RDFS interpretation with ordinary property extensions R. -/
def rdfsModelG (R : MU → MU → MU → Prop) : RdfsInterp ExT D_rdf :=
  { modelD (iextG R) with
    rec_lang := Or.inl rfl
    rec_string := Or.inr rfl
    prop_cond := fun x => by
      show True ↔ iextG R (.nm .type) x (.nm .Property)
      rw [iextG_type]; exact ⟨fun _ => icext_all (allY_nm _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) x, fun _ => trivial⟩
    vs_cond := by
      intro a ha x
      show iextG R (.nm .type) x (.nm a) ↔ _
      rw [iextG_type]
      rcases ha with rfl | rfl
      · unfold icext; rw [if_neg (by decide), if_pos rfl]; exact modelD_vsLang _ x
      · unfold icext; rw [if_pos rfl]; exact modelD_vsString _ x
    axioms := by
      have h : ∀ (i j : Iri), icext (.nm j) (.nm i) → ∃ s p o, some (MU.nm i) = some s ∧
          some (MU.nm .type) = some p ∧ some (MU.nm j) = some o ∧ True ∧ iextG R p s o :=
        fun i j hij => ⟨_, _, _, rfl, rfl, rfl, trivial, by rw [iextG_type]; exact hij⟩
      rintro t (ht | ⟨n, _, ht⟩)
      · simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact h _ _ (icext_all (allY_nm _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)) _)
      · simp only [rdfAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        exact h _ _ (icext_all (allY_nm _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)) _)
    c_resource := fun x => by
      show iextG R (.nm .type) x (.nm .Resource) ↔ True
      rw [iextG_type]; exact ⟨fun _ => trivial, fun _ => icext_all (allY_nm _ (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)) x⟩
    c_langString := fun x => by
      show iextG R (.nm .type) x (.nm .langString) ↔ ∃ s t, ILm (.lang s t) = some x
      rw [iextG_type]; unfold icext; rw [if_neg (by decide), if_pos rfl]
      constructor
      · rintro ⟨s, t, rfl⟩; exact ⟨s, t, rfl⟩
      · rintro ⟨s, t, h⟩; cases h; exact ⟨s, t, rfl⟩
    c_valueSpace := by
      intro a ha hne x
      rcases ha with rfl | rfl
      · exact absurd rfl hne
      · show iextG R (.nm .type) x (.nm .xsdString) ↔ _
        rw [iextG_type]; unfold icext; rw [if_pos rfl]; exact modelD_vsString _ x
    c_datatype := by
      intro a ha
      show iextG R (.nm .type) (.nm a) (.nm .Datatype)
      rw [iextG_type, icext_cls (Or.inr rfl)]
      rcases ha with rfl | rfl <;> decide
    c_domain := by
      intro x y u v hxy huv
      change iextG R (.nm .domain) x y at hxy
      change iextG R (.nm .type) u y
      rw [iextG_dom] at hxy; rw [iextG_type]
      rcases hxy with h | ⟨hc, rfl⟩
      · exact icext_all h u
      · rw [icext_cls hc]; change iextG R (.nm .subClassOf) u v at huv; rw [iextG_sc] at huv
        exact huv.1
    c_range := by
      intro x y u v hxy huv
      change iextG R (.nm .range) x y at hxy
      change iextG R (.nm .type) v y
      rw [iextG_rng] at hxy; rw [iextG_type]
      rcases hxy with h | ⟨hc, hx⟩
      · exact icext_all h v
      · rw [icext_cls hc]
        rcases hx with rfl | rfl | rfl | rfl
        · change iextG R (.nm .type) u v at huv
          rw [iextG_type] at huv; exact fun hb => icext_bad hb u huv
        · change iextG R (.nm .domain) u v at huv
          rw [iextG_dom] at huv
          rintro hb
          rcases huv with ⟨_, _, h3, _⟩ | ⟨hc', _⟩
          · exact h3 hb
          · rcases hc' with rfl | rfl <;> rcases hb with h | h <;> cases h
        · change iextG R (.nm .range) u v at huv
          rw [iextG_rng] at huv
          rintro hb
          rcases huv with ⟨_, _, h3, _⟩ | ⟨hc', _⟩
          · exact h3 hb
          · rcases hc' with rfl | rfl <;> rcases hb with h | h <;> cases h
        · change iextG R (.nm .subClassOf) u v at huv
          rw [iextG_sc] at huv; exact huv.2.1
    c_sp_refl := fun x _ => by
      show iextG R (.nm .subPropertyOf) x x; rw [iextG_sp]; exact Or.inl rfl
    c_sp_trans := by
      intro x y z _ _ _ h1 h2
      change iextG R (.nm .subPropertyOf) x y at h1
      change iextG R (.nm .subPropertyOf) y z at h2
      show iextG R (.nm .subPropertyOf) x z
      rw [iextG_sp] at *
      rcases h1 with rfl | ⟨hy, hx1, hx2⟩
      · exact h2
      rcases h2 with rfl | ⟨hz, hy1, hy2⟩
      · exact Or.inr ⟨hy, hx1, hx2⟩
      refine Or.inr ⟨hz, fun hx u v => hy2 hy u v (hx1 hx u v), fun hx u v h => hy2 hy u v (hx2 hx u v h)⟩
    c_sp := by
      intro x y h
      change iextG R (.nm .subPropertyOf) x y at h
      rw [iextG_sp] at h
      refine ⟨trivial, trivial, fun u v huv => ?_⟩
      rcases h with rfl | ⟨hy, h1, h2⟩
      · exact huv
      · change iextG R y u v
        rw [iextG_other R hy]
        by_cases hx : specialP x
        · exact h1 hx u v
        · change iextG R x u v at huv
          rw [iextG_other R hx] at huv
          exact h2 hx u v huv
    c_sc_resource := fun x hx => by
      change iextG R (.nm .type) x (.nm .Class) at hx
      show iextG R (.nm .subClassOf) x (.nm .Resource)
      rw [iextG_type, icext_cls (Or.inl rfl)] at hx
      rw [iextG_sc]
      exact ⟨hx, by decide, fun u _ => icext_all (allY_nm _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) u⟩
    c_sc_refl := fun x hx => by
      change iextG R (.nm .type) x (.nm .Class) at hx
      show iextG R (.nm .subClassOf) x x
      rw [iextG_type, icext_cls (Or.inl rfl)] at hx
      rw [iextG_sc]; exact ⟨hx, hx, fun _ h => h⟩
    c_sc_trans := by
      intro x y z _ _ _ h1 h2
      change iextG R (.nm .subClassOf) x y at h1
      change iextG R (.nm .subClassOf) y z at h2
      show iextG R (.nm .subClassOf) x z
      rw [iextG_sc] at *
      exact ⟨h1.1, h2.2.1, fun u h => h2.2.2 u (h1.2.2 u h)⟩
    c_sc := by
      intro x y h
      change iextG R (.nm .subClassOf) x y at h
      rw [iextG_sc] at h
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · show iextG R (.nm .type) x (.nm .Class); rw [iextG_type, icext_cls (Or.inl rfl)]; exact h.1
      · show iextG R (.nm .type) y (.nm .Class); rw [iextG_type, icext_cls (Or.inl rfl)]; exact h.2.1
      · change iextG R (.nm .type) u x at hu
        show iextG R (.nm .type) u y
        rw [iextG_type] at *; exact h.2.2 u hu
    c_cmp := fun x _ => by
      show iextG R (.nm .subPropertyOf) x (.nm .member)
      rw [iextG_sp]
      exact Or.inr ⟨by decide, fun _ u v => RgG_full R (Or.inl rfl) u v,
        fun _ u v _ => RgG_full R (Or.inl rfl) u v⟩
    c_dt_literal := fun x hx => by
      change iextG R (.nm .type) x (.nm .Datatype) at hx
      show iextG R (.nm .subClassOf) x (.nm .Literal)
      rw [iextG_type, icext_cls (Or.inr rfl)] at hx
      rw [iextG_sc]
      exact ⟨hx, by decide, fun u _ => icext_all (allY_nm _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) u⟩
    axiomsS := by
      have A : ∀ i, i ≠ .xsdString → i ≠ .langString → i ≠ .XMLLiteral → i ≠ .HTML →
          i ≠ .Class → i ≠ .Datatype → allY (.nm i) := allY_nm
      have T : ∀ (a b c : Iri), iextG R (.nm b) (.nm a) (.nm c) → ∃ s p o, some (MU.nm a) = some s ∧
          some (MU.nm b) = some p ∧ some (MU.nm c) = some o ∧ True ∧ iextG R p s o :=
        fun a b c h => ⟨_, _, _, rfl, rfl, rfl, trivial, h⟩
      rintro t (ht | ⟨n, _, ht⟩)
      · simp only [rdfsAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals refine T _ _ _ ?_
        all_goals first
          | (rw [iextG_dom]; first
              | exact Or.inl (A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              | exact Or.inr ⟨Or.inl rfl, rfl⟩)
          | (rw [iextG_rng]; first
              | exact Or.inl (A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              | exact Or.inr ⟨Or.inl rfl, by decide⟩)
          | (rw [iextG_sp]; exact Or.inr ⟨by decide, fun h => absurd h (by decide),
              fun _ u v _ => RgG_full R (Or.inr rfl) u v⟩)
          | (rw [iextG_sc]; refine ⟨by decide, by decide, fun u hu => ?_⟩
             first
              | exact icext_all (A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) u
              | (rw [icext_cls (Or.inr rfl)] at hu; rw [icext_cls (Or.inl rfl)]; exact hu))
      · simp only [rdfsAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact T _ _ _ (by rw [iextG_type]; exact icext_all (A _ (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)) _)
        · have h : allY (.nm .Resource) :=
            A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact T _ _ _ (by rw [iextG_dom]; exact Or.inl h)
        · have h : allY (.nm .Resource) :=
            A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact T _ _ _ (by rw [iextG_rng]; exact Or.inl h) }

/-- Terms that are not literals. -/
def Term.noLit (x : Term) : Prop := x.isLitB = false

instance (x : Term) : Decidable x.noLit := by unfold Term.noLit; infer_instance

/-- Value of a non-literal term under a blank-node valuation. -/
def evG (A : Nat → MU) : Term → MU
  | .iri i => .nm i
  | .bnode b => A b
  | .lit _ => .nm .type

theorem plusG {R : MU → MU → MU → Prop} (A : Nat → MU) {x : Term} (h : x.noLit) :
    (rdfsModelG R).plus A x = some (evG A x) := by
  cases x with
  | iri i => rfl
  | bnode b => rfl
  | lit l => cases h

/-- Truth of a triple without literals in `rdfsModelG R`. -/
theorem trueG {R : MU → MU → MU → Prop} (A : Nat → MU) (s p o : Term) (hs : s.noLit)
    (hp : p.noLit) (ho : o.noLit) :
    (rdfsModelG R).TrueUnder ((rdfsModelG R).plus A) ⟨s, p, o⟩ ↔
      iextG R (evG A p) (evG A s) (evG A o) := by
  constructor
  · rintro ⟨s', p', o', h1, h2, h3, _, h4⟩
    rw [plusG A hs] at h1; rw [plusG A hp] at h2; rw [plusG A ho] at h3
    cases Option.some.inj h1; cases Option.some.inj h2; cases Option.some.inj h3; exact h4
  · intro h; exact ⟨_, _, _, plusG A hs, plusG A hp, plusG A ho, trivial, h⟩

/-- Satisfaction of a finite graph without literals in `rdfsModelG R`. -/
theorem satG_iff (R : MU → MU → MU → Prop) (L : List Triple)
    (hL : ∀ t ∈ L, t.s.noLit ∧ t.p.noLit ∧ t.o.noLit) :
    (rdfsModelG R).Sat (ofList L) ↔
      ∃ A : Nat → MU, ∀ t ∈ L, iextG R (evG A t.p) (evG A t.s) (evG A t.o) := by
  constructor
  · rintro ⟨A, _, h⟩
    exact ⟨A, fun t ht => (trueG A t.s t.p t.o (hL t ht).1 (hL t ht).2.1 (hL t ht).2.2).1 (h t ht)⟩
  · rintro ⟨A, h⟩
    exact ⟨A, fun _ => trivial, fun t ht =>
      (trueG A t.s t.p t.o (hL t ht).1 (hL t ht).2.1 (hL t ht).2.2).2 (h t ht)⟩

/-- An RDFS non-entailment is an RDF and a simple non-entailment. -/
theorem not_entails_all {S E : Graph} (h : ¬ RdfsEntails ExT D_rdf S E) :
    ¬ RdfsEntails ExT D_rdf S E ∧ ¬ RdfEntails ExT D_rdf S E ∧ ¬ SimpleEntails S E :=
  ⟨h, fun h' => h (fun I hS => h' I.toRdfInterp hS),
   fun h' => h (fun I hS => h' I.toSimpleInterp hS)⟩

/-- Non-entailment witnessed by a model of the family. -/
theorem not_rdfsEntails_of (R : MU → MU → MU → Prop) {S E : List Triple}
    (hSl : ∀ t ∈ S, t.s.noLit ∧ t.p.noLit ∧ t.o.noLit)
    (hEl : ∀ t ∈ E, t.s.noLit ∧ t.p.noLit ∧ t.o.noLit)
    (hS : ∃ A : Nat → MU, ∀ t ∈ S, iextG R (evG A t.p) (evG A t.s) (evG A t.o))
    (hE : ∀ A : Nat → MU, (∀ t ∈ E, iextG R (evG A t.p) (evG A t.s) (evG A t.o)) → False) :
    ¬ RdfsEntails ExT D_rdf (ofList S) (ofList E) := fun h => by
  obtain ⟨A, hA⟩ := (satG_iff R E hEl).1 (h _ ((satG_iff R S hSl).2 hS))
  exact hE A hA

/-- In every model of the family every element is of every unconstrained type. -/
theorem typeG (R : MU → MU → MU → Prop) (x : MU) (i : Iri) (h1 : i ≠ .xsdString)
    (h2 : i ≠ .langString) (h3 : i ≠ .XMLLiteral) (h4 : i ≠ .HTML) (h5 : i ≠ .Class)
    (h6 : i ≠ .Datatype) : iextG R (.nm .type) x (.nm i) := by
  rw [iextG_type]; exact icext_all (allY_nm i h1 h2 h3 h4 h5 h6) x

/-- An ordinary property of the family has extension R. -/
theorem ordG (R : MU → MU → MU → Prop) {i : Iri} (h : ¬ specialP (.nm i))
    (h1 : i ≠ .member) (h2 : i ≠ .seeAlso) (x y : MU) : iextG R (.nm i) x y = R (.nm i) x y := by
  rw [iextG_other R h, RgG_R R (fun e => h1 (by cases e; rfl)) (fun e => h2 (by cases e; rfl))]

abbrev mo (s : String) : MU := .nm (.other s)

/-- Closes `iextG R (evG A p) (evG A s) (evG A o)` goals of the examples. -/
macro "rdfsg" : tactic => `(tactic| (simp only [evG, rdfT]; first
  | exact typeG _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | (rw [ordG _ (by decide) (by decide) (by decide)]; first | decide | simp [mo])))

/-! ## D.1 Reification -/

/-- The reification of `ex:a ex:b ex:c` with subject `ex:graph1`. -/
def reifG1 : List Triple :=
  [⟨exT "ex:graph1", rdfT .type, rdfT .Statement⟩, ⟨exT "ex:graph1", rdfT .subject, exT "ex:a"⟩,
   ⟨exT "ex:graph1", rdfT .predicate, exT "ex:b"⟩, ⟨exT "ex:graph1", rdfT .object, exT "ex:c"⟩]

def tripleABC : List Triple := [⟨exT "ex:a", exT "ex:b", exT "ex:c"⟩]

/-- The reification of `ex:a ex:b ex:c` with a blank node subject. -/
def reifB : List Triple :=
  [⟨.bnode 0, rdfT .type, rdfT .Statement⟩, ⟨.bnode 0, rdfT .subject, exT "ex:a"⟩,
   ⟨.bnode 0, rdfT .predicate, exT "ex:b"⟩, ⟨.bnode 0, rdfT .object, exT "ex:c"⟩]

/-- Model where ex:b has the empty extension. -/
abbrev R_noB : MU → MU → MU → Prop := fun p _ _ => p ≠ mo "ex:b"

/-- Model where rdf:subject has the empty extension. -/
abbrev R_noSubj : MU → MU → MU → Prop := fun p _ _ => p ≠ .nm .subject

/-- Appendix D.1: "A reification of a triple does not entail the triple" (RDFS, hence RDF and
    simple entailment). -/
theorem reification_not_entails_triple :
    ¬ RdfsEntails ExT D_rdf (ofList reifG1) (ofList tripleABC) ∧
      ¬ RdfEntails ExT D_rdf (ofList reifG1) (ofList tripleABC) ∧
      ¬ SimpleEntails (ofList reifG1) (ofList tripleABC) := by
  apply not_entails_all
  refine not_rdfsEntails_of R_noB (by decide) (by decide) ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
  · simp only [reifG1, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rdfsg
  · intro A h
    have hh := h _ (List.mem_singleton.2 rfl)
    simp only [evG, rdfT] at hh
    rw [ordG _ (by decide) (by decide) (by decide)] at hh
    exact hh rfl

/-- Appendix D.1: "... and is not entailed by it", even with a blank node subject (an
    interpretation "in which the universe contained only animals, and in which a reification
    of it was therefore false"). -/
theorem triple_not_entails_reification :
    ¬ RdfsEntails ExT D_rdf (ofList tripleABC) (ofList reifB) ∧
      ¬ RdfEntails ExT D_rdf (ofList tripleABC) (ofList reifB) ∧
      ¬ SimpleEntails (ofList tripleABC) (ofList reifB) := by
  apply not_entails_all
  refine not_rdfsEntails_of R_noSubj (by decide) (by decide) ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
  · simp only [tripleABC, List.mem_singleton] at ht; subst ht; rdfsg
  · intro A h
    have hh := h ⟨.bnode 0, rdfT .subject, exT "ex:a"⟩ (by simp [reifB])
    simp only [evG, rdfT] at hh
    rw [ordG _ (by decide) (by decide) (by decide)] at hh
    exact hh rfl

/-- The D.1 example with IRIs `ex:xxx`, `ex:yyy` in place of `_:xxx`, `_:yyy` (the reading in
    which the two reifications are distinct; the blank-node version as written IS entailed,
    `reification_example_entailed`). -/
def reifSI : List Triple :=
  [⟨exT "ex:xxx", rdfT .type, rdfT .Statement⟩, ⟨exT "ex:xxx", rdfT .subject, exT "ex:subject"⟩,
   ⟨exT "ex:xxx", rdfT .predicate, exT "ex:predicate"⟩, ⟨exT "ex:xxx", rdfT .object, exT "ex:object"⟩,
   ⟨exT "ex:yyy", rdfT .type, rdfT .Statement⟩, ⟨exT "ex:yyy", rdfT .subject, exT "ex:subject"⟩,
   ⟨exT "ex:yyy", rdfT .predicate, exT "ex:predicate"⟩, ⟨exT "ex:yyy", rdfT .object, exT "ex:object"⟩,
   ⟨exT "ex:xxx", exT "ex:property", exT "ex:foo"⟩]

def reifEI : List Triple := [⟨exT "ex:yyy", exT "ex:property", exT "ex:foo"⟩]

abbrev R_prop : MU → MU → MU → Prop := fun p x _ => p = mo "ex:property" → x = mo "ex:xxx"

/-- Appendix D.1: "asserting a property about some entity described by a reification need not
    entail that the same property holds of another such entity, even if it has the same
    components" (IRI version). -/
theorem reification_property_not_shared :
    ¬ RdfsEntails ExT D_rdf (ofList reifSI) (ofList reifEI) ∧
      ¬ RdfEntails ExT D_rdf (ofList reifSI) (ofList reifEI) ∧
      ¬ SimpleEntails (ofList reifSI) (ofList reifEI) := by
  apply not_entails_all
  refine not_rdfsEntails_of R_prop (by decide) (by decide) ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
  · simp only [reifSI, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rdfsg
  · intro A h
    have hh := h _ (List.mem_singleton.2 rfl)
    simp only [evG, rdfT] at hh
    rw [ordG _ (by decide) (by decide) (by decide)] at hh
    have := hh rfl
    simp [mo] at this

/-! ## D.2 Containers -/

def bagS : List Triple :=
  [⟨.bnode 0, rdfT .type, rdfT .Bag⟩, ⟨.bnode 0, rdfT (.cmp 1), exT "ex:a"⟩,
   ⟨.bnode 0, rdfT (.cmp 2), exT "ex:b"⟩]

def bagE : List Triple :=
  [⟨.bnode 0, rdfT (.cmp 1), exT "ex:b"⟩, ⟨.bnode 0, rdfT (.cmp 2), exT "ex:a"⟩]

abbrev R_bag : MU → MU → MU → Prop := fun p _ y =>
  (p = .nm (.cmp 1) → y = mo "ex:a") ∧ (p = .nm (.cmp 2) → y = mo "ex:b")

/-- Appendix D.2: the Bag permutation example is not entailed, also under RDFS. -/
theorem bag_permutation_not_entailed :
    ¬ RdfsEntails ExT D_rdf (ofList bagS) (ofList bagE) ∧
      ¬ RdfEntails ExT D_rdf (ofList bagS) (ofList bagE) ∧
      ¬ SimpleEntails (ofList bagS) (ofList bagE) := by
  apply not_entails_all
  refine not_rdfsEntails_of R_bag (by decide) (by decide) ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
  · simp only [bagS, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rdfsg
  · intro A h
    have hh := h ⟨.bnode 0, rdfT (.cmp 1), exT "ex:b"⟩ (by simp [bagE])
    simp only [evG, rdfT] at hh
    rw [ordG _ (by decide) (by decide) (by decide)] at hh
    have := hh.1 rfl
    simp [mo] at this

/-- "There is no assumption that a property of a container applies to any of the elements of
    the container, or vice versa." -/
def contS1 : List Triple :=
  [⟨exT "ex:c", rdfT .type, rdfT .Bag⟩, ⟨exT "ex:c", rdfT (.cmp 1), exT "ex:a"⟩,
   ⟨exT "ex:c", exT "ex:p", exT "ex:v"⟩]
def contE1 : List Triple := [⟨exT "ex:a", exT "ex:p", exT "ex:v"⟩]
def contS2 : List Triple :=
  [⟨exT "ex:c", rdfT .type, rdfT .Bag⟩, ⟨exT "ex:c", rdfT (.cmp 1), exT "ex:a"⟩,
   ⟨exT "ex:a", exT "ex:p", exT "ex:v"⟩]
def contE2 : List Triple := [⟨exT "ex:c", exT "ex:p", exT "ex:v"⟩]

abbrev R_only (s : String) : MU → MU → MU → Prop := fun p x _ => p = mo "ex:p" → x = mo s

theorem container_property_not_inherited :
    ¬ RdfsEntails ExT D_rdf (ofList contS1) (ofList contE1) ∧
      ¬ RdfsEntails ExT D_rdf (ofList contS2) (ofList contE2) := by
  constructor
  · refine not_rdfsEntails_of (R_only "ex:c") (by decide) (by decide)
      ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
    · simp only [contS1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> (simp only [R_only]; rdfsg)
    · intro A h
      have hh := h _ (List.mem_singleton.2 rfl)
      simp only [evG, rdfT] at hh
      rw [ordG _ (by decide) (by decide) (by decide)] at hh
      have := hh rfl
      simp [mo] at this
  · refine not_rdfsEntails_of (R_only "ex:a") (by decide) (by decide)
      ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
    · simp only [contS2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> (simp only [R_only]; rdfsg)
    · intro A h
      have hh := h _ (List.mem_singleton.2 rfl)
      simp only [evG, rdfT] at hh
      rw [ordG _ (by decide) (by decide) (by decide)] at hh
      have := hh rfl
      simp [mo] at this

/-- "it is consistent to assert that something is both an rdf:Bag and an rdf:Seq" (RDFS). -/
theorem bag_and_seq_consistent :
    RdfsSatisfiable ExT D_rdf
      (ofList [⟨exT "ex:c", rdfT .type, rdfT .Bag⟩, ⟨exT "ex:c", rdfT .type, rdfT .Seq⟩]) := by
  refine ⟨rdfsModelG (fun _ _ _ => True), (satG_iff _ _ (by decide)).2
    ⟨fun _ => .nm .type, fun t ht => ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> rdfsg

def seqS : List Triple :=
  [⟨.bnode 0, rdfT .type, rdfT .Seq⟩, ⟨.bnode 0, rdfT (.cmp 1), exT "ex:a"⟩,
   ⟨.bnode 0, rdfT (.cmp 3), exT "ex:c"⟩]
def seqE : List Triple := [⟨.bnode 0, rdfT (.cmp 2), .bnode 1⟩]

abbrev R_gap : MU → MU → MU → Prop := fun p _ _ => p ≠ .nm (.cmp 2)

/-- "There is no assumption that containers are gap-free" (also under RDFS). -/
theorem seq_gap_not_rdfsEntailed :
    ¬ RdfsEntails ExT D_rdf (ofList seqS) (ofList seqE) ∧
      ¬ RdfEntails ExT D_rdf (ofList seqS) (ofList seqE) ∧
      ¬ SimpleEntails (ofList seqS) (ofList seqE) := by
  apply not_entails_all
  refine not_rdfsEntails_of R_gap (by decide) (by decide) ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
  · simp only [seqS, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> (simp only [R_gap]; rdfsg)
  · intro A h
    have hh := h _ (List.mem_singleton.2 rfl)
    simp only [evG, rdfT] at hh
    rw [ordG _ (by decide) (by decide) (by decide)] at hh
    exact hh rfl

/-- "it is always consistent to add a triple to a graph asserting a membership property of any
    container", on the D.2 example: adding `_:xxx rdf:_2 ex:b` to the Seq with a gap keeps it
    RDFS-satisfiable. -/
theorem seq_add_member_consistent :
    RdfsSatisfiable ExT D_rdf (ofList (seqS ++ [⟨.bnode 0, rdfT (.cmp 2), exT "ex:b"⟩])) := by
  refine ⟨rdfsModelG (fun _ _ _ => True), (satG_iff _ _ (by decide)).2
    ⟨fun _ => .nm .type, fun t ht => ?_⟩⟩
  simp only [seqS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rdfsg

/-! ## D.3 Collections -/

def collS : List Triple :=
  [⟨.bnode 1, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 1, rdfT .rest, .bnode 2⟩,
   ⟨.bnode 2, rdfT .first, exT "ex:bbb"⟩, ⟨.bnode 2, rdfT .rest, rdfT .nil⟩]
def collE : List Triple :=
  [⟨.bnode 3, rdfT .first, exT "ex:bbb"⟩, ⟨.bnode 3, rdfT .rest, .bnode 4⟩,
   ⟨.bnode 4, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 4, rdfT .rest, rdfT .nil⟩]

abbrev R_coll : MU → MU → MU → Prop := fun p x y =>
  (p = .nm .first → (x = mo "c1" ∧ y = mo "ex:aaa") ∨ (x = mo "c2" ∧ y = mo "ex:bbb")) ∧
  (p = .nm .rest → (x = mo "c1" ∧ y = mo "c2") ∨ (x = mo "c2" ∧ y = .nm .nil))

abbrev A_coll (b : Nat) : MU := if b = 1 then mo "c1" else if b = 2 then mo "c2" else .nm .type

/-- Appendix D.3: "the existence of a collection containing two items does not automatically
    guarantee that the similar collection with the items permuted also exists" (RDFS, hence
    RDF and simple). -/
theorem collection_permutation_not_rdfsEntailed :
    ¬ RdfsEntails ExT D_rdf (ofList collS) (ofList collE) ∧
      ¬ RdfEntails ExT D_rdf (ofList collS) (ofList collE) ∧
      ¬ SimpleEntails (ofList collS) (ofList collE) := by
  apply not_entails_all
  refine not_rdfsEntails_of R_coll (by decide) (by decide) ⟨A_coll, fun t ht => ?_⟩ ?_
  · simp only [collS, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      (simp only [evG, rdfT]; rw [ordG _ (by decide) (by decide) (by decide)];
       simp [R_coll, A_coll, mo])
  · intro A h
    have h1 := h ⟨.bnode 3, rdfT .first, exT "ex:bbb"⟩ (by simp [collE])
    have h2 := h ⟨.bnode 3, rdfT .rest, .bnode 4⟩ (by simp [collE])
    have h3 := h ⟨.bnode 4, rdfT .first, exT "ex:aaa"⟩ (by simp [collE])
    simp only [evG, rdfT] at h1 h2 h3
    rw [ordG _ (by decide) (by decide) (by decide)] at h1 h2 h3
    have e1 := h1.1 rfl
    have e2 := h2.2 rfl
    have e3 := h3.1 rfl
    simp only [mo] at e1 e2 e3
    rcases e1 with ⟨_, e⟩ | ⟨e1, _⟩
    · simp at e
    rcases e2 with ⟨e, _⟩ | ⟨_, e2⟩
    · rw [e1] at e; simp at e
    rw [e2] at e3
    rcases e3 with ⟨e, _⟩ | ⟨e, _⟩ <;> simp at e

/-- "it is possible to write RDF graphs which assert the existence of highly peculiar objects
    such as lists with forked or non-list tails, or multiple heads": the D.3 example is
    RDFS-satisfiable. -/
theorem peculiar_list_consistent :
    RdfsSatisfiable ExT D_rdf
      (ofList [⟨.bnode 666, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 666, rdfT .first, exT "ex:bbb"⟩,
               ⟨.bnode 666, rdfT .rest, exT "ex:ccc"⟩, ⟨.bnode 666, rdfT .rest, rdfT .nil⟩]) := by
  refine ⟨rdfsModelG (fun _ _ _ => True), (satG_iff _ _ (by decide)).2
    ⟨fun _ => .nm .type, fun t ht => ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rdfsg

/-- "It is also possible to write a set of triples which under-specify a collection by failing
    to specify its rdf:rest property value": `_:c rdf:first ex:aaa` does not entail
    `_:c rdf:first ex:aaa . _:c rdf:rest _:d` (RDFS). -/
theorem underspecified_collection :
    ¬ RdfsEntails ExT D_rdf (ofList [⟨.bnode 0, rdfT .first, exT "ex:aaa"⟩])
      (ofList [⟨.bnode 0, rdfT .first, exT "ex:aaa"⟩, ⟨.bnode 0, rdfT .rest, .bnode 1⟩]) := by
  refine not_rdfsEntails_of (fun p _ _ => p ≠ .nm .rest) (by decide) (by decide)
    ⟨fun _ => .nm .type, fun t ht => ?_⟩ ?_
  · simp only [List.mem_singleton] at ht; subst ht; rdfsg
  · intro A h
    have hh := h ⟨.bnode 0, rdfT .rest, .bnode 1⟩ (by simp)
    simp only [evG, rdfT] at hh
    rw [ordG _ (by decide) (by decide) (by decide)] at hh
    exact hh rfl

/-- "no special semantic conditions are imposed on this vocabulary other than the type of
    rdf:nil being rdf:List": the empty graph RDF-entails `rdf:nil rdf:type rdf:List`. -/
theorem nil_is_list (T : DatatypeTheory) (D : Iri → Prop) :
    RdfEntails T D emptyGraph (tri .nil .type .List).toGraph := by
  intro I _
  obtain ⟨r, hr⟩ := I.IR_nonempty
  refine ⟨fun _ => r, fun _ => hr, ?_⟩
  intro t ht
  change t = _ at ht; subst ht
  have := I.axioms (tri .nil .type .List) (Or.inl (by simp [rdfAxiomsBase]))
  exact (I.trueUnder_ground _ (tri_ground _ _ _)).2 this

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
