import LeanSemanticWeb.Specs.OwlDirectSemantics.Semantics

/-!
  LeanSemanticWeb.Specs.OwlDirectSemantics.Basic

  Structural facts about the translation of the OWL 2 Direct Semantics and small worked
  checks on concrete interpretations. The Direct Semantics document has no worked examples
  of its own, so the checks here are small ontologies chosen to exercise each major
  definition (models vs. satisfaction, anonymous individuals, keys, data ranges with facets,
  conjunctive queries, the axiom closure with imports).
-/

namespace LeanSemanticWeb.Specs.OwlDirectSemantics

attribute [local simp] owlThing owlNothing owlTopObjectProperty owlBottomObjectProperty
  owlTopDataProperty owlBottomDataProperty rdfsLiteral

/-! ## General facts -/

section General

variable {Val : Type} {D : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}

/-- Section 2.4: "Thus, an interpretation I satisfying O is also a model of O." -/
theorem isModel_of_satOntology (resolve : Resolver) (I : Interpretation D V Δ X) (O : Ontology)
    (h : I.SatOntology resolve O) : I.IsModel resolve O := by
  refine ⟨I.ind, fun _ => rfl, ?_⟩
  have : I.withInd I.ind (fun _ => rfl) = I := by cases I; rfl
  rw [this]; exact h

/-- For an ontology without imports, being a model means some re-interpretation of the
    individuals that keeps the named ones satisfies each axiom of the ontology. -/
theorem isModel_noImports (resolve : Resolver) (I : Interpretation D V Δ X) (O : Ontology)
    (hO : O.imports = []) :
    I.IsModel resolve O ↔
      ∃ (f : Individual → Δ) (h : ∀ iri, f (.named iri) = I.ind (.named iri)),
        ∀ ax ∈ O.axioms, (I.withInd f h).Sat ax := by
  constructor
  · rintro ⟨f, h, hs⟩
    exact ⟨f, h, fun ax hax => hs ax ((inAxiomClosure_noImports resolve O hO ax).2 hax)⟩
  · rintro ⟨f, h, hs⟩
    exact ⟨f, h, fun ax hax => hs ax ((inAxiomClosure_noImports resolve O hO ax).1 hax)⟩

/-- Table 1: the inverse of a property relates (x, y) iff the property relates (y, x). -/
theorem OPE_inverse (I : Interpretation D V Δ X) (op : IRI) (x y : Δ) :
    I.OPE (.ObjectInverseOf op) x y ↔ I.OPE (.ObjectProperty op) y x := Iff.rfl

/-- Table 4: an exact cardinality is the conjunction of the min and max cardinalities. -/
theorem exact_iff_min_max (I : Interpretation D V Δ X) (n : Nat) (ope) (x : Δ) :
    I.CE (.ObjectExactCardinality n ope) x ↔
      I.CE (.ObjectMinCardinality n ope) x ∧ I.CE (.ObjectMaxCardinality n ope) x := Iff.rfl

/-- `#S ≥ 0` always holds. -/
theorem cardGe_zero {α : Type} (P : α → Prop) : CardGe P 0 :=
  ⟨[], List.nodup_nil, Nat.le_refl _, fun _ h => by cases h⟩

/-- Table 4, `ObjectMinCardinality( 1 OPE CE )` agrees with `ObjectSomeValuesFrom( OPE CE )`. -/
theorem minCard1_iff_some (I : Interpretation D V Δ X) (ope) (ce) (x : Δ) :
    I.CE (.ObjectMinCardinalityQ 1 ope ce) x ↔ I.CE (.ObjectSomeValuesFrom ope ce) x := by
  simp only [Interpretation.CE, CardGe]
  constructor
  · rintro ⟨ys, _, hlen, hall⟩
    match ys, hlen with
    | y :: _, _ => exact ⟨y, hall y (List.mem_cons_self ..)⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨[y], List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, Nat.le_refl _,
      fun z hz => by simp at hz; subst hz; exact ⟨h1, h2⟩⟩

/-- Table 4 with n = 1: `DataSomeValuesFrom( DPE DR )` is "∃ y : ( x , y ) ∈ (DPE)^DP and
    ( y ) ∈ (DR)^DT". -/
theorem dataSome_unary (I : Interpretation D V Δ X) (dp : IRI) (dr : DataRange) (x : Δ) :
    I.CE (.DataSomeValuesFrom [dp] dr) x ↔ ∃ y, I.DP dp x y ∧ I.DR dr [y] := by
  simp only [Interpretation.CE]
  constructor
  · rintro ⟨ys, hf, hdr⟩
    match ys, hf with
    | [y], ⟨h1, _⟩ => exact ⟨y, h1, hdr⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨[y], ⟨h1, trivial⟩, h2⟩

/-- Table 3: a complement only contains tuples over Δ_D of the right arity. -/
theorem dataComplement_sub (I : Interpretation D V Δ X) (dr : DataRange) (ys : List (Val ⊕ X))
    (h : I.DR (.DataComplementOf dr) ys) : ys.length = dr.arity ∧ ∀ y ∈ ys, I.ΔD y :=
  ⟨h.1, h.2.1⟩

/-- Data values of data properties lie in Δ_D, so data cardinalities only count data values. -/
theorem DP_values_in_ΔD (I : Interpretation D V Δ X) (dp : IRI) (hdp : V.VDP dp) (x : Δ) :
    ∀ y, I.DP dp x y → I.ΔD y := I.DP_sub dp hdp x

/-- "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n" on a two-element list. -/
theorem AllIdx_pair {α : Type} (a b : α) (R : α → α → Prop) :
    AllIdx [a, b] R ↔ R a a ∧ R a b ∧ R b a ∧ R b b := by
  constructor
  · intro h
    exact ⟨h 0 0 (by simp) (by simp), h 0 1 (by simp) (by simp), h 1 0 (by simp) (by simp),
      h 1 1 (by simp) (by simp)⟩
  · rintro ⟨h00, h01, h10, h11⟩ j k hj hk
    simp only [List.length_cons, List.length_nil] at hj hk
    match j, k, hj, hk with
    | 0, 0, _, _ => exact h00
    | 0, 1, _, _ => exact h01
    | 1, 0, _, _ => exact h10
    | 1, 1, _, _ => exact h11

/-- "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k" on a two-element list. -/
theorem AllIdxNe_pair {α : Type} (a b : α) (R : α → α → Prop) :
    AllIdxNe [a, b] R ↔ R a b ∧ R b a := by
  constructor
  · intro h
    exact ⟨h 0 1 (by simp) (by simp) (by decide), h 1 0 (by simp) (by simp) (by decide)⟩
  · rintro ⟨h01, h10⟩ j k hj hk hne
    simp only [List.length_cons, List.length_nil] at hj hk
    match j, k, hj, hk, hne with
    | 0, 0, _, _, hne => exact absurd rfl hne
    | 0, 1, _, _, _ => exact h01
    | 1, 0, _, _, _ => exact h10
    | 1, 1, _, _, hne => exact absurd rfl hne

/-- Table 5, index reading: `DisjointClasses( CE CE )` with a repeated argument forces CE to
    be empty (the indices 1 and 2 differ although the arguments are equal). See the
    Observations (set vs. list arguments; OWL errata no. 6). -/
theorem disjointClasses_repeated (I : Interpretation D V Δ X) (ce : ClassExpression) :
    I.Sat (.DisjointClasses [ce, ce]) ↔ ∀ x, ¬ I.CE ce x := by
  simp only [Interpretation.Sat, AllIdxNe_pair]
  constructor
  · intro h x hx; exact h.1 x ⟨hx, hx⟩
  · intro h; exact ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩

/-- Table 6: the empty chain `SubObjectPropertyOf( ObjectPropertyChain( ) OPE )` (n = 0,
    "∀ y0 : ... imply ( y0 , y0 ) ∈ (OPE)^OP") is reflexivity. -/
theorem emptyChain_iff_reflexive (I : Interpretation D V Δ X) (ope) :
    I.Sat (.SubObjectPropertyOfChain [] ope) ↔ I.Sat (.ReflexiveObjectProperty ope) := by
  simp only [Interpretation.Sat, Interpretation.Chain]
  constructor
  · intro h x; exact h x x rfl
  · intro h x y hxy; subst hxy; exact h x

/-- A one-element chain is an ordinary sub-property axiom. -/
theorem singleChain_iff_sub (I : Interpretation D V Δ X) (ope1 ope) :
    I.Sat (.SubObjectPropertyOfChain [ope1] ope) ↔ I.Sat (.SubObjectPropertyOf ope1 ope) := by
  simp only [Interpretation.Sat, Interpretation.Chain]
  constructor
  · intro h x y hxy; exact h x y ⟨y, hxy, rfl⟩
  · rintro h x y ⟨z, hxz, rfl⟩; exact h x z hxz

end General

/-! ## Inference problems: elementary relations -/

section Inference

variable {Val : Type} (resolve : Resolver) (D : DatatypeMap Val) (V : Vocabulary)

/-- An inconsistent ontology entails every ontology. -/
theorem entails_of_inconsistent (O O1 : Ontology) (h : ¬ Consistent resolve D V O) :
    Entails resolve D V O O1 :=
  fun Δ X I hI => absurd ⟨Δ, X, I, hI⟩ h

/-- Entailment is reflexive and transitive. -/
theorem entails_refl (O : Ontology) : Entails resolve D V O O := fun _ _ _ h => h

theorem entails_trans (O1 O2 O3 : Ontology) (h12 : Entails resolve D V O1 O2)
    (h23 : Entails resolve D V O2 O3) : Entails resolve D V O1 O3 :=
  fun Δ X I h => h23 Δ X I (h12 Δ X I h)

/-- Equivalent ontologies are equisatisfiable. -/
theorem equisatisfiable_of_equivalent (O O1 : Ontology) (h : Equivalent resolve D V O O1) :
    Equisatisfiable resolve D V O O1 :=
  ⟨fun ⟨Δ, X, I, hI⟩ => ⟨Δ, X, I, h.1 Δ X I hI⟩, fun ⟨Δ, X, I, hI⟩ => ⟨Δ, X, I, h.2 Δ X I hI⟩⟩

/-- CE is unsatisfiable w.r.t. O iff CE is subsumed by owl:Nothing w.r.t. O. -/
theorem not_satisfiable_iff_subsumed_nothing (ce : ClassExpression) (O : Ontology) :
    ¬ CESatisfiable resolve D V ce O ↔ Subsumed resolve D V ce (.Class owlNothing) O := by
  constructor
  · intro h Δ X I hI x hx; exact absurd ⟨Δ, X, I, hI, x, hx⟩ h
  · rintro h ⟨Δ, X, I, hI, x, hx⟩; exact I.C_nothing x (h Δ X I hI x hx)

/-- `SubClassOf( owl:Thing owl:Nothing )` has no model, since Δ_I is nonempty. -/
theorem thing_sub_nothing_inconsistent :
    ¬ Consistent resolve D V ⟨none, [], [.SubClassOf (.Class owlThing) (.Class owlNothing)]⟩ := by
  rintro ⟨Δ, X, I, hI⟩
  rw [isModel_noImports resolve I _ rfl] at hI
  obtain ⟨f, h, hs⟩ := hI
  obtain ⟨x⟩ := I.ΔI_nonempty
  have := hs _ (List.mem_cons_self ..) x ((I.withInd f h).C_thing x)
  exact (I.withInd f h).C_nothing x this

/-- Worked entailment: { SubClassOf( A B ), ClassAssertion( A a ) } entails
    { ClassAssertion( B a ) } for a named individual a. -/
theorem entails_classAssertion (A B a : IRI) :
    Entails resolve D V
      ⟨none, [], [.SubClassOf (.Class A) (.Class B), .ClassAssertion (.Class A) (.named a)]⟩
      ⟨none, [], [.ClassAssertion (.Class B) (.named a)]⟩ := by
  intro Δ X I hI
  rw [isModel_noImports resolve I _ rfl] at hI
  rw [isModel_noImports resolve I _ rfl]
  obtain ⟨f, h, hs⟩ := hI
  refine ⟨f, h, ?_⟩
  intro ax hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs (.ClassAssertion (.Class A) (.named a)) (by simp)
  exact h1 _ h2

/-- The same, as instance checking: a is an instance of B w.r.t. { SubClassOf( A B ),
    ClassAssertion( A a ) }. Instance checking evaluates (a)^I in the model I itself; this
    agrees with ⋅J because a is named. -/
theorem instance_of_classAssertion (A B a : IRI) :
    InstanceOf resolve D V a (.Class B)
      ⟨none, [], [.SubClassOf (.Class A) (.Class B), .ClassAssertion (.Class A) (.named a)]⟩ := by
  intro Δ X I hI
  rw [isModel_noImports resolve I _ rfl] at hI
  obtain ⟨f, h, hs⟩ := hI
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs (.ClassAssertion (.Class A) (.named a)) (by simp)
  have := h1 _ h2
  simp only [Interpretation.CE, Interpretation.withInd] at this
  rw [h a] at this
  exact this

/-- Conjunctive query with an anonymous individual: from
    { ObjectPropertyAssertion( p a _:b ) } the query ∃ x : p(a, x) is an answer, because the
    model's own object property extension contains the edge to (_:b)^J. -/
theorem bcq_anonymous (p a : IRI) (s n : String) :
    BCQAnswer resolve D V ⟨1, 0, [.OP p (.ind (.named a)) (.var 0)]⟩
      ⟨none, [], [.ObjectPropertyAssertion (.ObjectProperty p) (.named a) (.anon s n)]⟩ := by
  intro Δ X I hI
  rw [isModel_noImports resolve I _ rfl] at hI
  obtain ⟨f, h, hs⟩ := hI
  have hp := hs _ (List.mem_cons_self ..)
  simp only [Interpretation.Sat, Interpretation.OPE, Interpretation.withInd] at hp
  rw [h a] at hp
  obtain ⟨d, _⟩ := I.ΔD_nonempty
  refine ⟨fun _ => f (.anon s n), fun _ => d, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
  intro at_ hat
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hat
  subst hat
  exact hp

end Inference

/-! ## A small concrete datatype map, vocabulary and interpretations -/

/-- A toy datatype IRI (stands for xsd:nonNegativeInteger; values are `Nat`). -/
def xsdNNI : IRI := "http://www.w3.org/2001/XMLSchema#nonNegativeInteger"
/-- The constraining facet xsd:minInclusive. -/
def xsdMinInclusive : IRI := "http://www.w3.org/2001/XMLSchema#minInclusive"

/-- Value of a decimal numeral (a total stand-in for the XSD lexical-to-value mapping). -/
def decimalValue (lv : String) : Nat :=
  lv.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

example : decimalValue "105" = 105 := by decide

theorem literal_ne_NNI : rdfsLiteral ≠ xsdNNI := by decide

/-- A one-datatype datatype map over `Nat`: lexical forms are decimal numerals, the only
    facet is minInclusive with ( minInclusive , v )^FS = { x | v ≤ x }. -/
def D0 : DatatypeMap Nat where
  NDT dt := dt = xsdNNI
  NLS dt lv := dt = xsdNNI ∧ lv ≠ "" ∧ lv.toList.all Char.isDigit = true
  NFS dt F _ := dt = xsdNNI ∧ F = xsdMinInclusive
  DT dt _ := dt = xsdNNI
  LS lv _ := decimalValue lv
  FS F v x := F = xsdMinInclusive ∧ v ≤ x
  NDT_noLiteral := literal_ne_NNI
  LS_mem := fun _ _ h _ => h
  FS_sub := fun _ _ _ h _ _ _ => h

/-- The vocabulary containing every IRI and individual. -/
def V0 : Vocabulary := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

theorem V0_over_D0 : V0.IsOver D0 :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial, trivial⟩

theorem nothing_ne_thing : owlNothing ≠ owlThing := by decide
theorem bottomOP_ne_topOP : owlBottomObjectProperty ≠ owlTopObjectProperty := by decide
theorem bottomDP_ne_topDP : owlBottomDataProperty ≠ owlTopDataProperty := by decide

/-- Builder for interpretations for D0 and V0 with Δ_D = all of `Nat` (no extra data
    values). The built-in classes and properties get their fixed extensions; every other IRI
    gets the given one. -/
def mk0 (Δ : Type) [Inhabited Δ] (Cb : IRI → Δ → Prop) (OPb : IRI → Δ → Δ → Prop)
    (DPb : IRI → Δ → Nat → Prop) (ind : Individual → Δ) (NAMED : Δ → Prop)
    (hN : ∀ iri, NAMED (ind (.named iri))) : Interpretation D0 V0 Δ Empty where
  ΔI_nonempty := ⟨default⟩
  ΔD _ := True
  ΔD_nonempty := ⟨.inl 0, trivial⟩
  C c x := if c = owlThing then True else if c = owlNothing then False else Cb c x
  C_thing _ := by simp
  C_nothing _ := by simp
  OP p x y := if p = owlTopObjectProperty then True
    else if p = owlBottomObjectProperty then False else OPb p x y
  OP_top _ _ := by simp
  OP_bottom _ _ := by simp
  DP p x y := if p = owlTopDataProperty then True
    else if p = owlBottomDataProperty then False
    else match y with
      | .inl n => DPb p x n
      | .inr e => nomatch e
  DP_sub _ _ _ _ _ := trivial
  DP_top _ _ := by simp
  DP_bottom _ _ := by simp
  ind := ind
  DT _ _ := True
  DT_sub _ _ _ _ := trivial
  DT_map dt h y := by
    cases y with
    | inl v => exact ⟨fun _ => ⟨v, rfl, h⟩, fun _ => trivial⟩
    | inr e => exact nomatch e
  DT_literal _ := Iff.rfl
  NAMED := NAMED
  NAMED_mem iri _ := hN iri

/-! ### Data ranges with facets (Table 3) -/

/-- A literal "LV"^^xsd:nonNegativeInteger. -/
def nni (lv : String) : Literal := ⟨lv, xsdNNI⟩

/-- The one-point interpretation over D0. -/
def I1 : Interpretation D0 V0 Unit Empty :=
  mk0 Unit (fun _ _ => False) (fun _ _ _ => False) (fun _ _ _ => False) (fun _ => ())
    (fun _ => True) (fun _ => trivial)

/-- `DatatypeRestriction( xsd:nonNegativeInteger xsd:minInclusive "5" )` contains 7 ... -/
example : I1.DR (.DatatypeRestriction xsdNNI [(xsdMinInclusive, nni "5")]) [.inl 7] := by
  refine ⟨.inl 7, rfl, trivial, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  subst hr
  exact ⟨7, rfl, rfl, by decide⟩

/-- ... and does not contain 3. -/
example : ¬ I1.DR (.DatatypeRestriction xsdNNI [(xsdMinInclusive, nni "5")]) [.inl 3] := by
  rintro ⟨y, hy, _, hf⟩
  simp only [List.cons.injEq, and_true] at hy
  subst hy
  obtain ⟨v, hv, _, hle⟩ := hf (xsdMinInclusive, nni "5") (List.mem_cons_self ..)
  cases hv
  exact absurd hle (by decide)

/-- `DataOneOf( "1" "2" )` interprets literals by ⋅LT. -/
example : I1.DR (.DataOneOf [nni "1", nni "2"]) [.inl 2] :=
  ⟨nni "2", by simp, by decide⟩

/-- `DataComplementOf( xsd:nonNegativeInteger )` is empty in I1 (Δ_D = value space). -/
example (ys : List (Nat ⊕ Empty)) : ¬ I1.DR (.DataComplementOf (.Datatype xsdNNI)) ys := by
  rintro ⟨hlen, _, hn⟩
  match ys, hlen with
  | [y], _ => exact hn ⟨y, rfl, trivial⟩

/-- Arity propagates through complements and intersections (n-ary data ranges, Section 2.2.2). -/
example : (DataRange.DataComplementOf
    (.DataIntersectionOf [.DataComplementOf (.Datatype xsdNNI)])).arity = 1 := rfl

/-! ### Models versus satisfaction (Section 2.4) -/

/-- Two-element domain. -/
inductive E2 where
  | e0 | e1
  deriving DecidableEq, Inhabited

/-- An interpretation in which the anonymous individual _:b is interpreted outside A,
    although A is nonempty. -/
def I2 : Interpretation D0 V0 E2 Empty :=
  mk0 E2 (fun c x => c = "urn:A" ∧ x = .e1) (fun _ _ _ => False) (fun _ _ _ => False)
    (fun a => match a with | .named _ => .e0 | .anon _ _ => .e0) (fun _ => True)
    (fun _ => trivial)

/-- O_anon = { ClassAssertion( A _:b ) }. -/
def Oanon : Ontology := ⟨none, [], [.ClassAssertion (.Class "urn:A") (.anon "" "b")]⟩

/-- Section 2.4: "a model I of O may not satisfy O directly": I2 does not satisfy O_anon ... -/
theorem I2_not_sat : ¬ I2.SatOntology (fun _ => none) Oanon := by
  intro h
  have := h _ ((inAxiomClosure_noImports _ Oanon rfl _).2 (List.mem_cons_self ..))
  simp [Interpretation.Sat, Interpretation.CE, I2, mk0] at this

/-- ... but I2 is a model of O_anon: re-interpreting _:b as e1 satisfies it. -/
theorem I2_model : I2.IsModel (fun _ => none) Oanon := by
  rw [isModel_noImports _ I2 Oanon rfl]
  refine ⟨fun a => match a with | .named _ => .e0 | .anon _ _ => .e1, fun _ => rfl, ?_⟩
  intro ax hax
  simp only [Oanon, List.mem_cons, List.mem_nil_iff, or_false] at hax
  subst hax
  simp [Interpretation.Sat, Interpretation.CE, Interpretation.withInd, I2, mk0]

/-- Hence O_anon is consistent w.r.t. D0 and V0. -/
theorem Oanon_consistent : Consistent (fun _ => none) D0 V0 Oanon :=
  ⟨E2, Empty, I2, I2_model⟩

/-! ### Keys only constrain NAMED elements (Table 9); the earlier audit's PROF-2 witness -/

/-- Three-element domain: `ea` = (:a)^I, `eb` = (_:b)^I, `ec` = (:c)^I. -/
inductive E3 where
  | ea | eb | ec
  deriving DecidableEq, Inhabited

/-- Individual interpretation for the key example. -/
def ind3 : Individual → E3
  | .named i => if i = "urn:c" then .ec else .ea
  | .anon _ _ => .eb

/-- The countermodel of the earlier audit (`direct_key_anonymous_countermodel` in
    `LeanSemanticWeb/Logic/OwlProfiles.lean`), now as a full Direct Semantics interpretation:
    C = {a, b}, D = {b}, p = {(a, c), (b, c)}, NAMED = {a, c}. -/
def I3 : Interpretation D0 V0 E3 Empty :=
  mk0 E3
    (fun c x => (c = "urn:C" ∧ (x = .ea ∨ x = .eb)) ∨ (c = "urn:D" ∧ x = .eb))
    (fun p x y => p = "urn:p" ∧ (x = .ea ∨ x = .eb) ∧ y = .ec)
    (fun _ _ _ => False) ind3 (fun x => x = .ea ∨ x = .ec)
    (fun i => by simp only [ind3]; split <;> simp)

/-- PROF-2's O1 = { HasKey( :C ( :p ) () ), ClassAssertion( :C :a ),
    ObjectPropertyAssertion( :p :a :c ), ClassAssertion( :C _:b ),
    ObjectPropertyAssertion( :p _:b :c ), ClassAssertion( :D _:b ) }. -/
def Okey : Ontology := ⟨none, [], [
  .HasKey (.Class "urn:C") [.ObjectProperty "urn:p"] [],
  .ClassAssertion (.Class "urn:C") (.named "urn:a"),
  .ObjectPropertyAssertion (.ObjectProperty "urn:p") (.named "urn:a") (.named "urn:c"),
  .ClassAssertion (.Class "urn:C") (.anon "" "b"),
  .ObjectPropertyAssertion (.ObjectProperty "urn:p") (.anon "" "b") (.named "urn:c"),
  .ClassAssertion (.Class "urn:D") (.anon "" "b")]⟩

/-- PROF-2's O2 = { ClassAssertion( :D :a ) }. -/
def Okey2 : Ontology := ⟨none, [], [.ClassAssertion (.Class "urn:D") (.named "urn:a")]⟩

theorem I3_sat_Okey : I3.SatOntology (fun _ => none) Okey := by
  intro ax hax
  rw [inAxiomClosure_noImports _ Okey rfl] at hax
  simp only [Okey, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the key: x, y ∈ C ∩ NAMED forces x = y = ea
    intro x y _ _ hx hnx hy hny _ _
    simp [Interpretation.CE, I3, mk0] at hx hy
    simp [I3, mk0] at hnx hny
    rcases hnx with rfl | rfl <;> rcases hny with rfl | rfl <;> simp_all
  all_goals simp [Interpretation.Sat, Interpretation.CE, Interpretation.OPE, I3, mk0, ind3]

/-- Under the Direct Semantics, Okey does not entail Okey2 (reproduces PROF-2's
    `direct_key_anonymous_countermodel` against the full translation). -/
theorem key_anonymous_not_entailed : ¬ Entails (fun _ => none) D0 V0 Okey Okey2 := by
  intro h
  have hm := h E3 Empty I3 (isModel_of_satOntology _ I3 Okey I3_sat_Okey)
  rw [isModel_noImports _ I3 Okey2 rfl] at hm
  obtain ⟨f, hf, hs⟩ := hm
  have := hs _ (List.mem_cons_self ..)
  simp only [Interpretation.Sat, Interpretation.CE, Interpretation.withInd] at this
  rw [hf] at this
  simp [I3, mk0, ind3] at this

/-! ### Axiom closure with imports and standardisation apart (Section 2.3.7) -/

/-- An imported ontology using the same node ID `_:x` as the importing one. -/
def Oimp : Ontology :=
  ⟨some "urn:imp", [], [.ClassAssertion (.Class "urn:B") (.anon "" "x")]⟩

/-- The importing ontology. -/
def Oroot : Ontology :=
  ⟨some "urn:root", ["urn:imp"], [.ClassAssertion (.Class "urn:A") (.anon "" "x")]⟩

/-- Resolver for the example. -/
def resEx : Resolver := fun i => if i = "urn:imp" then some Oimp else none

/-- The axiom closure contains both assertions, and the two `_:x` are standardised apart
    (the imported one moves to scope "urn:imp"). -/
example : ((axiomClosureFuel resEx 3 Oroot).map (·.sig.individuals)) =
    [[.anon "" "x"], [.anon "urn:imp" "x"]] := by decide

/-- The executable closure is sound for the relational definition. -/
example : InAxiomClosure resEx Oroot (.ClassAssertion (.Class "urn:B") (.anon "urn:imp" "x")) :=
  axiomClosureFuel_sound resEx 3 Oroot _ (by
    show _ ∈ axiomClosureFuel resEx 3 Oroot
    simp [axiomClosureFuel, reachFuel, Oroot, resEx, Oimp, Axiom.standardizeApart,
      Axiom.mapInd, ClassExpression.mapInd, standardizeInd])

/-! ### Vocabulary, signatures, queries and the decidability restriction -/

/-- Section 2.1: "5"^^xsd:nonNegativeInteger is in V_LT for D0 ... -/
theorem nni5_VLT : VLT D0 (nni "5") := ⟨rfl, rfl, by decide, by decide⟩

/-- ... and ( xsd:minInclusive , "5" ) is in V_FA. -/
theorem minIncl5_VFA : VFA D0 xsdMinInclusive (nni "5") := ⟨nni5_VLT, xsdNNI, rfl, rfl, rfl⟩

/-- "abc" is not a lexical form of the toy datatype, so the literal is outside V_LT. -/
theorem abc_not_VLT : ¬ VLT D0 (nni "abc") := by
  rintro ⟨_, _, _, h⟩
  exact absurd h (by decide)

/-- Section 2.5: the object property expressions under cardinality restrictions and
    ObjectHasSelf are collected at any depth, and nowhere else. -/
example : (ClassExpression.ObjectSomeValuesFrom (.ObjectProperty "urn:r")
    (.ObjectIntersectionOf [.ObjectHasSelf (.ObjectProperty "urn:s"),
      .ObjectMaxCardinality 1 (.ObjectInverseOf "urn:t")])).restrictedOPEs =
    [.ObjectProperty "urn:s", .ObjectInverseOf "urn:t"] := by decide

/-- A closed Boolean conjunctive query ∃ x : p(a, x). -/
example : BCQ.Closed ⟨1, 0, [.OP "urn:p" (.ind (.named "urn:a")) (.var 0)]⟩ := by
  intro at_ h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  subst h
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · cases hj
  · injection hj with hj; subst hj; decide

/-- Signature of an axiom (used for "refer only to the vocabulary elements in V"). -/
example : (Axiom.ClassAssertion (.ObjectHasValue (.ObjectProperty "urn:p") (.named "urn:b"))
    (.named "urn:a")).sig.individuals = [.named "urn:b", .named "urn:a"] := by decide

end LeanSemanticWeb.Specs.OwlDirectSemantics
