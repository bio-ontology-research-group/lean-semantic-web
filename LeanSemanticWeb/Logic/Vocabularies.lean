/-!
  LeanSemanticWeb.Logic.Vocabularies
  Audit of W3C vocabularies with formal semantics: SKOS Reference, PROV-CONSTRAINTS,
  PROV-O, OWL-Time.  Self-contained, core Lean 4 only.

  Sections
  1. SKOS: integrity conditions S9, S13, S14, S19-S27, S37, S39-S46 over an abstract
     interpretation; the document's own examples (consistent / not consistent /
     entailment / non-entailment) are checked; the OWL 2 DL simple-role restriction is
     applied to S27 and S46.
  2. PROV-CONSTRAINTS: the normalisation algorithm of Section 7.1 (restricted chase) on the
     fragment {Inference 5, 6, 9}; one input has two non-isomorphic normal forms.
  3. PROV-O: ILLUSTRATION only (`provO_not_OWL2DL`): hand-typed declarations; the evidence is
     the downloaded prov-o.owl and the OWL API profile checker output, not this theorem.
  4. OWL-Time: deprecated class time:January is unsatisfiable under XSD value spaces
     (not detectable by OWL 2 DL reasoners: xsd:gMonth is outside the OWL 2 datatype map).

  Known gaps: Section 2 models the sequential reading and (second reading) a parallel-round
  reading of the Section 7.1 algorithm on the fragment {Inference 5, 6, 9} only; validity of the
  witness instance is argued by inspection, not in Lean.  `xl_file_header_incomplete` and
  `provO_not_OWL2DL` are illustrations of hand-typed data, not headline results.
-/

namespace LeanSemanticWeb.Logic.Vocabularies

/-! ===================================================================== -/
/-! ## 1. SKOS Reference                                                  -/
/-! ===================================================================== -/

/-- Abstract interpretation of the SKOS vocabulary: the extensions of the classes and
    properties named in conditions S9-S46.  Modelling simplification: we use plain binary
    relations on one domain `α` (OWL Full allows classes/properties to be domain elements; this
    is irrelevant for the conditions transcribed here, which only constrain extensions). -/
structure SkosI (α : Type) where
  concept    : α → Prop
  scheme     : α → Prop
  collection : α → Prop
  semantic   : α → α → Prop   -- skos:semanticRelation
  broader    : α → α → Prop
  narrower   : α → α → Prop
  related    : α → α → Prop
  bT         : α → α → Prop   -- skos:broaderTransitive
  nT         : α → α → Prop   -- skos:narrowerTransitive
  mapping    : α → α → Prop   -- skos:mappingRelation
  close      : α → α → Prop   -- skos:closeMatch
  exact      : α → α → Prop   -- skos:exactMatch
  broadM     : α → α → Prop   -- skos:broadMatch
  narrowM    : α → α → Prop   -- skos:narrowMatch
  relatedM   : α → α → Prop   -- skos:relatedMatch

/-- The numbered semantic conditions of the SKOS Reference (REC 2009-08-18) that concern
    classes Concept/ConceptScheme/Collection, semantic relations and mapping properties,
    transcribed one field per condition (the rdfs:domain/range, sub-property, inverse,
    symmetric, transitive and the integrity conditions S9, S27, S37, S46).
    "Disjoint properties" (S27, S46) is read as: no pair is in both extensions. -/
structure SkosCond {α : Type} (I : SkosI α) : Prop where
  s9   : ∀ x, ¬ (I.scheme x ∧ I.concept x)
  s19  : ∀ x y, I.semantic x y → I.concept x
  s20  : ∀ x y, I.semantic x y → I.concept y
  s21a : ∀ x y, I.bT x y → I.semantic x y
  s21b : ∀ x y, I.nT x y → I.semantic x y
  s21c : ∀ x y, I.related x y → I.semantic x y
  s22a : ∀ x y, I.broader x y → I.bT x y
  s22b : ∀ x y, I.narrower x y → I.nT x y
  s23  : ∀ x y, I.related x y → I.related y x
  s24a : ∀ x y z, I.bT x y → I.bT y z → I.bT x z
  s24b : ∀ x y z, I.nT x y → I.nT y z → I.nT x z
  s25  : ∀ x y, I.narrower x y ↔ I.broader y x
  s26  : ∀ x y, I.nT x y ↔ I.bT y x
  s27  : ∀ x y, I.related x y → ¬ I.bT x y
  s37a : ∀ x, ¬ (I.collection x ∧ I.concept x)
  s37b : ∀ x, ¬ (I.collection x ∧ I.scheme x)
  s39  : ∀ x y, I.mapping x y → I.semantic x y
  s40a : ∀ x y, I.close x y → I.mapping x y
  s40b : ∀ x y, I.broadM x y → I.mapping x y
  s40c : ∀ x y, I.narrowM x y → I.mapping x y
  s40d : ∀ x y, I.relatedM x y → I.mapping x y
  s41a : ∀ x y, I.broadM x y → I.broader x y
  s41b : ∀ x y, I.narrowM x y → I.narrower x y
  s41c : ∀ x y, I.relatedM x y → I.related x y
  s42  : ∀ x y, I.exact x y → I.close x y
  s43  : ∀ x y, I.narrowM x y ↔ I.broadM y x
  s44a : ∀ x y, I.relatedM x y → I.relatedM y x
  s44b : ∀ x y, I.close x y → I.close y x
  s44c : ∀ x y, I.exact x y → I.exact y x
  s45  : ∀ x y z, I.exact x y → I.exact y z → I.exact x z
  s46a : ∀ x y, I.exact x y → ¬ I.broadM x y
  s46b : ∀ x y, I.exact x y → ¬ I.relatedM x y

/-! ### Documents' own examples, section 8 (semantic relations) -/

/-- Example 26 ("not consistent"): `<A> broader <B> ; related <B>`. -/
theorem ex26_inconsistent {α : Type} (I : SkosI α) (h : SkosCond I) (a b : α)
    (h1 : I.broader a b) (h2 : I.related a b) : False :=
  h.s27 a b h2 (h.s22a a b h1)

/-- Example 27 ("not consistent"): the clash needs the transitivity of broaderTransitive. -/
theorem ex27_inconsistent {α : Type} (I : SkosI α) (h : SkosCond I) (a b c : α)
    (h1 : I.broader a b) (h2 : I.related a c) (h3 : I.broader b c) : False :=
  h.s27 a c h2 (h.s24a a b c (h.s22a a b h1) (h.s22a b c h3))

/-- Example 28 ("not consistent"). -/
theorem ex28_inconsistent {α : Type} (I : SkosI α) (h : SkosCond I) (a c : α)
    (h1 : I.bT a c) (h2 : I.related a c) : False :=
  h.s27 a c h2 h1

/-- Example 29 ("not consistent"): uses S23 (symmetry), S24b, S26. -/
theorem ex29_inconsistent {α : Type} (I : SkosI α) (h : SkosCond I) (a b c : α)
    (h1 : I.narrower a b) (h2 : I.related a c) (h3 : I.narrower b c) : False :=
  have hnt : I.nT a c := h.s24b a b c (h.s22b a b h1) (h.s22b b c h3)
  h.s27 c a (h.s23 a c h2) ((h.s26 a c).1 hnt)

/-- Example 35 (entailment): broader a b, broader b c entails broaderTransitive a c. -/
theorem ex35_entails {α : Type} (I : SkosI α) (h : SkosCond I) (a b c : α)
    (h1 : I.broader a b) (h2 : I.broader b c) : I.bT a c :=
  h.s24a a b c (h.s22a a b h1) (h.s22a b c h2)

/-- Example 30 (entailment): symmetry of related. -/
theorem ex30_entails {α : Type} (I : SkosI α) (h : SkosCond I) (a b : α)
    (h1 : I.related a b) : I.related b a := h.s23 a b h1

/-- Section 8.6.2: any link by a semantic relation types its end points as Concept. -/
theorem related_types_concepts {α : Type} (I : SkosI α) (h : SkosCond I) (a b : α)
    (h1 : I.related a b) : I.concept a ∧ I.concept b :=
  ⟨h.s19 a b (h.s21c a b h1), h.s20 a b (h.s21c a b h1)⟩

/-- Example 45 (collection used as end point of narrower is "not consistent"). -/
theorem ex45_inconsistent {α : Type} (I : SkosI α) (h : SkosCond I) (a b : α)
    (h1 : I.narrower a b) (h2 : I.collection b) : False :=
  have : I.concept b := h.s20 a b (h.s21b a b (h.s22b a b h1))
  h.s37a b ⟨h2, this⟩

/-! ### A concrete model on `Fin 3` for the consistent examples -/

/-- Model for Example 25: `<A> broader <B> ; related <C>` with A=0, B=1, C=2. -/
def m25 : SkosI (Fin 3) where
  concept _ := True
  scheme _ := False
  collection _ := False
  semantic _ _ := True
  broader x y := x = 0 ∧ y = 1
  narrower x y := x = 1 ∧ y = 0
  related x y := (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
  bT x y := x = 0 ∧ y = 1
  nT x y := x = 1 ∧ y = 0
  mapping _ _ := False
  close _ _ := False
  exact _ _ := False
  broadM _ _ := False
  narrowM _ _ := False
  relatedM _ _ := False

theorem m25_cond : SkosCond m25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [m25] <;> decide

/-- Example 25 is consistent with the transcribed data model (a model exists). -/
theorem ex25_consistent :
    ∃ (I : SkosI (Fin 3)), SkosCond I ∧ I.broader 0 1 ∧ I.related 0 2 :=
  ⟨m25, m25_cond, by simp [m25], by simp [m25]⟩

/-- Model for Example 34 / 32 non-entailments: A=0, B=1, C=2, broader 0 1, broader 1 2. -/
def m34 : SkosI (Fin 3) where
  concept _ := True
  scheme _ := False
  collection _ := False
  semantic _ _ := True
  broader x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  narrower x y := (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1)
  related _ _ := False
  bT x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2)
  nT x y := (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 0)
  mapping _ _ := False
  close _ _ := False
  exact _ _ := False
  broadM _ _ := False
  narrowM _ _ := False
  relatedM _ _ := False

theorem m34_cond : SkosCond m34 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [m34] <;> decide

/-- Example 34 (non-entailment): broader is not transitive. -/
theorem ex34_non_entailment :
    ∃ (I : SkosI (Fin 3)), SkosCond I ∧ I.broader 0 1 ∧ I.broader 1 2 ∧ ¬ I.broader 0 2 :=
  ⟨m34, m34_cond, by simp [m34], by simp [m34], by simp [m34]⟩

/-- Model for Example 32: related 0 1, related 1 2 but not related 0 2. -/
def m32 : SkosI (Fin 3) where
  concept _ := True
  scheme _ := False
  collection _ := False
  semantic _ _ := True
  broader _ _ := False
  narrower _ _ := False
  related x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  bT _ _ := False
  nT _ _ := False
  mapping _ _ := False
  close _ _ := False
  exact _ _ := False
  broadM _ _ := False
  narrowM _ _ := False
  relatedM _ _ := False

theorem m32_cond : SkosCond m32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [m32] <;> decide

/-- Example 32 (non-entailment): related is not transitive. -/
theorem ex32_non_entailment :
    ∃ (I : SkosI (Fin 3)), SkosCond I ∧ I.related 0 1 ∧ I.related 1 2 ∧ ¬ I.related 0 2 :=
  ⟨m32, m32_cond, by simp [m32], by simp [m32], by simp [m32]⟩

/-! ### Section 10 (mapping properties) -/

/-- Because exactMatch is symmetric (S44) and transitive (S45), every exactMatch link makes
    both end points exactMatch-reflexive.  (Stated by the document in 10.6.6, Example 69; the combination with S46 below is a one-step corollary.) -/
theorem exact_forces_reflexive {α : Type} (I : SkosI α) (h : SkosCond I) (x y : α)
    (h1 : I.exact x y) : I.exact x x ∧ I.exact y y :=
  ⟨h.s45 x y x h1 (h.s44c x y h1), h.s45 y x y (h.s44c x y h1) h1⟩

/-- Consequence of S44+S45+S46: `<A> exactMatch <B> . <B> relatedMatch <B>` is not consistent,
    although the document's Example 66 presents reflexive relatedMatch as consistent. -/
theorem exact_with_reflexive_relatedMatch_inconsistent {α : Type} (I : SkosI α)
    (h : SkosCond I) (x y : α) (h1 : I.exact x y) (h2 : I.relatedM y y) : False :=
  h.s46b y y (exact_forces_reflexive I h x y h1).2 h2

/-- Note after S46: exactMatch is also disjoint with narrowMatch (valid). -/
theorem exact_disjoint_narrowMatch {α : Type} (I : SkosI α) (h : SkosCond I) (x y : α)
    (h1 : I.exact x y) (h2 : I.narrowM x y) : False :=
  h.s46a y x (h.s44c x y h1) ((h.s43 x y).1 h2)

/-- Model of Example 66: `<A> exactMatch <A> . <B> broadMatch <B> . <C> relatedMatch <C>`. -/
def m66 : SkosI (Fin 3) where
  concept _ := True
  scheme _ := False
  collection _ := False
  semantic _ _ := True
  broader x y := x = 1 ∧ y = 1
  narrower x y := x = 1 ∧ y = 1
  related x y := x = 2 ∧ y = 2
  bT x y := x = 1 ∧ y = 1
  nT x y := x = 1 ∧ y = 1
  mapping x y := (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2)
  close x y := x = 0 ∧ y = 0
  exact x y := x = 0 ∧ y = 0
  broadM x y := x = 1 ∧ y = 1
  narrowM x y := x = 1 ∧ y = 1
  relatedM x y := x = 2 ∧ y = 2

theorem m66_cond : SkosCond m66 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [m66] <;> decide

/-- Example 66 is consistent (checked positive). -/
theorem ex66_consistent :
    ∃ (I : SkosI (Fin 3)), SkosCond I ∧ I.exact 0 0 ∧ I.broadM 1 1 ∧ I.relatedM 2 2 :=
  ⟨m66, m66_cond, by simp [m66], by simp [m66], by simp [m66]⟩

/-! ### OWL 2 DL simple-role restriction applied to S27 and S46

OWL 2 Structural Specification, Section 11.2: a property is simple iff it has no
(reflexive-transitive) sub-property that is transitive or the target of a chain.  SKOS has no
chains.  `DisjointObjectProperties` may only mention simple properties.  We take the
sub-property edges and the transitive properties from S22, S24, S39-S42, S45 (inverses are
covered because every inverse pair is edge-symmetric in the list below). -/

inductive Role where
  | semantic | related | bT | nT | broader | narrower
  | mapping | close | exact | broadM | narrowM | relatedM
  deriving DecidableEq, Repr

/-- Direct sub-property edges (child, parent) from S21, S22, S39-S42. -/
def edges : List (Role × Role) :=
  [ (.bT, .semantic), (.nT, .semantic), (.related, .semantic),
    (.broader, .bT), (.narrower, .nT),
    (.mapping, .semantic), (.close, .mapping), (.broadM, .mapping), (.narrowM, .mapping),
    (.relatedM, .mapping),
    (.broadM, .broader), (.narrowM, .narrower), (.relatedM, .related), (.exact, .close) ]

/-- Transitive properties: S24 (bT, nT), S45 (exact). -/
def isTrans : Role → Bool
  | .bT | .nT | .exact => true
  | _ => false

/-- Reflexive-transitive closure of `edges`, bounded by the number of roles (12). -/
def subStar (fuel : Nat) (s r : Role) : Bool :=
  match fuel with
  | 0 => s == r
  | n+1 => s == r || edges.any (fun e => e.1 == s && subStar n e.2 r)

def allRoles : List Role :=
  [.semantic, .related, .bT, .nT, .broader, .narrower, .mapping, .close, .exact,
   .broadM, .narrowM, .relatedM]

/-- Non-simple: some sub-property (possibly itself) is transitive. -/
def nonSimple (r : Role) : Bool := allRoles.any fun s => isTrans s && subStar 12 s r

/-- S27 mentions `broaderTransitive`, which is non-simple: S27 is not an OWL 2 DL axiom. -/
theorem s27_not_DL : nonSimple .bT = true := by decide

/-- S27 as stated also covers the symmetric/inverse form with `narrowerTransitive`. -/
theorem s27_inverse_not_DL : nonSimple .nT = true := by decide

/-- S46 mentions `exactMatch`, which is transitive (S45): S46 is not an OWL 2 DL axiom. -/
theorem s46_not_DL : nonSimple .exact = true := by decide

/-- The other partners of those disjointness axioms are simple. -/
theorem partners_simple :
    nonSimple .related = false ∧ nonSimple .broadM = false ∧ nonSimple .relatedM = false := by
  decide

/-- The nearest DL-expressible weakening of S27 is disjointness of `related` and `broader`
    (both simple). -/
theorem s27_weakening_simple : nonSimple .broader = false ∧ nonSimple .related = false := by
  decide

/-- The weakening is strictly weaker: it does not detect Example 27.  The conditions of
    `SkosCond`, with S27 replaced by "related disjoint broader", admit a model of Example 27. -/
structure SkosCondDL {α : Type} (I : SkosI α) : Prop where
  s9   : ∀ x, ¬ (I.scheme x ∧ I.concept x)
  s23  : ∀ x y, I.related x y → I.related y x
  s24a : ∀ x y z, I.bT x y → I.bT y z → I.bT x z
  s22a : ∀ x y, I.broader x y → I.bT x y
  s27w : ∀ x y, I.related x y → ¬ I.broader x y

def mDL : SkosI (Fin 3) where
  concept _ := True
  scheme _ := False
  collection _ := False
  semantic _ _ := True
  broader x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  narrower x y := (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1)
  related x y := (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
  bT x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2)
  nT x y := (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 0)
  mapping _ _ := False
  close _ _ := False
  exact _ _ := False
  broadM _ _ := False
  narrowM _ _ := False
  relatedM _ _ := False

theorem weakening_misses_ex27 :
    ∃ (I : SkosI (Fin 3)), SkosCondDL I ∧ I.broader 0 1 ∧ I.related 0 2 ∧ I.broader 1 2 := by
  refine ⟨mDL, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [mDL], by simp [mDL], by simp [mDL]⟩ <;>
    first | exact fun _ => trivial | (simp only [mDL]; decide)

/-! ### Section 5 (lexical labels): S13, S14 and the S14 erratum -/

/-- A plain literal: lexical form index and optional language tag. -/
abbrev PLit := Nat × Option Nat

structure LabelI (α : Type) where
  pref : α → PLit → Prop
  alt  : α → PLit → Prop
  hid  : α → PLit → Prop

/-- S13 (pairwise disjoint) and S14 as printed in the REC: "no more than one value of
    skos:prefLabel per language tag" -- quantified over tagged literals only. -/
structure LabelCond {α : Type} (L : LabelI α) : Prop where
  s13a : ∀ x l, ¬ (L.pref x l ∧ L.alt x l)
  s13b : ∀ x l, ¬ (L.alt x l ∧ L.hid x l)
  s13c : ∀ x l, ¬ (L.pref x l ∧ L.hid x l)
  s14  : ∀ x l1 l2 t, L.pref x (l1, some t) → L.pref x (l2, some t) → l1 = l2

/-- S14 as corrected by the 2011 erratum: also at most one untagged value. -/
structure LabelCondErr {α : Type} (L : LabelI α) : Prop extends LabelCond L where
  s14u : ∀ x l1 l2, L.pref x (l1, none) → L.pref x (l2, none) → l1 = l2

theorem ex12_inconsistent {α : Type} (L : LabelI α) (h : LabelCond L) (x : α) (l1 l2 t : Nat)
    (hne : l1 ≠ l2) (h1 : L.pref x (l1, some t)) (h2 : L.pref x (l2, some t)) : False :=
  hne (h.s14 x l1 l2 t h1 h2)

theorem ex13_inconsistent {α : Type} (L : LabelI α) (h : LabelCond L) (x : α) (l : PLit)
    (h1 : L.pref x l) (h2 : L.alt x l) : False := h.s13a x l ⟨h1, h2⟩

/-- The printed S14 admits two different untagged preferred labels (so the REC text alone
    does not make `<R> prefLabel "a", "b"` inconsistent); the erratum rules it out. -/
def lab2 : LabelI Unit where
  pref _ l := l = (0, none) ∨ l = (1, none)
  alt _ _ := False
  hid _ _ := False

theorem printed_S14_allows_two_untagged :
    LabelCond lab2 ∧ lab2.pref () (0, none) ∧ lab2.pref () (1, none) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [lab2]

theorem erratum_S14_rejects_two_untagged : ¬ LabelCondErr lab2 := by
  intro h
  have := h.s14u () 0 1 (by simp [lab2]) (by simp [lab2])
  exact absurd this (by decide)

/-! ### SKOS-XL numbering (S48, S58): the RDF file omits S58 -/

/-- ILLUSTRATION (hand-typed lists; evidence is the downloaded skos-xl.rdf). Numbers of the conditions the SKOS-XL RDF file says are NOT formally expressed (file header). -/
def xlFileDeclaredInexpressible : List Nat := [51, 55, 56, 57]

/-- Conditions of the XL part that are actually not expressed as triples in the file:
    S58 (pairwise disjoint skosxl label properties) is absent (checked by inspection of the
    file: no owl:propertyDisjointWith / rdfs:comment for it; the file's `S58` comment is on
    `labelRelation` rdf:type owl:ObjectProperty, which is S59 in the REC). -/
def xlActuallyInexpressible : List Nat := [51, 55, 56, 57, 58]

theorem xl_file_header_incomplete : xlFileDeclaredInexpressible ≠ xlActuallyInexpressible := by
  decide

/-! ===================================================================== -/
/-! ## 2. PROV-CONSTRAINTS: normal forms are not unique up to isomorphism  -/
/-! ===================================================================== -/

/-- Terms: constants (identifiers in the instance) and existential variables. -/
inductive Tm where
  | c (n : Nat)
  | v (n : Nat)
  deriving DecidableEq, Repr

/-- The fragment of PROV statements mentioned by Inferences 5, 6, 9.  Modelling
    simplification: identifiers, times and attribute lists of statements are omitted (in the
    inference conclusions they are existential variables or `[]`; in the witness they are
    placeholders / empty), and only the statement kinds occurring in these three inferences
    are present.  The remaining inferences (e.g. 15, influence) only add statements about other
    predicates and never enable or disable Inferences 5, 6, 9, so they do not change the
    argument. -/
inductive St where
  | informed (a2 a1 : Tm)        -- wasInformedBy(_; a2, a1)
  | gen (e a : Tm)               -- wasGeneratedBy(_; e, a, _)
  | use (a e : Tm)               -- used(_; a, e, _)
  | started (a e a1 : Tm)        -- wasStartedBy(_; a, e, a1, _)
  deriving DecidableEq, Repr

abbrev Inst := List St

def mentionsV (n : Nat) : St → Bool
  | .informed a b => a == .v n || b == .v n
  | .gen e a => e == .v n || a == .v n
  | .use a e => a == .v n || e == .v n
  | .started a e b => a == .v n || e == .v n || b == .v n

/-- Conclusion of Inference 5 already holds: some `e` with `wasGeneratedBy(e,a1)` and
    `used(a2,e)`. -/
def holds5 (I : Inst) (a2 a1 : Tm) : Bool :=
  I.any fun s => match s with
    | .gen e a => a == a1 && I.any (fun s' => s' == .use a2 e)
    | _ => false

/-- Conclusion of Inference 6 already holds: `wasInformedBy(a2, a1)`. -/
def holds6 (I : Inst) (a2 a1 : Tm) : Bool := I.any (· == .informed a2 a1)

/-- Conclusion of Inference 9 already holds: `wasGeneratedBy(e, a1)`. -/
def holds9 (I : Inst) (e a1 : Tm) : Bool := I.any (· == .gen e a1)

/-- One application of an inference, exactly as the text of Section 7.1 prescribes: add the
    conclusion (with fresh existential variables) if the hypotheses are satisfied and "the entire
    conclusion does not already hold". -/
inductive Step : Inst → Inst → Prop where
  | r5 (I : Inst) (a2 a1 : Tm) (n : Nat) :
      St.informed a2 a1 ∈ I → holds5 I a2 a1 = false → I.all (fun s => !mentionsV n s) = true →
      Step I (I ++ [.gen (.v n) a1, .use a2 (.v n)])
  | r6 (I : Inst) (e a1 a2 : Tm) :
      St.gen e a1 ∈ I → St.use a2 e ∈ I → holds6 I a2 a1 = false →
      Step I (I ++ [.informed a2 a1])
  | r9 (I : Inst) (a e a1 : Tm) :
      St.started a e a1 ∈ I → holds9 I e a1 = false →
      Step I (I ++ [.gen e a1])

inductive Reach : Inst → Inst → Prop where
  | refl (I : Inst) : Reach I I
  | step {I J K : Inst} : Step I J → Reach J K → Reach I K

/-- Executable closure test: no inference is applicable. -/
def closedB (I : Inst) : Bool :=
  I.all (fun s => match s with
    | .informed a2 a1 => holds5 I a2 a1
    | .started _ e a1 => holds9 I e a1
    | .gen e a1 => I.all (fun u => match u with
        | .use a2 e' => !(e' == e) || holds6 I a2 a1
        | _ => true)
    | _ => true)

theorem closedB_sound (I : Inst) (h : closedB I = true) : ¬ ∃ J, Step I J := by
  rintro ⟨J, hs⟩
  unfold closedB at h
  rw [List.all_eq_true] at h
  cases hs with
  | r5 a2 a1 n hm hh _ =>
    have := h _ hm
    simp only at this
    rw [this] at hh
    exact absurd hh (by simp)
  | r6 e a1 a2 hg hu hh =>
    have h1 := h _ hg
    simp only [List.all_eq_true] at h1
    have h2 := h1 _ hu
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_self_eq_true, Bool.true_eq_false,
      false_or] at h2
    rw [h2] at hh
    exact absurd hh (by simp)
  | r9 a e a1 hm hh =>
    have := h _ hm
    simp only at this
    rw [this] at hh
    exact absurd hh (by simp)

/-- The witness input: A1 informs A2 (`wasInformedBy(a2,a1)`), A2 used `e0`, and `e0`
    triggered the start of A3 by A1 (`wasStartedBy(a3, e0, a1)`).  Constants: e0=0, a1=1,
    a2=2, a3=3. -/
def I0 : Inst := [.informed (.c 2) (.c 1), .use (.c 2) (.c 0), .started (.c 3) (.c 0) (.c 1)]

/-- Normal form reached when Inference 5 is applied first: a fresh entity `v0` is invented. -/
def NFA : Inst := I0 ++ [.gen (.v 0) (.c 1), .use (.c 2) (.v 0)] ++ [.gen (.c 0) (.c 1)]

/-- Normal form reached when Inference 9 is applied first: Inference 5 is then blocked. -/
def NFB : Inst := I0 ++ [.gen (.c 0) (.c 1)]

theorem reach_NFA : Reach I0 NFA := by
  refine .step (J := I0 ++ [.gen (.v 0) (.c 1), .use (.c 2) (.v 0)]) ?_ ?_
  · exact Step.r5 I0 (.c 2) (.c 1) 0 (by simp [I0]) (by decide) (by decide)
  · refine .step (J := NFA) ?_ (.refl _)
    exact Step.r9 _ (.c 3) (.c 0) (.c 1) (by simp [I0]) (by decide)

theorem reach_NFB : Reach I0 NFB := by
  refine .step (J := NFB) ?_ (.refl _)
  exact Step.r9 _ (.c 3) (.c 0) (.c 1) (by simp [I0]) (by decide)

theorem NFA_normal : ¬ ∃ J, Step NFA J := closedB_sound _ (by decide)
theorem NFB_normal : ¬ ∃ J, Step NFB J := closedB_sound _ (by decide)

/-- Renaming of existential variables (constants are fixed): the substitution of the
    document's notion of isomorphism ("invertible substitution mapping existential variables
    to existential variables"). -/
def renTm (σ : Nat → Nat) : Tm → Tm
  | .c n => .c n
  | .v n => .v (σ n)

def renSt (σ : Nat → Nat) : St → St
  | .informed a b => .informed (renTm σ a) (renTm σ b)
  | .gen e a => .gen (renTm σ e) (renTm σ a)
  | .use a e => .use (renTm σ a) (renTm σ e)
  | .started a e b => .started (renTm σ a) (renTm σ e) (renTm σ b)

/-- `R` and `S` are isomorphic via the variable renaming `σ`. -/
def IsoVia (σ : Nat → Nat) (R S : Inst) : Prop :=
  (∀ s ∈ R, renSt σ s ∈ S) ∧ (∀ t ∈ S, ∃ s ∈ R, renSt σ s = t)

/-- HEADLINE (PROV-CONSTRAINTS Section 7.1 / Appendix A): the two normal forms of `I0` are not
    isomorphic under any renaming of existential variables -- not even one-sidedly. -/
theorem prov_normal_forms_not_isomorphic : ¬ ∃ σ, IsoVia σ NFA NFB := by
  rintro ⟨σ, h1, _⟩
  have h := h1 (.gen (.v 0) (.c 1)) (by simp [NFA, I0])
  simp [renSt, renTm, NFB, I0] at h

/-- HEADLINE: one input, two reachable normal forms (so "the normal form" is not well defined
    and the equivalence relation "isomorphic normal forms" depends on the order of rule
    application). -/
theorem prov_two_normal_forms :
    Reach I0 NFA ∧ Reach I0 NFB ∧ (¬ ∃ J, Step NFA J) ∧ (¬ ∃ J, Step NFB J) ∧
      ¬ ∃ σ, IsoVia σ NFA NFB :=
  ⟨reach_NFA, reach_NFB, NFA_normal, NFB_normal, prov_normal_forms_not_isomorphic⟩

/-- Repair evidence: the two normal forms are homomorphically equivalent (the usual
    guarantee of the chase), via `v 0 ↦ c 0`. -/
def τ : Tm → Tm
  | .v 0 => .c 0
  | t => t

def hSt : St → St
  | .informed a b => .informed (τ a) (τ b)
  | .gen e a => .gen (τ e) (τ a)
  | .use a e => .use (τ a) (τ e)
  | .started a e b => .started (τ a) (τ e) (τ b)

theorem prov_hom_equivalent :
    (∀ s ∈ NFA, hSt s ∈ NFB) ∧ (∀ s ∈ NFB, s ∈ NFA) := by
  constructor <;> decide

/-- NFB is smaller: it has one fewer generation event for the chain's activity.  (Counting
    fact used in the report.) -/
theorem prov_sizes : NFA.length = 6 ∧ NFB.length = 4 := by decide


/-- SECOND READING of Section 7.1 step 2 ("Apply all inferences to I1 by adding the conclusion of
    each inference whose hypotheses are satisfied and whose entire conclusion does not already
    hold ... yielding I2"): a parallel round, everything tested against the input of the round.
    Simplification: the fresh variable index is `I.length` (unused in our instances). -/
def parRound (I : Inst) : Inst :=
  I ++ I.flatMap (fun s => match s with
    | .informed a2 a1 => if holds5 I a2 a1 then [] else [.gen (.v I.length) a1, .use a2 (.v I.length)]
    | .started _ e a1 => if holds9 I e a1 then [] else [.gen e a1]
    | .gen e a1 => I.flatMap (fun u => match u with
        | .use a2 e' => if e' == e && !holds6 I a2 a1 then [.informed a2 a1] else []
        | _ => [])
    | _ => [])

def parNF : Nat → Inst → Inst
  | 0, I => I
  | n+1, I => if parRound I == I then I else parNF n (parRound I)

/-- `I0` after one application of Inference 9 (the document: this preserves equivalence). -/
def J1 : Inst := I0 ++ [.gen (.c 0) (.c 1)]

theorem J1_step : Step I0 J1 := Step.r9 I0 (.c 3) (.c 0) (.c 1) (by simp [I0]) (by decide)

/-- HEADLINE: under the parallel-round reading the algorithm is deterministic, but then an
    instance and the instance obtained from it by one inference application (which Section 7.1
    says "preserves equivalence") have normal forms of 6 and 4 statements, the first with an
    existential variable in a generation statement and the second with none: not isomorphic. -/
theorem prov_parallel_reading_diverges :
    Step I0 J1 ∧ closedB (parNF 5 I0) = true ∧ closedB (parNF 5 J1) = true ∧
    (parNF 5 I0).length = 6 ∧ (parNF 5 J1).length = 4 ∧
    ¬ ∃ σ, IsoVia σ (parNF 5 I0) (parNF 5 J1) := by
  refine ⟨J1_step, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨σ, h1, _⟩
  have h := h1 (.gen (.v 3) (.c 1)) (by decide)
  have hall : ∀ s ∈ parNF 5 J1, (match s with | .gen (.v _) _ => false | _ => true) = true := by
    decide
  have := hall _ h
  simp [renSt, renTm] at this

/-! ===================================================================== -/
/-! ## 3. PROV-O: illegal punning in the published OWL file                -/
/-! ===================================================================== -/

inductive PropKind where
  | annotation | object | data
  deriving DecidableEq, Repr

/-- OWL 2 DL (Structural Spec Sec. 5.8.1): a property IRI may not be declared with two
    different property kinds. -/
def noPropPunning (decls : List (String × PropKind)) : Prop :=
  ∀ d1 ∈ decls, ∀ d2 ∈ decls, d1.1 = d2.1 → d1.2 = d2.2

/-- ILLUSTRATION (hand-typed; evidence is prov-o.owl lines 47/1077, 95/769 and the OWL API checker). Property declarations in prov-o.owl for the two IRIs below: each is declared both as
    owl:AnnotationProperty (used in the ontology header triples `prov:specializationOf`,
    `prov:wasRevisionOf`) and as owl:ObjectProperty (used in axioms). -/
def provODecls : List (String × PropKind) :=
  [ ("prov:wasRevisionOf", .annotation), ("prov:wasRevisionOf", .object),
    ("prov:specializationOf", .annotation), ("prov:specializationOf", .object) ]

theorem provO_not_OWL2DL : ¬ noPropPunning provODecls := by
  intro h
  have := h ("prov:wasRevisionOf", .annotation) (by simp [provODecls])
    ("prov:wasRevisionOf", .object) (by simp [provODecls]) rfl
  simp at this

/-! ===================================================================== -/
/-! ## 4. OWL-Time: the deprecated class time:January is unsatisfiable     -/
/-! ===================================================================== -/

/-- Abstract data domain: values `β` with the primitive datatypes' value spaces.  XSD 1.1
    Part 2 makes the value spaces of distinct primitive datatypes disjoint (hypothesis `hdis`;
    xsd:string and xsd:gMonth are distinct primitives). -/
structure TimeI (α β : Type) where
  dtd     : α → Prop             -- time:DateTimeDescription
  january : α → Prop             -- time:January
  month   : α → β → Prop         -- time:month
  isGMonth : β → Prop            -- value space of xsd:gMonth
  isString : β → Prop            -- value space of xsd:string
  lit     : β                    -- denotation of the plain literal "--01" (xsd:string in RDF 1.1)

/-- The axioms of time.ttl involved: `DateTimeDescription ⊑ ∀ month . xsd:gMonth`,
    `January ⊑ DateTimeDescription`, `January ⊑ month value "--01"`, and the literal
    `"--01"` (no datatype IRI, hence xsd:string). -/
structure TimeCond {α β : Type} (T : TimeI α β) : Prop where
  allGMonth : ∀ x v, T.dtd x → T.month x v → T.isGMonth v
  janSub    : ∀ x, T.january x → T.dtd x
  janVal    : ∀ x, T.january x → T.month x T.lit
  litString : T.isString T.lit
  hdis      : ∀ v, ¬ (T.isString v ∧ T.isGMonth v)

/-- HEADLINE (value-space reading; an OWL 2 DL reasoner does not see this, gMonth is outside the datatype map): `time:January` has no instances. -/
theorem time_January_unsatisfiable {α β : Type} (T : TimeI α β) (h : TimeCond T) (x : α) :
    ¬ T.january x := fun hj =>
  h.hdis T.lit ⟨h.litString, h.allGMonth x T.lit (h.janSub x hj) (h.janVal x hj)⟩


/-! ===================================================================== -/
/-! ## 5. Repairs                                                          -/
/-! ===================================================================== -/

/-! ### VOC-1 repair: equivalence of normal forms = homomorphic equivalence -/

/-- Substitution applied to a statement (variables may map to constants or variables). -/
def applySt (τ : Tm → Tm) : St → St
  | .informed a b => .informed (τ a) (τ b)
  | .gen e a => .gen (τ e) (τ a)
  | .use a e => .use (τ a) (τ e)
  | .started a e b => .started (τ a) (τ e) (τ b)

/-- Homomorphism: a substitution fixing constants that maps R into S. -/
def Hom (R S : Inst) : Prop :=
  ∃ τ : Tm → Tm, (∀ n, τ (.c n) = .c n) ∧ ∀ s ∈ R, applySt τ s ∈ S

/-- Repaired equivalence of normal forms: homomorphic equivalence. -/
def HomEq (R S : Inst) : Prop := Hom R S ∧ Hom S R

theorem repair_homEq_refl (R : Inst) : HomEq R R :=
  have h : Hom R R := ⟨id, fun _ => rfl, fun s hs => by cases s <;> simpa [applySt] using hs⟩
  ⟨h, h⟩

theorem repair_homEq_symm {R S : Inst} (h : HomEq R S) : HomEq S R := ⟨h.2, h.1⟩

theorem hom_trans {R S T : Inst} (h1 : Hom R S) (h2 : Hom S T) : Hom R T := by
  obtain ⟨τ1, c1, m1⟩ := h1
  obtain ⟨τ2, c2, m2⟩ := h2
  refine ⟨fun t => τ2 (τ1 t), fun n => by show τ2 (τ1 _) = _; rw [c1, c2], fun s hs => ?_⟩
  have := m2 _ (m1 s hs)
  cases s <;> simpa [applySt] using this

theorem repair_homEq_trans {R S T : Inst} (h1 : HomEq R S) (h2 : HomEq S T) : HomEq R T :=
  ⟨hom_trans h1.1 h2.1, hom_trans h2.2 h1.2⟩

/-- The repaired equivalence is coarser than the old one: isomorphic normal forms stay
    equivalent (positive examples are preserved). -/
theorem repair_iso_implies_homEq {σ : Nat → Nat} {R S : Inst} (h : IsoVia σ R S)
    (h' : ∃ σ', IsoVia σ' S R) : HomEq R S := by
  obtain ⟨σ', h2⟩ := h'
  exact ⟨⟨renTm σ, fun _ => rfl, fun s hs => by simpa [applySt, renSt] using (by
      cases s <;> simpa [renSt, applySt] using h.1 _ hs)⟩,
    ⟨renTm σ', fun _ => rfl, fun s hs => by
      cases s <;> simpa [renSt, applySt] using h2.1 _ hs⟩⟩

/-- On the witness, sequential reading: the two normal forms are equivalent. -/
theorem repair_witness_seq : HomEq NFA NFB := by
  refine ⟨⟨fun t => match t with | .v 0 => .c 0 | t => t, fun _ => rfl, ?_⟩,
          ⟨id, fun _ => rfl, ?_⟩⟩
  · decide
  · intro s hs
    cases s <;> simp [applySt, NFA, NFB, I0] at hs ⊢ <;> simp_all

/-- On the witness, parallel reading: `I0` and its one-step extension `J1` get equivalent
    normal forms, so "applying an inference preserves equivalence" holds. -/
theorem repair_witness_par : HomEq (parNF 5 I0) (parNF 5 J1) := by
  refine ⟨⟨fun t => match t with | .v 3 => .c 0 | t => t, fun _ => rfl, ?_⟩,
          ⟨id, fun _ => rfl, ?_⟩⟩
  · decide
  · intro s hs
    have : ∀ s ∈ parNF 5 J1, applySt id s ∈ parNF 5 I0 := by decide
    exact this s hs

/-! ### VOC-2 repair: no punning in the repaired declaration set -/

/-- Repaired declarations: the ontology-header uses are replaced by other annotation properties
    (e.g. `owl:priorVersion`, `dct:isVersionOf`), so only the object-property declarations remain. -/
def provODeclsFixed : List (String × PropKind) :=
  [ ("prov:wasRevisionOf", .object), ("prov:specializationOf", .object) ]

theorem repair_provO_no_punning : noPropPunning provODeclsFixed := by
  unfold noPropPunning provODeclsFixed
  decide

/-! ### VOC-3 repair: a sound closure check for S27 -/

/-- Transitive closure. -/
inductive TC {α : Type} (r : α → α → Prop) : α → α → Prop where
  | base {a b} : r a b → TC r a b
  | trans {a b c} : TC r a b → TC r b c → TC r a c

/-- Graph data of Section 8: asserted broader, narrower, related. -/
structure SGraph (α : Type) where
  broader : α → α → Prop
  narrower : α → α → Prop
  related : α → α → Prop

/-- One hierarchical step upward. -/
def hStep {α : Type} (G : SGraph α) (a b : α) : Prop := G.broader a b ∨ G.narrower b a

/-- The check of the repaired text: a related link inside the transitive closure of the
    hierarchical links (in either direction). -/
def Clash {α : Type} (G : SGraph α) : Prop :=
  ∃ a b, TC (hStep G) a b ∧ (G.related a b ∨ G.related b a)

/-- The repaired check is sound: every graph it flags has no SKOS model (S27 violated). -/
theorem repair_clash_sound {α : Type} (G : SGraph α) (I : SkosI α) (h : SkosCond I)
    (hb : ∀ x y, G.broader x y → I.broader x y) (hn : ∀ x y, G.narrower x y → I.narrower x y)
    (hr : ∀ x y, G.related x y → I.related x y) : ¬ Clash G := by
  rintro ⟨a, b, htc, hrel⟩
  have key : ∀ x y, TC (hStep G) x y → I.bT x y := by
    intro x y t
    induction t with
    | base hs =>
      rcases hs with hs | hs
      · exact h.s22a _ _ (hb _ _ hs)
      · exact h.s22a _ _ ((h.s25 _ _).1 (hn _ _ hs))
    | trans _ _ ih1 ih2 => exact h.s24a _ _ _ ih1 ih2
  have hbt := key a b htc
  rcases hrel with hrel | hrel
  · exact h.s27 a b (hr _ _ hrel) hbt
  · exact h.s27 a b (h.s23 _ _ (hr _ _ hrel)) hbt

def g27 : SGraph (Fin 3) where
  broader x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  narrower _ _ := False
  related x y := x = 0 ∧ y = 2

def g25 : SGraph (Fin 3) where
  broader x y := x = 0 ∧ y = 1
  narrower _ _ := False
  related x y := x = 0 ∧ y = 2

/-- The repaired check flags Example 27 (which the DL weakening missed). -/
theorem repair_flags_ex27 : Clash g27 :=
  ⟨0, 2, .trans (b := 1) (.base (Or.inl (by simp [g27]))) (.base (Or.inl (by simp [g27]))),
    Or.inl (by simp [g27])⟩

/-- ... and does not flag Example 25 (consistent). -/
theorem repair_ex25_not_flagged : ¬ Clash g25 := by
  rintro ⟨a, b, htc, hrel⟩
  have key : ∀ x y, TC (hStep g25) x y → (x = 0 ∧ y = 1) := by
    intro x y t
    induction t with
    | base hs => simpa [hStep, g25] using hs
    | trans _ _ ih1 ih2 => omega
  have := key a b htc
  rcases hrel with hrel | hrel <;> simp [g25] at hrel <;> omega

/-! ### VOC-4 repair: header lists after correction -/

def xlRepairedHeader : List Nat := [51, 55, 56, 57, 58]

/-- ILLUSTRATION: after the repair the header equals the actual list. -/
theorem repair_xl_header : xlRepairedHeader = xlActuallyInexpressible := by decide

/-! ### VOC-5 repair: typed literal makes January satisfiable -/

structure TimeCondFixed {α β : Type} (T : TimeI α β) : Prop where
  allGMonth : ∀ x v, T.dtd x → T.month x v → T.isGMonth v
  janSub    : ∀ x, T.january x → T.dtd x
  janVal    : ∀ x, T.january x → T.month x T.lit
  litGMonth : T.isGMonth T.lit
  hdis      : ∀ v, ¬ (T.isString v ∧ T.isGMonth v)

theorem repair_time_January_satisfiable :
    ∃ T : TimeI Unit Unit, TimeCondFixed T ∧ T.january () :=
  ⟨{ dtd := fun _ => True, january := fun _ => True, month := fun _ _ => True,
     isGMonth := fun _ => True, isString := fun _ => False, lit := () },
   ⟨fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial,
    fun _ h => h.1⟩, trivial⟩

/-! ## Headline theorems

* `LeanSemanticWeb.Logic.Vocabularies.prov_normal_forms_not_isomorphic`
* `LeanSemanticWeb.Logic.Vocabularies.prov_two_normal_forms`
* `LeanSemanticWeb.Logic.Vocabularies.prov_hom_equivalent`
* `LeanSemanticWeb.Logic.Vocabularies.s27_not_DL`
* `LeanSemanticWeb.Logic.Vocabularies.s46_not_DL`
* `LeanSemanticWeb.Logic.Vocabularies.weakening_misses_ex27`
* `LeanSemanticWeb.Logic.Vocabularies.exact_with_reflexive_relatedMatch_inconsistent`
* `LeanSemanticWeb.Logic.Vocabularies.ex27_inconsistent`
* `LeanSemanticWeb.Logic.Vocabularies.ex66_consistent`
* `LeanSemanticWeb.Logic.Vocabularies.printed_S14_allows_two_untagged`
* `LeanSemanticWeb.Logic.Vocabularies.prov_parallel_reading_diverges`
* `LeanSemanticWeb.Logic.Vocabularies.time_January_unsatisfiable`
* repairs: `repair_homEq_trans`, `repair_witness_seq`, `repair_witness_par`, `repair_clash_sound`, `repair_flags_ex27`, `repair_ex25_not_flagged`, `repair_time_January_satisfiable`, `repair_provO_no_punning` (illustration), `repair_xl_header` (illustration)
-/

end LeanSemanticWeb.Logic.Vocabularies
