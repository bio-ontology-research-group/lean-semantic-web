import Owl2Verify.SemWeb.Full.OwlStructuralFull.Global

/-!
# OWL 2 Structural Specification: the prose meaning statements and the "syntactic shortcuts"

Part 4 of `Owl2Verify.SemWeb.Full.OwlStructuralFull`. The Structural Specification is not the
normative semantics of OWL 2 (that is the OWL 2 Direct Semantics, a separate document), but each
construct of Sections 6–9 is introduced with a sentence of the form "... contains all those
individuals that ..." or "... states that ...", and many constructs are declared to be "syntactic
shortcuts" for others. This file transcribes those sentences into a set-based interpretation, so
that every shortcut claim of the document can be checked (`*_shortcut` theorems), and states the
document's worked entailment examples as theorems.

Datatype extensions, the data value of a literal and the meaning of facets come from Section 4
and are parameters of the interpretation.
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

/-- An interpretation for the prose meaning statements: individuals in `Δ`, data values in
`V`. The fields `dt`, `lit`, `facet` are the Section 4 parameters (datatype extension, data
value of a literal, and "x satisfies the facet F with constraining value v for DT"). `named`
marks the individuals that are "explicitly named" (§9.5). -/
structure Interp (Δ V : Type) where
  cls : IRI → Δ → Prop
  op : IRI → Δ → Δ → Prop
  dp : IRI → Δ → V → Prop
  ind : IRI → Δ
  anon : String → Δ
  dt : IRI → V → Prop
  lit : Literal → V
  facet : IRI → IRI → V → V → Prop
  named : Δ → Prop

/-- The built-in entities: §5.1 "owl:Thing represents the set of all individuals", "owl:Nothing
represents the empty set"; §5.3 "owl:topObjectProperty connects all possible pairs of
individuals", "owl:bottomObjectProperty does not connect any pair"; §5.4 the same for data
properties; §5.2 rdfs:Literal (taken as the set of all data values); §9.5 named individuals are
named. -/
structure Interp.Builtins {Δ V : Type} (I : Interp Δ V) : Prop where
  thing : ∀ x, I.cls owlThing x
  nothing : ∀ x, ¬ I.cls owlNothing x
  top : ∀ x y, I.op owlTopObjectProperty x y
  bottom : ∀ x y, ¬ I.op owlBottomObjectProperty x y
  topData : ∀ x v, I.dp owlTopDataProperty x v
  bottomData : ∀ x v, ¬ I.dp owlBottomDataProperty x v
  literal : ∀ v, I.dt rdfsLiteral v
  namedInd : ∀ i, I.named (I.ind i)

variable {Δ V : Type}

/-- Value of an individual. -/
def Interp.indiv (I : Interp Δ V) : Individual → Δ
  | .NamedIndividual i => I.ind i
  | .AnonymousIndividual n => I.anon n

/-- §6.1 / §6.1.1 "An inverse object property expression ObjectInverseOf( P ) connects an
individual I1 with I2 if and only if the object property P connects I2 with I1." -/
def Interp.ope (I : Interp Δ V) : ObjectPropertyExpression → Δ → Δ → Prop
  | .ObjectProperty p, x, y => I.op p x y
  | .ObjectInverseOf p, x, y => I.op p y x

theorem Interp.ope_INV (I : Interp Δ V) (e : ObjectPropertyExpression) (x y : Δ) :
    I.ope (INV e) x y ↔ I.ope e y x := by
  cases e <;> exact Iff.rfl

/-- "at least n different" elements satisfying `P`. -/
def AtLeast {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ l : List α, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, P y

/-- "at most n different" elements satisfying `P`. -/
def AtMost {α : Type} (n : Nat) (P : α → Prop) : Prop := ¬ AtLeast (n + 1) P

/-- "exactly n different" elements satisfying `P` (§8.3 "at least, at most, and exactly"). -/
def Exactly {α : Type} (n : Nat) (P : α → Prop) : Prop := AtLeast n P ∧ AtMost n P

theorem atLeast_one_iff {α : Type} (P : α → Prop) : AtLeast 1 P ↔ ∃ y, P y := by
  constructor
  · rintro ⟨l, hl, _, hP⟩
    match l, hl with
    | [y], _ => exact ⟨y, hP y (by simp)⟩
  · rintro ⟨y, hy⟩
    exact ⟨[y], rfl, by simp, by simpa using hy⟩

theorem atMost_zero_iff {α : Type} (P : α → Prop) : AtMost 0 P ↔ ∀ y, ¬ P y := by
  unfold AtMost; rw [atLeast_one_iff]; simp

theorem atLeast_two_iff {α : Type} (P : α → Prop) :
    AtLeast 2 P ↔ ∃ y z, y ≠ z ∧ P y ∧ P z := by
  constructor
  · rintro ⟨l, hl, hnd, hP⟩
    match l, hl with
    | [y, z], _ =>
      refine ⟨y, z, ?_, hP y (by simp), hP z (by simp)⟩
      intro h; subst h; simp at hnd
  · rintro ⟨y, z, hne, hy, hz⟩
    refine ⟨[y, z], rfl, ?_, ?_⟩
    · simp [hne]
    · intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption

theorem atMost_one_iff {α : Type} (P : α → Prop) :
    AtMost 1 P ↔ ∀ y z, P y → P z → y = z := by
  unfold AtMost; rw [atLeast_two_iff]
  constructor
  · intro h y z hy hz
    exact Classical.byContradiction (fun hne => h ⟨y, z, hne, hy, hz⟩)
  · rintro h ⟨y, z, hne, hy, hz⟩; exact hne (h y z hy hz)

/-- Pointwise relation between a list of data properties and a tuple of values. -/
def zipRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: m => R a b ∧ zipRel R l m
  | _, _ => False

mutual
/-- §7 data ranges as sets of tuples: §5.2/§7 a datatype contains its one-tuples; §7.1 "contains
all tuples of literals that are contained in each data range DR[i]"; §7.2 "in the at least one
data range"; §7.3 "contains all tuples of literals that are not contained in the data range DR"
(of the arity of DR); §7.4 "contains exactly the explicitly specified literals"; §7.5 restricts
the value space of DT "according to the semantics of all ( F[i] , v[i] ) (multiple pairs are
interpreted conjunctively)". -/
def DataRange.sem (I : Interp Δ V) : DataRange → List V → Prop
  | .Datatype dt, t => ∃ v, t = [v] ∧ I.dt dt v
  | .DataIntersectionOf l, t => DataRange.semAll I l t
  | .DataUnionOf l, t => DataRange.semAny I l t
  | .DataComplementOf d, t => d.arity = some t.length ∧ ¬ DataRange.sem I d t
  | .DataOneOf lts, t => ∃ lt ∈ lts, t = [I.lit lt]
  | .DatatypeRestriction dt r, t => ∃ v, t = [v] ∧ I.dt dt v ∧
      ∀ p ∈ r, I.facet dt p.1 (I.lit p.2) v
termination_by structural x => x
/-- Tuple in every data range of the list. -/
def DataRange.semAll (I : Interp Δ V) : List DataRange → List V → Prop
  | [], _ => True
  | d :: l, t => DataRange.sem I d t ∧ DataRange.semAll I l t
termination_by structural x => x
/-- Tuple in some data range of the list. -/
def DataRange.semAny (I : Interp Δ V) : List DataRange → List V → Prop
  | [], _ => False
  | d :: l, t => DataRange.sem I d t ∨ DataRange.semAny I l t
termination_by structural x => x
end

/-- An optional data range of a data cardinality restriction: "If DR is not present, it is taken
to be rdfs:Literal" (§8.5.1–§8.5.3). -/
def DataRange.semOpt (I : Interp Δ V) : Option DataRange → V → Prop
  | none, v => (DataRange.Datatype rdfsLiteral).sem I [v]
  | some d, v => d.sem I [v]

mutual
/-- §8 class expressions: the "contains all those individuals that ..." sentences of §8.1–§8.5.
-/
def ClassExpression.sem (I : Interp Δ V) : ClassExpression → Δ → Prop
  | .Class c, x => I.cls c x
  | .ObjectIntersectionOf l, x => ClassExpression.semAll I l x
  | .ObjectUnionOf l, x => ClassExpression.semAny I l x
  | .ObjectComplementOf c, x => ¬ ClassExpression.sem I c x
  | .ObjectOneOf l, x => ∃ a ∈ l, x = I.indiv a
  | .ObjectSomeValuesFrom r c, x => ∃ y, I.ope r x y ∧ ClassExpression.sem I c y
  | .ObjectAllValuesFrom r c, x => ∀ y, I.ope r x y → ClassExpression.sem I c y
  | .ObjectHasValue r a, x => I.ope r x (I.indiv a)
  | .ObjectHasSelf r, x => I.ope r x x
  | .ObjectMinCardinality n r c, x => AtLeast n (fun y => I.ope r x y ∧ ClassExpression.semOpt I c y)
  | .ObjectMaxCardinality n r c, x => AtMost n (fun y => I.ope r x y ∧ ClassExpression.semOpt I c y)
  | .ObjectExactCardinality n r c, x =>
      Exactly n (fun y => I.ope r x y ∧ ClassExpression.semOpt I c y)
  | .DataSomeValuesFrom ps d, x => ∃ vs, zipRel (fun p v => I.dp p x v) ps vs ∧ d.sem I vs
  | .DataAllValuesFrom ps d, x => ∀ vs, zipRel (fun p v => I.dp p x v) ps vs → d.sem I vs
  | .DataHasValue p lt, x => I.dp p x (I.lit lt)
  | .DataMinCardinality n p d, x => AtLeast n (fun v => I.dp p x v ∧ DataRange.semOpt I d v)
  | .DataMaxCardinality n p d, x => AtMost n (fun v => I.dp p x v ∧ DataRange.semOpt I d v)
  | .DataExactCardinality n p d, x => Exactly n (fun v => I.dp p x v ∧ DataRange.semOpt I d v)
termination_by structural x => x
/-- In every class expression of the list. -/
def ClassExpression.semAll (I : Interp Δ V) : List ClassExpression → Δ → Prop
  | [], _ => True
  | c :: l, x => ClassExpression.sem I c x ∧ ClassExpression.semAll I l x
termination_by structural x => x
/-- In some class expression of the list. -/
def ClassExpression.semAny (I : Interp Δ V) : List ClassExpression → Δ → Prop
  | [], _ => False
  | c :: l, x => ClassExpression.sem I c x ∨ ClassExpression.semAny I l x
termination_by structural x => x
/-- "If CE is missing, it is taken to be owl:Thing" (§8.3.1–§8.3.3). -/
def ClassExpression.semOpt (I : Interp Δ V) : Option ClassExpression → Δ → Prop
  | none, x => I.cls owlThing x
  | some c, x => ClassExpression.sem I c x
termination_by structural x => x
end

theorem ClassExpression.semAll_iff (I : Interp Δ V) (l : List ClassExpression) (x : Δ) :
    ClassExpression.semAll I l x ↔ ∀ c ∈ l, c.sem I x := by
  induction l with
  | nil => simp [ClassExpression.semAll]
  | cons c l ih => simp [ClassExpression.semAll, ih]

theorem ClassExpression.semAny_iff (I : Interp Δ V) (l : List ClassExpression) (x : Δ) :
    ClassExpression.semAny I l x ↔ ∃ c ∈ l, c.sem I x := by
  induction l with
  | nil => simp [ClassExpression.semAny]
  | cons c l ih => simp [ClassExpression.semAny, ih]

/-- §9.2.1 "if an individual x is connected by a sequence of object property expressions OPE1,
..., OPEn with an individual y". -/
def Interp.chain (I : Interp Δ V) : List ObjectPropertyExpression → Δ → Δ → Prop
  | [], x, y => x = y
  | r :: l, x, y => ∃ z, I.ope r x z ∧ I.chain l z y

/-- §9–§10 the "states that" sentences of each axiom. Declarations (§5.8 "nonlogical") and
annotation axioms (§10.2 "treated as axioms only in order to simplify the structural
specification") impose nothing; axiom annotations are ignored (§9 "Axiom annotations have no
effect on the semantics of axioms"). Set-valued arguments are read by position as lists, as the
text does ("CE[i] and CE[j] for i ≠ j"). -/
def Axiom.sat (I : Interp Δ V) : Axiom → Prop
  | .Declaration .. => True
  | .SubClassOf _ a b => ∀ x, a.sem I x → b.sem I x
  | .EquivalentClasses _ l => ∀ c ∈ l, ∀ d ∈ l, ∀ x, c.sem I x ↔ d.sem I x
  | .DisjointClasses _ l => l.Pairwise (fun c d => ∀ x, ¬ (c.sem I x ∧ d.sem I x))
  | .DisjointUnion _ c l => (∀ x, I.cls c x ↔ ∃ d ∈ l, d.sem I x) ∧
      l.Pairwise (fun c d => ∀ x, ¬ (c.sem I x ∧ d.sem I x))
  | .SubObjectPropertyOf _ (.ope a) b => ∀ x y, I.ope a x y → I.ope b x y
  | .SubObjectPropertyOf _ (.ObjectPropertyChain l) b => ∀ x y, I.chain l x y → I.ope b x y
  | .EquivalentObjectProperties _ l => ∀ r ∈ l, ∀ s ∈ l, ∀ x y, I.ope r x y ↔ I.ope s x y
  | .DisjointObjectProperties _ l => l.Pairwise (fun r s => ∀ x y, ¬ (I.ope r x y ∧ I.ope s x y))
  | .InverseObjectProperties _ a b => ∀ x y, I.ope a x y ↔ I.ope b y x
  | .ObjectPropertyDomain _ r c => ∀ x y, I.ope r x y → c.sem I x
  | .ObjectPropertyRange _ r c => ∀ x y, I.ope r x y → c.sem I y
  | .FunctionalObjectProperty _ r => ∀ x y z, I.ope r x y → I.ope r x z → y = z
  | .InverseFunctionalObjectProperty _ r => ∀ x y z, I.ope r y x → I.ope r z x → y = z
  | .ReflexiveObjectProperty _ r => ∀ x, I.ope r x x
  | .IrreflexiveObjectProperty _ r => ∀ x, ¬ I.ope r x x
  | .SymmetricObjectProperty _ r => ∀ x y, I.ope r x y → I.ope r y x
  | .AsymmetricObjectProperty _ r => ∀ x y, I.ope r x y → ¬ I.ope r y x
  | .TransitiveObjectProperty _ r => ∀ x y z, I.ope r x y → I.ope r y z → I.ope r x z
  | .SubDataPropertyOf _ p q => ∀ x v, I.dp p x v → I.dp q x v
  | .EquivalentDataProperties _ l => ∀ p ∈ l, ∀ q ∈ l, ∀ x v, I.dp p x v ↔ I.dp q x v
  | .DisjointDataProperties _ l => l.Pairwise (fun p q => ∀ x v, ¬ (I.dp p x v ∧ I.dp q x v))
  | .DataPropertyDomain _ p c => ∀ x v, I.dp p x v → c.sem I x
  | .DataPropertyRange _ p d => ∀ x v, I.dp p x v → d.sem I [v]
  | .FunctionalDataProperty _ p => ∀ x v w, I.dp p x v → I.dp p x w → v = w
  | .DatatypeDefinition _ dt d => ∀ v, I.dt dt v ↔ d.sem I [v]
  | .HasKey _ c rs ps => ∀ x y, I.named x → I.named y → c.sem I x → c.sem I y →
      (∀ r ∈ rs, ∃ z, I.ope r x z ∧ I.ope r y z) → (∀ p ∈ ps, ∃ v, I.dp p x v ∧ I.dp p y v) →
      x = y
  | .SameIndividual _ l => ∀ a ∈ l, ∀ b ∈ l, I.indiv a = I.indiv b
  | .DifferentIndividuals _ l => l.Pairwise (fun a b => I.indiv a ≠ I.indiv b)
  | .ClassAssertion _ c a => c.sem I (I.indiv a)
  | .ObjectPropertyAssertion _ r a b => I.ope r (I.indiv a) (I.indiv b)
  | .NegativeObjectPropertyAssertion _ r a b => ¬ I.ope r (I.indiv a) (I.indiv b)
  | .DataPropertyAssertion _ p a lt => I.dp p (I.indiv a) (I.lit lt)
  | .NegativeDataPropertyAssertion _ p a lt => ¬ I.dp p (I.indiv a) (I.lit lt)
  | .AnnotationAssertion .. | .SubAnnotationPropertyOf .. | .AnnotationPropertyDomain ..
  | .AnnotationPropertyRange .. => True

/-- Entailment under the prose semantics. -/
def EntailsProse (Ax : List Axiom) (goal : Axiom) : Prop :=
  ∀ (Δ V : Type) (I : Interp Δ V), I.Builtins → (∀ ax ∈ Ax, ax.sat I) → goal.sat I

/-! ## The syntactic shortcuts of Sections 8 and 9 -/

/-- Class expression shortcuts: §8.2.1 "Provided that OPE is simple ..., such a class
expression can be seen as a syntactic shortcut for the class expression ObjectMinCardinality( 1
OPE CE )"; §8.2.2 "ObjectMaxCardinality( 0 OPE ObjectComplementOf( CE ) )"; §8.2.3
"ObjectSomeValuesFrom( OPE ObjectOneOf( a ) )"; §8.3.3 "ObjectIntersectionOf(
ObjectMinCardinality( n OPE CE ) ObjectMaxCardinality( n OPE CE ) )"; §8.4.1
"DataMinCardinality( 1 DPE DR )"; §8.4.2 "DataMaxCardinality( 0 DPE DataComplementOf( DR ) )";
§8.4.3 "DataSomeValuesFrom( DPE DataOneOf( lt ) )". -/
def ClassExpression.shortcut : ClassExpression → Option ClassExpression
  | .ObjectSomeValuesFrom r c => some (.ObjectMinCardinality 1 r (some c))
  | .ObjectAllValuesFrom r c => some (.ObjectMaxCardinality 0 r (some (.ObjectComplementOf c)))
  | .ObjectHasValue r a => some (.ObjectSomeValuesFrom r (.ObjectOneOf [a]))
  | .ObjectExactCardinality n r c =>
      some (.ObjectIntersectionOf [.ObjectMinCardinality n r c, .ObjectMaxCardinality n r c])
  | .DataSomeValuesFrom [p] d => some (.DataMinCardinality 1 p (some d))
  | .DataAllValuesFrom [p] d => some (.DataMaxCardinality 0 p (some (.DataComplementOf d)))
  | .DataHasValue p lt => some (.DataSomeValuesFrom [p] (.DataOneOf [lt]))
  | _ => none

theorem zipRel_single {α β : Type} (R : α → β → Prop) (a : α) (vs : List β) :
    zipRel R [a] vs ↔ ∃ v, vs = [v] ∧ R a v := by
  match vs with
  | [] => simp [zipRel]
  | [v] => simp [zipRel]
  | _ :: _ :: _ => simp [zipRel]

/-- Every class-expression shortcut of Section 8 preserves the meaning (for grammatical data
ranges, which have arity one). -/
theorem ClassExpression.shortcut_sound (I : Interp Δ V) (c c' : ClassExpression)
    (h : c.shortcut = some c') (hg : c.grammarOK = true) (x : Δ) :
    c.sem I x ↔ c'.sem I x := by
  match c, h with
  | .ObjectSomeValuesFrom r e, h =>
    cases h
    simp only [ClassExpression.sem, ClassExpression.semOpt]
    rw [atLeast_one_iff]
  | .ObjectAllValuesFrom r e, h =>
    cases h
    simp only [ClassExpression.sem, ClassExpression.semOpt]
    rw [atMost_zero_iff]
    constructor
    · intro hall y ⟨hr, hn⟩; exact hn (hall y hr)
    · intro hn y hr; exact Classical.byContradiction (fun hc => hn y ⟨hr, hc⟩)
  | .ObjectHasValue r a, h =>
    cases h
    simp only [ClassExpression.sem]
    constructor
    · intro hr; exact ⟨I.indiv a, hr, a, by simp, rfl⟩
    · rintro ⟨y, hr, b, hb, rfl⟩; simp at hb; subst hb; exact hr
  | .ObjectExactCardinality n r e, h =>
    cases h
    simp only [ClassExpression.sem, ClassExpression.semAll, Exactly, and_true]
  | .DataSomeValuesFrom [p] d, h =>
    cases h
    simp only [ClassExpression.sem, DataRange.semOpt]
    rw [atLeast_one_iff]
    constructor
    · rintro ⟨vs, hz, hd⟩
      obtain ⟨v, rfl, hv⟩ := (zipRel_single _ _ _).mp hz
      exact ⟨v, hv, hd⟩
    · rintro ⟨v, hv, hd⟩
      exact ⟨[v], (zipRel_single _ _ _).mpr ⟨v, rfl, hv⟩, hd⟩
  | .DataAllValuesFrom [p] d, h =>
    cases h
    have hd1 : d.arity = some 1 := by
      simp only [ClassExpression.grammarOK, Bool.and_eq_true] at hg
      exact DataRange.arity_eq_one d hg.2
    simp only [ClassExpression.sem, DataRange.semOpt, DataRange.sem, hd1]
    rw [atMost_zero_iff]
    constructor
    · intro hall v ⟨hv, _, hn⟩
      exact hn (hall [v] ((zipRel_single _ _ _).mpr ⟨v, rfl, hv⟩))
    · intro hn vs hz
      obtain ⟨v, rfl, hv⟩ := (zipRel_single _ _ _).mp hz
      exact Classical.byContradiction (fun hc => hn v ⟨hv, rfl, hc⟩)
  | .DataHasValue p lt, h =>
    cases h
    simp only [ClassExpression.sem, DataRange.sem]
    constructor
    · intro hv; exact ⟨[I.lit lt], (zipRel_single _ _ _).mpr ⟨_, rfl, hv⟩, lt, by simp, rfl⟩
    · rintro ⟨vs, hz, l2, hl2, rfl⟩
      simp at hl2; subst hl2
      obtain ⟨v, hv1, hv⟩ := (zipRel_single _ _ _).mp hz
      simp at hv1; subst hv1; exact hv

/-- Axiom shortcuts of Section 9: §9.1.2 "An axiom EquivalentClasses( CE1 CE2 ) is equivalent to
the following two axioms: SubClassOf( CE1 CE2 ) SubClassOf( CE2 CE1 )"; §9.1.3
"DisjointClasses( CE1 CE2 ) is equivalent to SubClassOf( CE1 ObjectComplementOf( CE2 ) )";
§9.1.4 "EquivalentClasses( C ObjectUnionOf( CE1 ... CEn ) ) DisjointClasses( CE1 ... CEn )";
§9.2.2 two SubObjectPropertyOf axioms; §9.2.4 "EquivalentObjectProperties( OPE1
ObjectInverseOf( OPE2 ) )" (written with INV, see Observations); §9.2.5 "SubClassOf(
ObjectSomeValuesFrom( OPE owl:Thing ) CE )"; §9.2.6 "SubClassOf( owl:Thing ObjectAllValuesFrom(
OPE CE ) )"; §9.2.7 "SubClassOf( owl:Thing ObjectMaxCardinality( 1 OPE ) )"; §9.2.8
"SubClassOf( owl:Thing ObjectMaxCardinality( 1 ObjectInverseOf( OPE ) ) )"; §9.2.9
"SubClassOf( owl:Thing ObjectHasSelf( OPE ) )"; §9.2.10 "SubClassOf( ObjectHasSelf( OPE )
owl:Nothing )"; §9.2.11 "SubObjectPropertyOf( OPE ObjectInverseOf( OPE ) )"; §9.2.13
"SubObjectPropertyOf( ObjectPropertyChain( OPE OPE ) OPE )"; §9.3.2 two SubDataPropertyOf
axioms; §9.3.4 "SubClassOf( DataSomeValuesFrom( DPE rdfs:Literal) CE )"; §9.3.5 "SubClassOf(
owl:Thing DataAllValuesFrom( DPE DR ) )"; §9.3.6 "SubClassOf( owl:Thing DataMaxCardinality( 1
DPE ) )". -/
def Axiom.shortcut : Axiom → Option (List Axiom)
  | .EquivalentClasses a [c, d] => some [.SubClassOf a c d, .SubClassOf a d c]
  | .DisjointClasses a [c, d] => some [.SubClassOf a c (.ObjectComplementOf d)]
  | .DisjointUnion a c l =>
      some [.EquivalentClasses a [.Class c, .ObjectUnionOf l], .DisjointClasses a l]
  | .EquivalentObjectProperties a [r, s] =>
      some [.SubObjectPropertyOf a (.ope r) s, .SubObjectPropertyOf a (.ope s) r]
  | .InverseObjectProperties a r s => some [.EquivalentObjectProperties a [r, INV s]]
  | .ObjectPropertyDomain a r c =>
      some [.SubClassOf a (.ObjectSomeValuesFrom r (.Class owlThing)) c]
  | .ObjectPropertyRange a r c => some [.SubClassOf a (.Class owlThing) (.ObjectAllValuesFrom r c)]
  | .FunctionalObjectProperty a r =>
      some [.SubClassOf a (.Class owlThing) (.ObjectMaxCardinality 1 r none)]
  | .InverseFunctionalObjectProperty a r =>
      some [.SubClassOf a (.Class owlThing) (.ObjectMaxCardinality 1 (INV r) none)]
  | .ReflexiveObjectProperty a r => some [.SubClassOf a (.Class owlThing) (.ObjectHasSelf r)]
  | .IrreflexiveObjectProperty a r => some [.SubClassOf a (.ObjectHasSelf r) (.Class owlNothing)]
  | .SymmetricObjectProperty a r => some [.SubObjectPropertyOf a (.ope r) (INV r)]
  | .TransitiveObjectProperty a r => some [.SubObjectPropertyOf a (.ObjectPropertyChain [r, r]) r]
  | .EquivalentDataProperties a [p, q] => some [.SubDataPropertyOf a p q, .SubDataPropertyOf a q p]
  | .DataPropertyDomain a p c =>
      some [.SubClassOf a (.DataSomeValuesFrom [p] (.Datatype rdfsLiteral)) c]
  | .DataPropertyRange a p d => some [.SubClassOf a (.Class owlThing) (.DataAllValuesFrom [p] d)]
  | .FunctionalDataProperty a p =>
      some [.SubClassOf a (.Class owlThing) (.DataMaxCardinality 1 p none)]
  | _ => none

/-- Every axiom shortcut of Section 9 preserves the meaning (given the built-in entities). -/
theorem Axiom.shortcut_sound (I : Interp Δ V) (hb : I.Builtins) (ax : Axiom) (l : List Axiom)
    (h : ax.shortcut = some l) : ax.sat I ↔ ∀ a ∈ l, a.sat I := by
  cases ax
  case EquivalentClasses a l0 =>
    rcases l0 with _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩ <;> simp [Axiom.shortcut] at h
    subst h
    constructor
    · intro h0 ax hax
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl
      · exact fun x => (h0 c (by simp) d (by simp) x).mp
      · exact fun x => (h0 d (by simp) c (by simp) x).mp
    · intro h0 c' hc d' hd x
      have h1 : ∀ x, c.sem I x → d.sem I x := h0 (.SubClassOf a c d) (by simp)
      have h2 : ∀ x, d.sem I x → c.sem I x := h0 (.SubClassOf a d c) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      all_goals first | exact Iff.rfl | exact ⟨h1 x, h2 x⟩ | exact ⟨h2 x, h1 x⟩
  case DisjointClasses a l0 =>
    rcases l0 with _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩ <;> simp [Axiom.shortcut] at h
    subst h
    constructor
    · intro h0 ax hax
      simp only [List.mem_singleton] at hax
      subst hax
      intro x hc hd
      exact (List.pairwise_cons.mp h0).1 d (by simp) x ⟨hc, hd⟩
    · intro h0
      have h1 : ∀ x, c.sem I x → ¬ d.sem I x := h0 (.SubClassOf a c (.ObjectComplementOf d)) (by simp)
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil)
      intro d' hd' x ⟨hc, hd⟩
      simp only [List.mem_singleton] at hd'
      subst hd'
      exact h1 x hc hd
  case DisjointUnion a c l =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    constructor
    · rintro ⟨h1, h2⟩ ax hax
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl
      · intro c' hc d' hd x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
        have key : (ClassExpression.Class c).sem I x ↔ (ClassExpression.ObjectUnionOf l).sem I x := by
          simp only [ClassExpression.sem, ClassExpression.semAny_iff]; exact h1 x
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        all_goals first | exact Iff.rfl | exact key | exact key.symm
      · exact h2
    · intro h0
      have he : ∀ c' ∈ [ClassExpression.Class c, .ObjectUnionOf l],
          ∀ d' ∈ [ClassExpression.Class c, .ObjectUnionOf l], ∀ x, c'.sem I x ↔ d'.sem I x :=
        h0 (.EquivalentClasses a [.Class c, .ObjectUnionOf l]) (by simp)
      have hd : l.Pairwise (fun c d => ∀ x, ¬ (c.sem I x ∧ d.sem I x)) :=
        h0 (.DisjointClasses a l) (by simp)
      refine ⟨fun x => ?_, hd⟩
      have := he (.Class c) (by simp) (.ObjectUnionOf l) (by simp) x
      simpa only [ClassExpression.sem, ClassExpression.semAny_iff] using this
  case EquivalentObjectProperties a l0 =>
    rcases l0 with _ | ⟨r, _ | ⟨s, _ | ⟨_, _⟩⟩⟩ <;> simp [Axiom.shortcut] at h
    subst h
    constructor
    · intro h0 ax hax
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl
      · exact fun x y => (h0 r (by simp) s (by simp) x y).mp
      · exact fun x y => (h0 s (by simp) r (by simp) x y).mp
    · intro h0 r' hr s' hs x y
      have h1 : ∀ x y, I.ope r x y → I.ope s x y := h0 (.SubObjectPropertyOf a (.ope r) s) (by simp)
      have h2 : ∀ x y, I.ope s x y → I.ope r x y := h0 (.SubObjectPropertyOf a (.ope s) r) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      all_goals first | exact Iff.rfl | exact ⟨h1 x y, h2 x y⟩ | exact ⟨h2 x y, h1 x y⟩
  case InverseObjectProperties a r s =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    constructor
    · intro h0 ax hax
      simp only [List.mem_singleton] at hax
      subst hax
      intro r' hr s' hs x y
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact Iff.rfl
      · rw [Interp.ope_INV]; exact h0 x y
      · rw [Interp.ope_INV]; exact (h0 x y).symm
      · exact Iff.rfl
    · intro h0 x y
      have he : ∀ r' ∈ [r, INV s], ∀ s' ∈ [r, INV s], ∀ x y, I.ope r' x y ↔ I.ope s' x y :=
        h0 (.EquivalentObjectProperties a [r, INV s]) (by simp)
      have := he r (by simp) (INV s) (by simp) x y
      rw [Interp.ope_INV] at this; exact this
  case ObjectPropertyDomain a r c =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem]
    constructor
    · rintro h1 x ⟨y, hr, _⟩; exact h1 x y hr
    · intro h1 x y hr; exact h1 x ⟨y, hr, hb.thing y⟩
  case ObjectPropertyRange a r c =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem]
    constructor
    · intro h1 x _ y hr; exact h1 x y hr
    · intro h1 x y hr; exact h1 x (hb.thing x) y hr
  case FunctionalObjectProperty a r =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem,
      ClassExpression.semOpt, atMost_one_iff]
    constructor
    · intro h1 x _ y z hy hz; exact h1 x y z hy.1 hz.1
    · intro h1 x y z hy hz; exact h1 x (hb.thing x) y z ⟨hy, hb.thing y⟩ ⟨hz, hb.thing z⟩
  case InverseFunctionalObjectProperty a r =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem,
      ClassExpression.semOpt, atMost_one_iff, Interp.ope_INV]
    constructor
    · intro h1 x _ y z hy hz; exact h1 x y z hy.1 hz.1
    · intro h1 x y z hy hz; exact h1 x (hb.thing x) y z ⟨hy, hb.thing y⟩ ⟨hz, hb.thing z⟩
  case ReflexiveObjectProperty a r =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem]
    exact ⟨fun h1 x _ => h1 x, fun h1 x => h1 x (hb.thing x)⟩
  case IrreflexiveObjectProperty a r =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem]
    exact ⟨fun h1 x hx => absurd hx (h1 x), fun h1 x hx => hb.nothing x (h1 x hx)⟩
  case SymmetricObjectProperty a r =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, Interp.ope_INV]
  case TransitiveObjectProperty a r =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, Interp.chain]
    constructor
    · rintro h1 x y ⟨z, hxz, w, hzw, rfl⟩; exact h1 x z w hxz hzw
    · intro h1 x y z hxy hyz; exact h1 x z ⟨y, hxy, z, hyz, rfl⟩
  case EquivalentDataProperties a l0 =>
    rcases l0 with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;> simp [Axiom.shortcut] at h
    subst h
    constructor
    · intro h0 ax hax
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl
      · exact fun x v => (h0 p (by simp) q (by simp) x v).mp
      · exact fun x v => (h0 q (by simp) p (by simp) x v).mp
    · intro h0 p' hp q' hq x v
      have h1 : ∀ x v, I.dp p x v → I.dp q x v := h0 (.SubDataPropertyOf a p q) (by simp)
      have h2 : ∀ x v, I.dp q x v → I.dp p x v := h0 (.SubDataPropertyOf a q p) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      all_goals first | exact Iff.rfl | exact ⟨h1 x v, h2 x v⟩ | exact ⟨h2 x v, h1 x v⟩
  case DataPropertyDomain a p c =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem, DataRange.sem]
    constructor
    · rintro h1 x ⟨vs, hz, v, rfl, _⟩
      obtain ⟨w, hw, hv⟩ := (zipRel_single _ _ _).mp hz
      exact h1 x w hv
    · intro h1 x v hv
      exact h1 x ⟨[v], (zipRel_single _ _ _).mpr ⟨v, rfl, hv⟩, v, rfl, hb.literal v⟩
  case DataPropertyRange a p d =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem]
    constructor
    · intro h1 x _ vs hz
      obtain ⟨v, rfl, hv⟩ := (zipRel_single _ _ _).mp hz
      exact h1 x v hv
    · intro h1 x v hv
      exact h1 x (hb.thing x) [v] ((zipRel_single _ _ _).mpr ⟨v, rfl, hv⟩)
  case FunctionalDataProperty a p =>
    simp only [Axiom.shortcut, Option.some.injEq] at h
    subst h
    simp only [Axiom.sat, List.mem_singleton, forall_eq, ClassExpression.sem, DataRange.semOpt,
      DataRange.sem, atMost_one_iff]
    constructor
    · intro h1 x _ v w hv hw; exact h1 x v w hv.1 hw.1
    · intro h1 x v w hv hw
      exact h1 x (hb.thing x) v w ⟨hv, v, rfl, hb.literal v⟩ ⟨hw, w, rfl, hb.literal w⟩
  all_goals simp [Axiom.shortcut] at h

/-! ## Axiom annotations have no effect on the semantics (§9) -/

/-- Replace the axiom annotations of an axiom. -/
def Axiom.withAnnotations (b : List Annotation) : Axiom → Axiom
  | .Declaration _ e => .Declaration b e
  | .SubClassOf _ x y => .SubClassOf b x y
  | .EquivalentClasses _ l => .EquivalentClasses b l
  | .DisjointClasses _ l => .DisjointClasses b l
  | .DisjointUnion _ c l => .DisjointUnion b c l
  | .SubObjectPropertyOf _ x y => .SubObjectPropertyOf b x y
  | .EquivalentObjectProperties _ l => .EquivalentObjectProperties b l
  | .DisjointObjectProperties _ l => .DisjointObjectProperties b l
  | .InverseObjectProperties _ x y => .InverseObjectProperties b x y
  | .ObjectPropertyDomain _ r c => .ObjectPropertyDomain b r c
  | .ObjectPropertyRange _ r c => .ObjectPropertyRange b r c
  | .FunctionalObjectProperty _ r => .FunctionalObjectProperty b r
  | .InverseFunctionalObjectProperty _ r => .InverseFunctionalObjectProperty b r
  | .ReflexiveObjectProperty _ r => .ReflexiveObjectProperty b r
  | .IrreflexiveObjectProperty _ r => .IrreflexiveObjectProperty b r
  | .SymmetricObjectProperty _ r => .SymmetricObjectProperty b r
  | .AsymmetricObjectProperty _ r => .AsymmetricObjectProperty b r
  | .TransitiveObjectProperty _ r => .TransitiveObjectProperty b r
  | .SubDataPropertyOf _ x y => .SubDataPropertyOf b x y
  | .EquivalentDataProperties _ l => .EquivalentDataProperties b l
  | .DisjointDataProperties _ l => .DisjointDataProperties b l
  | .DataPropertyDomain _ p c => .DataPropertyDomain b p c
  | .DataPropertyRange _ p d => .DataPropertyRange b p d
  | .FunctionalDataProperty _ p => .FunctionalDataProperty b p
  | .DatatypeDefinition _ dt d => .DatatypeDefinition b dt d
  | .HasKey _ c l k => .HasKey b c l k
  | .SameIndividual _ l => .SameIndividual b l
  | .DifferentIndividuals _ l => .DifferentIndividuals b l
  | .ClassAssertion _ c x => .ClassAssertion b c x
  | .ObjectPropertyAssertion _ r x y => .ObjectPropertyAssertion b r x y
  | .NegativeObjectPropertyAssertion _ r x y => .NegativeObjectPropertyAssertion b r x y
  | .DataPropertyAssertion _ p x v => .DataPropertyAssertion b p x v
  | .NegativeDataPropertyAssertion _ p x v => .NegativeDataPropertyAssertion b p x v
  | .AnnotationAssertion _ p s v => .AnnotationAssertion b p s v
  | .SubAnnotationPropertyOf _ x y => .SubAnnotationPropertyOf b x y
  | .AnnotationPropertyDomain _ p u => .AnnotationPropertyDomain b p u
  | .AnnotationPropertyRange _ p u => .AnnotationPropertyRange b p u

/-- §9 "Axiom annotations have no effect on the semantics of axioms". -/
theorem Axiom.sat_withAnnotations (I : Interp Δ V) (b : List Annotation) (ax : Axiom) :
    (ax.withAnnotations b).sat I ↔ ax.sat I := by
  cases ax <;> try exact Iff.rfl
  case SubObjectPropertyOf a s o => cases s <;> exact Iff.rfl

end Owl2Verify.SemWeb.Full.OwlStructuralFull
