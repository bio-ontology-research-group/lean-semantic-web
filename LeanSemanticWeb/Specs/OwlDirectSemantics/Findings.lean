import LeanSemanticWeb.Specs.OwlDirectSemantics.Basic
import LeanSemanticWeb.Logic.OwlCore

/-!
  LeanSemanticWeb.Specs.OwlDirectSemantics.Findings

  Checks of the full translation against stated claims and against earlier work:
  * Section 1, "For the constructs available in SROIQ, the semantics of SROIQ trivially
    corresponds to the one defined in this document": the repository's SROIQ core semantics
    (`LeanSemanticWeb.Certify`) agrees with this translation on every Certify class expression
    and axiom (`trC_agrees`, `trA_agrees`, `certify_models_agree`).
  * Section 3, Theorem DS1: stated as a Lean proposition (`TheoremDS1`) and refuted on the
    earlier audit's witness (OWLSTRUCT-2), now against the full semantics (`TheoremDS1_false`).
  * Section 2.1, the facet function ⋅FS is not indexed by the datatype: the earlier audit's
    OWLSTRUCT-3 restated against the full `DatatypeMap` (`no_map_coincides`,
    `owl2_like_map_unsatisfiable`).
-/

namespace LeanSemanticWeb.Specs.OwlDirectSemantics

attribute [local simp] owlThing owlNothing owlTopObjectProperty owlBottomObjectProperty
  owlTopDataProperty owlBottomDataProperty rdfsLiteral

/-! ## Section 1: agreement with the SROIQ core semantics of `LeanSemanticWeb.Certify` -/

section Certify

open LeanSemanticWeb

/-- IRI of Certify's class number n. -/
def cIRI (n : Nat) : IRI := "urn:certify:class:" ++ toString n
/-- IRI of Certify's role number n. -/
def rIRI (n : Nat) : IRI := "urn:certify:role:" ++ toString n
/-- IRI of Certify's individual number n. -/
def iIRI (n : Nat) : IRI := "urn:certify:ind:" ++ toString n

/-- Certify roles as object property expressions. -/
def trR : Certify.RExpr → ObjectPropertyExpression
  | .pos r => .ObjectProperty (rIRI r)
  | .neg r => .ObjectInverseOf (rIRI r)

/-- Certify concepts as OWL 2 class expressions (⊤ = owl:Thing, ⊥ = owl:Nothing, ⊓ =
    binary ObjectIntersectionOf, nominal = one-element ObjectOneOf, cardinalities =
    qualified cardinalities). -/
def trC : Certify.CExpr → ClassExpression
  | .top => .Class owlThing
  | .bot => .Class owlNothing
  | .named c => .Class (cIRI c)
  | .neg c => .ObjectComplementOf (trC c)
  | .inter c1 c2 => .ObjectIntersectionOf [trC c1, trC c2]
  | .existsR r c => .ObjectSomeValuesFrom (trR r) (trC c)
  | .hasSelf r => .ObjectHasSelf (trR r)
  | .nominal i => .ObjectOneOf [.named (iIRI i)]
  | .minCard n r c => .ObjectMinCardinalityQ n (trR r) (trC c)
  | .maxCard n r c => .ObjectMaxCardinalityQ n (trR r) (trC c)

/-- Certify axioms as OWL 2 axioms. -/
def trA : Certify.Axiom → Axiom
  | .subClass c1 c2 => .SubClassOf (trC c1) (trC c2)
  | .equivClass c1 c2 => .EquivalentClasses [trC c1, trC c2]
  | .disjClass c1 c2 => .DisjointClasses [trC c1, trC c2]
  | .subRole r1 r2 => .SubObjectPropertyOf (trR r1) (trR r2)
  | .roleChain r1 r2 rhs => .SubObjectPropertyOfChain [trR r1, trR r2] (trR rhs)
  | .invRoles r1 r2 => .InverseObjectProperties (trR r1) (trR r2)
  | .funcRole r => .FunctionalObjectProperty (trR r)
  | .symRole r => .SymmetricObjectProperty (trR r)
  | .transRole r => .TransitiveObjectProperty (trR r)
  | .classAssert c i => .ClassAssertion (trC c) (.named (iIRI i))
  | .roleAssert r i j => .ObjectPropertyAssertion (trR r) (.named (iIRI i)) (.named (iIRI j))

variable {Val : Type} {D : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}

/-- The Certify interpretation read off a Direct Semantics interpretation. -/
def toCertify (I : Interpretation D V Δ X) : Certify.Interp Δ where
  nonempty := I.ΔI_nonempty
  cls c := I.C (cIRI c)
  rol r := I.OP (rIRI r)
  indv i := I.ind (.named (iIRI i))

theorem trR_agrees (I : Interpretation D V Δ X) (r : Certify.RExpr) (x y : Δ) :
    Certify.evalR (toCertify I) r x y ↔ I.OPE (trR r) x y := by
  cases r <;> exact Iff.rfl

/-- Table 4 agrees with Certify's `evalC` on every SROIQ-core concept. -/
theorem trC_agrees (I : Interpretation D V Δ X) (c : Certify.CExpr) :
    ∀ x, Certify.evalC (toCertify I) c x ↔ I.CE (trC c) x := by
  induction c with
  | top => intro x; simp only [Certify.evalC, trC, Interpretation.CE]; exact ⟨fun _ => I.C_thing x, fun _ => trivial⟩
  | bot => intro x; simp only [Certify.evalC, trC, Interpretation.CE]; exact ⟨False.elim, I.C_nothing x⟩
  | named c => intro x; exact Iff.rfl
  | neg c ih => intro x; simp only [Certify.evalC, trC, Interpretation.CE, ih]
  | inter c1 c2 ih1 ih2 =>
    intro x; simp only [Certify.evalC, trC, Interpretation.CE, Interpretation.CEAll, ih1, ih2, and_true]
  | existsR r c ih => intro x; simp only [Certify.evalC, trC, Interpretation.CE, ih, trR_agrees]
  | hasSelf r => intro x; exact trR_agrees I r x x
  | nominal i =>
    intro x; simp only [Certify.evalC, trC, Interpretation.CE, toCertify]; simp
  | minCard n r c ih =>
    intro x; simp only [Certify.evalC, trC, Interpretation.CE, CardGe, ih, trR_agrees]
  | maxCard n r c ih =>
    intro x; simp only [Certify.evalC, trC, Interpretation.CE, CardLe, ih, trR_agrees]

/-- Tables 5, 6 and 10 agree with Certify's `satAx` on every SROIQ-core axiom. -/
theorem trA_agrees (I : Interpretation D V Δ X) (ax : Certify.Axiom) :
    Certify.satAx (toCertify I) ax ↔ I.Sat (trA ax) := by
  cases ax with
  | subClass c1 c2 => simp only [Certify.satAx, trA, Interpretation.Sat, trC_agrees]
  | equivClass c1 c2 =>
    simp only [Certify.satAx, trA, Interpretation.Sat]
    rw [AllIdx_pair]
    constructor
    · intro h
      refine ⟨fun _ => Iff.rfl, fun x => ?_, fun x => ?_, fun _ => Iff.rfl⟩
      · rw [← trC_agrees, ← trC_agrees]; exact h x
      · rw [← trC_agrees, ← trC_agrees]; exact (h x).symm
    · intro h x; rw [trC_agrees, trC_agrees]; exact h.2.1 x
  | disjClass c1 c2 =>
    simp only [Certify.satAx, trA, Interpretation.Sat, trC_agrees, AllIdxNe_pair]
    constructor
    · intro h; exact ⟨h, fun x hx => h x ⟨hx.2, hx.1⟩⟩
    · intro h; exact h.1
  | subRole r1 r2 => simp only [Certify.satAx, trA, Interpretation.Sat, trR_agrees]
  | roleChain r1 r2 rhs =>
    simp only [Certify.satAx, trA, Interpretation.Sat, Interpretation.Chain, trR_agrees]
    constructor
    · rintro h x y ⟨z, h1, z', h2, rfl⟩; exact h x z z' h1 h2
    · intro h x y z h1 h2; exact h x z ⟨y, h1, z, h2, rfl⟩
  | invRoles r1 r2 => simp only [Certify.satAx, trA, Interpretation.Sat, trR_agrees]
  | funcRole r => simp only [Certify.satAx, trA, Interpretation.Sat, trR_agrees]
  | symRole r => simp only [Certify.satAx, trA, Interpretation.Sat, trR_agrees]
  | transRole r => simp only [Certify.satAx, trA, Interpretation.Sat, trR_agrees]
  | classAssert c i => simp only [Certify.satAx, trA, Interpretation.Sat, trC_agrees]; exact Iff.rfl
  | roleAssert r i j => simp only [Certify.satAx, trA, Interpretation.Sat, trR_agrees]; exact Iff.rfl

/-- Certify's `Models` is satisfaction of the translated axioms. -/
theorem certify_models_agree (I : Interpretation D V Δ X) (O : Certify.Ontology) :
    Certify.Models (toCertify I) O ↔ ∀ ax ∈ O, I.Sat (trA ax) :=
  ⟨fun h ax hax => (trA_agrees I ax).1 (h ax hax), fun h ax hax => (trA_agrees I ax).2 (h ax hax)⟩

end Certify

/-! ## Section 3, Theorem DS1 (informative) -/

/-- DS1: "D' = ( N_DT' , ... ) be a datatype map such that N_DT ⊆ N_DT', N_LS(DT) =
    N_LS'(DT), and N_FS(DT) = N_FS'(DT) for each DT ∈ N_DT, and ⋅DT', ⋅LS', and ⋅FS' are
    extensions of ⋅DT, ⋅LS, and ⋅FS, respectively." Both maps share the value type `Val`
    (modelling simplification). -/
def ExtendsMap {Val : Type} (D D' : DatatypeMap Val) : Prop :=
  (∀ dt, D.NDT dt → D'.NDT dt) ∧
  (∀ dt, D.NDT dt → ∀ lv, D.NLS dt lv ↔ D'.NLS dt lv) ∧
  (∀ dt, D.NDT dt → ∀ F v, D.NFS dt F v ↔ D'.NFS dt F v) ∧
  (∀ dt, D.NDT dt → ∀ v, D.DT dt v ↔ D'.DT dt v) ∧
  (∀ dt lv, D.NDT dt → D.NLS dt lv → D.LS lv dt = D'.LS lv dt) ∧
  (∀ dt F v, D.NDT dt → D.NFS dt F v → ∀ x, D.FS F v x ↔ D'.FS F v x)

/-- Datatypes mentioned in the axioms of an ontology. -/
def datatypesMentioned (O : Ontology) : List IRI := O.axioms.flatMap (fun ax => ax.sig.datatypes)

/-- Datatypes defined by a `DatatypeDefinition` axiom of an ontology. -/
def datatypesDefined (O : Ontology) : List IRI :=
  O.axioms.filterMap fun
    | .DatatypeDefinition dt _ => some dt
    | _ => none

/-- Theorem DS1 as stated: "Let O1 and O2 be OWL 2 DL ontologies over a vocabulary V and D
    ... a datatype map such that each datatype mentioned in O1 and O2 is rdfs:Literal, a
    datatype defined in the respective ontology, or it occurs in N_DT. Furthermore, let D'
    ... [extend D]. Then, O1 entails O2 w.r.t. D if and only if O1 entails O2 w.r.t. D'."
    PARAMETER `isDL`: membership in OWL 2 DL (Structural Specification, Section 3 and 11). -/
def TheoremDS1 (isDL : Ontology → Prop) : Prop :=
  ∀ (Val : Type) (resolve : Resolver) (V : Vocabulary) (D D' : DatatypeMap Val)
    (O1 O2 : Ontology),
    isDL O1 → isDL O2 → V.IsOver D → V.IsOver D' →
    O1.InVocabulary resolve D V → O2.InVocabulary resolve D V →
    (∀ dt ∈ datatypesMentioned O1, dt = rdfsLiteral ∨ dt ∈ datatypesDefined O1 ∨ D.NDT dt) →
    (∀ dt ∈ datatypesMentioned O2, dt = rdfsLiteral ∨ dt ∈ datatypesDefined O2 ∨ D.NDT dt) →
    ExtendsMap D D' →
    (Entails resolve D V O1 O2 ↔ Entails resolve D' V O1 O2)

/-- Data values of the DS1 witness: numbers and strings. -/
inductive DSVal where
  | num (n : Nat)
  | str (n : Nat)
  deriving DecidableEq

/-- Values that are numbers. -/
def DSVal.isNum : DSVal → Prop
  | .num _ => True
  | .str _ => False

/-- Values that are strings. -/
def DSVal.isStr : DSVal → Prop
  | .num _ => False
  | .str _ => True

/-- xsd:integer (in both maps). -/
def xsdInt : IRI := "http://www.w3.org/2001/XMLSchema#integer"
/-- A datatype supplied by an implementation in D' (values: strings) and defined in O1. -/
def exDt : IRI := "urn:ex:dt"

theorem literal_ne_int : rdfsLiteral ≠ xsdInt := by decide
theorem exDt_ne_int : exDt ≠ xsdInt := by decide
theorem literal_ne_exDt : rdfsLiteral ≠ exDt := by decide

/-- D = { xsd:integer } (lexical and facet spaces empty: the witness uses no literals). -/
def Dds : DatatypeMap DSVal where
  NDT dt := dt = xsdInt
  NLS _ _ := False
  NFS _ _ _ := False
  DT _ v := v.isNum
  LS _ _ := .num 0
  FS _ _ _ := False
  NDT_noLiteral := literal_ne_int
  LS_mem := fun _ _ _ h => h.elim
  FS_sub := fun _ _ _ _ h => h.elim

/-- D' = { xsd:integer, ex:dt } with ex:dt's value space the strings. -/
def Dds' : DatatypeMap DSVal where
  NDT dt := dt = xsdInt ∨ dt = exDt
  NLS _ _ := False
  NFS _ _ _ := False
  DT dt v := if dt = exDt then v.isStr else v.isNum
  LS _ _ := .num 0
  FS _ _ _ := False
  NDT_noLiteral := fun h => h.elim literal_ne_int literal_ne_exDt
  LS_mem := fun _ _ _ h => h.elim
  FS_sub := fun _ _ _ _ h => h.elim

/-- The vocabulary with every IRI. -/
def Vall : Vocabulary := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

theorem Dds_extends : ExtendsMap Dds Dds' := by
  refine ⟨fun _ h => Or.inl h, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, ?_,
    fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
  intro dt h v
  have h' : dt = xsdInt := h
  subst h'
  simp [Dds, Dds', exDt_ne_int.symm]

/-- O1 = { Declaration( Datatype( ex:dt ) ), DatatypeDefinition( ex:dt xsd:integer ) }. -/
def O1ds : Ontology :=
  ⟨none, [], [.Declaration .Datatype exDt, .DatatypeDefinition exDt (.Datatype xsdInt)]⟩
/-- O2 = { SubClassOf( owl:Thing owl:Nothing ) }. -/
def O2ds : Ontology := ⟨none, [], [.SubClassOf (.Class owlThing) (.Class owlNothing)]⟩

/-- A one-element interpretation for Dds and Vall interpreting ex:dt as the numbers. -/
def Ids : Interpretation Dds Vall Unit Empty where
  ΔI_nonempty := ⟨()⟩
  ΔD _ := True
  ΔD_nonempty := ⟨.inl (.num 0), trivial⟩
  C c _ := c = owlThing
  C_thing _ := rfl
  C_nothing _ := by simp
  OP p _ _ := p = owlTopObjectProperty
  OP_top _ _ := rfl
  OP_bottom _ _ := by simp
  DP p _ _ := p = owlTopDataProperty
  DP_sub _ _ _ _ _ := trivial
  DP_top _ _ := by simp
  DP_bottom _ _ := by simp
  ind _ := ()
  DT dt y := if dt = rdfsLiteral then True else
    match y with
    | .inl v => v.isNum
    | .inr e => nomatch e
  DT_sub _ _ _ _ := trivial
  DT_map dt h y := by
    have h' : dt = xsdInt := h
    subst h'
    cases y with
    | inl v => simp [Dds, xsdInt]
    | inr e => exact nomatch e
  DT_literal _ := by simp
  NAMED _ := True
  NAMED_mem _ _ := trivial

theorem Ids_sat_O1 : Ids.SatOntology (fun _ => none) O1ds := by
  intro ax hax
  rw [inAxiomClosure_noImports _ O1ds rfl] at hax
  simp only [O1ds, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl
  · trivial
  · intro ys
    simp [Interpretation.DR, Ids, exDt, xsdInt]

/-- W.r.t. D, O1 does not entail O2 (O1 has a model, O2 has none). -/
theorem DS1_not_entails_D : ¬ Entails (fun _ => none) Dds Vall O1ds O2ds := by
  intro h
  exact thing_sub_nothing_inconsistent (fun _ => none) Dds Vall
    ⟨Unit, Empty, Ids, h Unit Empty Ids (isModel_of_satOntology _ Ids O1ds Ids_sat_O1)⟩

/-- W.r.t. D', O1 has no model, so it entails O2. -/
theorem DS1_entails_D' : Entails (fun _ => none) Dds' Vall O1ds O2ds := by
  apply entails_of_inconsistent
  rintro ⟨Δ, X, I, hI⟩
  rw [isModel_noImports _ I O1ds rfl] at hI
  obtain ⟨f, h, hs⟩ := hI
  have hdef := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) [.inl (.str 0)]
  simp only [Interpretation.DR, Interpretation.withInd] at hdef
  have hex := I.DT_map exDt (Or.inr rfl) (.inl (.str 0))
  have hint := I.DT_map xsdInt (Or.inl rfl) (.inl (.str 0))
  have h1 : I.DT exDt (.inl (.str 0)) := hex.2 ⟨.str 0, rfl, by simp [Dds', DSVal.isStr]⟩
  have h2 : I.DT xsdInt (.inl (.str 0)) := by
    obtain ⟨y, hy, hdt⟩ := hdef.1 ⟨_, rfl, h1⟩
    simp only [List.cons.injEq, and_true] at hy
    subst hy; exact hdt
  obtain ⟨v, hv, hnum⟩ := hint.1 h2
  cases hv
  simp [Dds', exDt_ne_int.symm, DSVal.isNum] at hnum

/-- Every datatype mentioned in O1 is defined in O1 or in N_DT; O2 mentions none. -/
theorem DS1_mentioned :
    (∀ dt ∈ datatypesMentioned O1ds, dt = rdfsLiteral ∨ dt ∈ datatypesDefined O1ds ∨ Dds.NDT dt) ∧
    (∀ dt ∈ datatypesMentioned O2ds, dt = rdfsLiteral ∨ dt ∈ datatypesDefined O2ds ∨ Dds.NDT dt) := by
  have e1 : datatypesMentioned O1ds = [exDt, xsdInt] := rfl
  have e2 : datatypesMentioned O2ds = [] := rfl
  rw [e1, e2]
  constructor
  · intro dt hdt
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdt
    rcases hdt with rfl | rfl
    · exact Or.inr (Or.inl (by simp [datatypesDefined, O1ds]))
    · exact Or.inr (Or.inr rfl)
  · intro dt hdt; cases hdt

theorem O_inVocabulary (O : Ontology) (hO : O.imports = [])
    (hlit : ∀ ax ∈ O.axioms, ax.sig.literals = [] ∧ ax.sig.facets = []) :
    O.InVocabulary (fun _ => none) Dds Vall := by
  intro ax hax
  rw [inAxiomClosure_noImports _ O hO] at hax
  refine ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial, ?_, ?_⟩
  · intro lt hlt; rw [(hlit ax hax).1] at hlt; cases hlt
  · intro p hp; rw [(hlit ax hax).2] at hp; cases hp

/-- Theorem DS1 is false as stated, for any notion of OWL 2 DL that admits O1 and O2
    (reproduces the earlier audit's OWLSTRUCT-2 `DS1_counterexample` against the full
    translation). O1 is OWL 2 DL under the Structural Specification (ex:dt is declared, not
    in the OWL 2 datatype map, and defined once); this is the hypothesis `h1`. -/
theorem TheoremDS1_false (isDL : Ontology → Prop) (h1 : isDL O1ds) (h2 : isDL O2ds) :
    ¬ TheoremDS1 isDL := by
  intro hDS1
  have hV : Vall.IsOver Dds :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial, trivial⟩
  have hV' : Vall.IsOver Dds' :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial, trivial⟩
  have hv1 := O_inVocabulary O1ds rfl (by
    intro ax hax
    simp only [O1ds, List.mem_cons, List.mem_nil_iff, or_false] at hax
    rcases hax with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have hv2 := O_inVocabulary O2ds rfl (by
    intro ax hax
    simp only [O2ds, List.mem_cons, List.mem_nil_iff, or_false] at hax
    subst hax; exact ⟨rfl, rfl⟩)
  have := hDS1 DSVal (fun _ => none) Vall Dds Dds' O1ds O2ds h1 h2 hV hV' hv1 hv2
    DS1_mentioned.1 DS1_mentioned.2 Dds_extends
  exact DS1_not_entails_D (this.2 DS1_entails_D')

/-! ### Proof of DS1, first step of the (⇐) direction

"The (⇐) direction is trivial since each interpretation I w.r.t. D' and V is also an
interpretation w.r.t. D and V." Formalised: the same tuple is an interpretation for D
(`Interpretation.ofExtension`), and ⋅LT and ⋅FA, the only components computed from the
datatype map, agree on V_LT and V_FA of D. The remaining steps of the proof (negation normal
form, unfolding datatype definitions, the construction of I' for (⇒)) are not formalised; the
theorem itself is false as stated (`TheoremDS1_false`). -/

/-- Each interpretation w.r.t. D' (an extension of D) is an interpretation w.r.t. D: all
    components are kept; only the condition "⋅DT is the same as in D for each DT ∈ N_DT"
    has to be re-established, from N_DT ⊆ N_DT' and ⋅DT' extending ⋅DT. -/
def Interpretation.ofExtension {Val : Type} {D D' : DatatypeMap Val} {V : Vocabulary}
    {Δ X : Type} (hE : ExtendsMap D D') (I : Interpretation D' V Δ X) :
    Interpretation D V Δ X where
  ΔI_nonempty := I.ΔI_nonempty
  ΔD := I.ΔD
  ΔD_nonempty := I.ΔD_nonempty
  C := I.C
  C_thing := I.C_thing
  C_nothing := I.C_nothing
  OP := I.OP
  OP_top := I.OP_top
  OP_bottom := I.OP_bottom
  DP := I.DP
  DP_sub := I.DP_sub
  DP_top := I.DP_top
  DP_bottom := I.DP_bottom
  ind := I.ind
  DT := I.DT
  DT_sub := I.DT_sub
  DT_map dt h y := by
    rw [I.DT_map dt (hE.1 dt h) y]
    constructor
    · rintro ⟨v, rfl, hv⟩; exact ⟨v, rfl, (hE.2.2.2.1 dt h v).2 hv⟩
    · rintro ⟨v, rfl, hv⟩; exact ⟨v, rfl, (hE.2.2.2.1 dt h v).1 hv⟩
  DT_literal := I.DT_literal
  NAMED := I.NAMED
  NAMED_mem := I.NAMED_mem

/-- ⋅LT agrees on V_LT of D. -/
theorem ofExtension_LT {Val : Type} {D D' : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}
    (hE : ExtendsMap D D') (I : Interpretation D' V Δ X) (lt : Literal) (h : VLT D lt) :
    (I.ofExtension hE).LT lt = I.LT lt := by
  simp only [Interpretation.LT]
  rw [hE.2.2.2.2.1 lt.datatype lt.lexicalForm h.1 h.2]

/-- ⋅FA agrees on V_FA of D. -/
theorem ofExtension_FA {Val : Type} {D D' : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}
    (hE : ExtendsMap D D') (I : Interpretation D' V Δ X) (F : IRI) (lt : Literal)
    (h : VFA D F lt) (y : Val ⊕ X) :
    (I.ofExtension hE).FA F lt y ↔ I.FA F lt y := by
  obtain ⟨hlt, dt, hdt, hfs⟩ := h
  simp only [Interpretation.FA]
  have hls := hE.2.2.2.2.1 lt.datatype lt.lexicalForm hlt.1 hlt.2
  rw [← hls]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v, rfl, (hE.2.2.2.2.2 dt F _ hdt hfs v).1 hv⟩
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v, rfl, (hE.2.2.2.2.2 dt F _ hdt hfs v).2 hv⟩

/-! ## Section 2.1: one facet function for all datatypes -/

/-- Read literally, ( F , v )^FS must lie inside the value space of EVERY datatype of N_DT
    whose facet space contains ( F , v ). -/
theorem FS_in_all_value_spaces {Val : Type} (D : DatatypeMap Val) {d1 d2 F : IRI} {v : Val}
    (h1 : D.NDT d1) (h2 : D.NDT d2) (f1 : D.NFS d1 F v) (f2 : D.NFS d2 F v) :
    ∀ x, D.FS F v x → D.DT d1 x ∧ D.DT d2 x :=
  fun x hx => ⟨D.FS_sub d1 F v h1 f1 x hx, D.FS_sub d2 F v h2 f2 x hx⟩

/-- Hence no datatype map containing two datatypes of the OWL 2 datatype map can coincide
    with it, as soon as the OWL 2 map sends a shared facet pair of d1 to a set containing a
    value outside d2's value space (reproduces OWLSTRUCT-3 `FS_unsatisfiable`). -/
theorem no_map_coincides {Val : Type} (R : OWL2DatatypeMapRef Val) {d1 d2 F : IRI} {v x : Val}
    (hn1 : R.names d1) (hn2 : R.names d2) (hf1 : R.NFS d1 F v) (hf2 : R.NFS d2 F v)
    (hx : R.FS d1 F v x) (hnx : ¬ R.DT d2 x) :
    ¬ ∃ D : DatatypeMap Val, D.NDT d1 ∧ D.NDT d2 ∧ D.CoincidesWith R := by
  rintro ⟨D, h1, h2, hc⟩
  obtain ⟨_, c1nfs, _, _, c1fs⟩ := hc d1 h1 hn1
  obtain ⟨_, c2nfs, c2dt, _, _⟩ := hc d2 h2 hn2
  have nfs1 := (c1nfs F v).2 hf1
  have nfs2 := (c2nfs F v).2 hf2
  have fs := (c1fs F v nfs1 x).2 hx
  exact hnx ((c2dt x).1 (D.FS_sub d2 F v h2 nfs2 x fs))

/-- owl:real. -/
def owlReal : IRI := "http://www.w3.org/2002/07/owl#real"

/-- A fragment of the OWL 2 datatype map with owl:real and xsd:integer, numbers counted in
    halves (`x : Int` stands for x/2) and the facet xsd:minInclusive, indexed by datatype as
    in the Structural Specification. -/
def Rhalves : OWL2DatatypeMapRef Int where
  names d := d = owlReal ∨ d = xsdInt
  NLS _ _ := False
  NFS _ F _ := F = xsdMinInclusive
  DT d x := if d = xsdInt then x % 2 = 0 else True
  LS _ _ := 0
  FS d _ v x := (if d = xsdInt then x % 2 = 0 else True) ∧ v ≤ x

/-- With owl:real and xsd:integer, no `DatatypeMap` (with the single ⋅FS of Section 2.1)
    satisfies the requirement to coincide with the OWL 2 datatype map: 5.5 (= 11 halves)
    must be in and not in ( xsd:minInclusive , 5 )^FS. -/
theorem owl2_like_map_unsatisfiable :
    ¬ ∃ D : DatatypeMap Int, D.NDT owlReal ∧ D.NDT xsdInt ∧ D.CoincidesWith Rhalves := by
  have hne : owlReal ≠ xsdInt := by decide
  apply no_map_coincides Rhalves (F := xsdMinInclusive) (v := 10) (x := 11)
    (Or.inl rfl) (Or.inr rfl) rfl rfl
  · simp [Rhalves, hne]
  · simp [Rhalves]

end LeanSemanticWeb.Specs.OwlDirectSemantics
