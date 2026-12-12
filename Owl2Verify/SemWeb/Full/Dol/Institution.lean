/-!
  Owl2Verify.SemWeb.Full.Dol.Institution

  DOL 1.0, clause 10.2 "Theoretical Foundations of the DOL Semantics" and the start of 10.3:
  satisfaction systems (Definition 1), institutions (Definition 2), theories and theory
  morphisms (Definitions 5, 6), institution comorphisms (Definition 7) with the properties
  faithful / model-expansive / (weakly) exact / subinstitution / inclusion, the institution of
  theories (Definition 8), theoroidal comorphisms (Definition 9), institution morphisms
  (Definition 10), networks, compatible families, cocones and amalgamation (Definition 11),
  inclusive categories, weakly inclusive institutions, differences and symbols
  (Definitions 12-14), and the clause 4.3 notions of conservative, monomorphic, definitional,
  weakly definitional and implied extension.

  Modelling choices (see the coverage file):
  * "class of realizations" is a Lean type `Real Σ`; classes of realizations are predicates.
  * Categories are given by their morphism types with identity, composition and the category
    laws as fields; functors by their action on objects and morphisms with the functor laws.
  * The reduct functor `Real(σ)` acts on realizations; its action on realization morphisms is
    not modelled (it is never used by the semantic rules).
  * Signature equality and signature inclusion are assumed decidable (`decSig`, `decIncl`):
    the semantic rules compare signatures ("must be equal with", "Σ ⊆ Sig(O2)").
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-- Definition 1: a satisfaction system (room) `R = (Sen, M, |=)`. -/
structure SatSystem where
  Sen : Type
  Real : Type
  sat : Real → Sen → Prop

/-- Definition 2: an institution `I = (Sig, Sen, Real, |=)` with the satisfaction condition
    `M' |=Σ' σ(φ) ⇔ M'|σ |=Σ φ`. Composition `compM f g` is diagrammatic (`f ; g`). -/
structure Institution where
  Sig : Type
  Mor : Sig → Sig → Type
  idM : (S : Sig) → Mor S S
  compM : {A B C : Sig} → Mor A B → Mor B C → Mor A C
  id_comp : ∀ {A B : Sig} (f : Mor A B), compM (idM A) f = f
  comp_id : ∀ {A B : Sig} (f : Mor A B), compM f (idM B) = f
  assoc : ∀ {A B C D : Sig} (f : Mor A B) (g : Mor B C) (h : Mor C D),
    compM (compM f g) h = compM f (compM g h)
  /-- the functor `Sen : Sig → Set` -/
  Sen : Sig → Type
  senMap : {A B : Sig} → Mor A B → Sen A → Sen B
  senMap_id : ∀ {A : Sig} (φ : Sen A), senMap (idM A) φ = φ
  senMap_comp : ∀ {A B C : Sig} (f : Mor A B) (g : Mor B C) (φ : Sen A),
    senMap (compM f g) φ = senMap g (senMap f φ)
  /-- the functor `Real : Sig^op → Cat`: objects of `Real(Σ)` ... -/
  Real : Sig → Type
  /-- ... and its morphisms of realizations (homomorphisms) -/
  RHom : {S : Sig} → Real S → Real S → Type
  rid : {S : Sig} → (M : Real S) → RHom M M
  rcomp : {S : Sig} → {M1 M2 M3 : Real S} → RHom M1 M2 → RHom M2 M3 → RHom M1 M3
  rid_comp : ∀ {S : Sig} {M1 M2 : Real S} (f : RHom M1 M2), rcomp (rid M1) f = f
  rcomp_id : ∀ {S : Sig} {M1 M2 : Real S} (f : RHom M1 M2), rcomp f (rid M2) = f
  /-- the reduct functor `Real(σ) : Real(Σ') → Real(Σ)` on objects, `M'|σ` -/
  reduct : {A B : Sig} → Mor A B → Real B → Real A
  reduct_id : ∀ {A : Sig} (M : Real A), reduct (idM A) M = M
  reduct_comp : ∀ {A B C : Sig} (f : Mor A B) (g : Mor B C) (M : Real C),
    reduct (compM f g) M = reduct f (reduct g M)
  sat : {S : Sig} → Real S → Sen S → Prop
  /-- the satisfaction condition (?) -/
  satCond : ∀ {A B : Sig} (σ : Mor A B) (M : Real B) (φ : Sen A),
    sat M (senMap σ φ) ↔ sat (reduct σ M) φ

namespace Institution
variable (I : Institution)

/-- Definition 2 restricted to one signature: the room `(Sen(Σ), Real(Σ), |=Σ)`. -/
def room (S : I.Sig) : SatSystem := ⟨I.Sen S, I.Real S, I.sat⟩

/-- Definition 5: a theory `(Σ, ∆)`. -/
structure Theory where
  sig : I.Sig
  ax : I.Sen sig → Prop

variable {I}

/-- Definition 5: the class of `T`-realizations. -/
def Theory.models (T : I.Theory) (M : I.Real T.sig) : Prop := ∀ δ, T.ax δ → I.sat M δ

/-- Definition 5: "A theory (Σ, ∆) is consistent if at least one (Σ, ∆)-realization exists". -/
def Theory.consistent (T : I.Theory) : Prop := ∃ M, T.models M

/-- Definition 5: semantic entailment `∆ |= φ`. -/
def entails {S : I.Sig} (Δ : I.Sen S → Prop) (φ : I.Sen S) : Prop :=
  ∀ M : I.Real S, (∀ δ, Δ δ → I.sat M δ) → I.sat M φ

/-- Definition 5: `∆•`, the set of all Σ-sentences entailed by ∆. -/
def closure {S : I.Sig} (Δ : I.Sen S → Prop) : I.Sen S → Prop := fun φ => entails Δ φ

/-- Entailment by a class of realizations (used for model-level semantics). -/
def classEntails {S : I.Sig} (C : I.Real S → Prop) (φ : I.Sen S) : Prop :=
  ∀ M, C M → I.sat M φ

/-- The image of a sentence set along a signature morphism, `σ(∆)`. -/
def img {A B : I.Sig} (σ : I.Mor A B) (Δ : I.Sen A → Prop) : I.Sen B → Prop :=
  fun ψ => ∃ φ, Δ φ ∧ I.senMap σ φ = ψ

/-- Definition 6: a theory morphism `φ : (Σ, ∆) → (Σ', ∆')` is a signature morphism with
    `∆' |= φ(∆)`. -/
def IsTheoryMor (T T' : I.Theory) (σ : I.Mor T.sig T'.sig) : Prop :=
  ∀ φ, T.ax φ → entails T'.ax (I.senMap σ φ)

/-- `∆• ⊇ ∆`. -/
theorem sub_closure {S : I.Sig} (Δ : I.Sen S → Prop) (φ : I.Sen S) (h : Δ φ) : closure Δ φ :=
  fun _ hM => hM φ h

/-- A realization homomorphism exists (the preorder of 10.3.3.5). -/
def Le {S : I.Sig} (M1 M2 : I.Real S) : Prop := Nonempty (I.RHom M1 M2)

/-- 10.3.3.5 "M is minimal in C", in the pre-order `M1 ≤ M2` iff there is a homomorphism. -/
def IsMinimal {S : I.Sig} (C : I.Real S → Prop) (M : I.Real S) : Prop :=
  C M ∧ ∀ M', C M' → Le M' M → Le M M'

/-- 10.3.3.6 "M is maximal in C". -/
def IsMaximal {S : I.Sig} (C : I.Real S → Prop) (M : I.Real S) : Prop :=
  C M ∧ ∀ M', C M' → Le M M' → Le M' M

/-- 10.3.3.5 / P.1.1 "M is initial in C": exactly one homomorphism into each member. -/
def IsInitial {S : I.Sig} (C : I.Real S → Prop) (M : I.Real S) : Prop :=
  C M ∧ ∀ M', C M' → ∃ h : I.RHom M M', ∀ h' : I.RHom M M', h' = h

/-- 10.3.3.5 / P.1.1 "M is terminal in C". -/
def IsTerminal {S : I.Sig} (C : I.Real S → Prop) (M : I.Real S) : Prop :=
  C M ∧ ∀ M', C M' → ∃ h : I.RHom M' M, ∀ h' : I.RHom M' M, h' = h

/-- Isomorphism of realizations (P.1: inverse homomorphisms). -/
def Iso {S : I.Sig} (M1 M2 : I.Real S) : Prop :=
  ∃ (f : I.RHom M1 M2) (g : I.RHom M2 M1), I.rcomp f g = I.rid M1 ∧ I.rcomp g f = I.rid M2

end Institution

/-! ## Definitions 7-10: comorphisms and morphisms -/

/-- Definition 7: an institution comorphism `(Φ, α, β) : I → J` with naturality of α and β and
    the satisfaction condition `M' |=J Φ(Σ) αΣ(φ) ⇔ βΣ(M') |=I Σ φ`. -/
structure Comorphism (I J : Institution) where
  Φ : I.Sig → J.Sig
  Φm : {A B : I.Sig} → I.Mor A B → J.Mor (Φ A) (Φ B)
  Φm_id : ∀ (A : I.Sig), Φm (I.idM A) = J.idM (Φ A)
  Φm_comp : ∀ {A B C : I.Sig} (f : I.Mor A B) (g : I.Mor B C),
    Φm (I.compM f g) = J.compM (Φm f) (Φm g)
  α : (S : I.Sig) → I.Sen S → J.Sen (Φ S)
  α_nat : ∀ {A B : I.Sig} (σ : I.Mor A B) (φ : I.Sen A),
    α B (I.senMap σ φ) = J.senMap (Φm σ) (α A φ)
  β : (S : I.Sig) → J.Real (Φ S) → I.Real S
  β_nat : ∀ {A B : I.Sig} (σ : I.Mor A B) (M : J.Real (Φ B)),
    β A (J.reduct (Φm σ) M) = I.reduct σ (β B M)
  sat : ∀ (S : I.Sig) (φ : I.Sen S) (M : J.Real (Φ S)), J.sat M (α S φ) ↔ I.sat (β S M) φ

namespace Comorphism
variable {I J K : Institution}

/-- The identity comorphism (10.3.3.10 "the identity comorphism of the current logic"). -/
def id (I : Institution) : Comorphism I I where
  Φ := fun S => S
  Φm := fun f => f
  Φm_id := fun _ => rfl
  Φm_comp := fun _ _ => rfl
  α := fun _ φ => φ
  α_nat := fun _ _ => rfl
  β := fun _ M => M
  β_nat := fun _ _ => rfl
  sat := fun _ _ _ => Iff.rfl

/-- Composition `ρ1 ; ρ2` of comorphisms (10.3.3.11 "(Φ, α, β) = ρ1; ρ2; ...; ρn"). -/
def comp (ρ1 : Comorphism I J) (ρ2 : Comorphism J K) : Comorphism I K where
  Φ := fun S => ρ2.Φ (ρ1.Φ S)
  Φm := fun f => ρ2.Φm (ρ1.Φm f)
  Φm_id := fun A => by simp only [ρ1.Φm_id, ρ2.Φm_id]
  Φm_comp := fun f g => by simp only [ρ1.Φm_comp, ρ2.Φm_comp]
  α := fun S φ => ρ2.α (ρ1.Φ S) (ρ1.α S φ)
  α_nat := fun σ φ => by simp only [ρ1.α_nat, ρ2.α_nat]
  β := fun S M => ρ1.β S (ρ2.β (ρ1.Φ S) M)
  β_nat := fun σ M => by simp only [ρ2.β_nat, ρ1.β_nat]
  sat := fun S φ M => (ρ2.sat _ _ _).trans (ρ1.sat _ _ _)

/-- 10.2 "faithful if logical consequence is preserved and reflected along the comorphism:
    Γ |=I φ ⇔ α(Γ) |=J α(φ)". -/
def Faithful (ρ : Comorphism I J) : Prop :=
  ∀ (S : I.Sig) (Γ : I.Sen S → Prop) (φ : I.Sen S),
    Institution.entails (I := I) Γ φ ↔ Institution.entails (I := J) (fun ψ => ∃ γ, Γ γ ∧ ρ.α S γ = ψ) (ρ.α S φ)

/-- 10.2 "model-expansive if each βΣ is surjective". -/
def ModelExpansive (ρ : Comorphism I J) : Prop :=
  ∀ (S : I.Sig) (M : I.Real S), ∃ M', ρ.β S M' = M

/-- 10.2 weak amalgamation of the naturality square of β for `σ : Σ1 → Σ2`. -/
def WeakAmalg (ρ : Comorphism I J) {A B : I.Sig} (σ : I.Mor A B) : Prop :=
  ∀ (M2 : I.Real B) (M1' : J.Real (ρ.Φ A)), I.reduct σ M2 = ρ.β A M1' →
    ∃ M2' : J.Real (ρ.Φ B), ρ.β B M2' = M2 ∧ J.reduct (ρ.Φm σ) M2' = M1'

/-- 10.2 "weakly exact": every naturality square admits weak amalgamation. -/
def WeaklyExact (ρ : Comorphism I J) : Prop := ∀ {A B : I.Sig} (σ : I.Mor A B), ρ.WeakAmalg σ

/-- 10.2 "exact": every naturality square admits (unique) amalgamation. -/
def Exact (ρ : Comorphism I J) : Prop :=
  ∀ {A B : I.Sig} (σ : I.Mor A B) (M2 : I.Real B) (M1' : J.Real (ρ.Φ A)),
    I.reduct σ M2 = ρ.β A M1' →
    ∃ M2' : J.Real (ρ.Φ B), (ρ.β B M2' = M2 ∧ J.reduct (ρ.Φm σ) M2' = M1') ∧
      ∀ N, ρ.β B N = M2 ∧ J.reduct (ρ.Φm σ) N = M1' → N = M2'

/-- 10.2 "a subinstitution comorphism if Φ is an embedding, each αΣ is injective and each βΣ is
    bijective" (embedding: injective on objects and on morphisms). -/
def Subinstitution (ρ : Comorphism I J) : Prop :=
  (∀ A B, ρ.Φ A = ρ.Φ B → A = B) ∧
  (∀ {A B : I.Sig} (f g : I.Mor A B), ρ.Φm f = ρ.Φm g → f = g) ∧
  (∀ S (φ ψ : I.Sen S), ρ.α S φ = ρ.α S ψ → φ = ψ) ∧
  (∀ S, (∀ M N, ρ.β S M = ρ.β S N → M = N) ∧ ∀ M, ∃ M', ρ.β S M' = M)

/-- 10.2 "It is known that ... each model-expansive comorphism is also faithful" (proved here). -/
theorem modelExpansive_faithful (ρ : Comorphism I J) (h : ρ.ModelExpansive) : ρ.Faithful := by
  intro S Γ φ
  constructor
  · intro hent M' hM'
    rw [ρ.sat]
    apply hent
    intro γ hγ
    rw [← ρ.sat]
    exact hM' _ ⟨γ, hγ, rfl⟩
  · intro hent M hM
    obtain ⟨M', rfl⟩ := h S M
    rw [← ρ.sat]
    apply hent
    rintro ψ ⟨γ, hγ, rfl⟩
    rw [ρ.sat]
    exact hM γ hγ

/-- 10.2 "each subinstitution comorphism is model-expansive" (proved here). -/
theorem subinstitution_modelExpansive (ρ : Comorphism I J) (h : ρ.Subinstitution) :
    ρ.ModelExpansive := fun S M => (h.2.2.2 S).2 M

end Comorphism

/-- 10.2 "an inclusion comorphism if Φ and each αΣ are inclusions, and each βΣ is the identity":
    here, between two institutions with the same signature, sentence and realization types,
    the comorphism acts as the identity on all three. -/
def Comorphism.IsInclusion {I : Institution} (ρ : Comorphism I I) : Prop :=
  (∀ S, ρ.Φ S = S) ∧ ∀ S φ, HEq (ρ.α S φ) φ

/-- Definition 10: an institution morphism `(Φ, α, β) : I → J` with
    `β : RealI ⇒ RealJ ∘ Φ^op`, `α : SenJ ∘ Φ ⇒ SenI` and `M |=I Σ αΣ(φ) ⇔ βΣ(M) |=J Φ(Σ) φ`. -/
structure InstMorphism (I J : Institution) where
  Φ : I.Sig → J.Sig
  Φm : {A B : I.Sig} → I.Mor A B → J.Mor (Φ A) (Φ B)
  Φm_id : ∀ (A : I.Sig), Φm (I.idM A) = J.idM (Φ A)
  Φm_comp : ∀ {A B C : I.Sig} (f : I.Mor A B) (g : I.Mor B C),
    Φm (I.compM f g) = J.compM (Φm f) (Φm g)
  α : (S : I.Sig) → J.Sen (Φ S) → I.Sen S
  α_nat : ∀ {A B : I.Sig} (σ : I.Mor A B) (φ : J.Sen (Φ A)),
    α B (J.senMap (Φm σ) φ) = I.senMap σ (α A φ)
  β : (S : I.Sig) → I.Real S → J.Real (Φ S)
  β_nat : ∀ {A B : I.Sig} (σ : I.Mor A B) (M : I.Real B),
    β A (I.reduct σ M) = J.reduct (Φm σ) (β B M)
  sat : ∀ (S : I.Sig) (φ : J.Sen (Φ S)) (M : I.Real S), I.sat M (α S φ) ↔ J.sat (β S M) φ

namespace InstMorphism
variable {I J K : Institution}

/-- The identity institution morphism (10.3.3.12, 10.3.3.16). -/
def id (I : Institution) : InstMorphism I I where
  Φ := fun S => S
  Φm := fun f => f
  Φm_id := fun _ => rfl
  Φm_comp := fun _ _ => rfl
  α := fun _ φ => φ
  α_nat := fun _ _ => rfl
  β := fun _ M => M
  β_nat := fun _ _ => rfl
  sat := fun _ _ _ => Iff.rfl

/-- Composition of institution morphisms. -/
def comp (ρ1 : InstMorphism I J) (ρ2 : InstMorphism J K) : InstMorphism I K where
  Φ := fun S => ρ2.Φ (ρ1.Φ S)
  Φm := fun f => ρ2.Φm (ρ1.Φm f)
  Φm_id := fun A => by simp only [ρ1.Φm_id, ρ2.Φm_id]
  Φm_comp := fun f g => by simp only [ρ1.Φm_comp, ρ2.Φm_comp]
  α := fun S φ => ρ1.α S (ρ2.α (ρ1.Φ S) φ)
  α_nat := fun σ φ => by simp only [ρ2.α_nat, ρ1.α_nat]
  β := fun S M => ρ2.β (ρ1.Φ S) (ρ1.β S M)
  β_nat := fun σ M => by simp only [ρ1.β_nat, ρ2.β_nat]
  sat := fun S φ M => (ρ1.sat _ _ _).trans (ρ2.sat _ _ _)

end InstMorphism

/-! ## Definition 8-9: the institution of theories, theoroidal comorphisms -/

/-- Definition 8: the institution `I^th` of theories of `I`: signatures are theories, morphisms
    theory morphisms, sentences those of the underlying signature, realizations the models of the
    theory. -/
def Institution.th (I : Institution) : Institution where
  Sig := I.Theory
  Mor := fun T T' => { σ : I.Mor T.sig T'.sig // I.IsTheoryMor T T' σ }
  idM := fun T => ⟨I.idM T.sig, fun φ h M hM => by rw [I.senMap_id]; exact hM φ h⟩
  compM := fun {A B C} f g => ⟨I.compM f.1 g.1, fun φ h M hM => by
    rw [I.senMap_comp, I.satCond]
    apply f.2 φ h
    intro δ hδ
    rw [← I.satCond]
    exact g.2 δ hδ M hM⟩
  id_comp := fun f => Subtype.ext (I.id_comp f.1)
  comp_id := fun f => Subtype.ext (I.comp_id f.1)
  assoc := fun f g h => Subtype.ext (I.assoc f.1 g.1 h.1)
  Sen := fun T => I.Sen T.sig
  senMap := fun σ φ => I.senMap σ.1 φ
  senMap_id := fun φ => I.senMap_id φ
  senMap_comp := fun f g φ => I.senMap_comp f.1 g.1 φ
  Real := fun T => { M : I.Real T.sig // T.models M }
  RHom := fun M1 M2 => I.RHom M1.1 M2.1
  rid := fun M => I.rid M.1
  rcomp := fun f g => I.rcomp f g
  rid_comp := fun f => I.rid_comp f
  rcomp_id := fun f => I.rcomp_id f
  reduct := fun {A B} σ M => ⟨I.reduct σ.1 M.1, fun δ hδ => by
    rw [← I.satCond]
    exact σ.2 δ hδ M.1 M.2⟩
  reduct_id := fun M => Subtype.ext (I.reduct_id M.1)
  reduct_comp := fun f g M => Subtype.ext (I.reduct_comp f.1 g.1 M.1)
  sat := fun M φ => I.sat M.1 φ
  satCond := fun σ M φ => I.satCond σ.1 M.1 φ

/-- Definition 9: a theoroidal institution comorphism from `I` to `J` is a comorphism from `I`
    to `J^th`. -/
abbrev TheoroidalComorphism (I J : Institution) := Comorphism I J.th

/-! ## Definition 11: networks, compatible families, amalgamation -/

/-- A network (diagram) `D : J → Sig` over a finite shape: nodes, and edges `e : p → q` labelled
    with signature morphisms `D(e) : D(p) → D(q)`. -/
structure SigNetwork (I : Institution) where
  Node : Type
  obj : Node → I.Sig
  edges : List (Σ p q : Node, I.Mor (obj p) (obj q))

namespace SigNetwork
variable {I : Institution} (D : SigNetwork I)

/-- Definition 11: a family of realizations `{Mp}` is consistent (compatible) with `D` if for
    each edge `e : p → q`, `Mp = Mq|D(e)` (`Mod(D(p))` is all of `Real(D(p))` for a network of
    signatures). -/
def Compatible (M : (p : D.Node) → I.Real (D.obj p)) : Prop :=
  ∀ e ∈ D.edges, M e.1 = I.reduct e.2.2 (M e.2.1)

/-- A cocone `(Σ, (μj))` over `D`. -/
structure Cocone where
  apex : I.Sig
  μ : (p : D.Node) → I.Mor (D.obj p) apex
  comm : ∀ e ∈ D.edges, I.compM e.2.2 (μ e.2.1) = μ e.1

variable {D}

/-- Definition 11: an amalgamation of a compatible family: `M |μj = Mj` for all j. -/
def IsAmalgamation (c : D.Cocone) (M : (p : D.Node) → I.Real (D.obj p)) (A : I.Real c.apex) :
    Prop := ∀ p, I.reduct (c.μ p) A = M p

/-- Definition 11: the cocone is weakly amalgamable (on realizations). -/
def WeaklyAmalgamable (c : D.Cocone) : Prop :=
  ∀ M, D.Compatible M → ∃ A, IsAmalgamation c M A

/-- Definition 11: the cocone is amalgamable (the amalgamation is unique). -/
def Amalgamable (c : D.Cocone) : Prop :=
  ∀ M, D.Compatible M → ∃ A, IsAmalgamation c M A ∧ ∀ B, IsAmalgamation c M B → B = A

/-- P.1.1: a cocone is a colimit if it factors uniquely through every other cocone. -/
def IsColimit (c : D.Cocone) : Prop :=
  ∀ c' : D.Cocone, ∃ u : I.Mor c.apex c'.apex,
    (∀ p, I.compM (c.μ p) u = c'.μ p) ∧
    ∀ v : I.Mor c.apex c'.apex, (∀ p, I.compM (c.μ p) v = c'.μ p) → v = u

/-- The amalgamation of a compatible family satisfies compatibility (cocone commutation). -/
theorem amalgamation_compatible (c : D.Cocone) (M : (p : D.Node) → I.Real (D.obj p))
    (A : I.Real c.apex) (h : IsAmalgamation c M A) : D.Compatible M := by
  intro e he
  rw [← h e.1, ← h e.2.1, ← I.reduct_comp, c.comm e he]

end SigNetwork

/-- Definition 11: `I` admits (weak) amalgamation if colimit cocones are (weakly) amalgamable. -/
def Institution.AdmitsWeakAmalgamation (I : Institution) : Prop :=
  ∀ (D : SigNetwork I) (c : D.Cocone), SigNetwork.IsColimit c → SigNetwork.WeaklyAmalgamable c

/-! ## Definitions 12-14: inclusive categories, weakly inclusive institutions, symbols -/

/-- Definitions 12-14 and the requirements of 10.3 on each institution of a heterogeneous logical
    environment: a broad subcategory of inclusions forming a partial order with least element
    `∅`, intersection and union (greatest lower / least upper bounds), inclusive sentence functor
    (sentence translation along inclusions is injective), differences, a symbol functor `|_|`
    that preserves inclusions and is faithful, decidability of signature equality and inclusion,
    and the trivial signature with a unique morphism to every signature. The pushout properties of
    Definitions 12 and 13 are not modelled. -/
structure Inclusive (I : Institution) where
  incl : I.Sig → I.Sig → Prop
  incl_refl : ∀ A, incl A A
  incl_trans : ∀ {A B C}, incl A B → incl B C → incl A C
  incl_antisymm : ∀ {A B}, incl A B → incl B A → A = B
  inclMor : {A B : I.Sig} → incl A B → I.Mor A B
  inclMor_refl : ∀ A, inclMor (incl_refl A) = I.idM A
  inclMor_trans : ∀ {A B C} (h1 : incl A B) (h2 : incl B C),
    inclMor (incl_trans h1 h2) = I.compM (inclMor h1) (inclMor h2)
  empty : I.Sig
  empty_least : ∀ A, incl empty A
  emptyMor_unique : ∀ {A} (f g : I.Mor empty A), f = g
  inter : I.Sig → I.Sig → I.Sig
  inter_lb1 : ∀ A B, incl (inter A B) A
  inter_lb2 : ∀ A B, incl (inter A B) B
  inter_glb : ∀ {A B C}, incl C A → incl C B → incl C (inter A B)
  union : I.Sig → I.Sig → I.Sig
  union_ub1 : ∀ A B, incl A (union A B)
  union_ub2 : ∀ A B, incl B (union A B)
  union_lub : ∀ {A B C}, incl A C → incl B C → incl (union A B) C
  senIncl_inj : ∀ {A B} (h : incl A B) (φ ψ : I.Sen A),
    I.senMap (inclMor h) φ = I.senMap (inclMor h) ψ → φ = ψ
  /-- 10.3 "I has differences": the greatest Σ with Σ ⊆ Σ1 and Σ ∩ Σ2 = ∅ is `Σ1 \ Σ2` -/
  diff : I.Sig → I.Sig → I.Sig
  diff_sub : ∀ A B, incl (diff A B) A
  diff_disj : ∀ A B, inter (diff A B) B = empty
  diff_greatest : ∀ {A B C}, incl C A → inter C B = empty → incl C (diff A B)
  /-- Definition 14: the symbol functor `|_| : Sig → Set` -/
  Sym : Type
  decSym : DecidableEq Sym
  syms : I.Sig → Sym → Prop
  symMap : {A B : I.Sig} → I.Mor A B → Sym → Sym
  symMap_mem : ∀ {A B} (σ : I.Mor A B) s, syms A s → syms B (symMap σ s)
  syms_incl : ∀ {A B} (_ : incl A B) s, syms A s → syms B s
  symMap_incl : ∀ {A B} (h : incl A B) s, syms A s → symMap (inclMor h) s = s
  symMap_faithful : ∀ {A B} (f g : I.Mor A B), (∀ s, syms A s → symMap f s = symMap g s) → f = g
  decSig : DecidableEq I.Sig
  decIncl : ∀ A B, Decidable (incl A B)

instance Inclusive.instDecIncl {I : Institution} (X : Inclusive I) (A B : I.Sig) :
    Decidable (X.incl A B) := X.decIncl A B

/-! ## Clause 4.3: kinds of extension (model-level, along a signature morphism) -/

namespace Institution
variable {I : Institution}

/-- 4.3 "model-theoretic conservative extension ... if each realization of O1 can be expanded to a
    realization of O2". `C1`, `C2` are the realization classes, `σ` the extension morphism. -/
def ModelConservative {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop)
    (C2 : I.Real B → Prop) : Prop :=
  ∀ M1, C1 M1 → ∃ M2, C2 M2 ∧ I.reduct σ M2 = M1

/-- 4.3 "consequence-theoretic conservative extension ... if all properties formulated in the
    signature of O1 hold for O1 whenever they hold for O2". -/
def ConsequenceConservative {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop)
    (C2 : I.Real B → Prop) : Prop :=
  ∀ φ, classEntails C2 (I.senMap σ φ) → classEntails C1 φ

/-- 4.3 "monomorphic extension ... each realization of O1 can be expanded to a realization of O2
    that is unique up to isomorphism". -/
def Monomorphic {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop) (C2 : I.Real B → Prop) :
    Prop :=
  ∀ M1, C1 M1 → ∃ M2, (C2 M2 ∧ I.reduct σ M2 = M1) ∧
    ∀ N, C2 N ∧ I.reduct σ N = M1 → Iso N M2

/-- 4.3 "definitional extension ... each realization of O1 can be uniquely expanded". -/
def Definitional {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop) (C2 : I.Real B → Prop) :
    Prop :=
  ∀ M1, C1 M1 → ∃ M2, (C2 M2 ∧ I.reduct σ M2 = M1) ∧ ∀ N, C2 N ∧ I.reduct σ N = M1 → N = M2

/-- 4.3 "weak definitional extension ... each realization of O1 can be expanded to at most one". -/
def WeaklyDefinitional {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop)
    (C2 : I.Real B → Prop) : Prop :=
  ∀ M1, C1 M1 → ∀ N N', C2 N → C2 N' → I.reduct σ N = M1 → I.reduct σ N' = M1 → N = N'

/-- 4.3 "Each model-theoretic conservative extension is also a consequence-theoretic one". -/
theorem modelConservative_consequenceConservative {A B : I.Sig} (σ : I.Mor A B)
    (C1 : I.Real A → Prop) (C2 : I.Real B → Prop) (h : ModelConservative σ C1 C2) :
    ConsequenceConservative σ C1 C2 := by
  intro φ hφ M1 hM1
  obtain ⟨M2, hM2, rfl⟩ := h M1 hM1
  rw [← I.satCond]
  exact hφ M2 hM2

/-- 4.3 "An extension is definitional if and only if it is both weakly definitional and
    model-theoretically conservative". -/
theorem definitional_iff {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop)
    (C2 : I.Real B → Prop) :
    Definitional σ C1 C2 ↔ WeaklyDefinitional σ C1 C2 ∧ ModelConservative σ C1 C2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro M1 hM1 N N' hN hN' hr hr'
      obtain ⟨M2, _, hu⟩ := h M1 hM1
      rw [hu N ⟨hN, hr⟩, hu N' ⟨hN', hr'⟩]
    · intro M1 hM1
      obtain ⟨M2, hM2, _⟩ := h M1 hM1
      exact ⟨M2, hM2⟩
  · rintro ⟨hw, hm⟩ M1 hM1
    obtain ⟨M2, hM2, hr⟩ := hm M1 hM1
    exact ⟨M2, ⟨hM2, hr⟩, fun N ⟨hN, hrN⟩ => hw M1 hM1 N M2 hN hM2 hrN hr⟩

/-- 4.3 "Each definitional extension is also a monomorphic extension". -/
theorem definitional_monomorphic {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop)
    (C2 : I.Real B → Prop) (h : Definitional σ C1 C2) : Monomorphic σ C1 C2 := by
  intro M1 hM1
  obtain ⟨M2, hM2, hu⟩ := h M1 hM1
  refine ⟨M2, hM2, fun N hN => ?_⟩
  rw [hu N hN]
  exact ⟨I.rid M2, I.rid M2, I.rid_comp _, I.rid_comp _⟩

/-- 4.3 "Each monomorphic extension is also a model-theoretic conservative extension". -/
theorem monomorphic_modelConservative {A B : I.Sig} (σ : I.Mor A B) (C1 : I.Real A → Prop)
    (C2 : I.Real B → Prop) (h : Monomorphic σ C1 C2) : ModelConservative σ C1 C2 := by
  intro M1 hM1
  obtain ⟨M2, hM2, _⟩ := h M1 hM1
  exact ⟨M2, hM2⟩

/-- 4.3 "implied extension: model-theoretic conservative extension that does not introduce new
    non-logical symbols" (`σ` is then the identity). -/
def Implied {A : I.Sig} (C1 C2 : I.Real A → Prop) : Prop :=
  ModelConservative (I.idM A) C1 C2 ∧ ∀ M, C2 M → C1 M

/-- 4.3 "O2 is an implied extension of O1 if and only if the class of realizations of O2 is the
    class of realizations of O1". -/
theorem implied_iff {A : I.Sig} (C1 C2 : I.Real A → Prop) :
    Implied C1 C2 ↔ ∀ M, C1 M ↔ C2 M := by
  constructor
  · rintro ⟨hm, hs⟩ M
    refine ⟨fun h1 => ?_, hs M⟩
    obtain ⟨M2, hM2, hr⟩ := hm M h1
    rw [I.reduct_id] at hr
    exact hr ▸ hM2
  · intro h
    refine ⟨fun M1 hM1 => ⟨M1, (h M1).1 hM1, I.reduct_id M1⟩, fun M hM => (h M).2 hM⟩

/-- 4.3 "satisfiability: property of an OMS expressing that it is satisfied by at least one
    realization". -/
def Satisfiable {A : I.Sig} (C : I.Real A → Prop) : Prop := ∃ M, C M

/-- 4.3 "consistency: ... not every sentence follows from the OMS". -/
def Consistent {A : I.Sig} (C : I.Real A → Prop) : Prop := ∃ φ, ¬ classEntails C φ

/-- 4.3 "Any satisfiable OMS is consistent" — holds whenever some sentence is unsatisfiable in
    every realization (e.g. a falsum); stated with that hypothesis. -/
theorem satisfiable_consistent {A : I.Sig} (C : I.Real A → Prop) (bot : I.Sen A)
    (hbot : ∀ M, ¬ I.sat M bot) (h : Satisfiable C) : Consistent C := by
  obtain ⟨M, hM⟩ := h
  exact ⟨bot, fun hc => hbot M (hc M hM)⟩

end Institution

end Owl2Verify.SemWeb.Full.Dol
