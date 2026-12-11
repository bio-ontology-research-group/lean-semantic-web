import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Complete

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Appendices

  RDF 1.1 Semantics, part 8 (completion pass, December 2026): the informative but formal
  appendices A, B and C.
  * Appendix A: soundness of the first (legal RDF, rdfD1) procedure; the legal-RDF closure and
    a proof that it is incomplete (the document's second example); the RDF completeness
    statement refuted (earlier audit RS-2, reproduced); the "tautologies" sentence refuted;
    "The closures are finite" proved.
  * Appendix B: finite interpretations: for simple entailment, interpretations whose universe
    has at most N+B+1 elements give the same entailments (proved).
  * Appendix C / Section 5.3: "if E is lean and E' is a proper instance of E, then E does not
    simply entail E'" proved for finite E.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Finite-list helpers -/

/-- Removing duplicates (keeps the last occurrence). -/
def dedupL {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: r => if a ∈ dedupL r then dedupL r else a :: dedupL r

theorem mem_dedupL {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedupL l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: r => by
    simp only [dedupL]
    split
    · rename_i h
      rw [mem_dedupL, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h'); · exact mem_dedupL.1 h
        · exact h'
    · rw [List.mem_cons, List.mem_cons, mem_dedupL]

theorem nodup_dedupL {α : Type} [DecidableEq α] : ∀ (l : List α), (dedupL l).Nodup
  | [] => List.nodup_nil
  | a :: r => by
    simp only [dedupL]
    split
    · exact nodup_dedupL r
    · rename_i h; exact List.nodup_cons.2 ⟨h, nodup_dedupL r⟩

/-- Pigeonhole: a duplicate-free list contained in another is not longer. -/
theorem nodup_sub_length {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: r, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hr : ∀ x ∈ r, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hnd.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx))
    have h1 := nodup_sub_length r (l2.erase a) hnd.2 hr
    rw [List.length_erase_of_mem ha] at h1
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- A duplicate-free list contained in a list that is not longer contains all of it. -/
theorem nodup_sub_full {α : Type} [DecidableEq α] (l1 l2 : List α) (hnd : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (hlen : l2.length ≤ l1.length) : ∀ x ∈ l2, x ∈ l1 := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have h2 : ∀ y ∈ l1, y ∈ l2.erase x := fun y hy =>
    (List.mem_erase_of_ne (fun (e : y = x) => hn (e ▸ hy))).2 (hsub y hy)
  have h3 := nodup_sub_length l1 _ hnd h2
  rw [List.length_erase_of_mem hx] at h3
  have : 0 < l2.length := List.length_pos_of_mem hx
  omega

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: r, hf, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hnd.2⟩
    intro hm
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    have := hf x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) e
    exact hnd.1 (this ▸ hx)

/-- The terms at the positions of the triples of a finite graph. -/
def termsOfL (L : List Triple) : List Term := L.flatMap fun t => [t.s, t.p, t.o]

theorem mem_termsOfL {L : List Triple} {x : Term} :
    x ∈ termsOfL L ↔ ∃ t ∈ L, x = t.s ∨ x = t.p ∨ x = t.o := by
  simp [termsOfL, List.mem_flatMap]

theorem termsOfL_append (G E : List Triple) : termsOfL (G ++ E) = termsOfL G ++ termsOfL E := by
  simp [termsOfL, List.flatMap_append]

/-! ## Appendix A: soundness of the first procedure (legal RDF, rule rdfD1) -/

section rclosure

variable {T : DatatypeTheory}

open Classical in
/-- The value given to the blank node `bn l` that rdfD1 allocates to literal `l`: the
    denotation of `l` (or `r` when `l` denotes nothing); other blank nodes keep A. -/
noncomputable def bnVal (I : SimpleInterp) (bn : Literal → Nat) (A : Nat → I.U) (r : I.U)
    (b : Nat) : I.U :=
  if h : ∃ l, bn l = b then (match I.IL (Classical.choose h) with | some u => u | none => r)
  else A b

theorem bnVal_bn (I : SimpleInterp) (bn : Literal → Nat) (hinj : ∀ l l', bn l = bn l' → l = l')
    (A : Nat → I.U) (r : I.U) (l : Literal) :
    bnVal I bn A r (bn l) = (match I.IL l with | some u => u | none => r) := by
  have h : ∃ l', bn l' = bn l := ⟨l, rfl⟩
  have e : Classical.choose h = l := hinj _ _ (Classical.choose_spec h)
  simp only [bnVal, dif_pos h, e]

theorem bnVal_other (I : SimpleInterp) (bn : Literal → Nat) (A : Nat → I.U) (r : I.U) (b : Nat)
    (h : ∀ l, bn l ≠ b) : bnVal I bn A r b = A b := by
  have : ¬ ∃ l, bn l = b := fun ⟨l, e⟩ => h l e
  simp only [bnVal, dif_neg this]

theorem bnVal_IR (I : SimpleInterp) (bn : Literal → Nat) (A : Nat → I.U) (r : I.U)
    (hA : ∀ b, I.IR (A b)) (hr : I.IR r) (b : Nat) : I.IR (bnVal I bn A r b) := by
  unfold bnVal
  split
  · split
    · rename_i u hu; exact I.IL_range _ _ hu
    · exact hr
  · exact hA b

theorem SimpleInterp.plus_congr (I : SimpleInterp) {A A' : Nat → I.U} (x : Term)
    (h : ∀ b, x = .bnode b → A b = A' b) : I.plus A x = I.plus A' x := by
  cases x with
  | bnode b => show some (A b) = some (A' b); rw [h b rfl]
  | _ => rfl

theorem SimpleInterp.trueUnder_congr (I : SimpleInterp) {A A' : Nat → I.U} (t : Triple)
    (h : ∀ b, t.hasNat b → A b = A' b) (ht : I.TrueUnder (I.plus A) t) :
    I.TrueUnder (I.plus A') t := by
  obtain ⟨s, p, o, hs, hp, ho, hip, he⟩ := ht
  refine ⟨s, p, o, ?_, ?_, ?_, hip, he⟩
  · rw [← I.plus_congr t.s (fun b e => h b (Or.inl e))]; exact hs
  · rw [← I.plus_congr t.p (fun b e => h b (Or.inr (Or.inl e)))]; exact hp
  · rw [← I.plus_congr t.o (fun b e => h b (Or.inr (Or.inr e)))]; exact ho

/-- The literal's value is the value of its allocated blank node. -/
theorem plus_bn (I : SimpleInterp) (bn : Literal → Nat) (hinj : ∀ l l', bn l = bn l' → l = l')
    (A : Nat → I.U) (r : I.U) (l : Literal) (o : I.U) (ho : I.IL l = some o) :
    I.plus (bnVal I bn A r) (.bnode (bn l)) = some o := by
  show some (bnVal I bn A r (bn l)) = some o
  rw [bnVal_bn I bn hinj, ho]

/-- Appendix A: "This process is clearly correct", for the first procedure (RDF rules with
    rdfD1): every triple of `RClosure false bn S E` is true under [I+A'] whenever S is true
    under [I+A], provided the allocated blank nodes are distinct (`bn` injective) and do not
    occur in S. -/
theorem rclosure_rdf_sound (I : RdfInterp T D_rdf) (A : Nat → I.U) (r : I.U) (bn : Literal → Nat)
    (hinj : ∀ l l', bn l = bn l' → l = l') (S E : Graph) (hfresh : ∀ l, ¬ S.bnodes (bn l))
    (hS : ∀ t, S t → I.TrueUnder (I.plus A) t) :
    ∀ t, RClosure false bn S E t → I.TrueUnder (I.plus (bnVal I.toSimpleInterp bn A r)) t := by
  have hvi : ∀ i, I.plus (bnVal I.toSimpleInterp bn A r) (.iri i) = some (I.IS i) := fun _ => rfl
  intro t h
  induction h with
  | src h =>
    refine I.trueUnder_congr _ (fun b hb => ?_) (hS _ h)
    exact (bnVal_other _ bn A r b (fun l e => hfresh l (e ▸ ⟨_, h, hb⟩))).symm
  | axRdf h => exact ground_true_plus _ _ (rdfAxiomsBase_ground h) (I.axioms _ (Or.inl h))
  | axRdfs h => cases h
  | cmpE hn h =>
    exact ground_true_plus _ _ (list_tri_ground _ (rdfAxiomsCmp_tri _) h)
      (I.axioms _ (Or.inr ⟨_, hn.1, h⟩))
  | cmpEs h => cases h
  | rdfD1a _ _ _ ih =>
    obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := ih
    exact ⟨s, p, o, hs, hp, plus_bn _ bn hinj A r _ o ho, hip, hext⟩
  | rdfD1b _ hwf hD ih =>
    obtain ⟨s, p, o, _, _, ho, _, _⟩ := ih
    obtain ⟨h1, h2⟩ := I.lit_typed _ hwf hD o ho
    exact ⟨o, _, _, plus_bn _ bn hinj A r _ o ho, hvi _, hvi _, h1, h2⟩
  | rdfD2 _ ih => exact rdfD2_sound I _ hvi _ _ _ ih
  | rdfs1 h => cases h
  | rdfs2 h => cases h
  | rdfs3 h => cases h
  | rdfs4a h => cases h
  | rdfs4b h => cases h
  | rdfs5 h => cases h
  | rdfs6 h => cases h
  | rdfs7 h => cases h
  | rdfs8 h => cases h
  | rdfs9 h => cases h
  | rdfs10 h => cases h
  | rdfs11 h => cases h
  | rdfs12 h => cases h
  | rdfs13 h => cases h

/-- The same for the RDFS version of the first procedure. -/
theorem rclosure_rdfs_sound (I : RdfsInterp T D_rdf) (A : Nat → I.U) (r : I.U)
    (bn : Literal → Nat) (hinj : ∀ l l', bn l = bn l' → l = l') (S E : Graph)
    (hfresh : ∀ l, ¬ S.bnodes (bn l)) (hS : ∀ t, S t → I.TrueUnder (I.plus A) t) :
    ∀ t, RClosure true bn S E t → I.TrueUnder (I.plus (bnVal I.toSimpleInterp bn A r)) t := by
  have hvi : ∀ i, I.plus (bnVal I.toSimpleInterp bn A r) (.iri i) = some (I.IS i) := fun _ => rfl
  intro t h
  induction h with
  | src h =>
    refine I.trueUnder_congr _ (fun b hb => ?_) (hS _ h)
    exact (bnVal_other _ bn A r b (fun l e => hfresh l (e ▸ ⟨_, h, hb⟩))).symm
  | axRdf h => exact ground_true_plus _ _ (rdfAxiomsBase_ground h) (I.axioms _ (Or.inl h))
  | axRdfs _ h =>
    exact ground_true_plus _ _ (list_tri_ground _ rdfsAxiomsBase_tri h) (I.axiomsS _ (Or.inl h))
  | cmpE hn h =>
    exact ground_true_plus _ _ (list_tri_ground _ (rdfAxiomsCmp_tri _) h)
      (I.axioms _ (Or.inr ⟨_, hn.1, h⟩))
  | cmpEs _ hn h =>
    exact ground_true_plus _ _ (list_tri_ground _ (rdfsAxiomsCmp_tri _) h)
      (I.axiomsS _ (Or.inr ⟨_, hn.1, h⟩))
  | rdfD1a _ _ _ ih =>
    obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := ih
    exact ⟨s, p, o, hs, hp, plus_bn _ bn hinj A r _ o ho, hip, hext⟩
  | rdfD1b _ hwf hD ih =>
    obtain ⟨s, p, o, _, _, ho, _, _⟩ := ih
    obtain ⟨h1, h2⟩ := I.toRdfInterp.lit_typed _ hwf hD o ho
    exact ⟨o, _, _, plus_bn _ bn hinj A r _ o ho, hvi _, hvi _, h1, h2⟩
  | rdfD2 _ ih => exact rdfD2_sound I.toRdfInterp _ hvi _ _ _ ih
  | rdfs1 _ hD => exact rdfs1_sound I _ hvi _ hD
  | rdfs2 _ _ _ ih1 ih2 => exact rdfs2_sound I _ hvi _ _ _ _ ih1 ih2
  | rdfs3 _ _ _ ih1 ih2 => exact rdfs3_sound I _ hvi _ _ _ _ ih1 ih2
  | rdfs4a _ _ ih => exact rdfs4a_sound I _ hvi _ _ _ ih
  | rdfs4b _ _ ih => exact rdfs4b_sound I _ hvi _ _ _ ih
  | rdfs5 _ _ _ ih1 ih2 => exact rdfs5_sound I _ hvi _ _ _ ih1 ih2
  | rdfs6 _ _ ih => exact rdfs6_sound I _ hvi _ ih
  | rdfs7 _ _ _ ih1 ih2 => exact rdfs7_sound I _ hvi _ _ _ _ ih1 ih2
  | rdfs8 _ _ ih => exact rdfs8_sound I _ hvi _ ih
  | rdfs9 _ _ _ ih1 ih2 => exact rdfs9_sound I _ hvi _ _ _ ih1 ih2
  | rdfs10 _ _ ih => exact rdfs10_sound I _ hvi _ ih
  | rdfs11 _ _ _ ih1 ih2 => exact rdfs11_sound I _ hvi _ _ _ ih1 ih2
  | rdfs12 _ _ ih => exact rdfs12_sound I _ hvi _ ih
  | rdfs13 _ _ ih => exact rdfs13_sound I _ hvi _ ih

/-- Appendix A, first procedure, "if it gives a positive result then indeed S does RDF
    entail E". -/
theorem rclosure_rdf_correct (bn : Literal → Nat) (hinj : ∀ l l', bn l = bn l' → l = l')
    (S E : Graph) (hfresh : ∀ l, ¬ S.bnodes (bn l)) (h : RProcedureAccepts false bn S E) :
    RdfEntails T D_rdf S E := by
  rintro I ⟨A, hA, hS⟩
  obtain ⟨r, hr⟩ := I.IR_nonempty
  exact h I.toSimpleInterp ⟨_, bnVal_IR _ bn A r hA hr,
    rclosure_rdf_sound I A r bn hinj S E hfresh hS⟩

/-- ... "S does RDFS entail E". -/
theorem rclosure_rdfs_correct (bn : Literal → Nat) (hinj : ∀ l l', bn l = bn l' → l = l')
    (S E : Graph) (hfresh : ∀ l, ¬ S.bnodes (bn l)) (h : RProcedureAccepts true bn S E) :
    RdfsEntails T D_rdf S E := by
  rintro I ⟨A, hA, hS⟩
  obtain ⟨r, hr⟩ := I.IR_nonempty
  exact h I.toSimpleInterp ⟨_, bnVal_IR _ bn A r hA hr,
    rclosure_rdfs_sound I A r bn hinj S E hfresh hS⟩

end rclosure

/-! ## Appendix A: the first procedure kept within legal RDF, and its incompleteness -/

/-- Bool tests used for the RDF well-formedness of a triple. -/
def Term.isIriB : Term → Bool
  | .iri _ => true
  | _ => false

def Term.isLitB : Term → Bool
  | .lit _ => true
  | _ => false

theorem Triple.isRdf_iff (t : Triple) : t.IsRdf ↔ t.p.isIriB = true ∧ t.s.isLitB = false := by
  obtain ⟨s, p, o⟩ := t
  constructor
  · rintro ⟨hs, i, rfl⟩
    refine ⟨rfl, ?_⟩
    rcases hs with ⟨j, rfl⟩ | ⟨b, rfl⟩ <;> rfl
  · rintro ⟨hp, hs⟩
    refine ⟨?_, ?_⟩
    · cases s with
      | iri j => exact Or.inl ⟨j, rfl⟩
      | bnode b => exact Or.inr ⟨b, rfl⟩
      | lit l => cases hs
    · cases p with
      | iri j => exact ⟨j, rfl⟩
      | _ => cases hp

/-- The first procedure of Appendix A read as staying within legal RDF ("If it is important to
    stay within legal RDF syntax, rule rdfD1 may be used instead of GrdfD1"): the patterns are
    applied only where the conclusion is an RDF triple.  rdfD1 allocates the blank node
    `bn l` to literal `l` (Observation O10). -/
inductive LegalClosure (rdfs : Bool) (bn : Literal → Nat) (S E : Graph) : Triple → Prop where
  | src {t} : S t → LegalClosure rdfs bn S E t
  | axRdf {t} : t ∈ rdfAxiomsBase → LegalClosure rdfs bn S E t
  | axRdfs {t} : rdfs = true → t ∈ rdfsAxiomsBase → LegalClosure rdfs bn S E t
  | cmpE {n t} : cmpOccurs E n → t ∈ rdfAxiomsCmp n → LegalClosure rdfs bn S E t
  | cmpEs {n t} : rdfs = true → cmpOccurs E n → t ∈ rdfsAxiomsCmp n → LegalClosure rdfs bn S E t
  | rdfD1a {x a l} : LegalClosure rdfs bn S E ⟨x, a, .lit l⟩ → l.WF → D_rdf l.dt →
      Triple.IsRdf ⟨x, a, .bnode (bn l)⟩ → LegalClosure rdfs bn S E ⟨x, a, .bnode (bn l)⟩
  | rdfD1b {x a l} : LegalClosure rdfs bn S E ⟨x, a, .lit l⟩ → l.WF → D_rdf l.dt →
      LegalClosure rdfs bn S E ⟨.bnode (bn l), .iri .type, .iri l.dt⟩
  | rdfD2 {x a y} : LegalClosure rdfs bn S E ⟨x, a, y⟩ →
      Triple.IsRdf ⟨a, .iri .type, .iri .Property⟩ →
      LegalClosure rdfs bn S E ⟨a, .iri .type, .iri .Property⟩
  | rdfs1 {a} : rdfs = true → D_rdf a →
      LegalClosure rdfs bn S E ⟨.iri a, .iri .type, .iri .Datatype⟩
  | rdfs2 {a x y z} : rdfs = true → LegalClosure rdfs bn S E ⟨a, .iri .domain, x⟩ →
      LegalClosure rdfs bn S E ⟨y, a, z⟩ → LegalClosure rdfs bn S E ⟨y, .iri .type, x⟩
  | rdfs3 {a x y z} : rdfs = true → LegalClosure rdfs bn S E ⟨a, .iri .range, x⟩ →
      LegalClosure rdfs bn S E ⟨y, a, z⟩ → Triple.IsRdf ⟨z, .iri .type, x⟩ →
      LegalClosure rdfs bn S E ⟨z, .iri .type, x⟩
  | rdfs4a {x a y} : rdfs = true → LegalClosure rdfs bn S E ⟨x, a, y⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .type, .iri .Resource⟩
  | rdfs4b {x a y} : rdfs = true → LegalClosure rdfs bn S E ⟨x, a, y⟩ →
      Triple.IsRdf ⟨y, .iri .type, .iri .Resource⟩ →
      LegalClosure rdfs bn S E ⟨y, .iri .type, .iri .Resource⟩
  | rdfs5 {x y z} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .subPropertyOf, y⟩ →
      LegalClosure rdfs bn S E ⟨y, .iri .subPropertyOf, z⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subPropertyOf, z⟩
  | rdfs6 {x} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .type, .iri .Property⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subPropertyOf, x⟩
  | rdfs7 {a b x y} : rdfs = true → LegalClosure rdfs bn S E ⟨a, .iri .subPropertyOf, b⟩ →
      LegalClosure rdfs bn S E ⟨x, a, y⟩ → Triple.IsRdf ⟨x, b, y⟩ →
      LegalClosure rdfs bn S E ⟨x, b, y⟩
  | rdfs8 {x} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .type, .iri .Class⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subClassOf, .iri .Resource⟩
  | rdfs9 {x y z} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .subClassOf, y⟩ →
      LegalClosure rdfs bn S E ⟨z, .iri .type, x⟩ → LegalClosure rdfs bn S E ⟨z, .iri .type, y⟩
  | rdfs10 {x} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .type, .iri .Class⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subClassOf, x⟩
  | rdfs11 {x y z} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .subClassOf, y⟩ →
      LegalClosure rdfs bn S E ⟨y, .iri .subClassOf, z⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subClassOf, z⟩
  | rdfs12 {x} : rdfs = true →
      LegalClosure rdfs bn S E ⟨x, .iri .type, .iri .ContainerMembershipProperty⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subPropertyOf, .iri .member⟩
  | rdfs13 {x} : rdfs = true → LegalClosure rdfs bn S E ⟨x, .iri .type, .iri .Datatype⟩ →
      LegalClosure rdfs bn S E ⟨x, .iri .subClassOf, .iri .Literal⟩

/-- The legal closure is part of the first-procedure closure `RClosure`. -/
theorem legal_sub_rclosure {rdfs : Bool} {bn : Literal → Nat} {S E : Graph} {t : Triple}
    (h : LegalClosure rdfs bn S E t) : RClosure rdfs bn S E t := by
  induction h with
  | src h => exact .src h
  | axRdf h => exact .axRdf h
  | axRdfs r h => exact .axRdfs r h
  | cmpE hn h => exact .cmpE hn h
  | cmpEs r hn h => exact .cmpEs r hn h
  | rdfD1a _ hw hD _ ih => exact .rdfD1a ih hw hD
  | rdfD1b _ hw hD ih => exact .rdfD1b ih hw hD
  | rdfD2 _ _ ih => exact .rdfD2 ih
  | rdfs1 r hD => exact .rdfs1 r hD
  | rdfs2 r _ _ ih1 ih2 => exact .rdfs2 r ih1 ih2
  | rdfs3 r _ _ _ ih1 ih2 => exact .rdfs3 r ih1 ih2
  | rdfs4a r _ ih => exact .rdfs4a r ih
  | rdfs4b r _ _ ih => exact .rdfs4b r ih
  | rdfs5 r _ _ ih1 ih2 => exact .rdfs5 r ih1 ih2
  | rdfs6 r _ ih => exact .rdfs6 r ih
  | rdfs7 r _ _ _ ih1 ih2 => exact .rdfs7 r ih1 ih2
  | rdfs8 r _ ih => exact .rdfs8 r ih
  | rdfs9 r _ _ ih1 ih2 => exact .rdfs9 r ih1 ih2
  | rdfs10 r _ ih => exact .rdfs10 r ih
  | rdfs11 r _ _ ih1 ih2 => exact .rdfs11 r ih1 ih2
  | rdfs12 r _ ih => exact .rdfs12 r ih
  | rdfs13 r _ ih => exact .rdfs13 r ih

/-- Step 4 of the first procedure, legal-RDF reading. -/
def LegalAccepts (rdfs : Bool) (bn : Literal → Nat) (S E : Graph) : Prop :=
  SimpleEntails (LegalClosure rdfs bn S E) E

/-- Appendix A: the legal procedure is correct ("if it gives a positive result then indeed S
    does RDFS entail E"). -/
theorem legal_rdfs_correct {T : DatatypeTheory} (bn : Literal → Nat)
    (hinj : ∀ l l', bn l = bn l' → l = l') (S E : Graph) (hfresh : ∀ l, ¬ S.bnodes (bn l))
    (h : LegalAccepts true bn S E) : RdfsEntails T D_rdf S E :=
  rclosure_rdfs_correct bn hinj S E hfresh
    (simpleEntails_trans (entails_subgraph (fun _ => legal_sub_rclosure)) h)

theorem legal_rdf_correct {T : DatatypeTheory} (bn : Literal → Nat)
    (hinj : ∀ l l', bn l = bn l' → l = l') (S E : Graph) (hfresh : ∀ l, ¬ S.bnodes (bn l))
    (h : LegalAccepts false bn S E) : RdfEntails T D_rdf S E :=
  rclosure_rdf_correct bn hinj S E hfresh
    (simpleEntails_trans (entails_subgraph (fun _ => legal_sub_rclosure)) h)

/-- The conclusion of the second example of Appendix A. -/
def appA_E2 : List Triple := [⟨exT "ex:d", .iri .type, exT "ex:c"⟩]

/-- An invariant of the legal RDFS closure of the second example: no triple has `ex:c` as an
    rdf:type object. -/
abbrev Inv2 (t : Triple) : Prop :=
  (t.p.isIriB = true ∧ t.s.isLitB = false) ∧
  (t.p = .iri .type → t.o ≠ exT "ex:c") ∧
  (t.p = .iri .range → t.o ≠ exT "ex:c") ∧
  (t.p = .iri .subClassOf → t.o = exT "ex:c" → t.s = exT "ex:c") ∧
  (t.p = .iri .domain → t.o = exT "ex:c" → t.s = .bnode 0) ∧
  (t.p = .iri .subPropertyOf → t.o = t.s ∨ t.o = .bnode 0 ∨ t.o = .iri .seeAlso ∨
    t.o = .iri .member)

instance (t : Triple) : Decidable (Inv2 t) := by unfold Inv2; infer_instance

theorem inv2_rdfAx : ∀ t ∈ rdfAxiomsBase, Inv2 t := by decide
theorem inv2_rdfsAx : ∀ t ∈ rdfsAxiomsBase, Inv2 t := by decide
theorem inv2_src : ∀ t ∈ appA_S2, Inv2 t := by decide

theorem appA_E2_no_cmp (n : Nat) : ¬ cmpOccurs (ofList appA_E2) n := by
  rintro ⟨_, t, ht, hn⟩
  simp only [ofList, appA_E2, List.mem_singleton] at ht; subst ht
  rcases hn with h | h | h <;> simp [Term.names, exT, exI] at h

theorem legal_inv2 (bn : Literal → Nat) {t : Triple}
    (h : LegalClosure true bn (ofList appA_S2) (ofList appA_E2) t) : Inv2 t := by
  have part1 : ∀ u : Triple, u.IsRdf → u.p.isIriB = true ∧ u.s.isLitB = false :=
    fun u hu => (Triple.isRdf_iff u).1 hu
  induction h with
  | src h => exact inv2_src _ h
  | axRdf h => exact inv2_rdfAx _ h
  | axRdfs _ h => exact inv2_rdfsAx _ h
  | cmpE hn _ => exact absurd hn (appA_E2_no_cmp _)
  | cmpEs _ hn _ => exact absurd hn (appA_E2_no_cmp _)
  | @rdfD1a x a l _ _ _ hr ih =>
    refine ⟨part1 _ hr, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
      fun _ e => (by cases e), fun hp => ?_⟩
    rcases ih.2.2.2.2.2 hp with e | e | e | e
    · have := ih.1.2; rw [← e] at this; cases this
    · cases e
    · cases e
    · cases e
  | @rdfD1b x a l _ _ hD _ =>
    refine ⟨⟨rfl, rfl⟩, fun _ e => ?_, fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
    rcases hD with h | h <;> rw [h] at e <;> cases e
  | rdfD2 _ hr _ =>
    exact ⟨part1 _ hr, fun _ e => (by cases e), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
  | rdfs1 _ _ =>
    exact ⟨⟨rfl, rfl⟩, fun _ e => (by cases e), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
  | rdfs2 _ _ _ ih1 ih2 =>
    refine ⟨⟨rfl, ?_⟩, fun _ e => ?_, fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
    · exact ih2.1.2
    · have := ih1.2.2.2.2.1 rfl e
      have h2 := ih2.1.1
      simp only at h2 this; rw [this] at h2; cases h2
  | rdfs3 _ _ _ hr ih1 _ =>
    exact ⟨part1 _ hr, fun _ e => ih1.2.2.1 rfl e, fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
  | rdfs4a _ _ ih =>
    exact ⟨⟨rfl, ih.1.2⟩, fun _ e => (by cases e), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
  | rdfs4b _ _ hr _ =>
    exact ⟨part1 _ hr, fun _ e => (by cases e), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
  | @rdfs5 x y z _ _ _ ih1 ih2 =>
    refine ⟨⟨rfl, ih1.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun _ => ?_⟩
    have h1 := ih1.2.2.2.2.2 rfl
    have h2 := ih2.2.2.2.2.2 rfl
    simp only at h1 h2 ⊢
    rcases h2 with e | e | e | e
    · rw [e]; exact h1
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  | rdfs6 _ _ ih =>
    exact ⟨⟨rfl, ih.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun _ => Or.inl rfl⟩
  | @rdfs7 a b x y _ _ _ hr ih1 ih2 =>
    rcases ih1.2.2.2.2.2 rfl with e | e | e | e
    · simp only at e; rw [e]; exact ih2
    · have := (part1 _ hr).1; simp only at e this; rw [e] at this; cases this
    · simp only at e; subst e
      exact ⟨part1 _ hr, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    · simp only at e; subst e
      exact ⟨part1 _ hr, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
  | rdfs8 _ _ ih =>
    exact ⟨⟨rfl, ih.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun _ e => (by cases e),
      fun h => (by cases h), fun h => (by cases h)⟩
  | @rdfs9 x y z _ _ _ ih1 ih2 =>
    refine ⟨⟨rfl, ih2.1.2⟩, fun _ e => ?_, fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun h => (by cases h)⟩
    have hx := ih1.2.2.2.1 rfl e
    exact ih2.2.1 rfl hx
  | rdfs10 _ _ ih =>
    exact ⟨⟨rfl, ih.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun _ e => e,
      fun h => (by cases h), fun h => (by cases h)⟩
  | @rdfs11 x y z _ _ _ ih1 ih2 =>
    refine ⟨⟨rfl, ih1.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun _ e => ?_,
      fun h => (by cases h), fun h => (by cases h)⟩
    have hy := ih2.2.2.2.1 rfl e
    exact ih1.2.2.2.1 rfl hy
  | rdfs12 _ _ ih =>
    exact ⟨⟨rfl, ih.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h), fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
  | rdfs13 _ _ ih =>
    exact ⟨⟨rfl, ih.1.2⟩, fun h => (by cases h), fun h => (by cases h), fun _ e => (by cases e),
      fun h => (by cases h), fun h => (by cases h)⟩

/-- Appendix A: "It is not, however, complete: there are cases of S entailing E which are not
    detectable by this process", on the document's second example: the legal procedure
    (whatever blank nodes rdfD1 allocates) rejects `ex:d rdf:type ex:c`, which the premises
    RDFS-entail (`appA_example2_entailed`). -/
theorem legal_example2_rejected (bn : Literal → Nat) :
    ¬ LegalAccepts true bn (ofList appA_S2) (ofList appA_E2) := by
  intro h
  have hg : (ofList appA_E2).Ground := by
    rintro b ⟨t, ht, hb⟩
    simp only [ofList, appA_E2, List.mem_singleton] at ht; subst ht
    rcases hb with h | h | h <;> cases h
  have hin := (ground_entails_iff _ _ hg).1 h ⟨exT "ex:d", .iri .type, exT "ex:c"⟩
    (by simp [ofList, appA_E2])
  exact (legal_inv2 bn hin).2.1 rfl rfl

theorem legal_procedure_incomplete :
    (ofList appA_S2).IsRdf ∧ (ofList appA_E2).IsRdf ∧
      RdfsEntails ExT D_rdf (ofList appA_S2) (ofList appA_E2) ∧
      ∀ bn, ¬ LegalAccepts true bn (ofList appA_S2) (ofList appA_E2) := by
  refine ⟨?_, ?_, appA_example2_entailed, legal_example2_rejected⟩
  · intro t ht
    simp only [ofList, appA_S2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
    · exact ⟨Or.inr ⟨_, rfl⟩, _, rfl⟩
    · exact ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
  · intro t ht
    simp only [ofList, appA_E2, List.mem_singleton] at ht; subst ht
    exact ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩

/-- Observation O16: with rdfD1 allocating one blank node per literal (the reading suggested
    by "the introduced blank node can be used as a substitute for the literal in subsequent
    derivations"), the legal procedure DOES detect the first example that Appendix A lists as
    "not detectable by this process". -/
theorem legal_example1_accepted (bn : Literal → Nat) :
    LegalAccepts false bn (ofList appA_S1) (ofList appA_E1) := by
  have hn : (ofList appA_E1).NoBNodePred := by
    intro t ht b hb; simp [ofList, appA_E1] at ht
    rcases ht with rfl | rfl | rfl <;> cases hb
  apply (interpolation _ _ hn).2
  let l : Literal := .typed "string" .xsdString
  refine ⟨fun _ => .bnode (bn l), ?_⟩
  have s1 : LegalClosure false bn (ofList appA_S1) (ofList appA_E1)
      ⟨exT "ex:a", exT "ex:p", .lit l⟩ := .src (by simp [ofList, appA_S1, l, litT])
  have s2 : LegalClosure false bn (ofList appA_S1) (ofList appA_E1)
      ⟨exT "ex:b", exT "ex:q", .lit l⟩ := .src (by simp [ofList, appA_S1, l, litT])
  have hwf : l.WF := show Iri.xsdString ≠ .langString by decide
  have hD : D_rdf l.dt := Or.inr rfl
  rintro t ⟨u, hu, rfl⟩
  simp only [ofList, appA_E1, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact .rdfD1a s1 hwf hD ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
  · exact .rdfD1a s2 hwf hD ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
  · exact .rdfD1b s1 hwf hD

/-! ## Appendix A: the completeness statement for RDF (earlier audit RS-2) -/

/-- RS-2 witness: `_:x rdf:type rdf:langString .` -/
def rs2E : Graph := ofList [⟨.bnode 0, .iri .type, .iri .langString⟩]

/-- Every RDF interpretation contains a language-tagged value, typed rdf:langString by the
    second RDF semantic condition, so the empty graph RDF-entails `_:x rdf:type
    rdf:langString`. -/
theorem empty_rdfEntails_rs2E (T : DatatypeTheory) (D : Iri → Prop) :
    RdfEntails T D emptyGraph rs2E := by
  intro I _
  have h : I.IEXT (I.IS .type) (I.val (T.langPair "" (lowerAscii ""))) (I.IS .langString) :=
    (I.vs_cond _ I.rec_lang _).2 ⟨_, rfl, Or.inl ⟨rfl, "", "", rfl⟩⟩
  refine ⟨fun _ => I.val (T.langPair "" (lowerAscii "")), fun _ => (I.IEXT_dom _ _ _ h).2.1, ?_⟩
  intro t ht
  simp only [rs2E, ofList, List.mem_singleton] at ht; subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, I.type_IP, h⟩

theorem rs2E_no_cmp (n : Nat) : ¬ cmpOccurs rs2E n := by
  rintro ⟨_, t, ht, hn⟩
  simp only [rs2E, ofList, List.mem_singleton] at ht; subst ht
  rcases hn with h | h | h <;> simp [Term.names] at h

/-- In the generalized RDF closure of the empty graph towards `rs2E` every object is
    rdf:Property or rdf:List. -/
theorem gclosure_rs2_objects {t : Triple} (h : GClosure false emptyGraph rs2E t) :
    t.o = .iri .Property ∨ t.o = .iri .List := by
  induction h with
  | src h => exact h.elim
  | axRdf h =>
    simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tri]
  | axRdfs h => cases h
  | cmpE hn _ => exact absurd hn (rs2E_no_cmp _)
  | cmpEs h => cases h
  | cmp1 _ h =>
    simp only [rdfAxiomsCmp, List.mem_singleton] at h; subst h; simp [tri]
  | cmp1s h => cases h
  | grdfD1 _ _ _ ih => rcases ih with h | h <;> cases h
  | rdfD2 _ _ => exact Or.inl rfl
  | rdfs1 h => cases h
  | rdfs2 h => cases h
  | rdfs3 h => cases h
  | rdfs4a h => cases h
  | rdfs4b h => cases h
  | rdfs5 h => cases h
  | rdfs6 h => cases h
  | rdfs7 h => cases h
  | rdfs8 h => cases h
  | rdfs9 h => cases h
  | rdfs10 h => cases h
  | rdfs11 h => cases h
  | rdfs12 h => cases h
  | rdfs13 h => cases h

/-- Earlier audit RS-2 reproduced on the full model: the Appendix A completeness statement is
    false for RDF entailment.  The empty graph is RDF-consistent and RDF-entails
    `_:x rdf:type rdf:langString`, but its generalized RDF closure does not. -/
theorem rs2_completeness_fails : ¬ CompletenessClaimRdf ExT := by
  intro h
  have hE : rs2E.IsRdf := by
    intro t ht; simp only [rs2E, ofList, List.mem_singleton] at ht; subst ht
    exact ⟨Or.inr ⟨_, rfl⟩, _, rfl⟩
  have := (h emptyGraph rs2E (fun _ h => h.elim) hE ⟨rdfModel, rdfModel.sat_empty⟩).1
    (empty_rdfEntails_rs2E ExT D_rdf)
  obtain ⟨M, hM⟩ := interpolation_only_if this
  have hin := hM _ ⟨⟨.bnode 0, .iri .type, .iri .langString⟩,
    (by simp [rs2E, ofList]), rfl⟩
  have := gclosure_rs2_objects hin
  simp [Triple.inst, Term.inst] at this

/-- Earlier audit RS-3 witness: `ex:a ex:p rdf:_5 .` -/
def rs3S : Graph := ofList [⟨exT "ex:a", exT "ex:p", .iri (.cmp 5)⟩]

/-- `ex:a ex:p _:x . _:x rdf:type rdf:Property .` -/
def rs3E : Graph := ofList [⟨exT "ex:a", exT "ex:p", .bnode 0⟩, ⟨.bnode 0, .iri .type, .iri .Property⟩]

/-- S RDF-entails E: map _:x to rdf:_5, which is a property by the RDF axiom
    `rdf:_5 rdf:type rdf:Property`. -/
theorem rs3_entailed (T : DatatypeTheory) (D : Iri → Prop) : RdfEntails T D rs3S rs3E := by
  rintro I ⟨A, _, hS⟩
  obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := hS _ (List.mem_singleton.2 rfl)
  cases hs; cases hp; cases ho
  refine ⟨fun _ => I.IS (.cmp 5), fun _ => (I.IEXT_dom _ _ _ hext).2.2, fun t ht => ?_⟩
  simp only [rs3E, ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨_, _, _, rfl, rfl, rfl, hip, hext⟩
  · obtain ⟨s', p', o', hs', hp', ho', hip', hext'⟩ :=
      I.axioms (tri (.cmp 5) .type .Property) (Or.inr ⟨5, by decide, by simp [rdfAxiomsCmp]⟩)
    exact ⟨s', p', o', hs', hp', ho', hip', hext'⟩

/-- Invariant of the generalized RDF closure of rs3S towards rs3E. -/
abbrev Inv3 (t : Triple) : Prop :=
  t.o.isLitB = false ∧ t.p ≠ .iri (.cmp 5) ∧ (t.p = .iri .type → t.s ≠ .iri (.cmp 5)) ∧
    (t.p = exT "ex:p" → t.s = exT "ex:a" ∧ t.o = .iri (.cmp 5))

theorem inv3_rdfAx : ∀ t ∈ rdfAxiomsBase, Inv3 t := by decide

theorem rs3E_no_cmp (n : Nat) : ¬ cmpOccurs rs3E n := by
  rintro ⟨_, t, ht, hn⟩
  simp only [rs3E, ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> rcases hn with h | h | h <;> simp [Term.names, exT, exI] at h

theorem gclosure_rs3_inv {t : Triple} (h : GClosure false rs3S rs3E t) : Inv3 t := by
  induction h with
  | src h =>
    simp only [rs3S, ofList, List.mem_singleton] at h; subst h; decide
  | axRdf h => exact inv3_rdfAx _ h
  | axRdfs h => cases h
  | cmpE hn _ => exact absurd hn (rs3E_no_cmp _)
  | cmpEs h => cases h
  | cmp1 _ h =>
    simp only [rdfAxiomsCmp, List.mem_singleton] at h; subst h; decide
  | cmp1s h => cases h
  | grdfD1 _ _ _ ih => exact absurd ih.1 (by simp [Term.isLitB])
  | rdfD2 _ ih =>
    refine ⟨rfl, fun e => (by cases e), fun _ e => ih.2.1 e, fun e => (by cases e)⟩
  | rdfs1 h => cases h
  | rdfs2 h => cases h
  | rdfs3 h => cases h
  | rdfs4a h => cases h
  | rdfs4b h => cases h
  | rdfs5 h => cases h
  | rdfs6 h => cases h
  | rdfs7 h => cases h
  | rdfs8 h => cases h
  | rdfs9 h => cases h
  | rdfs10 h => cases h
  | rdfs11 h => cases h
  | rdfs12 h => cases h
  | rdfs13 h => cases h

/-- Earlier audit RS-3 reproduced on the full model: the Appendix A RDF completeness statement
    fails because step 2 adds container-membership axioms only for the rdf:_n occurring in E:
    `ex:a ex:p rdf:_5` RDF-entails `ex:a ex:p _:x . _:x rdf:type rdf:Property`, but the
    generalized RDF closure towards E does not contain `rdf:_5 rdf:type rdf:Property`. -/
theorem rs3_completeness_fails : ¬ CompletenessClaimRdf ExT := by
  intro h
  have hS : rs3S.IsRdf := by
    intro t ht; simp only [rs3S, ofList, List.mem_singleton] at ht; subst ht
    exact ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
  have hE : rs3E.IsRdf := by
    intro t ht; simp only [rs3E, ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨Or.inl ⟨_, rfl⟩, _, rfl⟩
    · exact ⟨Or.inr ⟨_, rfl⟩, _, rfl⟩
  have hsat : RdfSatisfiable ExT D_rdf rs3S := by
    refine ⟨rdfModel, fun _ => .nm .type, fun _ => trivial, fun t ht => ?_⟩
    simp only [rs3S, ofList, List.mem_singleton] at ht; subst ht
    refine ⟨_, _, _, rfl, rfl, rfl, trivial, ?_⟩
    show iextR (.nm (.other "ex:p")) (.nm (.other "ex:a")) (.nm (.cmp 5))
    unfold iextR; rw [if_neg (by decide)]; trivial
  have := (h rs3S rs3E hS hE hsat).1 (rs3_entailed ExT D_rdf)
  obtain ⟨M, hM⟩ := interpolation_only_if this
  have h1 := gclosure_rs3_inv (hM _ ⟨⟨exT "ex:a", exT "ex:p", .bnode 0⟩, (by simp [rs3E, ofList]), rfl⟩)
  have h2 := gclosure_rs3_inv (hM _ ⟨⟨.bnode 0, .iri .type, .iri .Property⟩, (by simp [rs3E, ofList]), rfl⟩)
  simp only [Triple.inst, Term.inst] at h1 h2
  have e := (h1.2.2.2 rfl).2
  exact h2.2.2.1 rfl e

/-- Appendix A: "Every RDF(S) closure, even starting with the empty graph, will contain all
    RDF(S) tautologies which can be expressed using the vocabulary of the original graph plus
    the RDF and RDFS vocabularies" (RDF case; "contain" read as "simply entails", the most
    favourable reading). -/
def TautologyClaimRdf (T : DatatypeTheory) : Prop :=
  ∀ S E : Graph, (∀ i, E.hasIri i → S.hasIri i ∨ rdfVocabulary i ∨ i ∈ rdfsVocabulary) →
    RdfEntails T D_rdf emptyGraph E → SimpleEntails (GClosure false S E) E

/-- The tautology sentence is false: `_:x rdf:type rdf:langString` uses only RDF vocabulary,
    is an RDF tautology, and is not in (not even simply entailed by) the RDF closure of the
    empty graph. -/
theorem tautologyClaim_fails : ¬ TautologyClaimRdf ExT := by
  intro h
  have hv : ∀ i, rs2E.hasIri i → emptyGraph.hasIri i ∨ rdfVocabulary i ∨ i ∈ rdfsVocabulary := by
    rintro i ⟨t, ht, hn⟩
    simp only [rs2E, ofList, List.mem_singleton] at ht; subst ht
    rcases hn with hn | hn | hn <;> simp only [Term.names, Term.iri.injEq] at hn
    · exact Or.inr (Or.inl (Or.inl (by rw [← hn]; simp)))
    · exact Or.inr (Or.inl (Or.inl (by rw [← hn]; simp)))
  have := h emptyGraph rs2E hv (empty_rdfEntails_rs2E ExT D_rdf)
  obtain ⟨M, hM⟩ := interpolation_only_if this
  have hin := hM _ ⟨⟨.bnode 0, .iri .type, .iri .langString⟩, (by simp [rs2E, ofList]), rfl⟩
  have := gclosure_rs2_objects hin
  simp [Triple.inst, Term.inst] at this

/-! ## Appendix A: "The closures are finite" -/

/-- The RDF, RDFS and XSD IRIs that axioms and rules introduce. -/
def vocabTerms : List Term :=
  [Iri.type, .subject, .predicate, .object, .first, .rest, .value, .nil, .List, .Property,
   .Statement, .Alt, .Bag, .Seq, .langString, .xsdString, .domain, .range, .Resource, .Literal,
   .Datatype, .Class, .subClassOf, .subPropertyOf, .member, .Container,
   .ContainerMembershipProperty, .comment, .seeAlso, .isDefinedBy, .label].map Term.iri

/-- Container membership IRIs that steps 2 and 3 may add. -/
def cmpTerms (E : List Triple) : List Term := (1 :: cmpsOf E).map (fun n => .iri (.cmp n))

/-- All terms that can occur in the generalized closure of S towards E. -/
def closureTerms (S E : List Triple) : List Term := termsOfL S ++ vocabTerms ++ cmpTerms E

/-- All triples over a finite list of terms. -/
def triplesOver (L : List Term) : List Triple :=
  L.flatMap fun s => L.flatMap fun p => L.map fun o => ⟨s, p, o⟩

theorem mem_triplesOver {L : List Term} {t : Triple} :
    t ∈ triplesOver L ↔ t.s ∈ L ∧ t.p ∈ L ∧ t.o ∈ L := by
  obtain ⟨s, p, o⟩ := t
  simp only [triplesOver, List.mem_flatMap, List.mem_map, Triple.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨s, ha, p, hb, o, hc, rfl, rfl, rfl⟩

theorem cmpOccurs_mem {E : List Triple} {n : Nat} (h : cmpOccurs (ofList E) n) : n ∈ cmpsOf E := by
  obtain ⟨hn, t, ht, hnm⟩ := h
  have key : ∀ x : Term, x.names (.iri (.cmp n)) → n ∈ termCmps x := by
    intro x hx
    cases x with
    | iri i =>
      simp only [Term.names, Term.iri.injEq] at hx; subst hx
      simp [termCmps, hn]
    | bnode b => exact hx.elim
    | lit l =>
      rcases hx with hx | hx
      · cases hx
      · simp only [Term.iri.injEq] at hx
        simp [termCmps, ← hx, hn]
  simp only [cmpsOf, List.mem_flatMap, List.mem_append]
  refine ⟨t, ht, ?_⟩
  rcases hnm with h | h | h
  · exact Or.inl (Or.inl (key _ h))
  · exact Or.inl (Or.inr (key _ h))
  · exact Or.inr (key _ h)

theorem vocab_rdfAx : ∀ t ∈ rdfAxiomsBase, t.s ∈ vocabTerms ∧ t.p ∈ vocabTerms ∧ t.o ∈ vocabTerms := by
  decide
theorem vocab_rdfsAx : ∀ t ∈ rdfsAxiomsBase, t.s ∈ vocabTerms ∧ t.p ∈ vocabTerms ∧ t.o ∈ vocabTerms := by
  decide

theorem closure_vocab {S E : List Triple} {x : Term} (h : x ∈ vocabTerms) : x ∈ closureTerms S E := by
  simp only [closureTerms, List.mem_append]; exact Or.inl (Or.inr h)

theorem closure_cmp {S E : List Triple} {n : Nat} (h : n = 1 ∨ n ∈ cmpsOf E) :
    Term.iri (.cmp n) ∈ closureTerms S E := by
  simp only [closureTerms, cmpTerms, List.mem_append, List.mem_map, List.mem_cons]
  rcases h with h | h
  · exact Or.inr ⟨n, Or.inl h, rfl⟩
  · exact Or.inr ⟨n, Or.inr h, rfl⟩

/-- Every term of every triple of the generalized closure of S towards E is in
    `closureTerms S E`. -/
theorem gclosure_terms {rdfs : Bool} {S E : List Triple} {t : Triple}
    (h : GClosure rdfs (ofList S) (ofList E) t) :
    t.s ∈ closureTerms S E ∧ t.p ∈ closureTerms S E ∧ t.o ∈ closureTerms S E := by
  have V : ∀ i, Term.iri i ∈ vocabTerms → Term.iri i ∈ closureTerms S E := fun _ h => closure_vocab h
  have vt : Term.iri .type ∈ closureTerms S E := V _ (by decide)
  have cmpAx : ∀ n, (n = 1 ∨ n ∈ cmpsOf E) → ∀ u ∈ rdfAxiomsCmp n ++ rdfsAxiomsCmp n,
      u.s ∈ closureTerms S E ∧ u.p ∈ closureTerms S E ∧ u.o ∈ closureTerms S E := by
    intro n hn u hu
    simp only [rdfAxiomsCmp, rdfsAxiomsCmp, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      exact ⟨closure_cmp hn, V _ (by decide), V _ (by decide)⟩
  have dD : ∀ a, D_rdf a → Term.iri a ∈ closureTerms S E := by
    intro a ha; rcases ha with rfl | rfl <;> exact V _ (by decide)
  induction h with
  | src h =>
    have m : ∀ x, (x = _ ∨ x = _ ∨ x = _) → x ∈ closureTerms S E := fun x hx => by
      simp only [closureTerms, List.mem_append]
      exact Or.inl (Or.inl (mem_termsOfL.2 ⟨_, h, hx⟩))
    exact ⟨m _ (Or.inl rfl), m _ (Or.inr (Or.inl rfl)), m _ (Or.inr (Or.inr rfl))⟩
  | axRdf h =>
    obtain ⟨a, b, c⟩ := vocab_rdfAx _ h
    exact ⟨closure_vocab a, closure_vocab b, closure_vocab c⟩
  | axRdfs _ h =>
    obtain ⟨a, b, c⟩ := vocab_rdfsAx _ h
    exact ⟨closure_vocab a, closure_vocab b, closure_vocab c⟩
  | cmpE hn h => exact cmpAx _ (Or.inr (cmpOccurs_mem hn)) _ (List.mem_append_left _ h)
  | cmpEs _ hn h => exact cmpAx _ (Or.inr (cmpOccurs_mem hn)) _ (List.mem_append_right _ h)
  | cmp1 _ h => exact cmpAx 1 (Or.inl rfl) _ (List.mem_append_left _ h)
  | cmp1s _ _ h => exact cmpAx 1 (Or.inl rfl) _ (List.mem_append_right _ h)
  | grdfD1 _ _ hD ih => exact ⟨ih.2.2, vt, dD _ hD⟩
  | rdfD2 _ ih => exact ⟨ih.2.1, vt, V _ (by decide)⟩
  | rdfs1 _ hD => exact ⟨dD _ hD, vt, V _ (by decide)⟩
  | rdfs2 _ _ _ ih1 ih2 => exact ⟨ih2.1, vt, ih1.2.2⟩
  | rdfs3 _ _ _ ih1 ih2 => exact ⟨ih2.2.2, vt, ih1.2.2⟩
  | rdfs4a _ _ ih => exact ⟨ih.1, vt, V _ (by decide)⟩
  | rdfs4b _ _ ih => exact ⟨ih.2.2, vt, V _ (by decide)⟩
  | rdfs5 _ _ _ ih1 ih2 => exact ⟨ih1.1, ih1.2.1, ih2.2.2⟩
  | rdfs6 _ _ ih => exact ⟨ih.1, V _ (by decide), ih.1⟩
  | rdfs7 _ _ _ ih1 ih2 => exact ⟨ih2.1, ih1.2.2, ih2.2.2⟩
  | rdfs8 _ _ ih => exact ⟨ih.1, V _ (by decide), V _ (by decide)⟩
  | rdfs9 _ _ _ ih1 ih2 => exact ⟨ih2.1, vt, ih1.2.2⟩
  | rdfs10 _ _ ih => exact ⟨ih.1, V _ (by decide), ih.1⟩
  | rdfs11 _ _ _ ih1 ih2 => exact ⟨ih1.1, ih1.2.1, ih2.2.2⟩
  | rdfs12 _ _ ih => exact ⟨ih.1, V _ (by decide), V _ (by decide)⟩
  | rdfs13 _ _ ih => exact ⟨ih.1, V _ (by decide), V _ (by decide)⟩

/-- Appendix A: "The closures are finite": for finite S and E the generalized RDF and RDFS
    closures are finite sets (they lie within the triples over `closureTerms S E`, whose size
    is polynomial in the sizes of S and E). -/
theorem closureFiniteClaim_holds : ClosureFiniteClaim := by
  classical
  intro rdfs S E
  refine ⟨(triplesOver (closureTerms S E)).filter
    (fun t => decide (GClosure rdfs (ofList S) (ofList E) t)), fun t => ?_⟩
  rw [List.mem_filter, mem_triplesOver, decide_eq_true_iff]
  exact ⟨fun h => ⟨gclosure_terms h, h⟩, fun h => h.2⟩

/-! ## Appendix B: finite interpretations -/

/-- One more than the largest blank node index in a list of terms. -/
def bval : Term → Nat
  | .bnode b => b + 1
  | _ => 0

def freshB : List Term → Nat
  | [] => 0
  | x :: r => max (bval x) (freshB r)

theorem lt_freshB : ∀ (L : List Term) (b : Nat), Term.bnode b ∈ L → b < freshB L
  | [], _, h => absurd h List.not_mem_nil
  | x :: r, b, h => by
    simp only [freshB]
    rcases List.mem_cons.1 h with e | e
    · subst e; simp only [bval]; omega
    · have := lt_freshB r b e; omega

theorem freshB_not_mem (L : List Term) : Term.bnode (freshB L) ∉ L :=
  fun h => Nat.lt_irrefl _ (lt_freshB L _ h)

/-- The finite Herbrand interpretation of a finite graph G (Appendix B: "it is only necessary
    for an interpretation structure to interpret the names actually used in the graphs ...
    and to consider interpretations whose universes are at most as big as the number of
    names and blank nodes in the graphs"): the resources are the terms of G plus one extra
    element d (a blank node not in G); names not in G denote d. -/
abbrev herbrandFin (G : List Triple) : SimpleInterp where
  U := Term
  IR := fun x => x ∈ termsOfL G ∨ x = .bnode (freshB (termsOfL G))
  IP := fun _ => True
  IEXT := fun p x y => ⟨x, p, y⟩ ∈ G
  IS := fun i => if Term.iri i ∈ termsOfL G then .iri i else .bnode (freshB (termsOfL G))
  IL := fun l => some (if Term.lit l ∈ termsOfL G then .lit l else .bnode (freshB (termsOfL G)))
  IR_nonempty := ⟨_, Or.inr rfl⟩
  IEXT_dom := fun p x y h =>
    ⟨trivial, Or.inl (mem_termsOfL.2 ⟨_, h, Or.inl rfl⟩),
      Or.inl (mem_termsOfL.2 ⟨_, h, Or.inr (Or.inr rfl)⟩)⟩
  IS_range := fun _ => Or.inr trivial
  IL_range := by
    intro l x h
    simp only [Option.some.injEq] at h
    subst h
    split
    · rename_i hm; exact Or.inl hm
    · exact Or.inr rfl

/-- The valuation of the blank nodes of G by themselves. -/
def herbrandFinA (G : List Triple) (b : Nat) : Term :=
  if Term.bnode b ∈ termsOfL G then .bnode b else .bnode (freshB (termsOfL G))

theorem herbrandFin_plus_self (G : List Triple) (x : Term) (hx : x ∈ termsOfL G) :
    (herbrandFin G).plus (herbrandFinA G) x = some x := by
  cases x with
  | iri i => show some (if _ then _ else _) = _; rw [if_pos hx]
  | lit l => show some (if _ then _ else _) = _; rw [if_pos hx]
  | bnode b => show some (if _ then _ else _) = _; rw [if_pos hx]

theorem herbrandFin_sat (G : List Triple) : (herbrandFin G).Sat (ofList G) := by
  refine ⟨herbrandFinA G, fun b => ?_, fun t ht => ?_⟩
  · unfold herbrandFinA
    split
    · rename_i h; exact Or.inl h
    · exact Or.inr rfl
  · have m : ∀ x, (x = t.s ∨ x = t.p ∨ x = t.o) → x ∈ termsOfL G :=
      fun x hx => mem_termsOfL.2 ⟨t, ht, hx⟩
    exact ⟨t.s, t.p, t.o, herbrandFin_plus_self G _ (m _ (Or.inl rfl)),
      herbrandFin_plus_self G _ (m _ (Or.inr (Or.inl rfl))),
      herbrandFin_plus_self G _ (m _ (Or.inr (Or.inr rfl))), trivial, ht⟩

/-- If the finite Herbrand interpretation of G satisfies E then G simply entails E. -/
theorem herbrandFin_entails (G E : List Triple) (hE : (ofList E).NoBNodePred)
    (h : (herbrandFin G).Sat (ofList E)) : SimpleEntails (ofList G) (ofList E) := by
  obtain ⟨A, _, hS⟩ := h
  apply (interpolation _ _ hE).2
  refine ⟨A, ?_⟩
  have key : ∀ x v, (herbrandFin G).plus A x = some v → v ∈ termsOfL G → x.inst A = v := by
    intro x v hx hv
    cases x with
    | bnode b => simp only [SimpleInterp.plus, Option.some.injEq] at hx; exact hx
    | iri i =>
      change some (if Term.iri i ∈ termsOfL G then Term.iri i else _) = some v at hx
      split at hx
      · simp only [Option.some.injEq] at hx; exact hx
      · simp only [Option.some.injEq] at hx; subst hx; exact absurd hv (freshB_not_mem _)
    | lit l =>
      change some (if Term.lit l ∈ termsOfL G then Term.lit l else _) = some v at hx
      split at hx
      · simp only [Option.some.injEq] at hx; exact hx
      · simp only [Option.some.injEq] at hx; subst hx; exact absurd hv (freshB_not_mem _)
  rintro t ⟨u, hu, rfl⟩
  obtain ⟨s, p, o, hs, hp, ho, _, hext⟩ := hS u hu
  have m : ∀ x, (x = s ∨ x = p ∨ x = o) → x ∈ termsOfL G :=
    fun x hx => mem_termsOfL.2 ⟨_, hext, hx⟩
  have e : u.inst A = ⟨s, p, o⟩ := by
    simp only [Triple.inst, key _ _ hs (m _ (Or.inl rfl)), key _ _ hp (m _ (Or.inr (Or.inl rfl))),
      key _ _ ho (m _ (Or.inr (Or.inr rfl)))]
  show u.inst A ∈ G
  rw [e]; exact hext

/-- Appendix B, for simple entailment: interpretations with a finite universe give the same
    entailments (the first-pass statement `FinitePreInterpClaim`, now proved). -/
theorem finitePreInterpClaim_holds : FinitePreInterpClaim := by
  intro G E hE
  constructor
  · intro h I _ hG; exact h I hG
  · intro h
    refine herbrandFin_entails G E hE (h (herbrandFin G) ⟨.bnode (freshB (termsOfL G)) :: termsOfL G,
      fun x hx => ?_⟩ (herbrandFin_sat G))
    rcases hx with hx | hx
    · exact List.mem_cons_of_mem _ hx
    · rw [hx]; exact List.mem_cons_self ..

/-- Appendix B with the stated bound: "The universe of such a pre-interpretation can be
    restricted to the cardinality N+B+1, where N is the size of the vocabulary and B is the
    number of blank nodes in the graphs."  N+B is bounded below by the number of distinct
    terms in the positions of the triples of G and E, which is the bound used here. -/
def FinitePreInterpBoundClaim : Prop :=
  ∀ G E : List Triple, (ofList E).NoBNodePred →
    (SimpleEntails (ofList G) (ofList E) ↔
      ∀ I : SimpleInterp,
        (∃ l : List I.U, l.length ≤ (dedupL (termsOfL (G ++ E))).length + 1 ∧ ∀ x, I.IR x → x ∈ l) →
        I.Sat (ofList G) → I.Sat (ofList E))

theorem finitePreInterpBoundClaim_holds : FinitePreInterpBoundClaim := by
  intro G E hE
  constructor
  · intro h I _ hG; exact h I hG
  · intro h
    refine herbrandFin_entails G E hE (h (herbrandFin G)
      ⟨.bnode (freshB (termsOfL G)) :: dedupL (termsOfL G), ?_, fun x hx => ?_⟩ (herbrandFin_sat G))
    · simp only [List.length_cons]
      have := nodup_sub_length (dedupL (termsOfL G)) (dedupL (termsOfL (G ++ E)))
        (nodup_dedupL _) (fun x hx => by
          rw [mem_dedupL, termsOfL_append]; exact List.mem_append_left _ (mem_dedupL.1 hx))
      omega
    · rcases hx with hx | hx
      · exact List.mem_cons_of_mem _ (mem_dedupL.2 hx)
      · rw [hx]; exact List.mem_cons_self ..

/-! ## Appendix C / Section 5.3: the lean-graph lemma for finite graphs -/

theorem Term.inst_eq_bnode {σ : Nat → Term} {x : Term} {c : Nat} (h : x.inst σ = .bnode c) :
    ∃ b, x = .bnode b ∧ σ b = .bnode c := by
  cases x with
  | bnode b => exact ⟨b, rfl, h⟩
  | iri i => cases h
  | lit l => cases h

/-- Pigeonhole for instance mappings: if every blank node of a finite set B is the image of a
    blank node of B, then the mapping is 1:1 on B and sends B into blank nodes of B. -/
theorem surj_bnodes {B : List Nat} (hB : B.Nodup) (σ : Nat → Term)
    (hs : ∀ c ∈ B, ∃ b ∈ B, σ b = .bnode c) :
    (∀ b ∈ B, ∃ c ∈ B, σ b = .bnode c) ∧ (∀ b ∈ B, ∀ b' ∈ B, σ b = σ b' → b = b') := by
  classical
  let g : Nat → Nat := fun c => if h : ∃ b ∈ B, σ b = .bnode c then Classical.choose h else c
  have hg : ∀ c ∈ B, g c ∈ B ∧ σ (g c) = .bnode c := by
    intro c hc
    have h := hs c hc
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  have ginj : ∀ c ∈ B, ∀ c' ∈ B, g c = g c' → c = c' := by
    intro c hc c' hc' e
    have h1 := (hg c hc).2
    have h2 := (hg c' hc').2
    rw [e] at h1; rw [h1] at h2; cases h2; rfl
  have hnd : (B.map g).Nodup := nodup_map_on ginj hB
  have hall := nodup_sub_full (B.map g) B hnd
    (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hg c hc).1)
    (by rw [List.length_map]; exact Nat.le_refl _)
  constructor
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hall b hb)
    exact ⟨c, hc, (hg c hc).2⟩
  · intro b hb b' hb' e
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hall b hb)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (hall b' hb')
    rw [(hg c hc).2, (hg c' hc').2] at e
    cases e; rfl

/-- The blank nodes of a finite graph, as a list. -/
def bnodesOfL (L : List Triple) : List Nat :=
  (termsOfL L).flatMap fun x => match x with
    | .bnode b => [b]
    | _ => []

theorem mem_bnodesOfL {L : List Triple} {b : Nat} : b ∈ bnodesOfL L ↔ (ofList L).bnodes b := by
  simp only [bnodesOfL, List.mem_flatMap, mem_termsOfL]
  constructor
  · rintro ⟨x, ⟨t, ht, hx⟩, hb⟩
    cases x with
    | bnode c =>
      simp only [List.mem_singleton] at hb; subst hb
      refine ⟨t, ht, ?_⟩
      rcases hx with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    | iri i => cases hb
    | lit l => cases hb
  · rintro ⟨t, ht, hb⟩
    refine ⟨.bnode b, ⟨t, ht, ?_⟩, List.mem_singleton.2 rfl⟩
    rcases hb with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

/-- Section 5.3 / Appendix C: "If E is a lean graph and E' is a proper instance of E, then E
    does not simply entail E'", proved for finite E (the Appendix C proof does not consider
    the case where the subgraph of E that is an instance of E' is E itself; for finite E
    that case is closed by counting blank nodes). -/
theorem lean_proper_instance_finite (E : List Triple) (E' : Graph) (hl : (ofList E).Lean)
    (hp : E'.ProperInstanceOf (ofList E)) : ¬ SimpleEntails (ofList E) E' := by
  intro h
  obtain ⟨M, rfl, hprop⟩ := hp
  obtain ⟨N, hN⟩ := interpolation_only_if h
  rw [Graph.inst_comp] at hN
  have hall : ∀ t, ofList E t → ((ofList E).inst (fun b => (M b).inst N)) t := by
    intro t ht
    apply Classical.byContradiction
    intro hn
    exact hl _ ⟨_, rfl⟩ ⟨hN, t, ht, hn⟩
  have hs : ∀ c ∈ dedupL (bnodesOfL E), ∃ b ∈ dedupL (bnodesOfL E),
      (fun b => (M b).inst N) b = .bnode c := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := mem_bnodesOfL.1 (mem_dedupL.1 hc)
    obtain ⟨u, hu, rfl⟩ := hall t ht
    have fin : ∀ x : Term, (x = u.s ∨ x = u.p ∨ x = u.o) → x.inst (fun b => (M b).inst N) = .bnode c →
        ∃ b ∈ dedupL (bnodesOfL E), (fun b => (M b).inst N) b = .bnode c := by
      intro x hx e
      obtain ⟨b, rfl, hb⟩ := Term.inst_eq_bnode e
      refine ⟨b, mem_dedupL.2 (mem_bnodesOfL.2 ⟨u, hu, ?_⟩), hb⟩
      rcases hx with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    rcases hct with e | e | e
    · exact fin _ (Or.inl rfl) e
    · exact fin _ (Or.inr (Or.inl rfl)) e
    · exact fin _ (Or.inr (Or.inr rfl)) e
  obtain ⟨hto, hinj⟩ := surj_bnodes (nodup_dedupL _) _ hs
  rcases hprop with ⟨b, hb, hname⟩ | ⟨b, c, hb, hc, hne, heq⟩
  · obtain ⟨c, _, e⟩ := hto b (mem_dedupL.2 (mem_bnodesOfL.2 hb))
    cases hMb : M b with
    | bnode d => rw [hMb] at hname; cases hname
    | iri i => rw [hMb] at e; cases e
    | lit l => rw [hMb] at e; cases e
  · exact hne (hinj b (mem_dedupL.2 (mem_bnodesOfL.2 hb)) c (mem_dedupL.2 (mem_bnodesOfL.2 hc))
      (by simp only [heq]))

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
