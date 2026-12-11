/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 2b: correctness of the
executable check of the OWL 2 EL global restriction (Section 2.2.6).

Proved: the Boolean check `elRangeRestrictionB` is equivalent to the 2.2.6 restriction in which
"imposes a range restriction" is limited to SubObjectPropertyOf paths of at most |E| steps
(E = the SubObjectPropertyOf axioms between named properties), and the unbounded relation
`ImposesRange` of 2.2.6 is the union over all path lengths. Completion pass: |E| steps suffice
(`imposesRange_iff_bounded`), so the check decides 2.2.6 exactly (`elRangeRestrictionB_correct`).
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Profiles

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-! ## Structural equality is equality -/

mutual
theorem DataRange.beq_sound : ∀ (a b : DataRange), DataRange.beq a b = true → a = b
  | .datatype x, b, h => by cases b <;> simp_all [DataRange.beq]
  | .dataIntersectionOf as, b, h => by
      cases b <;> simp only [DataRange.beq, Bool.false_eq_true] at h
      rw [DataRange.beqs_sound _ _ h]
  | .dataUnionOf as, b, h => by
      cases b <;> simp only [DataRange.beq, Bool.false_eq_true] at h
      rw [DataRange.beqs_sound _ _ h]
  | .dataComplementOf a, b, h => by
      cases b <;> simp only [DataRange.beq, Bool.false_eq_true] at h
      rw [DataRange.beq_sound _ _ h]
  | .dataOneOf ls, b, h => by cases b <;> simp_all [DataRange.beq]
  | .datatypeRestriction d fs, b, h => by cases b <;> simp_all [DataRange.beq]
theorem DataRange.beqs_sound : ∀ (as bs : List DataRange), DataRange.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [DataRange.beqs] at h
  | _ :: _, [], h => by simp [DataRange.beqs] at h
  | a :: as, b :: bs, h => by
      simp only [DataRange.beqs, Bool.and_eq_true] at h
      rw [DataRange.beq_sound _ _ h.1, DataRange.beqs_sound _ _ h.2]
end

mutual
theorem DataRange.beq_refl : ∀ (a : DataRange), DataRange.beq a a = true
  | .datatype _ => by simp [DataRange.beq]
  | .dataIntersectionOf as => by simp only [DataRange.beq]; exact DataRange.beqs_refl as
  | .dataUnionOf as => by simp only [DataRange.beq]; exact DataRange.beqs_refl as
  | .dataComplementOf a => by simp only [DataRange.beq]; exact DataRange.beq_refl a
  | .dataOneOf _ => by simp [DataRange.beq]
  | .datatypeRestriction _ _ => by simp [DataRange.beq]
theorem DataRange.beqs_refl : ∀ (as : List DataRange), DataRange.beqs as as = true
  | [] => rfl
  | a :: as => by
      simp only [DataRange.beqs, Bool.and_eq_true]
      exact ⟨DataRange.beq_refl a, DataRange.beqs_refl as⟩
end

theorem DataRange.beqo_sound : ∀ (a b : Option DataRange), DataRange.beqo a b = true → a = b
  | none, none, _ => rfl
  | none, some _, h => by simp [DataRange.beqo] at h
  | some _, none, h => by simp [DataRange.beqo] at h
  | some a, some b, h => by rw [DataRange.beq_sound a b h]

theorem DataRange.beqo_refl : ∀ (a : Option DataRange), DataRange.beqo a a = true
  | none => rfl
  | some a => DataRange.beq_refl a

mutual
theorem ClassExpression.beq_sound :
    ∀ (a b : ClassExpression), ClassExpression.beq a b = true → a = b
  | .class _, b, h => by cases b <;> simp_all [ClassExpression.beq]
  | .objectIntersectionOf as, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true] at h
      rw [ClassExpression.beqs_sound _ _ h]
  | .objectUnionOf as, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true] at h
      rw [ClassExpression.beqs_sound _ _ h]
  | .objectComplementOf a, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true] at h
      rw [ClassExpression.beq_sound _ _ h]
  | .objectOneOf _, b, h => by cases b <;> simp_all [ClassExpression.beq]
  | .objectSomeValuesFrom p a, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1, ClassExpression.beq_sound _ _ h.2]
  | .objectAllValuesFrom p a, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1, ClassExpression.beq_sound _ _ h.2]
  | .objectHasValue _ _, b, h => by cases b <;> simp_all [ClassExpression.beq]
  | .objectHasSelf _, b, h => by cases b <;> simp_all [ClassExpression.beq]
  | .objectMinCardinality n p a, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1.1, h.1.2, ClassExpression.beqo_sound _ _ h.2]
  | .objectMaxCardinality n p a, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1.1, h.1.2, ClassExpression.beqo_sound _ _ h.2]
  | .objectExactCardinality n p a, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1.1, h.1.2, ClassExpression.beqo_sound _ _ h.2]
  | .dataSomeValuesFrom ps r, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1, DataRange.beq_sound _ _ h.2]
  | .dataAllValuesFrom ps r, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1, DataRange.beq_sound _ _ h.2]
  | .dataHasValue _ _, b, h => by cases b <;> simp_all [ClassExpression.beq]
  | .dataMinCardinality n p r, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1.1, h.1.2, DataRange.beqo_sound _ _ h.2]
  | .dataMaxCardinality n p r, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1.1, h.1.2, DataRange.beqo_sound _ _ h.2]
  | .dataExactCardinality n p r, b, h => by
      cases b <;> simp only [ClassExpression.beq, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rw [h.1.1, h.1.2, DataRange.beqo_sound _ _ h.2]
theorem ClassExpression.beqs_sound :
    ∀ (as bs : List ClassExpression), ClassExpression.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ClassExpression.beqs] at h
  | _ :: _, [], h => by simp [ClassExpression.beqs] at h
  | a :: as, b :: bs, h => by
      simp only [ClassExpression.beqs, Bool.and_eq_true] at h
      rw [ClassExpression.beq_sound _ _ h.1, ClassExpression.beqs_sound _ _ h.2]
theorem ClassExpression.beqo_sound :
    ∀ (a b : Option ClassExpression), ClassExpression.beqo a b = true → a = b
  | none, none, _ => rfl
  | none, some _, h => by simp [ClassExpression.beqo] at h
  | some _, none, h => by simp [ClassExpression.beqo] at h
  | some a, some b, h => by rw [ClassExpression.beq_sound a b h]
end

mutual
theorem ClassExpression.beq_refl : ∀ (a : ClassExpression), ClassExpression.beq a a = true
  | .class _ => by simp [ClassExpression.beq]
  | .objectIntersectionOf as => by
      simp only [ClassExpression.beq]; exact ClassExpression.beqs_refl as
  | .objectUnionOf as => by simp only [ClassExpression.beq]; exact ClassExpression.beqs_refl as
  | .objectComplementOf a => by simp only [ClassExpression.beq]; exact ClassExpression.beq_refl a
  | .objectOneOf _ => by simp [ClassExpression.beq]
  | .objectSomeValuesFrom _ a => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact ClassExpression.beq_refl a
  | .objectAllValuesFrom _ a => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact ClassExpression.beq_refl a
  | .objectHasValue _ _ => by simp [ClassExpression.beq]
  | .objectHasSelf _ => by simp [ClassExpression.beq]
  | .objectMinCardinality _ _ a => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact ClassExpression.beqo_refl a
  | .objectMaxCardinality _ _ a => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact ClassExpression.beqo_refl a
  | .objectExactCardinality _ _ a => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact ClassExpression.beqo_refl a
  | .dataSomeValuesFrom _ r => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact DataRange.beq_refl r
  | .dataAllValuesFrom _ r => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact DataRange.beq_refl r
  | .dataHasValue _ _ => by simp [ClassExpression.beq]
  | .dataMinCardinality _ _ r => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact DataRange.beqo_refl r
  | .dataMaxCardinality _ _ r => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact DataRange.beqo_refl r
  | .dataExactCardinality _ _ r => by
      simp only [ClassExpression.beq, beq_self_eq_true, Bool.true_and]
      exact DataRange.beqo_refl r
theorem ClassExpression.beqs_refl : ∀ (as : List ClassExpression), ClassExpression.beqs as as = true
  | [] => rfl
  | a :: as => by
      simp only [ClassExpression.beqs, Bool.and_eq_true]
      exact ⟨ClassExpression.beq_refl a, ClassExpression.beqs_refl as⟩
theorem ClassExpression.beqo_refl :
    ∀ (a : Option ClassExpression), ClassExpression.beqo a a = true
  | none => rfl
  | some a => ClassExpression.beq_refl a
end

theorem ClassExpression.beq_iff (a b : ClassExpression) : ClassExpression.beq a b = true ↔ a = b :=
  ⟨ClassExpression.beq_sound a b, fun h => h ▸ ClassExpression.beq_refl a⟩

/-! ## The axioms the check reads -/

theorem edgeOf_eq {ax : Axiom} {a b : IRI} :
    edgeOf ax = some (a, b) ↔ ax = .subObjectPropertyOf (.ope (.prop a)) (.prop b) := by
  constructor
  · intro h
    unfold edgeOf at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · simp at h
  · rintro rfl; rfl

theorem mem_subPropEdges {Ax : List Axiom} {a b : IRI} :
    (a, b) ∈ subPropEdges Ax ↔ .subObjectPropertyOf (.ope (.prop a)) (.prop b) ∈ Ax := by
  simp only [subPropEdges, List.mem_filterMap, edgeOf_eq]
  constructor
  · rintro ⟨ax, hax, rfl⟩; exact hax
  · intro h; exact ⟨_, h, rfl⟩

theorem rangeOf_eq {ax : Axiom} {a : IRI} {c : ClassExpression} :
    rangeOf ax = some (a, c) ↔ ax = .objectPropertyRange (.prop a) c := by
  constructor
  · intro h
    unfold rangeOf at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · simp at h
  · rintro rfl; rfl

theorem mem_rangeAxioms {Ax : List Axiom} {a : IRI} {c : ClassExpression} :
    (a, c) ∈ rangeAxioms Ax ↔ .objectPropertyRange (.prop a) c ∈ Ax := by
  simp only [rangeAxioms, List.mem_filterMap, rangeOf_eq]
  constructor
  · rintro ⟨ax, hax, rfl⟩; exact hax
  · intro h; exact ⟨_, h, rfl⟩

theorem namedProps_eq : ∀ {ps : List ObjectPropertyExpression} {ops : List IRI},
    namedProps ps = some ops ↔ ps = ops.map .prop
  | [], ops => by cases ops <;> simp [namedProps]
  | .prop p :: ps, ops => by
      cases ops with
      | nil => simp [namedProps]
      | cons o os =>
          simp only [namedProps, Option.map_eq_some_iff, List.cons.injEq, List.map_cons,
            ObjectPropertyExpression.prop.injEq]
          constructor
          · rintro ⟨l, hl, hl'⟩
            obtain ⟨rfl, rfl⟩ := hl'
            exact ⟨rfl, namedProps_eq.mp hl⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨os, namedProps_eq.mpr rfl, rfl, rfl⟩
  | .inverseOf _ :: _, ops => by cases ops <;> simp [namedProps]

theorem chainOf_eq {ax : Axiom} {l b : IRI} :
    chainOf ax = some (l, b) ↔
      ∃ ops : List IRI, ops ≠ [] ∧ ax = .subObjectPropertyOf (.chain (ops.map .prop)) (.prop b) ∧
        l = ops.getLast?.getD "" := by
  constructor
  · intro h
    unfold chainOf at h
    split at h
    · rename_i ps b'
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ops, hops, h⟩ := h
      split at h
      · simp at h
      · rename_i hne
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ops, hne, by rw [namedProps_eq.mp hops], rfl⟩
    · simp at h
  · rintro ⟨ops, hne, rfl, rfl⟩
    simp [chainOf, namedProps_eq.mpr rfl, hne]

theorem mem_chainAxioms {Ax : List Axiom} {l b : IRI} :
    (l, b) ∈ chainAxioms Ax ↔ ∃ ops : List IRI, ops ≠ [] ∧
      Axiom.subObjectPropertyOf (.chain (ops.map .prop)) (.prop b) ∈ Ax ∧
      l = ops.getLast?.getD "" := by
  simp only [chainAxioms, List.mem_filterMap, chainOf_eq]
  constructor
  · rintro ⟨ax, hax, ops, hne, rfl, rfl⟩; exact ⟨ops, hne, hax, rfl⟩
  · rintro ⟨ops, hne, hax, rfl⟩; exact ⟨_, hax, ops, hne, rfl, rfl⟩

/-! ## Bounded "imposes a range restriction" -/

/-- 2.2.6 "imposes a range restriction" with a path of at most `n` SubObjectPropertyOf steps. -/
inductive ImposesRangeWithin (Ax : List Axiom) : Nat → IRI → ClassExpression → Prop where
  | range {n : Nat} {op : IRI} {ce : ClassExpression} :
      Axiom.objectPropertyRange (.prop op) ce ∈ Ax → ImposesRangeWithin Ax n op ce
  | step {n : Nat} {op1 op2 : IRI} {ce : ClassExpression} :
      Axiom.subObjectPropertyOf (.ope (.prop op1)) (.prop op2) ∈ Ax →
      ImposesRangeWithin Ax n op2 ce → ImposesRangeWithin Ax (n + 1) op1 ce

/-- The relation of 2.2.6 is the union of its bounded versions. -/
theorem imposesRange_iff_within {Ax : List Axiom} {op : IRI} {ce : ClassExpression} :
    ImposesRange Ax op ce ↔ ∃ n, ImposesRangeWithin Ax n op ce := by
  constructor
  · intro h
    induction h with
    | range hr => exact ⟨0, .range hr⟩
    | step he _ ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, .step he hn⟩
  · rintro ⟨n, h⟩
    induction h with
    | range hr => exact .range hr
    | step he _ ih => exact .step he ih

theorem rangePred_iff {Ax : List Axiom} {q : IRI} {ce : ClassExpression} :
    ((rangeAxioms Ax).any fun rc => rc.1 == q && ClassExpression.beq rc.2 ce) = true ↔
      Axiom.objectPropertyRange (.prop q) ce ∈ Ax := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ClassExpression.beq_iff]
  constructor
  · rintro ⟨⟨a, c⟩, hm, rfl, rfl⟩; exact mem_rangeAxioms.mp hm
  · intro h; exact ⟨(q, ce), mem_rangeAxioms.mpr h, rfl, rfl⟩

/-- One unfolding of `imposesRangeB`. -/
theorem imposesRangeB_succ (Ax : List Axiom) (n : Nat) (op : IRI) (ce : ClassExpression) :
    imposesRangeB Ax (n + 1) op ce = true ↔
      Axiom.objectPropertyRange (.prop op) ce ∈ Ax ∨
      ∃ op2, Axiom.subObjectPropertyOf (.ope (.prop op)) (.prop op2) ∈ Ax ∧
        imposesRangeB Ax n op2 ce = true := by
  unfold imposesRangeB
  rw [reachWithin, List.any_cons, Bool.or_eq_true, rangePred_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      obtain ⟨q, hq, hp⟩ := List.any_eq_true.mp h
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hq
      obtain ⟨⟨a, b⟩, ⟨he, ha⟩, hq⟩ := hq
      simp only at ha
      subst ha
      exact ⟨b, mem_subPropEdges.mp he, List.any_eq_true.mpr ⟨q, hq, hp⟩⟩
  · rintro (h | ⟨op2, he, hb⟩)
    · exact Or.inl h
    · right
      obtain ⟨q, hq, hp⟩ := List.any_eq_true.mp hb
      exact List.any_eq_true.mpr ⟨q, List.mem_flatMap.mpr ⟨(op, op2),
        List.mem_filter.mpr ⟨mem_subPropEdges.mpr he, by simp⟩, hq⟩, hp⟩

/-- The executable `imposesRangeB` decides the bounded relation exactly. -/
theorem imposesRangeB_iff (Ax : List Axiom) (ce : ClassExpression) :
    ∀ (n : Nat) (op : IRI), imposesRangeB Ax n op ce = true ↔ ImposesRangeWithin Ax n op ce
  | 0, op => by
      simp only [imposesRangeB, reachWithin, List.any_cons, List.any_nil, Bool.or_false]
      rw [rangePred_iff]
      constructor
      · exact .range
      · intro h; cases h with | range hr => exact hr
  | n + 1, op => by
      have ih := imposesRangeB_iff Ax ce n
      rw [imposesRangeB_succ]
      constructor
      · rintro (h | ⟨op2, he, hb⟩)
        · exact .range h
        · exact .step he ((ih op2).mp hb)
      · intro h
        cases h with
        | range hr => exact Or.inl hr
        | step he hw => exact Or.inr ⟨_, he, (ih _).mpr hw⟩

/-- 2.2.6 with "imposes" bounded by `n` steps. -/
def ELRangeRestrictionWithin (Ax : List Axiom) (n : Nat) : Prop :=
  ∀ (ops : List IRI) (op : IRI) (ce : ClassExpression),
    Axiom.subObjectPropertyOf (.chain (ops.map .prop)) (.prop op) ∈ Ax →
    ops ≠ [] → ImposesRangeWithin Ax n op ce → ImposesRangeWithin Ax n (ops.getLast?.getD "") ce

theorem reach_range_iff {Ax : List Axiom} {n : Nat} {op : IRI} {ce : ClassExpression} :
    (∃ q ∈ reachWithin (subPropEdges Ax) n op, Axiom.objectPropertyRange (.prop q) ce ∈ Ax) ↔
      ImposesRangeWithin Ax n op ce := by
  rw [← imposesRangeB_iff]
  simp only [imposesRangeB, List.any_eq_true, ← rangePred_iff]

/-- The executable check of 2.2.6 is exact for the restriction bounded by |E| steps. -/
theorem elRangeRestrictionB_iff (Ax : List Axiom) :
    elRangeRestrictionB Ax = true ↔
      ELRangeRestrictionWithin Ax (subPropEdges Ax).length := by
  simp only [elRangeRestrictionB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    ELRangeRestrictionWithin]
  constructor
  · intro h ops op ce hc hne hw
    obtain ⟨q, hq, hr⟩ := reach_range_iff.mpr hw
    have := h (ops.getLast?.getD "", op) (mem_chainAxioms.mpr ⟨ops, hne, hc, rfl⟩) q hq (q, ce)
      (mem_rangeAxioms.mpr hr)
    simp only [not_true_eq_false, false_or] at this
    exact (imposesRangeB_iff Ax ce _ _).mp this
  · rintro h ⟨l, op⟩ hc q hq ⟨a, c⟩ hr
    by_cases haq : a = q
    · subst haq
      right
      obtain ⟨ops, hne, hcax, rfl⟩ := mem_chainAxioms.mp hc
      exact (imposesRangeB_iff Ax c _ _).mpr
        (h ops op c hcax hne (reach_range_iff.mp ⟨a, hq, mem_rangeAxioms.mp hr⟩))
    · left; exact haq

/-! ## |E| SubObjectPropertyOf steps suffice (completion pass, December 2026)

A shortest SubObjectPropertyOf path never visits a property twice, and every property at which
a step starts is the source of one of the |E| edges; so a path of at most |E| steps exists
whenever any path exists. With this, the executable check decides the unbounded restriction of
2.2.6 exactly. -/

/-- Monotonicity of the bounded relation in the bound. -/
theorem ImposesRangeWithin.mono {Ax : List Axiom} {n : Nat} {op : IRI} {ce : ClassExpression}
    (h : ImposesRangeWithin Ax n op ce) : ∀ m, n ≤ m → ImposesRangeWithin Ax m op ce := by
  induction h with
  | range hr => intro m _; exact .range hr
  | step he _ ih =>
      intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact .step he (ih m' (by omega))

/-- A witness of "imposes a range restriction to CE on OP" listing the properties at which its
SubObjectPropertyOf steps start, in order. -/
inductive RangeWitness (Ax : List Axiom) (ce : ClassExpression) : List IRI → IRI → Prop where
  | range {op : IRI} :
      Axiom.objectPropertyRange (.prop op) ce ∈ Ax → RangeWitness Ax ce [] op
  | step {l : List IRI} {op1 op2 : IRI} :
      Axiom.subObjectPropertyOf (.ope (.prop op1)) (.prop op2) ∈ Ax →
      RangeWitness Ax ce l op2 → RangeWitness Ax ce (op1 :: l) op1

/-- Cutting a cycle: from any property on the path there is a witness using a sub-list of the
steps. -/
theorem RangeWitness.cut {Ax : List Axiom} {ce : ClassExpression} {l : List IRI} {y : IRI}
    (h : RangeWitness Ax ce l y) : ∀ x, x ∈ l → ∃ l', l'.Sublist l ∧ RangeWitness Ax ce l' x := by
  induction h with
  | range _ => intro x hx; simp at hx
  | @step l op1 op2 he hw ih =>
      intro x hx
      by_cases hxo : x = op1
      · subst hxo; exact ⟨_, List.Sublist.refl _, .step he hw⟩
      · have hxl : x ∈ l := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxo
          · exact h
        obtain ⟨l', hs, hw'⟩ := ih x hxl
        exact ⟨l', hs.cons _, hw'⟩

/-- Every witness can be made duplicate-free. -/
theorem imposesRange_nodup_witness {Ax : List Axiom} {op : IRI} {ce : ClassExpression}
    (h : ImposesRange Ax op ce) : ∃ l : List IRI, l.Nodup ∧ RangeWitness Ax ce l op := by
  induction h with
  | range hr => exact ⟨[], List.nodup_nil, .range hr⟩
  | @step op1 op2 _ he _ ih =>
      obtain ⟨l, hnd, hw⟩ := ih
      by_cases hin : op1 ∈ l
      · obtain ⟨l', hs, hw'⟩ := hw.cut op1 hin
        exact ⟨l', hnd.sublist hs, hw'⟩
      · exact ⟨op1 :: l, List.nodup_cons.mpr ⟨hin, hnd⟩, .step he hw⟩

/-- A witness with `l` steps gives the relation bounded by `l.length`. -/
theorem RangeWitness.within {Ax : List Axiom} {ce : ClassExpression} {l : List IRI} {op : IRI}
    (h : RangeWitness Ax ce l op) : ImposesRangeWithin Ax l.length op ce := by
  induction h with
  | range hr => exact .range hr
  | step he _ ih => exact .step he ih

/-- Every step of a witness starts at the source of a SubObjectPropertyOf edge. -/
theorem RangeWitness.sources {Ax : List Axiom} {ce : ClassExpression} {l : List IRI} {op : IRI}
    (h : RangeWitness Ax ce l op) : ∀ x ∈ l, x ∈ (subPropEdges Ax).map Prod.fst := by
  induction h with
  | range _ => intro x hx; simp at hx
  | @step l op1 op2 he _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact List.mem_map.mpr ⟨(x, op2), mem_subPropEdges.mpr he, rfl⟩
      · exact ih x h

/-- Counting: a duplicate-free list whose elements all occur in `L` is at most as long as `L`. -/
theorem nodup_length_le_of_subset : ∀ {l L : List IRI}, l.Nodup → (∀ x ∈ l, x ∈ L) →
    l.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, L, hnd, hsub => by
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      have hxL : x ∈ L := hsub x (List.mem_cons_self ..)
      have hsub' : ∀ y ∈ l, y ∈ L.erase x := by
        intro y hy
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr (hsub y (List.mem_cons_of_mem _ hy))
      have ih := nodup_length_le_of_subset hnd' hsub'
      rw [List.length_erase_of_mem hxL] at ih
      have hpos := List.length_pos_of_mem hxL
      simp only [List.length_cons]
      omega

/-- 2.2.6: "imposes a range restriction" holds iff it holds within |E| SubObjectPropertyOf
steps (E = the SubObjectPropertyOf axioms between named properties). -/
theorem imposesRange_iff_bounded {Ax : List Axiom} {op : IRI} {ce : ClassExpression} :
    ImposesRange Ax op ce ↔ ImposesRangeWithin Ax (subPropEdges Ax).length op ce := by
  constructor
  · intro h
    obtain ⟨l, hnd, hw⟩ := imposesRange_nodup_witness h
    have hle : l.length ≤ (subPropEdges Ax).length := by
      have := nodup_length_le_of_subset hnd hw.sources
      simpa using this
    exact hw.within.mono _ hle
  · intro h; exact imposesRange_iff_within.mpr ⟨_, h⟩

/-- The unbounded 2.2.6 restriction equals the one bounded by |E| steps. -/
theorem elRangeRestriction_iff_bounded (Ax : List Axiom) :
    ELRangeRestriction Ax ↔ ELRangeRestrictionWithin Ax (subPropEdges Ax).length := by
  simp only [ELRangeRestriction, ELRangeRestrictionWithin, imposesRange_iff_bounded]

/-- The executable check of 2.2.6 decides the restriction exactly as stated. -/
theorem elRangeRestrictionB_correct (Ax : List Axiom) :
    elRangeRestrictionB Ax = true ↔ ELRangeRestriction Ax := by
  rw [elRangeRestrictionB_iff, elRangeRestriction_iff_bounded]

/-- OWL 2 EL membership, unfolded: the Section 11 parameter, the grammar of 6.1 on every axiom,
and the 2.2.6 restriction (unbounded, as stated). -/
theorem inEL_iff (S11 : Ontology → Bool) (O : Ontology) :
    inEL S11 O = true ↔
      S11 O = true ∧ (∀ ax ∈ O.axioms, elAxiom ax = true) ∧ ELRangeRestriction O.axioms := by
  simp only [inEL, Bool.and_eq_true, List.all_eq_true, elRangeRestrictionB_correct, and_assoc]

end Owl2Verify.SemWeb.Full.OwlProfilesFull
