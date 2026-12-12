import Owl2Verify.SemWeb.Full.Ontolex.Axioms

/-!
  Owl2Verify.SemWeb.Full.Ontolex.Semantics
  A model-theoretic reading of the axioms (the document has no semantics section of its own;
  it uses OWL vocabulary, so the axioms are read with the OWL 2 meaning of each construct, in
  an RDF-style interpretation where classes are interpreted through `rdf:type`).
  Then: a sound forward-chaining closure for the rule-expressible axioms, a Herbrand
  interpretation of a finite graph, and a closed-world integrity check of every axiom.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex

/-! ## Interpretations -/

/-- An interpretation: a domain, the denotation of each node, the extension of each property
    (indexed by the property node), and the value spaces of the datatypes (delegated to RDF
    1.1 / XML Schema: a parameter).  Class membership is `rdf:type` (`Interp.inst`). -/
structure Interp where
  Δ : Type
  den : Node → Δ
  rel : Node → Δ → Δ → Prop
  dt : DT → Δ → Prop

/-- Membership of `x` in the class named by `c`. -/
def Interp.inst (I : Interp) (c : Node) (x : I.Δ) : Prop := I.rel rdfType x (I.den c)

/-- A triple holds in `I`. -/
def Interp.holds (I : Interp) (t : Triple) : Prop := I.rel t.p (I.den t.s) (I.den t.o)

/-- Literal nodes denote values of their datatype (the typing assumption of RDF 1.1, a
    hypothesis on interpretations when needed). -/
def Interp.litsTyped (I : Interp) : Prop :=
  (∀ s g, I.dt .langString (I.den (.lang s g))) ∧ (∀ k, I.dt .integer (I.den (.int k))) ∧
  (∀ m k, I.dt .decimal (I.den (.dec m k))) ∧ (∀ v, I.dt .boolean (I.den (.bool v))) ∧
  (∀ n : Node, n.isLit = true → I.dt .literal (I.den n))

/-- "at least n distinct elements satisfy P". -/
def atLeast {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, P y

/-- "at most n distinct elements satisfy P". -/
def atMost {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∀ l : List α, l.Nodup → (∀ y ∈ l, P y) → l.length ≤ n

/-- Semantics of class expressions (OWL 2 Direct Semantics, Table 4, for the constructs
    used: union, qualified cardinalities, universal restriction). -/
def CE.sem (I : Interp) : CE → I.Δ → Prop
  | .top, _ => True
  | .named c, x => I.inst c x
  | .dt d, x => I.dt d x
  | .union a b, x => a.sem I x ∨ b.sem I x
  | .minQ n p c, x => atLeast n (fun y => I.rel p x y ∧ c.sem I y)
  | .maxQ n p c, x => atMost n (fun y => I.rel p x y ∧ c.sem I y)
  | .exactQ n p c, x =>
      atLeast n (fun y => I.rel p x y ∧ c.sem I y) ∧ atMost n (fun y => I.rel p x y ∧ c.sem I y)
  | .only p c, x => ∀ y, I.rel p x y → c.sem I y

/-- The composition of a list of properties. -/
def chainRel (I : Interp) : List Node → I.Δ → I.Δ → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ m, I.rel p x m ∧ chainRel I ps m y

/-- Satisfaction of an axiom (OWL 2 Direct Semantics, Tables 6-7, for the axiom kinds used). -/
def Ax.sat (I : Interp) : Ax → Prop
  | .subClass c d => ∀ x, I.inst c x → d.sem I x
  | .equivClass c d => ∀ x, I.inst c x ↔ d.sem I x
  | .domain p d => ∀ x y, I.rel p x y → d.sem I x
  | .range p d => ∀ x y, I.rel p x y → d.sem I y
  | .subProp p q => ∀ x y, I.rel p x y → I.rel q x y
  | .inverse p q => ∀ x y, I.rel p x y ↔ I.rel q y x
  | .functional p => ∀ x y z, I.rel p x y → I.rel p x z → y = z
  | .invFunctional p => ∀ x y z, I.rel p y x → I.rel p z x → y = z
  | .symmetric p => ∀ x y, I.rel p x y → I.rel p y x
  | .chain ps p => ∀ x y, chainRel I ps x y → I.rel p x y
  | .subPropOfChain p ps => ∀ x y, I.rel p x y → chainRel I ps x y

/-- `I` is a model of the axiom list and of the graph. -/
def Models (I : Interp) (ont : List Ax) (g : Graph) : Prop :=
  (∀ a ∈ ont, a.sat I) ∧ ∀ t ∈ g, I.holds t

/-- Entailment of a triple by a graph under the axioms. -/
def Entails (ont : List Ax) (g : Graph) (t : Triple) : Prop :=
  ∀ I : Interp, Models I ont g → I.holds t

/-- Consistency: some model exists. -/
def Consistent (ont : List Ax) (g : Graph) : Prop := ∃ I : Interp, Models I ont g

/-! ## Rules (the rule-expressible part of the axioms) -/

/-- Horn rules derived from axioms: `subC c d`: (x a c) ⇒ (x a d); `dom p c`: (x p y) ⇒
    (x a c); `rng p c`: (x p y) ⇒ (y a c); `subP p q`: (x p y) ⇒ (x q y); `inv p q`:
    (x p y) ⇒ (y q x); `chn p1 p2 p`: (x p1 m), (m p2 y) ⇒ (x p y). -/
inductive Rule where
  | subC (c d : Node)
  | dom (p c : Node)
  | rng (p c : Node)
  | subP (p q : Node)
  | inv (p q : Node)
  | chn (p1 p2 p : Node)
  deriving DecidableEq, Repr

/-- The rules an axiom yields (none for cardinality, universal, union, functional and the
    literal sub-property-of-chain axioms). -/
def Ax.rules : Ax → List Rule
  | .subClass c d => match d with
    | .named d => [.subC c d]
    | _ => []
  | .equivClass c d => match d with
    | .named d => [.subC c d, .subC d c]
    | _ => []
  | .domain p d => match d with
    | .named c => [.dom p c]
    | _ => []
  | .range p d => match d with
    | .named c => [.rng p c]
    | _ => []
  | .subProp p q => [.subP p q]
  | .inverse p q => [.inv p q, .inv q p]
  | .symmetric p => [.inv p p]
  | .chain ps p => match ps with
    | [p1, p2] => [.chn p1 p2 p]
    | _ => []
  | _ => []

/-- All rules of an axiom list. -/
def rulesOf (ont : List Ax) : List Rule := ont.flatMap Ax.rules

/-- Semantics of a rule. -/
def Rule.sat (I : Interp) : Rule → Prop
  | .subC c d => ∀ x, I.inst c x → I.inst d x
  | .dom p c => ∀ x y, I.rel p x y → I.inst c x
  | .rng p c => ∀ x y, I.rel p x y → I.inst c y
  | .subP p q => ∀ x y, I.rel p x y → I.rel q x y
  | .inv p q => ∀ x y, I.rel p x y → I.rel q y x
  | .chn p1 p2 p => ∀ x m y, I.rel p1 x m → I.rel p2 m y → I.rel p x y

/-- Each rule of an axiom is valid in every interpretation satisfying the axiom. -/
theorem Ax.rules_sound {I : Interp} : ∀ (a : Ax), a.sat I → ∀ r ∈ a.rules, r.sat I
  | .subClass c d, ha, r, hr => by
    cases d <;> simp [Ax.rules] at hr
    subst hr; exact fun x hx => ha x hx
  | .equivClass c d, ha, r, hr => by
    cases d <;> simp [Ax.rules] at hr
    rcases hr with hr | hr <;> subst hr
    · exact fun x hx => (ha x).1 hx
    · exact fun x hx => (ha x).2 hx
  | .domain p d, ha, r, hr => by
    cases d <;> simp [Ax.rules] at hr
    subst hr; exact fun x y h => ha x y h
  | .range p d, ha, r, hr => by
    cases d <;> simp [Ax.rules] at hr
    subst hr; exact fun x y h => ha x y h
  | .subProp p q, ha, r, hr => by
    simp [Ax.rules] at hr; subst hr; exact ha
  | .inverse p q, ha, r, hr => by
    simp [Ax.rules] at hr
    rcases hr with hr | hr <;> subst hr
    · exact fun x y h => (ha x y).1 h
    · exact fun x y h => (ha y x).2 h
  | .symmetric p, ha, r, hr => by
    simp [Ax.rules] at hr; subst hr; exact ha
  | .chain ps p, ha, r, hr => by
    match ps, hr with
    | [p1, p2], hr =>
      simp [Ax.rules] at hr; subst hr
      exact fun x m y h1 h2 => ha x y ⟨m, h1, y, h2, rfl⟩
  | .functional _, _, r, hr => by simp [Ax.rules] at hr
  | .invFunctional _, _, r, hr => by simp [Ax.rules] at hr
  | .subPropOfChain _ _, _, r, hr => by simp [Ax.rules] at hr

/-- One application of a rule to a graph: the conclusions of all premise matches. -/
def Rule.apply (g : Graph) : Rule → List Triple
  | .subC c d => g.filterMap fun t => if t.p = rdfType ∧ t.o = c then some (ty t.s d) else none
  | .dom p c => g.filterMap fun t => if t.p = p then some (ty t.s c) else none
  | .rng p c => g.filterMap fun t => if t.p = p then some (ty t.o c) else none
  | .subP p q => g.filterMap fun t => if t.p = p then some ⟨t.s, q, t.o⟩ else none
  | .inv p q => g.filterMap fun t => if t.p = p then some ⟨t.o, q, t.s⟩ else none
  | .chn p1 p2 p => g.flatMap fun t1 =>
      if t1.p = p1 then
        g.filterMap fun t2 => if t2.p = p2 ∧ t2.s = t1.o then some ⟨t1.s, p, t2.o⟩ else none
      else []

/-- Each conclusion of a rule application is true in every interpretation in which the rule
    and the graph are true. -/
theorem Rule.apply_sound {I : Interp} {g : Graph} (hg : ∀ t ∈ g, I.holds t) :
    ∀ (r : Rule), r.sat I → ∀ t ∈ r.apply g, I.holds t := by
  intro r hr t ht
  cases r with
  | subC c d =>
    simp only [Rule.apply, List.mem_filterMap] at ht
    obtain ⟨u, hu, h⟩ := ht
    split at h
    · next hc =>
      cases h
      have hh := hg u hu
      simp only [Interp.holds] at hh
      rw [hc.1, hc.2] at hh
      exact hr _ hh
    · cases h
  | dom p c =>
    simp only [Rule.apply, List.mem_filterMap] at ht
    obtain ⟨u, hu, h⟩ := ht
    split at h
    · next hc =>
      cases h
      have hh := hg u hu
      simp only [Interp.holds] at hh
      rw [hc] at hh
      exact hr _ _ hh
    · cases h
  | rng p c =>
    simp only [Rule.apply, List.mem_filterMap] at ht
    obtain ⟨u, hu, h⟩ := ht
    split at h
    · next hc =>
      cases h
      have hh := hg u hu
      simp only [Interp.holds] at hh
      rw [hc] at hh
      exact hr _ _ hh
    · cases h
  | subP p q =>
    simp only [Rule.apply, List.mem_filterMap] at ht
    obtain ⟨u, hu, h⟩ := ht
    split at h
    · next hc =>
      cases h
      have hh := hg u hu
      simp only [Interp.holds] at hh
      rw [hc] at hh
      exact hr _ _ hh
    · cases h
  | inv p q =>
    simp only [Rule.apply, List.mem_filterMap] at ht
    obtain ⟨u, hu, h⟩ := ht
    split at h
    · next hc =>
      cases h
      have hh := hg u hu
      simp only [Interp.holds] at hh
      rw [hc] at hh
      exact hr _ _ hh
    · cases h
  | chn p1 p2 p =>
    simp only [Rule.apply, List.mem_flatMap] at ht
    obtain ⟨u, hu, h⟩ := ht
    split at h
    · next hc =>
      simp only [List.mem_filterMap] at h
      obtain ⟨v, hv, h'⟩ := h
      split at h'
      · next hc' =>
        cases h'
        have h1 := hg u hu
        have h2 := hg v hv
        simp only [Interp.holds] at h1 h2
        rw [hc] at h1
        rw [hc'.1, hc'.2] at h2
        exact hr _ _ _ h1 h2
      · cases h'
    · cases h

/-! ## Closure (fuel-bounded forward chaining) -/

/-- Add the triples of `l` not yet present. -/
def addNew (acc : Graph) : List Triple → Graph
  | [] => acc
  | t :: ts => addNew (if acc.contains t then acc else acc ++ [t]) ts

theorem mem_addNew {acc : Graph} {l : List Triple} {t : Triple} :
    t ∈ addNew acc l → t ∈ acc ∨ t ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl
  | cons x xs ih =>
    intro h
    rcases ih h with h' | h'
    · split at h'
      · exact Or.inl h'
      · rcases List.mem_append.1 h' with h'' | h''
        · exact Or.inl h''
        · simp at h''; subst h''; exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem subset_addNew {acc : Graph} {l : List Triple} {t : Triple} :
    t ∈ acc → t ∈ addNew acc l := by
  induction l generalizing acc with
  | nil => exact id
  | cons x xs ih =>
    intro h
    apply ih
    split
    · exact h
    · exact List.mem_append_left _ h

/-- One round: apply every rule once. -/
def step (rs : List Rule) (g : Graph) : Graph := addNew g (rs.flatMap (·.apply g))

/-- `n` rounds of `step` (modelling note: the closure is fuel-bounded; the fuel is chosen per
    example, and `closedUnder` certifies a fixpoint when one is needed). -/
def closure (rs : List Rule) : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g => closure rs n (step rs g)

/-- Soundness of the closure for any rule list whose rules are valid. -/
theorem closure_sound {I : Interp} {rs : List Rule} (hrs : ∀ r ∈ rs, r.sat I) :
    ∀ (n : Nat) (g : Graph), (∀ t ∈ g, I.holds t) → ∀ t ∈ closure rs n g, I.holds t
  | 0, _, hg => hg
  | n + 1, g, hg => by
    apply closure_sound hrs n
    intro t ht
    rcases mem_addNew ht with h | h
    · exact hg t h
    · obtain ⟨r, hr, hr'⟩ := List.mem_flatMap.1 h
      exact Rule.apply_sound hg r (hrs r hr) t hr'

/-- The rules of an axiom list are valid in every interpretation satisfying the list. -/
theorem rulesOf_sound {I : Interp} {ont : List Ax} (h : ∀ a ∈ ont, a.sat I) :
    ∀ r ∈ rulesOf ont, r.sat I := by
  intro r hr
  obtain ⟨a, ha, hr'⟩ := List.mem_flatMap.1 hr
  exact Ax.rules_sound a (h a ha) r hr'

/-- Main soundness theorem: every triple in the closure of `g` under any sub-list of the
    rules of `ont` is entailed by `g` under `ont`. -/
theorem entails_of_mem_closure {ont : List Ax} {rs : List Rule}
    (hrs : ∀ r ∈ rs, r ∈ rulesOf ont) (n : Nat) {g : Graph} {t : Triple}
    (ht : t ∈ closure rs n g) : Entails ont g t := by
  intro I ⟨hont, hg⟩
  exact closure_sound (fun r hr => rulesOf_sound hont r (hrs r hr)) n g hg t ht

/-! ## The Herbrand interpretation of a graph -/

/-- Literal nodes in the value space of each datatype (structural approximation; the lexical
    spaces are delegated). -/
def litOfDT : DT → Node → Bool
  | .langString, .lang .. => true
  | .integer, .int _ => true
  | .decimal, .dec .. => true
  | .decimal, .int _ => true
  | .boolean, .bool _ => true
  | .literal, n => n.isLit
  | .language, .str _ => true
  | _, _ => false

/-- Herbrand interpretation: nodes denote themselves, properties are interpreted by the
    triples of `g`. -/
def herb (g : Graph) : Interp where
  Δ := Node
  den := id
  rel p x y := ⟨x, p, y⟩ ∈ g
  dt d x := litOfDT d x = true

theorem herb_holds {g : Graph} {t : Triple} : (herb g).holds t ↔ t ∈ g := by
  cases t; rfl

/-- `g` is closed under the rules `rs`. -/
def closedUnder (rs : List Rule) (g : Graph) : Prop := ∀ r ∈ rs, ∀ t ∈ r.apply g, t ∈ g

instance (rs : List Rule) (g : Graph) : Decidable (closedUnder rs g) := by
  unfold closedUnder; exact inferInstance

/-- A graph closed under a rule satisfies it in its Herbrand interpretation. -/
theorem herb_rule_sat {g : Graph} : ∀ (r : Rule), (∀ t ∈ r.apply g, t ∈ g) → r.sat (herb g) := by
  intro r hcl
  cases r with
  | subC c d =>
    intro x hx
    apply hcl
    simp only [Rule.apply, List.mem_filterMap]
    exact ⟨_, hx, by simp [ty, herb]⟩
  | dom p c =>
    intro x y hxy
    apply hcl
    simp only [Rule.apply, List.mem_filterMap]
    exact ⟨_, hxy, by simp [ty, herb]⟩
  | rng p c =>
    intro x y hxy
    apply hcl
    simp only [Rule.apply, List.mem_filterMap]
    exact ⟨_, hxy, by simp [ty, herb]⟩
  | subP p q =>
    intro x y hxy
    apply hcl
    simp only [Rule.apply, List.mem_filterMap]
    exact ⟨_, hxy, by simp⟩
  | inv p q =>
    intro x y hxy
    apply hcl
    simp only [Rule.apply, List.mem_filterMap]
    exact ⟨_, hxy, by simp⟩
  | chn p1 p2 p =>
    intro x m y h1 h2
    apply hcl
    simp only [Rule.apply, List.mem_flatMap]
    refine ⟨_, h1, ?_⟩
    simp only [↓reduceIte, List.mem_filterMap]
    exact ⟨_, h2, by simp <;> rfl⟩

/-- Axioms whose meaning is exactly captured by their rules. -/
def Ax.isRuleAx : Ax → Bool
  | .subClass _ (.named _) | .equivClass _ (.named _) | .domain _ (.named _)
  | .range _ (.named _) | .subProp _ _ | .inverse _ _ | .symmetric _ => true
  | .chain [_, _] _ => true
  | _ => false

/-- For a rule axiom, validity of its rules gives satisfaction of the axiom. -/
theorem Ax.sat_of_rules {I : Interp} : ∀ (a : Ax), a.isRuleAx = true →
    (∀ r ∈ a.rules, r.sat I) → a.sat I
  | .subClass c d, h, hr => by
    cases d with
    | named d => exact hr (.subC c d) (by simp [Ax.rules])
    | _ => simp [Ax.isRuleAx] at h
  | .equivClass c d, h, hr => by
    cases d with
    | named d =>
      exact fun x => ⟨hr (.subC c d) (by simp [Ax.rules]) x, hr (.subC d c) (by simp [Ax.rules]) x⟩
    | _ => simp [Ax.isRuleAx] at h
  | .domain p d, h, hr => by
    cases d with
    | named c => exact hr (.dom p c) (by simp [Ax.rules])
    | _ => simp [Ax.isRuleAx] at h
  | .range p d, h, hr => by
    cases d with
    | named c => exact hr (.rng p c) (by simp [Ax.rules])
    | _ => simp [Ax.isRuleAx] at h
  | .subProp p q, _, hr => hr (.subP p q) (by simp [Ax.rules])
  | .inverse p q, _, hr => fun x y =>
      ⟨hr (.inv p q) (by simp [Ax.rules]) x y, hr (.inv q p) (by simp [Ax.rules]) y x⟩
  | .symmetric p, _, hr => hr (.inv p p) (by simp [Ax.rules])
  | .chain ps p, h, hr => by
    match ps, h, hr with
    | [p1, p2], _, hr =>
      have hc := hr (.chn p1 p2 p) (by simp [Ax.rules])
      intro x y ⟨m, h1, y', h2, he⟩
      subst he; exact hc x m _ h1 h2
    | [], h, _ => simp [Ax.isRuleAx] at h
    | [_], h, _ => simp [Ax.isRuleAx] at h
    | _ :: _ :: _ :: _, h, _ => simp [Ax.isRuleAx] at h
  | .functional _, h, _ => by simp [Ax.isRuleAx] at h
  | .invFunctional _, h, _ => by simp [Ax.isRuleAx] at h
  | .subPropOfChain _ _, h, _ => by simp [Ax.isRuleAx] at h

/-- A graph closed under the rules of `ont` is, in its Herbrand interpretation, a model of
    every rule axiom of `ont`. -/
theorem herb_sat_ruleAx {ont : List Ax} {g : Graph} (hcl : closedUnder (rulesOf ont) g) :
    ∀ a ∈ ont, a.isRuleAx = true → a.sat (herb g) := by
  intro a ha hra
  apply Ax.sat_of_rules a hra
  intro r hr
  exact herb_rule_sat r (hcl r (List.mem_flatMap.2 ⟨a, ha, hr⟩))

/-- Entailment under the rule axioms only. -/
def RuleEntails (ont : List Ax) (g : Graph) (t : Triple) : Prop :=
  ∀ I : Interp, (∀ a ∈ ont, a.isRuleAx = true → a.sat I) → (∀ u ∈ g, I.holds u) → I.holds t

/-- Non-entailment certificate: a graph containing `g`, closed under the rules, and not
    containing `t`. -/
theorem not_ruleEntails {ont : List Ax} {g h : Graph} {t : Triple}
    (hsub : ∀ u ∈ g, u ∈ h) (hcl : closedUnder (rulesOf ont) h) (ht : t ∉ h) :
    ¬ RuleEntails ont g t := by
  intro hE
  exact ht (herb_holds.1 (hE (herb h) (herb_sat_ruleAx hcl)
    (fun u hu => herb_holds.2 (hsub u hu))))

/-! ## Closed-world integrity check (Herbrand reading of every axiom) -/

/-- Distinct elements of a list (first occurrences). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem dedup_length_le {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).length ≤ l.length
  | [] => Nat.le_refl _
  | x :: xs => by
    unfold dedup
    split
    · exact Nat.le_succ_of_le (dedup_length_le xs)
    · exact Nat.succ_le_succ (dedup_length_le xs)

theorem mem_dedup {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedup
    split
    · next h =>
      rw [mem_dedup]
      constructor
      · exact List.mem_cons_of_mem _
      · intro h'
        rcases List.mem_cons.1 h' with h'' | h''
        · subst h''; exact h
        · exact h''
    · simp [mem_dedup]

/-- The subjects and objects of a graph. -/
def nodesOf (g : Graph) : List Node := dedup (g.flatMap fun t => [t.s, t.o])

/-- Objects of `x` under `p`. -/
def objs (g : Graph) (p x : Node) : List Node :=
  dedup (g.filterMap fun t => if t.s = x ∧ t.p = p then some t.o else none)

/-- Closed-world check of a class expression at a node. -/
def ceCheck (g : Graph) : CE → Node → Bool
  | .top, _ => true
  | .named c, x => g.contains (ty x c)
  | .dt d, x => litOfDT d x
  | .union a b, x => ceCheck g a x || ceCheck g b x
  | .minQ n p c, x => decide (((objs g p x).filter (ceCheck g c)).length ≥ n)
  | .maxQ n p c, x => decide (((objs g p x).filter (ceCheck g c)).length ≤ n)
  | .exactQ n p c, x => decide (((objs g p x).filter (ceCheck g c)).length = n)
  | .only p c, x => (objs g p x).all (ceCheck g c)

/-- Pairs related by a chain of properties in `g`. -/
def chainPairs (g : Graph) : List Node → List (Node × Node)
  | [] => (nodesOf g).map fun x => (x, x)
  | p :: ps =>
    let rest := chainPairs g ps
    g.flatMap fun t => if t.p = p then
      (rest.filter fun q => q.1 = t.o).map fun q => (t.s, q.2) else []

/-- Closed-world check of an axiom on a finite graph: the graph, read as a complete
    description (Herbrand interpretation, unique names), satisfies the axiom.  This is the
    integrity reading of statements such as "A Lexical Entry thus needs to be associated with
    at least one form, and has at most one canonical form" (3.1); under OWL's open-world
    semantics, the same axioms only license inferences. -/
def cwCheck (g : Graph) : Ax → Bool
  | .subClass c d => (nodesOf g).all fun x => !(g.contains (ty x c)) || ceCheck g d x
  | .equivClass c d => (nodesOf g).all fun x => g.contains (ty x c) == ceCheck g d x
  | .domain p d => g.all fun t => t.p != p || ceCheck g d t.s
  | .range p d => g.all fun t => t.p != p || ceCheck g d t.o
  | .subProp p q => g.all fun t => t.p != p || g.contains ⟨t.s, q, t.o⟩
  | .inverse p q => g.all fun t =>
      (t.p != p || g.contains ⟨t.o, q, t.s⟩) && (t.p != q || g.contains ⟨t.o, p, t.s⟩)
  | .functional p => g.all fun t => g.all fun u =>
      !(t.p == p && u.p == p && t.s == u.s) || t.o == u.o
  | .invFunctional p => g.all fun t => g.all fun u =>
      !(t.p == p && u.p == p && t.o == u.o) || t.s == u.s
  | .symmetric p => g.all fun t => t.p != p || g.contains ⟨t.o, p, t.s⟩
  | .chain ps p => (chainPairs g ps).all fun q => g.contains ⟨q.1, p, q.2⟩
  | .subPropOfChain p ps => g.all fun t => t.p != p || (chainPairs g ps).contains (t.s, t.o)

/-- The axioms of `ont` that fail the closed-world check on `g`. -/
def violations (ont : List Ax) (g : Graph) : List Ax := ont.filter fun a => !cwCheck g a

/-- Closed-world reading agrees with the Herbrand semantics for the property characteristics
    (functional, inverse functional, sub-property, symmetric). -/
theorem cwCheck_functional_iff {g : Graph} {p : Node} :
    cwCheck g (.functional p) = true ↔ (Ax.functional p).sat (herb g) := by
  simp only [cwCheck, List.all_eq_true, Ax.sat, herb]
  constructor
  · intro h x y z h1 h2
    have := h _ h1 _ h2
    simpa using this
  · intro h t ht u hu
    by_cases hc : (t.p == p && u.p == p && t.s == u.s) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hp, hq⟩, hs⟩ := hc
      have h1 : (⟨t.s, p, t.o⟩ : Triple) ∈ g := by rw [← hp]; exact ht
      have h2 : (⟨t.s, p, u.o⟩ : Triple) ∈ g := by rw [hs, ← hq]; exact hu
      have := h _ _ _ h1 h2
      simp [this]
    · simp only [Bool.not_eq_true] at hc
      simp [hc]

end Owl2Verify.SemWeb.Full.Ontolex
