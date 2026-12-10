/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 4: an executable
forward-chaining interpreter for the OWL 2 RL/RDF rules of Section 4.3 over finite graphs of
generalized triples, and its soundness with respect to the first-order semantics of `Rules.lean`.

Design: generate and test. For each rule, an enumerator proposes variable bindings (matching
triple patterns against the graph, walking RDF lists, and enumerating unbound guard variables
over the terms of the graph plus the finite constant lists of the guards); every proposal is then
re-checked by `checkItem`, a direct Boolean reading of `Item.holds` over the graph. Soundness
needs only the checker; the enumerator affects completeness only.

Modelling notes (fuel):
* RDF lists are walked to depth |G| + 1. A generalized graph can contain a cyclic list (for
  example h rdf:rest h), which ruleMatches LIST[...] for unboundedly many n; the interpreter only
  finds the ruleMatches up to that depth (Observation O11).
* The fact rules of Table 8 ("for each literal lt") have infinitely many instances; the
  interpreter instantiates them only for literals occurring in the current graph.
* `closure n` performs at most n rounds; it stops early at a fixpoint or when `false` is derived.
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Rules

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-- The objects o with T(s, p, o) in G. -/
def objs (G : List Triple) (s p : Term) : List Term :=
  (G.filter fun t => t.1 == s && t.2.1 == p).map fun t => t.2.2

theorem mem_objs {G : List Triple} {s p o : Term} (h : o ∈ objs G s p) : (s, p, o) ∈ G := by
  simp only [objs, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a, b, c⟩, ⟨hm, h1, h2⟩, rfl⟩ := h
  simp only at h1 h2
  subst h1 h2
  exact hm

/-- All element lists e1, ..., en (n ≥ 1) with LIST[h, e1, ..., en] in G, walked to depth `n`. -/
def lists (G : List Triple) : Nat → Term → List (List Term)
  | 0, _ => []
  | n + 1, h =>
      (objs G h (.v "rdf:first")).flatMap fun e =>
        (if (objs G h (.v "rdf:rest")).contains (.v "rdf:nil") then [[e]] else []) ++
        ((objs G h (.v "rdf:rest")).flatMap fun z => (lists G n z).map (e :: ·))

theorem lists_ne_nil {G : List Triple} : ∀ {n : Nat} {h : Term} {l : List Term},
    l ∈ lists G n h → l ≠ []
  | 0, _, _, hl => by simp [lists] at hl
  | n + 1, h, l, hl => by
      simp only [lists, List.mem_flatMap, List.mem_append, List.mem_map] at hl
      obtain ⟨e, _, hl⟩ := hl
      rcases hl with hl | ⟨z, _, l', _, rfl⟩
      · split at hl
        · simp at hl; subst hl; simp
        · simp at hl
      · simp

theorem lists_sound {G : List Triple} : ∀ {n : Nat} {h : Term} {l : List Term},
    l ∈ lists G n h → IsList (· ∈ G) h l
  | 0, _, _, hl => by simp [lists] at hl
  | n + 1, h, l, hl => by
      simp only [lists, List.mem_flatMap, List.mem_append, List.mem_map] at hl
      obtain ⟨e, he, hl⟩ := hl
      have hfirst := mem_objs he
      rcases hl with hl | ⟨z, hz, l', hl', rfl⟩
      · split at hl
        · rename_i hnil
          simp at hl; subst hl
          exact ⟨hfirst, mem_objs (List.contains_iff_mem.mp hnil)⟩
        · simp at hl
      · have hne := lists_ne_nil hl'
        have ih := lists_sound hl'
        match l', hne, ih with
        | e' :: es, _, ih => exact ⟨hfirst, z, mem_objs hz, ih⟩

/-- The end points of the chain T(u, p1, u2) ... T(un, pn, v) in G. -/
def pathEnds (G : List Triple) : Term → List Term → List Term
  | u, [] => [u]
  | u, p :: ps => (objs G u p).flatMap fun w => pathEnds G w ps

theorem pathEnds_sound {G : List Triple} : ∀ {u : Term} {l : List Term} {v : Term},
    v ∈ pathEnds G u l → Path (· ∈ G) u l v
  | u, [], v, h => by simp [pathEnds] at h; exact h.symm
  | u, p :: ps, v, h => by
      simp only [pathEnds, List.mem_flatMap] at h
      obtain ⟨w, hw, hv⟩ := h
      exact ⟨w, mem_objs hw, pathEnds_sound hv⟩

/-- All pairs (l[i], l[j]) with i < j. -/
def pairsLt : List Term → List (Term × Term)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ pairsLt rest

theorem pairsLt_sound : ∀ {l : List Term} {a b : Term}, (a, b) ∈ pairsLt l →
    ∃ i j : Nat, i < j ∧ l[i]? = some a ∧ l[j]? = some b
  | [], _, _, h => by simp [pairsLt] at h
  | c :: rest, a, b, h => by
      simp only [pairsLt, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      rcases h with ⟨b', hb', rfl, rfl⟩ | h
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb'
        exact ⟨0, j + 1, Nat.succ_pos _, rfl, by simpa using hj⟩
      · obtain ⟨i, j, hij, hi, hj⟩ := pairsLt_sound h
        exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, by simpa using hi, by simpa using hj⟩

/-- The terms occurring in G. -/
def termsOf (G : List Triple) : List Term := G.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- Boolean reading of `Item.holds` over the finite graph G (lists walked to depth `fuel`). -/
def checkItem (D : DatatypeMap) (G : List Triple) (fuel : Nat) (σ : String → Term) :
    Item → Bool
  | .tri a => G.contains (a.inst σ)
  | .member h e => (lists G fuel (h.inst σ)).any fun l => l.contains (σ e)
  | .pair h e1 e2 => (lists G fuel (h.inst σ)).any fun l => (pairsLt l).contains (σ e1, σ e2)
  | .all h e z atoms => (lists G fuel (h.inst σ)).any fun l =>
      l.all fun c => (Term.bnode 0 :: termsOf G).any fun w =>
        atoms.all fun a => G.contains (a.inst (upd (upd σ e c) z w))
  | .chain h u v => (lists G fuel (h.inst σ)).any fun l => (pathEnds G (σ u) l).contains (σ v)
  | .guard g => g.check D σ

/-- The checker is sound: an accepted item holds in the interpretation "T(t) iff t ∈ G". -/
theorem checkItem_sound (D : DatatypeMap) (G : List Triple) (fuel : Nat) (σ : String → Term) :
    ∀ it : Item, checkItem D G fuel σ it = true → it.holds D (· ∈ G) σ
  | .tri a, h => by
      simp only [checkItem, List.contains_iff_mem] at h
      exact h
  | .member hd e, h => by
      simp only [checkItem, List.any_eq_true, List.contains_iff_mem] at h
      obtain ⟨l, hl, he⟩ := h
      exact ⟨l, lists_sound hl, he⟩
  | .pair hd e1 e2, h => by
      simp only [checkItem, List.any_eq_true, List.contains_iff_mem] at h
      obtain ⟨l, hl, hp⟩ := h
      exact ⟨l, lists_sound hl, pairsLt_sound hp⟩
  | .all hd e z atoms, h => by
      simp only [checkItem, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨l, hl, hall⟩ := h
      refine ⟨l, lists_sound hl, fun c hc => ?_⟩
      obtain ⟨w, _, hw⟩ := hall c hc
      exact ⟨w, hw⟩
  | .chain hd u v, h => by
      simp only [checkItem, List.any_eq_true, List.contains_iff_mem] at h
      obtain ⟨l, hl, hv⟩ := h
      exact ⟨l, lists_sound hl, pathEnds_sound hv⟩
  | .guard g, h => h

/-! ## Enumeration of candidate bindings -/

/-- Partial substitutions. -/
abbrev Subst := List (String × Term)

/-- The total assignment of a partial substitution (unbound variables go to `_:0`). -/
def Subst.total (σ : Subst) : String → Term := fun x => (σ.lookup x).getD default

/-- Bind a variable, or check its current binding. -/
def bindVar (σ : Subst) (x : String) (t : Term) : Option Subst :=
  match σ.lookup x with
  | some t' => if t' = t then some σ else none
  | none => some ((x, t) :: σ)

/-- Match a pattern term. -/
def matchPT (σ : Subst) : PT → Term → Option Subst
  | .var x, t => bindVar σ x t
  | .const c, t => if c = t then some σ else none

/-- Match a triple pattern against a triple. -/
def matchPat (σ : Subst) (a : Pat) (tr : Triple) : Option Subst :=
  (matchPT σ a.s tr.1).bind fun σ => (matchPT σ a.p tr.2.1).bind fun σ => matchPT σ a.o tr.2.2

/-- Candidate values for unbound variables: the terms of the graph (without duplicates). -/
def candVals (G : List Triple) : List Term := (termsOf G).eraseDups

/-- The literals occurring in G. -/
def literalsOf (G : List Triple) : List Term :=
  (candVals G).filter fun t => match t with | .lit _ => true | _ => false

/-- Bind every still-unbound variable of `xs` to every candidate value. -/
def bindAll (G : List Triple) : Subst → List String → List Subst
  | σ, [] => [σ]
  | σ, x :: xs =>
      if (σ.lookup x).isSome then bindAll G σ xs
      else (candVals G).flatMap fun t => bindAll G ((x, t) :: σ) xs

/-- Variables of a pattern term. -/
def PT.vars : PT → List String
  | .var x => [x]
  | .const _ => []

/-- Variables of a triple pattern. -/
def Pat.vars (a : Pat) : List String := a.s.vars ++ a.p.vars ++ a.o.vars

/-- Variables of a guard. -/
def Guard.vars : Guard → List String
  | .isLiteral x | .supportedDatatype x | .builtinAnnotationProperty x => [x]
  | .valueIn x y | .valueNotIn x y | .sameValue x y | .differentValue x y => [x, y]

/-- Bind a variable to each element of a list of values. -/
def bindEach (σ : Subst) (x : String) (ts : List Term) : List Subst :=
  ts.filterMap fun t => bindVar σ x t

/-- Candidate extensions of σ for one body item. -/
def enumItem (G : List Triple) (fuel : Nat) (σ : Subst) : Item → List Subst
  | .tri a => G.filterMap (matchPat σ a)
  | .member h e => (bindAll G σ h.vars).flatMap fun σ =>
      (lists G fuel (h.inst σ.total)).flatMap fun l => bindEach σ e l
  | .pair h e1 e2 => (bindAll G σ h.vars).flatMap fun σ =>
      (lists G fuel (h.inst σ.total)).flatMap fun l => (pairsLt l).flatMap fun ab =>
        (bindVar σ e1 ab.1).toList.flatMap fun σ => (bindVar σ e2 ab.2).toList
  | .all h e z atoms =>
      bindAll G σ (h.vars ++ (atoms.flatMap Pat.vars).filter (fun y => y != e && y != z))
  | .chain h u v => (bindAll G σ (h.vars ++ [u])).flatMap fun σ =>
      (lists G fuel (h.inst σ.total)).flatMap fun l => bindEach σ v (pathEnds G (σ.total u) l)
  | .guard (.isLiteral x) => bindEach σ x (literalsOf G)
  | .guard (.supportedDatatype x) => bindEach σ x (rlDatatypes.map Term.iri)
  | .guard (.builtinAnnotationProperty x) => bindEach σ x (builtinAnnotationProperties.map Term.iri)
  | .guard g => bindAll G σ g.vars

/-- Candidate substitutions for a whole body. -/
def enumBody (G : List Triple) (fuel : Nat) : Subst → List Item → List Subst
  | σ, [] => [σ]
  | σ, it :: its => (enumItem G fuel σ it).flatMap fun σ' => enumBody G fuel σ' its

/-- The accepted instances of a rule's body on G: candidates that pass `checkItem` on every
item. -/
def ruleMatches (D : DatatypeMap) (G : List Triple) (fuel : Nat) (r : Rule) : List Subst :=
  (enumBody G fuel [] r.body).filter fun σ => r.body.all (checkItem D G fuel σ.total)

/-- Fire one rule on G: the instantiated head triples, and whether `false` was derived. -/
def fire (D : DatatypeMap) (G : List Triple) (fuel : Nat) (r : Rule) : List Triple × Bool :=
  match r.head with
  | .triples ts => ((ruleMatches D G fuel r).flatMap fun σ => ts.map (Pat.inst σ.total), false)
  | .falsum => ([], !(ruleMatches D G fuel r).isEmpty)

/-- One round of forward chaining with all rules of R. -/
def step (D : DatatypeMap) (R : List Rule) (G : List Triple) : List Triple × Bool :=
  let res := R.map (fire D G (G.length + 1))
  (res.flatMap Prod.fst, res.any Prod.snd)

/-- The state of the interpreter: the current graph and whether `false` has been derived. -/
structure State where
  graph : List Triple
  inconsistent : Bool

/-- Forward chaining for at most `n` rounds (fuel), stopping at a fixpoint or at `false`. -/
def closure (D : DatatypeMap) (R : List Rule) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
      if s.inconsistent then s
      else
        let r := step D R s.graph
        let fresh := (r.1.filter fun t => !s.graph.contains t).eraseDups
        if fresh.isEmpty && !r.2 then s
        else closure D R n ⟨s.graph ++ fresh, r.2⟩

/-- Run the OWL 2 RL/RDF rules on a graph. -/
def runRL (D : DatatypeMap) (fuel : Nat) (G : List Triple) : State :=
  closure D rlRules fuel ⟨G, false⟩

/-! ## Soundness of the interpreter -/

theorem matches_sound {D : DatatypeMap} {G : List Triple} {fuel : Nat} {r : Rule} {σ : Subst}
    (h : σ ∈ ruleMatches D G fuel r) : ∀ it ∈ r.body, it.holds D (· ∈ G) σ.total := by
  simp only [ruleMatches, List.mem_filter, List.all_eq_true] at h
  exact fun it hit => checkItem_sound D G fuel σ.total it (h.2 it hit)

/-- Every triple produced by firing a rule of R on G holds in every model of R containing G. -/
theorem fire_sound {D : DatatypeMap} {R : List Rule} {T : Triple → Prop} (hM : RLModel D R T)
    {G : List Triple} (hG : ∀ t ∈ G, T t) {fuel : Nat} {r : Rule} (hr : r ∈ R) :
    (∀ t ∈ (fire D G fuel r).1, T t) ∧ ((fire D G fuel r).2 = true → False) := by
  have hrule := hM r hr
  have hbody : ∀ σ ∈ ruleMatches D G fuel r, ∀ it ∈ r.body, it.holds D T σ.total := fun σ hσ it hit =>
    Item.holds_mono D (fun t ht => hG t ht) σ.total it (matches_sound hσ it hit)
  unfold fire
  split
  · rename_i ts hts
    refine ⟨fun t ht => ?_, fun h => by simp at h⟩
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨σ, hσ, a, ha, rfl⟩ := ht
    have := hrule σ.total (hbody σ hσ)
    rw [hts] at this
    exact this a ha
  · rename_i hf
    refine ⟨fun t ht => by simp at ht, fun h => ?_⟩
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ h
    have := hrule σ.total (hbody σ hσ)
    rw [hf] at this
    exact this

theorem step_sound {D : DatatypeMap} {R : List Rule} {T : Triple → Prop} (hM : RLModel D R T)
    {G : List Triple} (hG : ∀ t ∈ G, T t) :
    (∀ t ∈ (step D R G).1, T t) ∧ ((step D R G).2 = true → False) := by
  refine ⟨fun t ht => ?_, fun h => ?_⟩
  · simp only [step, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨_, ⟨r, hr, rfl⟩, ht⟩ := ht
    exact (fire_sound hM hG hr).1 t ht
  · simp only [step, List.any_map, List.any_eq_true, Function.comp] at h
    obtain ⟨r, hr, hf⟩ := h
    exact (fire_sound hM hG hr).2 hf

/-- Soundness of forward chaining (the "only correct entailments" property of 4.3): every
derived triple holds in every model of R that contains the input, and if `false` is derived then
no model of R contains the input. -/
theorem closure_sound {D : DatatypeMap} {R : List Rule} {T : Triple → Prop} (hM : RLModel D R T) :
    ∀ (n : Nat) (s : State), (∀ t ∈ s.graph, T t) → (s.inconsistent = true → False) →
      (∀ t ∈ (closure D R n s).graph, T t) ∧ ((closure D R n s).inconsistent = true → False)
  | 0, s, hG, hF => by simp only [closure]; exact ⟨hG, hF⟩
  | n + 1, s, hG, hF => by
      simp only [closure]
      split
      · exact ⟨hG, hF⟩
      · have hs := step_sound hM hG
        split
        · exact ⟨hG, hF⟩
        · apply closure_sound hM n
          · intro t ht
            simp only [List.mem_append] at ht
            rcases ht with ht | ht
            · exact hG t ht
            · have ht' := (List.mem_eraseDups.mp ht)
              simp only [List.mem_filter] at ht'
              exact hs.1 t ht'.1
          · exact hs.2

/-- Corollary: the interpreter's output is FO-entailed by the input, and a derived `false`
certifies FO inconsistency. -/
theorem runRL_sound (D : DatatypeMap) (fuel : Nat) (G : List Triple) :
    FOEntails D rlRules G (runRL D fuel G).graph ∧
    ((runRL D fuel G).inconsistent = true → FOInconsistent D rlRules G) := by
  refine ⟨fun T hM hG => (closure_sound hM fuel ⟨G, false⟩ hG (by simp)).1, fun hi => ?_⟩
  rintro ⟨T, hM, hG⟩
  exact (closure_sound hM fuel ⟨G, false⟩ hG (by simp)).2 hi

end Owl2Verify.SemWeb.Full.OwlProfilesFull
