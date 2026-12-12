import Owl2Verify.SemWeb.Full.SparqlRl.WellFormed
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Depend

  SPARQL 1.2 RL, Section 4.3 "Rule Dependency" (matching of triple patterns and triple
  templates, rule dependency, closed and open dependencies, dependency graph and the algorithm
  of 4.3.2) and Section 4.4 "Stratification" (layers, stratifications, the stratification
  condition, the algorithm of 4.4.2).

  Rules of a rule set are identified by their position in `RuleSet.rules`.

  The definitions "a triple template can generate an RDF triple" and "a triple pattern matches
  a triple" are transcribed as `Prop`s quantifying over all values (`TTGenerates`,
  `TPMatchesTriple`, `TPMatchesTT`). The algorithm of 4.3.2 needs a decision procedure for
  "triple pattern TP matches triple template TT"; `matchesB` decides it by syntactic
  unification (with occurs check) of the pattern (blank nodes as variables) against the
  template (variables renamed apart; blank nodes as rigid fresh blank nodes) followed by the
  RDF 1.2 position check of the unified triple. Its agreement with the `Prop` is checked on the
  examples, not proved in general.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl

/-! ## 4.3 Matching (definitions) -/

/-- Instantiate a `PTerm`, with `σ` the values of variables and `β` the values of blank nodes. -/
def PTerm.inst (σ : Var → Term) (β : BNode → Term) : PTerm → Term
  | .var v => σ v
  | .iri s => .iri s
  | .lit l => .lit l
  | .bnode b => β b
  | .tt s p o => .triple (s.inst σ β) (p.inst σ β) (o.inst σ β)

def TriplePattern.inst (σ : Var → Term) (β : BNode → Term) (t : TriplePattern) : Triple :=
  ⟨t.s.inst σ β, t.p.inst σ β, t.o.inst σ β⟩

/-- 4.3 "A triple template can generate an RDF triple T1 if there are values for the variables
    of the triple template such that replacing variables by values in the template gives a
    triple T2 where T2 equals T1." Blank nodes of the template become (fresh) blank nodes, and
    the result must be an RDF triple. -/
def TTGenerates (tt : TripleTemplate) (t1 : Triple) : Prop :=
  ∃ (σ : Var → Term) (β : BNode → BNode), tt.inst σ (fun b => .bnode (β b)) = t1 ∧ t1.wf = true

/-- 4.3 "a triple pattern matches a triple T1 if there are values for the variables of the
    triple pattern such that replacing variables, including treating blank nodes as variables,
    in the pattern by the values gives a triple T2 where T2 equals T1." -/
def TPMatchesTriple (tp : TriplePattern) (t1 : Triple) : Prop :=
  ∃ (σ : Var → Term) (β : BNode → Term), tp.inst σ β = t1

/-- 4.3 "Triple pattern matching": "A triple pattern matches a triple template if the triple
    template can generate a triple that matches the triple pattern." "Triple pattern
    dependency" is the same relation. -/
def TPMatchesTT (tp : TriplePattern) (tt : TripleTemplate) : Prop :=
  ∃ t1, TTGenerates tt t1 ∧ TPMatchesTriple tp t1

/-! ## Decision procedure for matching: unification -/

/-- Unification variables: pattern side (`false`, variables and blank nodes) or template side
    (`true`, variables). -/
structure UVar where
  side : Bool
  name : String
  deriving DecidableEq, Repr

/-- Unification terms. `fbn` is a template blank node: it stands for a fresh blank node. -/
inductive UT where
  | v (x : UVar)
  | iri (s : String)
  | lit (l : Literal)
  | fbn (b : BNode)
  | tt (s p o : UT)
  deriving DecidableEq, Repr

def bnodeName : BNode → String
  | .label s => "_:" ++ s
  | .fresh n => "_:#" ++ toString n

/-- Pattern side: "treating blank nodes as variables". -/
def PTerm.toUTp : PTerm → UT
  | .var v => .v ⟨false, v⟩
  | .bnode b => .v ⟨false, bnodeName b⟩
  | .iri s => .iri s
  | .lit l => .lit l
  | .tt s p o => .tt s.toUTp p.toUTp o.toUTp

/-- Template side: variables renamed apart, blank nodes rigid. -/
def PTerm.toUTt : PTerm → UT
  | .var v => .v ⟨true, v⟩
  | .bnode b => .fbn b
  | .iri s => .iri s
  | .lit l => .lit l
  | .tt s p o => .tt s.toUTt p.toUTt o.toUTt

abbrev USubst := List (UVar × UT)

def UT.apply (θ : USubst) : UT → UT
  | .v x => match θ.lookup x with | some t => t | none => .v x
  | .tt s p o => .tt (s.apply θ) (p.apply θ) (o.apply θ)
  | t => t

def UT.occurs (x : UVar) : UT → Bool
  | .v y => x == y
  | .tt s p o => s.occurs x || p.occurs x || o.occurs x
  | _ => false

/-- Robinson unification with occurs check (idempotent substitution), with fuel. -/
def unify : Nat → List (UT × UT) → USubst → Option USubst
  | 0, _, _ => none
  | _ + 1, [], θ => some θ
  | n + 1, (a, b) :: rest, θ =>
      let a' := a.apply θ
      let b' := b.apply θ
      if a' == b' then unify n rest θ else
      match a', b' with
      | .v x, t | t, .v x =>
          if t.occurs x then none
          else unify n rest ((x, t) :: θ.map (fun p => (p.1, p.2.apply [(x, t)])))
      | .tt s p o, .tt s' p' o' => unify n ((s, s') :: (p, p') :: (o, o') :: rest) θ
      | _, _ => none

/-- Position check of RDF 1.2 after unification: variables can take an IRI, which is allowed
    in every position; a constant must suit its position. -/
def UT.okSubj : UT → Bool
  | .v _ | .iri _ | .fbn _ => true
  | _ => false
def UT.okPred : UT → Bool
  | .v _ | .iri _ => true
  | _ => false
def UT.okObj : UT → Bool
  | .tt s p o => s.okSubj && p.okPred && o.okObj
  | _ => true

/-- Decision procedure for "triple pattern TP matches triple template TT". -/
def matchesB (tp : TriplePattern) (tt : TripleTemplate) : Bool :=
  match unify 1000 [(tp.s.toUTp, tt.s.toUTt), (tp.p.toUTp, tt.p.toUTt),
      (tp.o.toUTp, tt.o.toUTt)] [] with
  | none => false
  | some θ =>
      (tt.s.toUTt.apply θ).okSubj && (tt.p.toUTt.apply θ).okPred &&
      (tt.o.toUTt.apply θ).okObj

/-! ## 4.3 Rule dependency -/

/-- Triple patterns of an inner sequence. -/
def innerTPs (S : List InnerElt) : List TriplePattern :=
  S.filterMap (fun e => match e with | .tp t => some t | _ => none)

/-- The dependency labels of 4.3.1. (`open` is a Lean keyword.) -/
inductive Label where
  | openDep
  | closedDep
  deriving DecidableEq, Repr

/-- The triple patterns of a rule body considered by "Rule dependency": triple pattern
    elements, those inside a negation element with `.evalground` false, those inside a group
    pattern. -/
def depPatterns (r : Rule) : List TriplePattern :=
  r.body.flatMap fun e => match e with
    | .tp t => [t]
    | .neg g inner => if g then [] else innerTPs inner
    | .group _ pat _ => innerTPs pat
    | _ => []

/-- Triple patterns inside negation elements with `.evalground` false. -/
def negPatterns (r : Rule) : List TriplePattern :=
  r.body.flatMap fun e => match e with
    | .neg g inner => if g then [] else innerTPs inner
    | _ => []

/-- 4.3 "Rule dependency": "Rule R1 depends on rule R2 if R1.evalground is false and any triple
    pattern in the body of R1 ... depends on a triple template in the head of R2." -/
def DependsOn (r1 r2 : Rule) : Prop :=
  r1.evalground = false ∧ ∃ tp ∈ depPatterns r1, ∃ tt ∈ r2.head, TPMatchesTT tp tt

/-- 4.3 "Closed dependency": a dependency such that a triple pattern inside a negation element
    (flag false) of R1 matches a head template of R2, or R1 is a run-once rule. -/
def ClosedDep (r1 r2 : Rule) : Prop :=
  DependsOn r1 r2 ∧
  ((∃ tp ∈ negPatterns r1, ∃ tt ∈ r2.head, TPMatchesTT tp tt) ∨ r1.runOnce = true)

/-- 4.3 "Open dependency": a dependency that is not closed. -/
def OpenDep (r1 r2 : Rule) : Prop := DependsOn r1 r2 ∧ ¬ ClosedDep r1 r2

/-- Executable counterparts using `matchesB`. -/
def dependsB (r1 r2 : Rule) : Bool :=
  !r1.evalground && (depPatterns r1).any (fun tp => r2.head.any (matchesB tp))

def closedB (r1 r2 : Rule) : Bool :=
  dependsB r1 r2 &&
  ((negPatterns r1).any (fun tp => r2.head.any (matchesB tp)) || r1.runOnce)

/-- 4.3 "A rule with flag .evalground set to true matches using the base graph and the rule has
    no dependencies." -/
theorem evalground_no_dependency (r1 r2 : Rule) (h : r1.evalground = true) :
    ¬ DependsOn r1 r2 := by
  intro ⟨h', _⟩; rw [h] at h'; cases h'

/-! ## 4.3.1 Dependency graph -/

/-- A labelled edge `R1 → R2` between rule indices. -/
structure Edge where
  src : Nat
  dst : Nat
  label : Label
  deriving DecidableEq, Repr

abbrev DepGraph := List Edge

/-- 4.3.1 "Dependency graph": an edge from R1 to R2 exists iff R1 depends on R2, labelled
    closed or open according to the kind of dependency; vertices are the rules. -/
def IsDependencyGraph (rs : RuleSet) (E : DepGraph) : Prop :=
  (∀ e ∈ E, e.src < rs.rules.length ∧ e.dst < rs.rules.length) ∧
  (∀ i j (hi : i < rs.rules.length) (hj : j < rs.rules.length),
    (Edge.mk i j .closedDep ∈ E ↔ ClosedDep rs.rules[i] rs.rules[j]) ∧
    (Edge.mk i j .openDep ∈ E ↔ OpenDep rs.rules[i] rs.rules[j]))

/-- A path in a dependency graph (one or more edges). -/
inductive Path (E : DepGraph) : Nat → Nat → Prop where
  | edge {a b l} : Edge.mk a b l ∈ E → Path E a b
  | trans {a b c} : Path E a b → Path E b c → Path E a c

/-- 4.3.1 "Transitive rule dependency": a path from R1 to R2. -/
def TransitiveDep (E : DepGraph) (i j : Nat) : Prop := Path E i j

/-- 4.3.1 "Recursive rule dependency": a cyclic path involving R. -/
def RecursiveDep (E : DepGraph) (i : Nat) : Prop := Path E i i

/-! ## 4.3.2 Dependency graph algorithm -/

/-- 4.3.2 `mergeLabel`: "Closed dependency overrides open dependency." -/
def mergeLabel : Label → Label → Label
  | .openDep, .openDep => .openDep
  | _, _ => .closedDep

/-- `bodyDependencies` of 4.3.2. -/
def bodyDependencies (r : Rule) : List (TriplePattern × Label) :=
  if r.evalground then [] else
  r.body.flatMap fun e => match e with
    | .tp t => [(t, .openDep)]
    | .filter _ => []
    | .neg g inner => if g then [] else (innerTPs inner).map (·, .closedDep)
    | .assign .. => []
    | .group _ pat _ => (innerTPs pat).map (·, .closedDep)

/-- `edgeLabelMap.set` with merge, keeping insertion order. -/
def setEdge (m : List ((Nat × Nat) × Label)) (key : Nat × Nat) (l : Label) :
    List ((Nat × Nat) × Label) :=
  match m.lookup key with
  | some old => m.map (fun p => if p.1 == key then (key, mergeLabel old l) else p)
  | none => m ++ [(key, l)]

/-- 4.3.2 `buildDependencyGraph(ruleSet)`. -/
def buildDependencyGraph (rs : RuleSet) : DepGraph :=
  let idx := (List.range rs.rules.length).zip rs.rules
  let m := idx.foldl (fun m (i, r1) =>
    (bodyDependencies r1).foldl (fun m (tp, l) =>
      let l := if r1.runOnce then Label.closedDep else l
      idx.foldl (fun m (j, r2) =>
        r2.head.foldl (fun m tt => if matchesB tp tt then setEdge m (i, j) l else m) m) m) m) []
  m.map (fun ((i, j), l) => ⟨i, j, l⟩)

/-! ## 4.4 Stratification -/

/-- 4.4 "Stratification layer": a pair of disjoint sets of rules `(SL.once, SL.general)`. -/
structure Layer where
  once : List Nat
  general : List Nat
  deriving DecidableEq, Repr

/-- 4.4 "Stratification": a sequence of layers. -/
abbrev Stratification := List Layer

/-- Stratum number of a rule: the number of the layer that contains it. -/
def stratumOf (L : Stratification) (i : Nat) : Option Nat :=
  L.findIdx? (fun sl => sl.once.contains i || sl.general.contains i)

/-- 4.4 "Stratification" of a rule set with dependency graph `E`: every rule appears in exactly
    one of the sets of one of the layers; `SL.once` is exactly the run-once rules of the
    layer; for every edge, closed: stratum(R1) > stratum(R2), open: stratum(R1) ≥ stratum(R2). -/
def IsStratification (rs : RuleSet) (E : DepGraph) (L : Stratification) : Prop :=
  (∀ sl ∈ L, ∀ i ∈ sl.once ++ sl.general, i < rs.rules.length) ∧
  (∀ i (hi : i < rs.rules.length),
    ((L.flatMap (fun sl => sl.once ++ sl.general)).count i = 1) ∧
    (∀ sl ∈ L, i ∈ sl.once → rs.rules[i].runOnce = true) ∧
    (∀ sl ∈ L, i ∈ sl.general → rs.rules[i].runOnce = false)) ∧
  (∀ e ∈ E, ∃ na nb, stratumOf L e.src = some na ∧ stratumOf L e.dst = some nb ∧
    (e.label = .closedDep → nb < na) ∧ (e.label = .openDep → nb ≤ na))

/-- Boolean version of `IsStratification` (used for the examples). -/
def isStratificationB (rs : RuleSet) (E : DepGraph) (L : Stratification) : Bool :=
  let n := rs.rules.length
  let all := L.flatMap (fun sl => sl.once ++ sl.general)
  all.all (· < n) &&
  (List.range n).all (fun i => all.count i == 1) &&
  L.all (fun sl => sl.once.all (fun i => (rs.rules[i]?.map Rule.runOnce) == some true) &&
                   sl.general.all (fun i => (rs.rules[i]?.map Rule.runOnce) == some false)) &&
  E.all (fun e => match stratumOf L e.src, stratumOf L e.dst with
    | some na, some nb => match e.label with
        | .closedDep => decide (nb < na)
        | .openDep => decide (nb ≤ na)
    | _, _ => false)

/-- 4.4.1 "Stratification condition": "there is no recursive dependency involving a closed
    dependency in the dependency graph". -/
def StratificationCondition (E : DepGraph) : Prop :=
  ¬ ∃ a b, Edge.mk a b .closedDep ∈ E ∧ (b = a ∨ Path E b a)

/-- Along a path stratum numbers do not increase. -/
theorem path_stratum {rs : RuleSet} {E : DepGraph} {L : Stratification}
    (h : IsStratification rs E L) {a b : Nat} (p : Path E a b) :
    ∃ na nb, stratumOf L a = some na ∧ stratumOf L b = some nb ∧ nb ≤ na := by
  induction p with
  | @edge a b l he =>
      obtain ⟨na, nb, ha, hb, hc, ho⟩ := h.2.2 _ he
      refine ⟨na, nb, ha, hb, ?_⟩
      cases l with
      | openDep => exact ho rfl
      | closedDep => exact Nat.le_of_lt (hc rfl)
  | trans _ _ ih1 ih2 =>
      obtain ⟨na, nb, ha, hb, h1⟩ := ih1
      obtain ⟨nb', nc, hb', hc, h2⟩ := ih2
      rw [hb] at hb'; cases hb'
      exact ⟨na, nc, ha, hc, Nat.le_trans h2 h1⟩

/-- 4.4.1 Note (one direction): if a stratification exists, the stratification condition
    holds. -/
theorem stratification_condition_of_stratification {rs : RuleSet} {E : DepGraph}
    {L : Stratification} (h : IsStratification rs E L) : StratificationCondition E := by
  intro ⟨a, b, he, hp⟩
  obtain ⟨na, nb, ha, hb, hlt, _⟩ := h.2.2 _ he
  have hlt' := hlt rfl
  rcases hp with rfl | hp
  · rw [ha] at hb; cases hb; exact Nat.lt_irrefl _ hlt'
  · obtain ⟨nb', na', hb', ha', hle⟩ := path_stratum h hp
    rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt' hle)

/-! ## 4.4.2 Stratification algorithm -/

/-- `stratumMap` as a function on rule indices (initialised to 0). -/
abbrev StratumMap := Nat → Nat

def StratumMap.set (m : StratumMap) (i v : Nat) : StratumMap := fun j => if j = i then v else m j

/-- Result of one pass over the edges: the map, `maxStratum`, `changed`, or an error. -/
structure PassState where
  map : StratumMap
  maxStratum : Nat
  changed : Bool

/-- The body of "foreach edge E in DP" of 4.4.2. `none` is `error "Stratification error"`. -/
def passEdge (limit : Nat) (st : PassState) (e : Edge) : Option PassState :=
  match e.label with
  | .openDep =>
      if st.map e.src < st.map e.dst then
        some { st with map := st.map.set e.src (st.map e.dst), changed := true }
      else some st
  | .closedDep =>
      if st.map e.src ≤ st.map e.dst then
        let x := 1 + st.map e.dst
        if x > limit then none
        else some { map := st.map.set e.src x, maxStratum := max st.maxStratum x,
                    changed := true }
      else some st

def pass (limit : Nat) : List Edge → PassState → Option PassState
  | [], st => some st
  | e :: es, st => match passEdge limit st e with
      | none => none
      | some st' => pass limit es st'

/-- "while changed": at most `fuel` passes (`none` when the fuel runs out, which the
    `limit` guard makes impossible for at most `fuel = n * (n + 2) + 2` passes; argued, not
    proved). -/
def loop (limit : Nat) (E : DepGraph) : Nat → StratumMap → Nat → Option (StratumMap × Nat)
  | 0, _, _ => none
  | f + 1, m, mx => match pass limit E ⟨m, mx, false⟩ with
      | none => none
      | some st => if st.changed then loop limit E f st.map st.maxStratum else some (st.map, st.maxStratum)

/-- 4.4.2 `stratification(ruleSet)`; `none` is "Stratification error". -/
def stratificationAlg (rs : RuleSet) : Option Stratification :=
  let n := rs.rules.length
  let E := buildDependencyGraph rs
  match loop (n + 1) E (n * (n + 2) + 2) (fun _ => 0) 0 with
  | none => none
  | some (m, maxStratum) =>
      some <| (List.range (maxStratum + 1)).map fun i =>
        let rules := (List.range n).filter (fun r => m r == i)
        { once := rules.filter (fun r => (rs.rules[r]?.map Rule.runOnce) == some true)
          general := rules.filter (fun r => (rs.rules[r]?.map Rule.runOnce) != some true) }

/-- Every edge satisfies the stratum constraint for a map. -/
def EdgesOK (E : DepGraph) (m : StratumMap) : Prop :=
  ∀ e ∈ E, (e.label = .closedDep → m e.dst < m e.src) ∧ (e.label = .openDep → m e.dst ≤ m e.src)

/-- A pass that reports no change leaves the map unchanged. -/
theorem pass_unchanged (limit : Nat) :
    ∀ (E : DepGraph) (st st' : PassState), pass limit E st = some st' → st'.changed = false →
      st.changed = false ∧ st'.map = st.map ∧ EdgesOK E st.map := by
  intro E
  induction E with
  | nil =>
      intro st st' h hc
      simp only [pass, Option.some.injEq] at h; subst h
      exact ⟨hc, rfl, by intro e he; cases he⟩
  | cons e es ih =>
      intro st st' h hc
      simp only [pass] at h
      cases hpe : passEdge limit st e with
      | none => rw [hpe] at h; cases h
      | some st1 =>
        rw [hpe] at h
        obtain ⟨h1c, h1m, h1ok⟩ := ih st1 st' h hc
        -- the step on `e` did not set `changed`, so it changed nothing
        unfold passEdge at hpe
        cases hl : e.label with
        | openDep =>
            rw [hl] at hpe
            by_cases hlt : st.map e.src < st.map e.dst
            · simp only [hlt, ite_true, Option.some.injEq] at hpe; subst hpe; cases h1c
            · simp only [hlt, ite_false, Option.some.injEq] at hpe; subst hpe
              refine ⟨h1c, h1m, ?_⟩
              intro e' he'
              rcases List.mem_cons.mp he' with rfl | he'
              · exact ⟨fun hc' => (by rw [hl] at hc'; cases hc'), fun _ => Nat.le_of_not_lt hlt⟩
              · exact h1ok e' he'
        | closedDep =>
            rw [hl] at hpe
            by_cases hle : st.map e.src ≤ st.map e.dst
            · simp only [hle, ite_true] at hpe
              by_cases hx : 1 + st.map e.dst > limit
              · simp only [hx, ite_true] at hpe; cases hpe
              · simp only [hx, ite_false, Option.some.injEq] at hpe; subst hpe; cases h1c
            · simp only [hle, ite_false, Option.some.injEq] at hpe; subst hpe
              refine ⟨h1c, h1m, ?_⟩
              intro e' he'
              rcases List.mem_cons.mp he' with rfl | he'
              · exact ⟨fun _ => Nat.lt_of_not_le hle, fun ho => (by rw [hl] at ho; cases ho)⟩
              · exact h1ok e' he'

/-- When the loop of 4.4.2 finishes, the stratum map satisfies the constraints of a
    stratification for every edge of the dependency graph. -/
theorem loop_edgesOK (limit : Nat) (E : DepGraph) :
    ∀ (f : Nat) (m : StratumMap) (mx : Nat) (r : StratumMap × Nat),
      loop limit E f m mx = some r → EdgesOK E r.1 := by
  intro f
  induction f with
  | zero => intro m mx r h; simp [loop] at h
  | succ f ih =>
      intro m mx r h
      simp only [loop] at h
      cases hp : pass limit E ⟨m, mx, false⟩ with
      | none => rw [hp] at h; cases h
      | some st =>
        rw [hp] at h
        by_cases hc : st.changed = true
        · simp only [hc, ite_true] at h; exact ih _ _ _ h
        · simp only [hc, Bool.false_eq_true, ite_false, Option.some.injEq] at h
          subst h
          have hc' : st.changed = false := by simpa using hc
          obtain ⟨_, hm, hok⟩ := pass_unchanged limit E _ st hp hc'
          simp only at hm
          show EdgesOK E st.map
          rw [hm]; exact hok

end Owl2Verify.SemWeb.Full.SparqlRl
