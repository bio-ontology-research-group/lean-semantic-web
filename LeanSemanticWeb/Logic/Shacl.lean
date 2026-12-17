/-!
  LeanSemanticWeb.Logic.Shacl

  Audit of the W3C Shapes Constraint Language (SHACL), W3C Recommendation 20 July 2017,
  https://www.w3.org/TR/shacl/ (re-checked against the SHACL 1.2 Core Working Draft of
  4 December 2026, https://www.w3.org/TR/shacl12-core/, which keeps the same text).

  Contents
  * A faithful core of SHACL Core validation at the level of conformance (`sh:conforms`):
    data graphs, SHACL property paths, shapes with sh:minCount, sh:maxCount, sh:hasValue,
    sh:in, sh:node, sh:property, sh:not, sh:and, sh:or, sh:xone, sh:qualifiedValueShape
    (with sh:qualifiedValueShapesDisjoint and the spec's "sibling shapes"), sh:closed,
    sh:deactivated, sh:targetNode.
  * Conformance is defined, as in the literature on recursive SHACL (Corman, Reutter,
    Savkovic, ISWC 2018) and in data-shapes issue #1199, through *consistent readings*:
    assignments `σ : shape → node → Bool` that agree with the one-step evaluation of every
    shape at every node.  The spec itself does not name this notion: its definitions of
    validation and conformance (Sec. 3.4, 3.5, 4) refer to each other and simply fix no
    result when they do not unfold in finitely many steps.  Counting consistent readings
    (zero, one, two) is the standard fixpoint way of making that precise.
  * Positive result (`unique_reading`, `exists_reading`): if the *full* dependency relation
    (spec "refers" PLUS the sibling-shape dependency of sh:qualifiedValueShapesDisjoint) is
    well-founded, there is exactly one consistent reading.
  * SHACL-1 (`liar_*`, `truth_*`, `var_*`): the spec's definition of "recursive shape"
    (Sec. 3.4.3) only follows shape-expecting parameters and omits the dependency created by
    sh:qualifiedValueShapesDisjoint (sibling shapes).  Shapes graphs with no recursive shape
    make a shape's conformance depend on its own negation (or on itself); the spec's
    definitions then fix no result, and the consistent readings number zero (liar) or two
    with different `sh:conforms` (truth-teller).  Two witnesses: one where P is its own
    sibling (`liar_*`, `truth_*`) and one with no self-sibling, where the sibling is a node
    shape N with `sh:property P` (`var_*`).
  * SHACL-2 (`zeroLength_*`): value nodes of a zero-or-more path at a target node absent from
    the data graph.  Under Sec. 1.1 + 3.7 the set is empty; implementations return the focus
    node.  Sec. 3.4 speaks only of focus nodes "in the data graph", so the text may also be
    read as not defining this validation at all; that reading is not modelled.
  * SHACL-3 (`datatype_*`): sh:datatype rejects ill-typed literals only "for the datatypes
    supported by SPARQL 1.1", a phrase SHACL does not define (SPARQL 17.1 allows extensions).
    Two readings (the 17.1 list; an extended list containing xsd:date) give different results
    for an ill-typed xsd:date literal.
  * SHACL-4 (`seqPath_*`, editorial): read literally, the path mapping of a sequence path
    descends to a one-member list, which is no SHACL property path, so it is undefined for
    every sequence path (shown for two and three members).
  * Repairs (`repair_*`): amended definitions for SHACL-1..4 with proofs that they remove
    the defects (SHACL-1 and SHACL-2 in general, SHACL-3/4 on witnesses plus general lemmas).
  * Recursion (`rec_*`): the minimal recursive shapes graphs `S sh:not S` (no consistent
    reading) and `S sh:node S` (two consistent readings).

  Zero external dependencies; no `sorry`, no `axiom`, no `native_decide`.
-/

namespace LeanSemanticWeb.Logic.Shacl

/-! ## RDF data graphs -/

/-- RDF terms are modelled as natural numbers (IRIs, blank nodes and literals alike);
    predicates are terms too.  Modelling gap: the IRI / blank node / literal distinction is
    not needed for the constraints modelled here (sh:nodeKind, sh:datatype on graphs are
    not modelled except in the separate datatype section). -/
abbrev Node := Nat

structure Triple where
  s : Node
  p : Node
  o : Node
  deriving DecidableEq, Repr

abbrev Graph := List Triple

/-- `nodes(G)` of SPARQL 1.1 Sec. 18.4: terms used as subject or object of a triple of G. -/
def nodesOf (G : Graph) : List Node := G.flatMap (fun t => [t.s, t.o])

/-! ### Small list helpers with easy congruence lemmas (core Lean only) -/

def allL {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | a :: as => f a && allL f as

def anyL {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a || anyL f as

def countL {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => (if f a then 1 else 0) + countL f as

def memB (n : Node) : List Node → Bool
  | [] => false
  | m :: ms => n == m || memB n ms

/-- Duplicate-free version (value nodes form a *set*, Sec. 3.7). -/
def dedupL : List Node → List Node
  | [] => []
  | a :: as => let r := dedupL as; if memB a r then r else a :: r

theorem allL_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) → allL f l = allL g l
  | [], _ => rfl
  | a :: as, h => by
      simp only [allL]
      rw [h a (List.Mem.head _), allL_congr (fun b hb => h b (List.Mem.tail _ hb))]

theorem anyL_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) → anyL f l = anyL g l
  | [], _ => rfl
  | a :: as, h => by
      simp only [anyL]
      rw [h a (List.Mem.head _), anyL_congr (fun b hb => h b (List.Mem.tail _ hb))]

theorem countL_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) → countL f l = countL g l
  | [], _ => rfl
  | a :: as, h => by
      simp only [countL]
      rw [h a (List.Mem.head _), countL_congr (fun b hb => h b (List.Mem.tail _ hb))]

/-! ## SHACL property paths (Sec. 2.3.1) and their evaluation (Sec. 1.1, Sec. 3.7) -/

/-- Abstract syntax of SHACL property paths after the path mapping of Sec. 2.3.1
    (sh:oneOrMorePath and sh:zeroOrOnePath omitted: they behave like zeroOrMore for the
    zero-length question and add nothing to the findings). -/
inductive Path where
  | pred (p : Node)
  | inv (q : Path)
  | seq (a b : Path)
  | alt (a b : Path)
  | zeroOrMore (a : Path)
  deriving Repr

/-- Two readings of "value of a property path at a focus node".
    * `spec`: SHACL Sec. 1.1 "An RDF term n has value v for SPARQL property path expression p
      in an RDF graph G if there is a solution mapping in the result of the SPARQL query
      SELECT ?s ?o WHERE { ?s p' ?o } on G that binds ?s to n and ?o to v", together with
      Sec. 3.7 "the set of nodes in the data graph that can be reached".  With ?s unbound,
      SPARQL 1.1 Sec. 18.4 lets zero-length matches range over nodes(G) only.
    * `substitute`: the focus node is substituted as a constant (as the Sec. 4 "potential
      SPARQL definitions" with $this suggest, and as implementations do); then the
      zero-length match always yields the focus node (SPARQL 1.1 eval(Path(X:term,
      ZeroOrMorePath(path), vy:var)) contains X). -/
inductive PathMode where
  | spec
  | substitute
  deriving DecidableEq, Repr

/-- Iterated successor closure, bounded by `fuel` rounds. -/
def closure (f : Node → List Node) : Nat → List Node → List Node
  | 0, acc => acc
  | k + 1, acc => closure f k (dedupL (acc ++ acc.flatMap f))

def evalPath (G : Graph) (mode : PathMode) : Path → Node → List Node
  | .pred p, n => G.filterMap (fun t => if t.s == n && t.p == p then some t.o else none)
  | .inv q, n => (nodesOf G).filter (fun m => memB n (evalPath G mode q m))
  | .seq a b, n => (evalPath G mode a n).flatMap (evalPath G mode b)
  | .alt a b, n => evalPath G mode a n ++ evalPath G mode b n
  | .zeroOrMore a, n =>
      let reach := closure (evalPath G mode a) ((nodesOf G).length + 1) [n]
      match mode with
      | .spec => reach.filter (fun m => memB m (nodesOf G))
      | .substitute => reach

/-! ## Shapes graphs (abstract syntax of the RDF shapes graph) -/

abbrev ShapeId := Nat

/-- Core constraints.  Each constructor corresponds to one constraint declared by a shape
    (Sec. 2.1.1); shape-valued parameters are shape identifiers, as in RDF. -/
inductive Constraint where
  | minCount (k : Nat)
  | maxCount (k : Nat)
  | hasValue (v : Node)
  | inList (vs : List Node)
  | node (s : ShapeId)
  | property (s : ShapeId)
  | not (s : ShapeId)
  | and (ss : List ShapeId)
  | or (ss : List ShapeId)
  | xone (ss : List ShapeId)
  /-- sh:qualifiedValueShape q with optional sh:qualifiedMinCount / sh:qualifiedMaxCount
      and sh:qualifiedValueShapesDisjoint. -/
  | qualified (q : ShapeId) (min : Option Nat) (max : Option Nat) (disjoint : Bool)
  /-- sh:closed true with sh:ignoredProperties. -/
  | closed (ignored : List Node)
  deriving Repr

structure Shape where
  id : ShapeId
  /-- `some p` for property shapes (Sec. 2.3), `none` for node shapes (Sec. 2.2). -/
  path : Option Path
  constraints : List Constraint
  deactivated : Bool := false
  targetNodes : List Node := []
  deriving Repr

abbrev ShapesGraph := List Shape

def lookup (SG : ShapesGraph) (s : ShapeId) : Option Shape := SG.find? (fun sh => sh.id == s)

/-- Spec Sec. 3.4.3: "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as
    value for some non-list-taking, shape-expecting parameter of some constraint component or
    s2 as a member of the value for some list-taking, shape-expecting parameter".  The
    shape-expecting parameters are sh:and, sh:not, sh:or, sh:property,
    sh:qualifiedValueShape, sh:node, sh:xone. -/
def constraintRefers : Constraint → List ShapeId
  | .node s => [s]
  | .property s => [s]
  | .not s => [s]
  | .and ss => ss
  | .or ss => ss
  | .xone ss => ss
  | .qualified q _ _ _ => [q]
  | _ => []

def refers (SG : ShapesGraph) (s : ShapeId) : List ShapeId :=
  match lookup SG s with
  | none => []
  | some sh => sh.constraints.flatMap constraintRefers

/-- The value of sh:qualifiedValueShape of a shape, if it declares one. -/
def qvsOf (sh : Shape) : List ShapeId :=
  sh.constraints.flatMap (fun c => match c with | .qualified q _ _ _ => [q] | _ => [])

/-- The sh:property values of a shape. -/
def propsOf (sh : Shape) : List ShapeId :=
  sh.constraints.flatMap (fun c => match c with | .property s => [s] | _ => [])

/-- Spec Sec. 4.7.3, TEXTUAL DEFINITION of Sibling Shapes: "Let ps be the set of shapes in G
    that have Q as a value of sh:property. If Q has true as a value for
    sh:qualifiedValueShapesDisjoint then the set of sibling shapes for Q is defined as the set
    of all values of the SPARQL property path sh:property/sh:qualifiedValueShape for any shape
    in ps minus the value of sh:qualifiedValueShape of Q itself."  (`disjoint` is checked by
    the caller.) -/
def siblings (SG : ShapesGraph) (Q : Shape) : List ShapeId :=
  let ps := SG.filter (fun sh => memB Q.id (propsOf sh))
  let cands := ps.flatMap (fun sh => (propsOf sh).flatMap (fun s' =>
    match lookup SG s' with | none => [] | some sh' => qvsOf sh'))
  cands.filter (fun s => !memB s (qvsOf Q))

/-- Sibling shapes consulted by a qualified constraint (empty unless
    sh:qualifiedValueShapesDisjoint is true). -/
def sibOf (SG : ShapesGraph) (sh : Shape) (disj : Bool) : List ShapeId :=
  if disj then siblings SG sh else []

/-- All shapes whose conformance the validator of a constraint may consult: "refers" plus,
    for sh:qualifiedValueShapesDisjoint true, the sibling shapes. -/
def constraintDeps (SG : ShapesGraph) (sh : Shape) (c : Constraint) : List ShapeId :=
  match c with
  | .qualified q _ _ disj => q :: sibOf SG sh disj
  | c => constraintRefers c

def deps (SG : ShapesGraph) (s : ShapeId) : List ShapeId :=
  match lookup SG s with
  | none => []
  | some sh => sh.constraints.flatMap (constraintDeps SG sh)

/-! ## One-step evaluation of conformance -/

/-- An assignment: σ s n = true means "n conforms to s" (Sec. 3.5). -/
abbrev Assignment := ShapeId → Node → Bool

/-- Sec. 3.7 value nodes: the focus node for node shapes, the (set of) path values for
    property shapes. -/
def valueNodes (G : Graph) (mode : PathMode) (sh : Shape) (n : Node) : List Node :=
  match sh.path with
  | none => [n]
  | some p => dedupL (evalPath G mode p n)

/-- Predicates enumerated as sh:path (IRI paths only) of the property shapes of `sh`
    (Sec. 4.8.1). -/
def closedAllowed (SG : ShapesGraph) (sh : Shape) (ignored : List Node) : List Node :=
  (propsOf sh).flatMap (fun s' => match lookup SG s' with
    | some sh' => (match sh'.path with | some (.pred p) => [p] | _ => [])
    | none => []) ++ ignored

/-- The number C of Sec. 4.7.3: value nodes conforming to q and to none of the siblings. -/
def qcount (σ : Assignment) (q : ShapeId) (sib : List ShapeId) (vn : List Node) : Nat :=
  countL (fun v => σ q v && !anyL (fun s => σ s v) sib) vn

/-- Validators of Sec. 4 at the level of "produces no validation result". -/
def evalC (G : Graph) (mode : PathMode) (SG : ShapesGraph) (σ : Assignment) (sh : Shape)
    (n : Node) : Constraint → Bool
  | .minCount k => decide (k ≤ (valueNodes G mode sh n).length)
  | .maxCount k => decide ((valueNodes G mode sh n).length ≤ k)
  | .hasValue v => memB v (valueNodes G mode sh n)
  | .inList vs => allL (fun v => memB v vs) (valueNodes G mode sh n)
  | .node s => allL (fun v => σ s v) (valueNodes G mode sh n)
  | .property s => allL (fun v => σ s v) (valueNodes G mode sh n)
  | .not s => allL (fun v => !σ s v) (valueNodes G mode sh n)
  | .and ss => allL (fun v => allL (fun s => σ s v) ss) (valueNodes G mode sh n)
  | .or ss => allL (fun v => anyL (fun s => σ s v) ss) (valueNodes G mode sh n)
  | .xone ss => allL (fun v => countL (fun s => σ s v) ss == 1) (valueNodes G mode sh n)
  | .qualified q mn mx disj =>
      (match mn with
        | some k => decide (k ≤ qcount σ q (sibOf SG sh disj) (valueNodes G mode sh n))
        | none => true) &&
      (match mx with
        | some k => decide (qcount σ q (sibOf SG sh disj) (valueNodes G mode sh n) ≤ k)
        | none => true)
  | .closed ignored =>
      allL (fun v => allL (fun t => !(t.s == v) || memB t.p (closedAllowed SG sh ignored)) G)
        (valueNodes G mode sh n)

/-- Validation of a focus node against a shape (Sec. 3.4), at the level of conformance:
    deactivated shapes are conformed to by every node (Sec. 2.1.6); a node that is not a
    shape has no constraints. -/
def step (G : Graph) (mode : PathMode) (SG : ShapesGraph) (σ : Assignment) (s : ShapeId)
    (n : Node) : Bool :=
  match lookup SG s with
  | none => true
  | some sh => if sh.deactivated then true else allL (evalC G mode SG σ sh n) sh.constraints

/-- The nodes at which the one-step evaluation of s at n consults σ. -/
def queried (G : Graph) (mode : PathMode) (SG : ShapesGraph) (s : ShapeId) (n : Node) :
    List Node :=
  match lookup SG s with
  | none => []
  | some sh => valueNodes G mode sh n

/-- A consistent reading: σ agrees with one-step evaluation everywhere. -/
def Consistent (G : Graph) (mode : PathMode) (SG : ShapesGraph) (σ : Assignment) : Prop :=
  ∀ s n, σ s n = step G mode SG σ s n

/-- Decidable version restricted to finitely many shapes `ids` and nodes `U`.  When
    `closedOn` holds (all dependencies of ids lie in ids, all queried nodes of U lie in U),
    these are all the pairs any validation of the targets in U ever consults. -/
def consistentOn (G : Graph) (mode : PathMode) (SG : ShapesGraph) (σ : Assignment)
    (ids : List ShapeId) (U : List Node) : Bool :=
  allL (fun s => allL (fun n => σ s n == step G mode SG σ s n) U) ids

def closedOn (G : Graph) (mode : PathMode) (SG : ShapesGraph) (ids : List ShapeId)
    (U : List Node) : Bool :=
  allL (fun s => allL (fun d => memB d ids) (deps SG s) &&
    allL (fun n => allL (fun v => memB v U) (queried G mode SG s n)) U) ids

/-- `sh:conforms` of the report (Sec. 3.6.1.1) under reading σ: every target node of every
    shape conforms (failures not modelled). -/
def conformsUnder (SG : ShapesGraph) (σ : Assignment) : Bool :=
  allL (fun sh => allL (fun t => σ sh.id t) sh.targetNodes) SG

/-! ## Spec definition of recursive shapes (Sec. 3.4.3) -/

/-- Transitive closure of "refers". -/
inductive RefersPlus (SG : ShapesGraph) : ShapeId → ShapeId → Prop where
  | base {s d : ShapeId} : d ∈ refers SG s → RefersPlus SG s d
  | trans {s m d : ShapeId} : m ∈ refers SG s → RefersPlus SG m d → RefersPlus SG s d

/-- "A shape in an RDF graph G is a recursive shape in G if it is related to itself by the
    transitive closure of the refers relationship in G." -/
def Recursive (SG : ShapesGraph) (s : ShapeId) : Prop := RefersPlus SG s s

theorem refersPlus_rank {SG : ShapesGraph} {rank : ShapeId → Nat}
    (hr : ∀ s, ∀ d, d ∈ refers SG s → rank d < rank s) :
    ∀ {s d}, RefersPlus SG s d → rank d < rank s := by
  intro s d h
  induction h with
  | base hd => exact hr _ _ hd
  | trans hm _ ih => exact Nat.lt_trans ih (hr _ _ hm)

/-- If some rank decreases along "refers", no shape is recursive in the sense of the spec. -/
theorem no_recursive_of_rank {SG : ShapesGraph} {rank : ShapeId → Nat}
    (hr : ∀ s, ∀ d, d ∈ refers SG s → rank d < rank s) : ∀ s, ¬ Recursive SG s := by
  intro s h
  exact Nat.lt_irrefl _ (refersPlus_rank hr h)

theorem allL_iff {α : Type} {f : α → Bool} :
    ∀ {l : List α}, allL f l = true ↔ ∀ a, a ∈ l → f a = true
  | [] => by simp [allL]
  | a :: as => by
      simp only [allL, Bool.and_eq_true]
      rw [allL_iff]
      constructor
      · intro ⟨h1, h2⟩ b hb
        cases hb with
        | head => exact h1
        | tail _ hb => exact h2 b hb
      · intro h
        exact ⟨h a (List.Mem.head _), fun b hb => h b (List.Mem.tail _ hb)⟩

theorem lookup_some : ∀ {SG : ShapesGraph} {s : ShapeId} {sh : Shape},
    lookup SG s = some sh → sh ∈ SG ∧ sh.id = s
  | [], _, _, h => by simp [lookup] at h
  | a :: as, s, sh, h => by
      unfold lookup at h
      rw [List.find?_cons] at h
      cases hb : (a.id == s) with
      | true =>
          rw [hb] at h
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨List.Mem.head _, by simpa using hb⟩
      | false =>
          rw [hb] at h
          have ih := lookup_some (SG := as) h
          exact ⟨List.Mem.tail _ ih.1, ih.2⟩

/-- Decidable rank check for the spec's "refers" relation. -/
def rankOK (SG : ShapesGraph) (rank : ShapeId → Nat) : Bool :=
  allL (fun sh => allL (fun d => decide (rank d < rank sh.id))
    (sh.constraints.flatMap constraintRefers)) SG

theorem rankOK_sound {SG : ShapesGraph} {rank : ShapeId → Nat} (h : rankOK SG rank = true) :
    ∀ s d, d ∈ refers SG s → rank d < rank s := by
  intro s d hd
  unfold refers at hd
  cases hl : lookup SG s with
  | none => rw [hl] at hd; cases hd
  | some sh =>
      rw [hl] at hd
      have hmem : sh ∈ SG := (lookup_some hl).1
      have hid' : sh.id = s := (lookup_some hl).2
      have h1 := (allL_iff.mp h) sh hmem
      have h2 := (allL_iff.mp h1) d hd
      rw [← hid']
      simpa using h2

/-! ## Positive result: well-founded full dependencies give a unique reading -/

theorem qcount_congr {σ₁ σ₂ : Assignment} {q : ShapeId} {sib : List ShapeId}
    {vn : List Node} (h : ∀ d, (d = q ∨ d ∈ sib) → ∀ v, v ∈ vn → σ₁ d v = σ₂ d v) :
    qcount σ₁ q sib vn = qcount σ₂ q sib vn := by
  unfold qcount
  exact countL_congr (fun v hv => by
    rw [h q (Or.inl rfl) v hv, anyL_congr (fun s hs => h s (Or.inr hs) v hv)])

theorem evalC_congr {G : Graph} {mode : PathMode} {SG : ShapesGraph} {σ₁ σ₂ : Assignment}
    {sh : Shape} {n : Node} (c : Constraint)
    (h : ∀ d, d ∈ constraintDeps SG sh c → ∀ v, v ∈ valueNodes G mode sh n → σ₁ d v = σ₂ d v) :
    evalC G mode SG σ₁ sh n c = evalC G mode SG σ₂ sh n c := by
  cases c with
  | minCount k => rfl
  | maxCount k => rfl
  | hasValue v => rfl
  | inList vs => rfl
  | closed ig => rfl
  | node s =>
      simp only [evalC]
      exact allL_congr (fun v hv => h s (by simp [constraintDeps, constraintRefers]) v hv)
  | property s =>
      simp only [evalC]
      exact allL_congr (fun v hv => h s (by simp [constraintDeps, constraintRefers]) v hv)
  | not s =>
      simp only [evalC]
      exact allL_congr (fun v hv => by
        rw [h s (by simp [constraintDeps, constraintRefers]) v hv])
  | and ss =>
      simp only [evalC]
      exact allL_congr (fun v hv => allL_congr (fun s hs =>
        h s (by simpa [constraintDeps, constraintRefers] using hs) v hv))
  | or ss =>
      simp only [evalC]
      exact allL_congr (fun v hv => anyL_congr (fun s hs =>
        h s (by simpa [constraintDeps, constraintRefers] using hs) v hv))
  | xone ss =>
      simp only [evalC]
      exact allL_congr (fun v hv => by
        rw [countL_congr (fun s hs =>
          h s (by simpa [constraintDeps, constraintRefers] using hs) v hv)])
  | qualified q mn mx disj =>
      have hq : qcount σ₁ q (sibOf SG sh disj) (valueNodes G mode sh n)
              = qcount σ₂ q (sibOf SG sh disj) (valueNodes G mode sh n) :=
        qcount_congr (fun d hd v hv => h d (by
          rcases hd with rfl | hd
          · exact List.Mem.head _
          · exact List.Mem.tail _ hd) v hv)
      simp only [evalC]
      rw [hq]

/-- Locality: one-step evaluation of s at n only consults σ at the dependencies of s and at
    the queried (value) nodes. -/
theorem step_congr {G : Graph} {mode : PathMode} {SG : ShapesGraph} {σ₁ σ₂ : Assignment}
    (s : ShapeId) (n : Node)
    (h : ∀ d, d ∈ deps SG s → ∀ v, v ∈ queried G mode SG s n → σ₁ d v = σ₂ d v) :
    step G mode SG σ₁ s n = step G mode SG σ₂ s n := by
  unfold step
  unfold deps queried at h
  cases hl : lookup SG s with
  | none => rfl
  | some sh =>
      rw [hl] at h
      simp only
      split
      · rfl
      · exact allL_congr (fun c hc => evalC_congr c (fun d hd v hv =>
          h d (List.mem_flatMap.mpr ⟨c, hc, hd⟩) v hv))

/-- Uniqueness: if a rank decreases along the full dependency relation (refers + siblings),
    any two consistent readings coincide. -/
theorem unique_reading {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    {rank : ShapeId → Nat} (hr : ∀ s, ∀ d, d ∈ deps SG s → rank d < rank s)
    {σ₁ σ₂ : Assignment} (h₁ : Consistent G mode SG σ₁) (h₂ : Consistent G mode SG σ₂) :
    ∀ s n, σ₁ s n = σ₂ s n := by
  have key : ∀ k, ∀ s, rank s < k → ∀ n, σ₁ s n = σ₂ s n := by
    intro k
    induction k with
    | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
        intro s hs n
        rw [h₁ s n, h₂ s n]
        exact step_congr s n (fun d hd v _ =>
          ih d (Nat.lt_of_lt_of_le (hr s d hd) (Nat.le_of_lt_succ hs)) v)
  intro s n
  exact key (rank s + 1) s (Nat.lt_succ_self _) n

/-- Fuel-bounded evaluation. -/
def evalFuel (G : Graph) (mode : PathMode) (SG : ShapesGraph) : Nat → Assignment
  | 0 => fun _ _ => true
  | k + 1 => fun s n => step G mode SG (evalFuel G mode SG k) s n

theorem evalFuel_stable {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    {rank : ShapeId → Nat} (hr : ∀ s, ∀ d, d ∈ deps SG s → rank d < rank s) :
    ∀ K, ∀ k, k ≤ K → ∀ s, rank s < k → ∀ n,
      evalFuel G mode SG k s n = evalFuel G mode SG (rank s + 1) s n := by
  intro K
  induction K with
  | zero => intro k hk s hs; exact absurd (Nat.lt_of_lt_of_le hs hk) (Nat.not_lt_zero _)
  | succ K ih =>
      intro k hk s hs n
      cases k with
      | zero => exact absurd hs (Nat.not_lt_zero _)
      | succ k =>
          show step G mode SG (evalFuel G mode SG k) s n
             = step G mode SG (evalFuel G mode SG (rank s)) s n
          apply step_congr
          intro d hd v _
          have hds := hr s d hd
          have hk' : k ≤ K := Nat.le_of_succ_le_succ hk
          have hsk : rank s ≤ k := Nat.le_of_lt_succ hs
          rw [ih k hk' d (Nat.lt_of_lt_of_le hds hsk) v,
              ih (rank s) (Nat.le_trans hsk hk') d hds v]

/-- Existence: the fuel-bounded evaluation at fuel rank+1 is a consistent reading. -/
theorem exists_reading {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    {rank : ShapeId → Nat} (hr : ∀ s, ∀ d, d ∈ deps SG s → rank d < rank s) :
    Consistent G mode SG (fun s n => evalFuel G mode SG (rank s + 1) s n) := by
  intro s n
  show step G mode SG (evalFuel G mode SG (rank s)) s n = _
  apply step_congr
  intro d hd v _
  exact (evalFuel_stable hr (rank s) (rank s) (Nat.le_refl _) d (hr s d hd) v)

/-- Headline positive theorem: under a well-founded full dependency relation, the outcome
    `sh:conforms` is the same for every consistent reading (and one exists). -/
theorem conforms_determined {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    {rank : ShapeId → Nat} (hr : ∀ s, ∀ d, d ∈ deps SG s → rank d < rank s)
    {σ₁ σ₂ : Assignment} (h₁ : Consistent G mode SG σ₁) (h₂ : Consistent G mode SG σ₂) :
    conformsUnder SG σ₁ = conformsUnder SG σ₂ := by
  have he : σ₁ = σ₂ := funext (fun s => funext (fun n => unique_reading hr h₁ h₂ s n))
  rw [he]

/-! ## SHACL-1: sibling shapes create recursion that the spec does not call recursive

  Shapes graph (identifiers: S = 0, P = 1, R = 2, Q = 3; nodes x = 10; predicates
  ex:p = 20, ex:r = 21):

      ex:S a sh:NodeShape ; sh:targetNode ex:x ; sh:property ex:P , ex:R .
      ex:P a sh:PropertyShape ; sh:path ex:p ; sh:qualifiedValueShape ex:Q ;
           sh:qualifiedValueShapesDisjoint true ; sh:qualifiedMinCount 1 .   # liar
           (truth-teller: sh:qualifiedMaxCount 0 instead of sh:qualifiedMinCount 1)
      ex:R a sh:PropertyShape ; sh:path ex:r ; sh:qualifiedValueShape ex:P ;
           sh:qualifiedMinCount 0 .
      ex:Q a sh:NodeShape .

  Data graph:  ex:x ex:p ex:x .
-/

def sS : ShapeId := 0
def sP : ShapeId := 1
def sR : ShapeId := 2
def sQ : ShapeId := 3
def nx : Node := 10
def pp : Node := 20
def pr : Node := 21

def mkSG (min max : Option Nat) : ShapesGraph :=
  [ { id := sS, path := none, constraints := [.property sP, .property sR], targetNodes := [nx] },
    { id := sP, path := some (.pred pp), constraints := [.qualified sQ min max true] },
    { id := sR, path := some (.pred pr), constraints := [.qualified sP (some 0) none false] },
    { id := sQ, path := none, constraints := [] } ]

def liarSG : ShapesGraph := mkSG (some 1) none
def truthSG : ShapesGraph := mkSG none (some 0)
def sibG : Graph := [⟨nx, pp, nx⟩]

/-- Rank for the spec's "refers" relation: S = 3, R = 2, P = 1, Q = 0. -/
def sibRank : ShapeId → Nat := fun s =>
  if s = sS then 3 else if s = sR then 2 else if s = sP then 1 else 0

/-- SHACL-1 (a): no shape of the witness is recursive according to SHACL Sec. 3.4.3, so the
    spec requires validation to be defined. -/
theorem liar_not_recursive : ∀ s, ¬ Recursive liarSG s :=
  no_recursive_of_rank (rankOK_sound (rank := sibRank) (by decide))

theorem truth_not_recursive : ∀ s, ¬ Recursive truthSG s :=
  no_recursive_of_rank (rankOK_sound (rank := sibRank) (by decide))

/-- SHACL-1 (b): yet P depends on itself through its sibling shapes, so no rank can
    decrease along the full dependency relation. -/
theorem liar_P_depends_on_itself : sP ∈ deps liarSG sP := by decide
theorem truth_P_depends_on_itself : sP ∈ deps truthSG sP := by decide

/-- The universe {S,P,R,Q} × {x} is closed: every pair consulted from it lies in it. -/
theorem liar_closedOn : closedOn sibG .spec liarSG [sS, sP, sR, sQ] [nx] = true := by decide
theorem truth_closedOn : closedOn sibG .spec truthSG [sS, sP, sR, sQ] [nx] = true := by decide

/-- A concrete assignment that agrees with σ on (P,x) and (Q,x). -/
def pin (bP bQ : Bool) : Assignment := fun s _ => if s = sP then bP else if s = sQ then bQ else true

theorem step_P_pin (SG : ShapesGraph) (σ : Assignment)
    (hdeps : deps SG sP = [sQ, sP]) (hq : queried sibG .spec SG sP nx = [nx]) :
    step sibG .spec SG σ sP nx = step sibG .spec SG (pin (σ sP nx) (σ sQ nx)) sP nx := by
  apply step_congr
  intro d hd v hv
  rw [hdeps] at hd
  rw [hq] at hv
  have hv' : v = nx := by simpa using hv
  subst hv'
  simp at hd
  rcases hd with rfl | rfl <;> simp [pin, sP, sQ]

/-- One-step evaluation of P at x in the liar graph: x conforms to P iff x conforms to Q
    and x does not conform to P. -/
theorem liar_step_P (σ : Assignment) :
    step sibG .spec liarSG σ sP nx = (σ sQ nx && !σ sP nx) := by
  rw [step_P_pin liarSG σ (by decide) (by decide)]
  cases σ sP nx <;> cases σ sQ nx <;> decide

theorem truth_step_P (σ : Assignment) :
    step sibG .spec truthSG σ sP nx = (!σ sQ nx || σ sP nx) := by
  rw [step_P_pin truthSG σ (by decide) (by decide)]
  cases σ sP nx <;> cases σ sQ nx <;> decide

theorem step_Q (G : Graph) (mode : PathMode) (min max : Option Nat) (σ : Assignment) (n : Node) :
    step G mode (mkSG min max) σ sQ n = true := by
  simp [step, lookup, mkSG, sS, sP, sR, sQ, allL]

/-- SHACL-1 (c), liar: no assignment satisfies even the two equations for (Q,x) and (P,x);
    in particular there is no consistent reading. -/
theorem liar_no_reading (σ : Assignment)
    (hQ : σ sQ nx = step sibG .spec liarSG σ sQ nx)
    (hP : σ sP nx = step sibG .spec liarSG σ sP nx) : False := by
  have hq : σ sQ nx = true := by rw [hQ]; exact step_Q _ _ _ _ _ _
  rw [liar_step_P, hq] at hP
  cases hσ : σ sP nx <;> simp [hσ] at hP

theorem liar_not_consistent (σ : Assignment) : ¬ Consistent sibG .spec liarSG σ :=
  fun h => liar_no_reading σ (h sQ nx) (h sP nx)

/-- The two readings of the truth-teller variant: they differ on (P,x) and (S,x). -/
def truthσ (b : Bool) : Assignment := fun s n => if (s = sP ∨ s = sS) ∧ n = nx then b else true

/-- SHACL-1 (d), truth-teller: the non-recursive witness has two consistent readings on the
    closed universe, one with `sh:conforms true` and one with `sh:conforms false`. -/
theorem truth_two_readings :
    consistentOn sibG .spec truthSG (truthσ true) [sS, sP, sR, sQ] [nx] = true ∧
    consistentOn sibG .spec truthSG (truthσ false) [sS, sP, sR, sQ] [nx] = true ∧
    conformsUnder truthSG (truthσ true) = true ∧
    conformsUnder truthSG (truthσ false) = false := by
  decide

/-! ### SHACL-1, second witness: no shape is its own sibling

      ex:S a sh:NodeShape ; sh:targetNode ex:x ; sh:property ex:P , ex:R .
      ex:P a sh:PropertyShape ; sh:path ex:p ; sh:qualifiedValueShape ex:Q ;
           sh:qualifiedValueShapesDisjoint true ; sh:qualifiedMinCount 1 .   # liar
           (truth-teller: sh:qualifiedMaxCount 0)
      ex:R a sh:PropertyShape ; sh:path ex:r ; sh:qualifiedValueShape ex:N ;
           sh:qualifiedMinCount 0 .
      ex:N a sh:NodeShape ; sh:property ex:P .
      ex:Q a sh:NodeShape .
      # data:  ex:x ex:p ex:x .

  refers = {S→P, S→R, R→N, N→P, P→Q} is acyclic.  Parents of P = {S, N}; siblings of P =
  {Q, N} minus Q = {N}.  x conforms to N iff x conforms to P (node shape N, value node x).
-/

def sN : ShapeId := 4

def mkSG2 (min max : Option Nat) : ShapesGraph :=
  [ { id := sS, path := none, constraints := [.property sP, .property sR], targetNodes := [nx] },
    { id := sP, path := some (.pred pp), constraints := [.qualified sQ min max true] },
    { id := sR, path := some (.pred pr), constraints := [.qualified sN (some 0) none false] },
    { id := sN, path := none, constraints := [.property sP] },
    { id := sQ, path := none, constraints := [] } ]

def varLiarSG : ShapesGraph := mkSG2 (some 1) none
def varTruthSG : ShapesGraph := mkSG2 none (some 0)

/-- Rank for "refers": S = 4, R = 3, N = 2, P = 1, Q = 0. -/
def varRank : ShapeId → Nat := fun s =>
  if s = sS then 4 else if s = sR then 3 else if s = sN then 2 else if s = sP then 1 else 0

theorem var_liar_not_recursive : ∀ s, ¬ Recursive varLiarSG s :=
  no_recursive_of_rank (rankOK_sound (rank := varRank) (by decide))

theorem var_truth_not_recursive : ∀ s, ¬ Recursive varTruthSG s :=
  no_recursive_of_rank (rankOK_sound (rank := varRank) (by decide))

/-- The sibling of P is N (not P itself), and N refers to P. -/
theorem var_siblings : deps varLiarSG sP = [sQ, sN] ∧ refers varLiarSG sN = [sP] := by decide

/-- Concrete assignment agreeing with σ on (P,x), (N,x) and (Q,x). -/
def pin3 (bP bN bQ : Bool) : Assignment := fun s _ =>
  if s = sP then bP else if s = sN then bN else if s = sQ then bQ else true

theorem var_step_congr (SG : ShapesGraph) (σ : Assignment) (s : ShapeId)
    (hdeps : ∀ d, d ∈ deps SG s → d = sP ∨ d = sN ∨ d = sQ)
    (hq : queried sibG .spec SG s nx = [nx]) :
    step sibG .spec SG σ s nx = step sibG .spec SG (pin3 (σ sP nx) (σ sN nx) (σ sQ nx)) s nx := by
  apply step_congr
  intro d hd v hv
  rw [hq] at hv
  have hv' : v = nx := by simpa using hv
  subst hv'
  rcases hdeps d hd with rfl | rfl | rfl <;> simp [pin3, sP, sQ, sN]

theorem var_liar_step_P (σ : Assignment) :
    step sibG .spec varLiarSG σ sP nx = (σ sQ nx && !σ sN nx) := by
  rw [var_step_congr varLiarSG σ sP (fun d hd => by
        have : deps varLiarSG sP = [sQ, sN] := by decide
        rw [this] at hd
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)) (by decide)]
  cases σ sP nx <;> cases σ sN nx <;> cases σ sQ nx <;> decide

theorem var_liar_step_N (σ : Assignment) :
    step sibG .spec varLiarSG σ sN nx = σ sP nx := by
  rw [var_step_congr varLiarSG σ sN (fun d hd => by
        have : deps varLiarSG sN = [sP] := by decide
        rw [this] at hd
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
        exact Or.inl hd) (by decide)]
  cases σ sP nx <;> cases σ sN nx <;> cases σ sQ nx <;> decide

theorem step_Q2 (G : Graph) (mode : PathMode) (min max : Option Nat) (σ : Assignment)
    (n : Node) : step G mode (mkSG2 min max) σ sQ n = true := by
  simp [step, lookup, mkSG2, sS, sP, sR, sQ, sN, allL]

/-- Second witness, liar: no assignment satisfies the equations for (Q,x), (N,x), (P,x). -/
theorem var_liar_no_reading (σ : Assignment)
    (hQ : σ sQ nx = step sibG .spec varLiarSG σ sQ nx)
    (hN : σ sN nx = step sibG .spec varLiarSG σ sN nx)
    (hP : σ sP nx = step sibG .spec varLiarSG σ sP nx) : False := by
  have hq : σ sQ nx = true := by rw [hQ]; exact step_Q2 _ _ _ _ _ _
  rw [var_liar_step_N] at hN
  rw [var_liar_step_P, hq, hN] at hP
  cases hσ : σ sP nx <;> simp [hσ] at hP

theorem var_liar_not_consistent (σ : Assignment) : ¬ Consistent sibG .spec varLiarSG σ :=
  fun h => var_liar_no_reading σ (h sQ nx) (h sN nx) (h sP nx)

def varσ (b : Bool) : Assignment :=
  fun s n => if (s = sP ∨ s = sN ∨ s = sS) ∧ n = nx then b else true

theorem var_truth_closedOn :
    closedOn sibG .spec varTruthSG [sS, sP, sR, sN, sQ] [nx] = true := by decide

/-- Second witness, truth-teller: two consistent readings with different `sh:conforms`. -/
theorem var_truth_two_readings :
    consistentOn sibG .spec varTruthSG (varσ true) [sS, sP, sR, sN, sQ] [nx] = true ∧
    consistentOn sibG .spec varTruthSG (varσ false) [sS, sP, sR, sN, sQ] [nx] = true ∧
    conformsUnder varTruthSG (varσ true) = true ∧
    conformsUnder varTruthSG (varσ false) = false := by
  decide

/-! ## SHACL-2: zero-length paths at focus nodes outside the data graph -/

def zx : Node := 1   -- ex:a, the target node, not in the data graph
def zb : Node := 2
def zc : Node := 3
def zp : Node := 4
def zG : Graph := [⟨zb, zp, zc⟩]
def zPath : Path := .zeroOrMore (.pred zp)

/-- Spec reading: no value nodes, so `sh:minCount 1` produces a validation result. -/
theorem zeroLength_spec : evalPath zG .spec zPath zx = [] := by decide

/-- Substitution reading (implementations, e.g. pySHACL 0.40.2): the focus node itself. -/
theorem zeroLength_substitute : evalPath zG .substitute zPath zx = [zx] := by decide

def zShape : Shape :=
  { id := 0, path := some zPath, constraints := [Constraint.minCount 1], targetNodes := [zx] }

theorem zeroLength_minCount_differs :
    evalC zG .spec [zShape] (fun _ _ => true) zShape zx (.minCount 1) = false ∧
    evalC zG .substitute [zShape] (fun _ _ => true) zShape zx (.minCount 1) = true := by
  decide

/-! ## SHACL-3: sh:datatype and ill-typed literals of datatypes "not supported by SPARQL" -/

/-- A typed literal (language tags omitted). -/
structure Literal where
  lex : String
  dt : String
  deriving DecidableEq, Repr

/-- SPARQL 1.1 Sec. 17.1 operand datatypes and the listed derived numeric types. -/
def sparql11Types : List String :=
  ["xsd:integer", "xsd:decimal", "xsd:float", "xsd:double", "xsd:string", "xsd:boolean",
   "xsd:dateTime", "xsd:nonPositiveInteger", "xsd:negativeInteger", "xsd:long", "xsd:int",
   "xsd:short", "xsd:byte", "xsd:nonNegativeInteger", "xsd:unsignedLong", "xsd:unsignedInt",
   "xsd:unsignedShort", "xsd:unsignedByte", "xsd:positiveInteger"]

/-- SHACL Sec. 4.1.2: "A literal matches a datatype if the literal's datatype has the same
    IRI and, for the datatypes supported by SPARQL 1.1, is not an ill-typed literal."
    SHACL does not define "datatypes supported by SPARQL 1.1", and SPARQL 1.1 17.1 allows
    extensions, so the supported list is a parameter: `sparql11Types` (the 17.1 list) is one
    reading, an implementation's extended list another.  `wellTyped` is any oracle for XSD
    lexical spaces. -/
def matchesDatatype (supported : List String) (wellTyped : Literal → Bool) (l : Literal)
    (dt : String) : Bool :=
  l.dt == dt && (!(supported.contains dt) || wellTyped l)

/-- Reading 1 (17.1 list only): an ill-typed xsd:date literal matches xsd:date whatever the
    oracle says. -/
theorem datatype_date_matches (wt : Literal → Bool) :
    matchesDatatype sparql11Types wt ⟨"2017-02-30", "xsd:date"⟩ "xsd:date" = true := by
  simp [matchesDatatype, sparql11Types]

/-- Every reading that lists xsd:byte rejects the ill-typed xsd:byte case (W3C test
    datatype-ill-formed). -/
theorem datatype_byte_rejected (supported : List String)
    (hs : supported.contains "xsd:byte" = true) (wt : Literal → Bool)
    (h : wt ⟨"300", "xsd:byte"⟩ = false) :
    matchesDatatype supported wt ⟨"300", "xsd:byte"⟩ "xsd:byte" = false := by
  have hm : "xsd:byte" ∈ supported := by simpa using hs
  simp [matchesDatatype, hm, h]

/-- The two readings disagree on the ill-typed xsd:date literal: with xsd:date counted as
    supported (as an engine with XSD date support would), it does not match. -/
theorem datatype_readings_differ (wt : Literal → Bool)
    (h : wt ⟨"2017-02-30", "xsd:date"⟩ = false) :
    matchesDatatype sparql11Types wt ⟨"2017-02-30", "xsd:date"⟩ "xsd:date" = true ∧
    matchesDatatype ("xsd:date" :: sparql11Types) wt ⟨"2017-02-30", "xsd:date"⟩ "xsd:date"
      = false := by
  constructor
  · simp [matchesDatatype, sparql11Types]
  · simp [matchesDatatype, h]

/-! ## SHACL-4: the path mapping of sequence paths has no base case -/

/-- RDF terms of the shapes graph: IRIs and blank nodes. -/
inductive Term where
  | iri (i : Nat)
  | bnode (b : Nat)
  deriving DecidableEq, Repr

def rdfFirst : Nat := 1000
def rdfRest : Nat := 1001
def rdfNil : Term := .iri 1002

structure STriple where
  s : Term
  p : Nat
  o : Term
  deriving DecidableEq, Repr

/-- Members of the SHACL list at `l` (fuel-bounded; `none` if not a well-formed list). -/
def listMembers (G : List STriple) : Nat → Term → Option (List Term)
  | 0, _ => none
  | k + 1, l =>
      if l = rdfNil then some [] else
      match G.filter (fun t => t.s == l && t.p == rdfFirst),
            G.filter (fun t => t.s == l && t.p == rdfRest) with
      | [f], [r] => (listMembers G k r.o).map (fun ms => f.o :: ms)
      | _, _ => none

def restOf (G : List STriple) (l : Term) : Option Term :=
  match G.filter (fun t => t.s == l && t.p == rdfRest) with
  | [r] => some r.o
  | _ => none

/-- SPARQL path syntax (only what is needed). -/
inductive SPath where
  | pred (i : Nat)
  | seq (a b : SPath)
  deriving DecidableEq, Repr

/-- Literal transcription of Sec. 2.3.1.1/2.3.1.2: an IRI is a predicate path; a blank node
    is a sequence path if it is a SHACL list with at least two members, and then
    "path(p,G) is a SPARQL SequencePath of path(v[1],G) as elt1, and the results of the path
    mapping of the list node of v[2] as elt2".  The list node of v[2] must itself be a SHACL
    property path for path(·,G) to be defined.  (Other path kinds omitted.) -/
def pathMapLiteral (G : List STriple) : Nat → Term → Option SPath
  | 0, _ => none
  | _ + 1, .iri i => some (.pred i)
  | k + 1, .bnode b =>
      match listMembers G 100 (.bnode b) with
      | some (v1 :: _ :: _) =>
          match pathMapLiteral G k v1, restOf G (.bnode b) with
          | some e1, some l2 => (pathMapLiteral G k l2).map (fun e2 => .seq e1 e2)
          | _, _ => none
      | _ => none

/-- The path ( ex:a ex:b ), i.e. _:l1 rdf:first ex:a ; rdf:rest _:l2 .
    _:l2 rdf:first ex:b ; rdf:rest rdf:nil . -/
def seqG : List STriple :=
  [⟨.bnode 1, rdfFirst, .iri 7⟩, ⟨.bnode 1, rdfRest, .bnode 2⟩,
   ⟨.bnode 2, rdfFirst, .iri 8⟩, ⟨.bnode 2, rdfRest, rdfNil⟩]

/-- `_:l1` is a sequence path by the syntax rule (a SHACL list with two IRI members) ... -/
theorem seqPath_is_sequence : listMembers seqG 100 (.bnode 1) = some [.iri 7, .iri 8] := by
  decide

/-- ... but the literal path mapping is undefined on it: the list node of v[2] is a
    one-member list, which is no SHACL property path. -/
theorem seqPath_literal_undefined : pathMapLiteral seqG 10 (.bnode 1) = none := by decide

/-- The same for a three-member sequence ( ex:a ex:b ex:c ): the recursion descends to the
    two-member tail and then to a one-member list, so the literal mapping is undefined for
    every sequence path. -/
def seqG3 : List STriple :=
  [⟨.bnode 1, rdfFirst, .iri 7⟩, ⟨.bnode 1, rdfRest, .bnode 2⟩,
   ⟨.bnode 2, rdfFirst, .iri 8⟩, ⟨.bnode 2, rdfRest, .bnode 3⟩,
   ⟨.bnode 3, rdfFirst, .iri 9⟩, ⟨.bnode 3, rdfRest, rdfNil⟩]

theorem seqPath3_is_sequence :
    listMembers seqG3 100 (.bnode 1) = some [.iri 7, .iri 8, .iri 9] := by decide

theorem seqPath3_literal_undefined : pathMapLiteral seqG3 10 (.bnode 1) = none := by decide

/-! ## Recursion: what is left undefined (Sec. 3.4.3) -/

def recNotSG : ShapesGraph := [{ id := 0, path := none, constraints := [.not 0], targetNodes := [5] }]
def recNodeSG : ShapesGraph := [{ id := 0, path := none, constraints := [.node 0], targetNodes := [5] }]

theorem rec_not_recursive : Recursive recNotSG 0 := RefersPlus.base (by decide)
theorem rec_node_recursive : Recursive recNodeSG 0 := RefersPlus.base (by decide)

/-- `ex:S sh:not ex:S` : no consistent reading (on any data graph). -/
theorem rec_not_no_reading (G : Graph) (σ : Assignment) : ¬ Consistent G .spec recNotSG σ := by
  intro h
  have h5 := h 0 5
  cases hb : σ 0 5 <;>
    simp [step, lookup, recNotSG, evalC, valueNodes, allL, hb] at h5

/-- `ex:S sh:node ex:S` : both "everything conforms to S" and "nothing conforms to S" are
    consistent readings, with `sh:conforms true` and `sh:conforms false`. -/
theorem rec_node_two_readings (G : Graph) :
    Consistent G .spec recNodeSG (fun _ _ => true) ∧
    Consistent G .spec recNodeSG (fun s _ => decide (s ≠ 0)) ∧
    conformsUnder recNodeSG (fun _ _ => true) = true ∧
    conformsUnder recNodeSG (fun s _ => decide (s ≠ 0)) = false := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;> intro s n <;> by_cases h : s = 0
  · subst h; simp [step, lookup, recNodeSG, evalC, valueNodes, allL]
  · have h' : ¬ (0 = s) := fun e => h e.symm
    simp [step, lookup, recNodeSG, h']
  · subst h; simp [step, lookup, recNodeSG, evalC, valueNodes, allL]
  · have h' : ¬ (0 = s) := fun e => h e.symm
    simp [step, lookup, recNodeSG, h']
    exact h

/-! ## Repairs -/

/-! ### SHACL-1 repair: count sibling shapes as references (Sec. 3.4.3)

  Repaired definition: "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as
  value for some non-list-taking, shape-expecting parameter ..., or s2 as a member of the value
  for some list-taking, shape-expecting parameter ..., or if s1 has true as value for
  sh:qualifiedValueShapesDisjoint and s2 is a sibling shape for s1."
  This is exactly `deps`. -/

def refersRep (SG : ShapesGraph) (s : ShapeId) : List ShapeId := deps SG s

inductive DepsPlus (SG : ShapesGraph) : ShapeId → ShapeId → Prop where
  | base {s d : ShapeId} : d ∈ refersRep SG s → DepsPlus SG s d
  | trans {s m d : ShapeId} : m ∈ refersRep SG s → DepsPlus SG m d → DepsPlus SG s d

/-- "Recursive shape" under the repaired definition. -/
def RecursiveRep (SG : ShapesGraph) (s : ShapeId) : Prop := DepsPlus SG s s

/-- The repair only adds edges: every old reference is a repaired reference. -/
theorem refers_sub_refersRep {SG : ShapesGraph} {s d : ShapeId} (h : d ∈ refers SG s) :
    d ∈ refersRep SG s := by
  unfold refersRep deps
  unfold refers at h
  cases hl : lookup SG s with
  | none => rw [hl] at h; cases h
  | some sh =>
      rw [hl] at h
      simp only
      obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp h
      refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
      cases c with
      | qualified q mn mx disj =>
          simp [constraintRefers] at hd
          subst hd
          exact List.Mem.head _
      | _ => exact hd

/-- Compatibility: every shape recursive under SHACL 2017 stays recursive under the repair. -/
theorem repair_recursive_monotone {SG : ShapesGraph} {s d : ShapeId} (h : RefersPlus SG s d) :
    DepsPlus SG s d := by
  induction h with
  | base hd => exact DepsPlus.base (refers_sub_refersRep hd)
  | trans hm _ ih => exact DepsPlus.trans (refers_sub_refersRep hm) ih

/-- Under the repair both SHACL-1 witnesses are recursive (so their validation is, as for
    every recursive graph, explicitly left to implementations). -/
theorem repair_liar_recursive : RecursiveRep liarSG sP := DepsPlus.base (by decide)
theorem repair_truth_recursive : RecursiveRep truthSG sP := DepsPlus.base (by decide)
theorem repair_var_recursive : RecursiveRep varLiarSG sP :=
  DepsPlus.trans (m := sN) (by decide) (DepsPlus.base (by decide))
theorem repair_var_truth_recursive : RecursiveRep varTruthSG sP :=
  DepsPlus.trans (m := sN) (by decide) (DepsPlus.base (by decide))

/-- The dependency relation as a relation `d ≺ s`. -/
def DepRel (SG : ShapesGraph) (d s : ShapeId) : Prop := d ∈ deps SG s

theorem not_acc_step {SG : ShapesGraph} {s : ShapeId} (h : ¬ Acc (DepRel SG) s) :
    ∃ d, DepRel SG d s ∧ ¬ Acc (DepRel SG) d := by
  apply Classical.byContradiction
  intro hne
  apply h
  constructor
  intro d hd
  apply Classical.byContradiction
  intro hnd
  exact hne ⟨d, hd, hnd⟩

/-- An infinite descending chain through non-accessible shapes. -/
noncomputable def chain (SG : ShapesGraph) (s0 : ShapeId) (h0 : ¬ Acc (DepRel SG) s0) :
    Nat → {s : ShapeId // ¬ Acc (DepRel SG) s}
  | 0 => ⟨s0, h0⟩
  | k + 1 =>
      let p := chain SG s0 h0 k
      ⟨Classical.choose (not_acc_step p.2), (Classical.choose_spec (not_acc_step p.2)).2⟩

theorem chain_step (SG : ShapesGraph) (s0 : ShapeId) (h0 : ¬ Acc (DepRel SG) s0) (k : Nat) :
    DepRel SG (chain SG s0 h0 (k + 1)).1 (chain SG s0 h0 k).1 :=
  (Classical.choose_spec (not_acc_step (chain SG s0 h0 k).2)).1

/-- A non-accessible shape has dependencies, hence is declared in the shapes graph. -/
theorem declared_of_not_acc {SG : ShapesGraph} {s : ShapeId} (h : ¬ Acc (DepRel SG) s) :
    s ∈ SG.map (·.id) := by
  cases hl : lookup SG s with
  | none =>
      exfalso; apply h; constructor; intro d hd
      unfold DepRel deps at hd; rw [hl] at hd; cases hd
  | some sh =>
      have ⟨hm, hid⟩ := lookup_some hl
      exact List.mem_map.mpr ⟨sh, hm, hid⟩

/-- Pigeonhole: n+1 values in a list of length n contain a repetition. -/
theorem pigeon : ∀ (n : Nat) (L : List Nat) (f : Nat → Nat), L.length = n →
    (∀ i, i ≤ n → f i ∈ L) → ∃ i j, i < j ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
      intro L f hL hf
      have : L = [] := List.eq_nil_of_length_eq_zero hL
      have h0 := hf 0 (Nat.le_refl _)
      rw [this] at h0; cases h0
  | succ n ih =>
      intro L f hL hf
      by_cases hex : ∃ j, 0 < j ∧ j ≤ n + 1 ∧ f j = f 0
      · obtain ⟨j, hj, _, hfj⟩ := hex
        exact ⟨0, j, hj, hfj.symm⟩
      · have hf0 : f 0 ∈ L := hf 0 (Nat.zero_le _)
        have hlen : (L.erase (f 0)).length = n := by
          rw [List.length_erase_of_mem hf0, hL]; rfl
        have hg : ∀ i, i ≤ n → f (i + 1) ∈ L.erase (f 0) := by
          intro i hi
          have hne : f (i + 1) ≠ f 0 := fun he =>
            hex ⟨i + 1, Nat.succ_pos _, Nat.succ_le_succ hi, he⟩
          exact (List.mem_erase_of_ne hne).mpr (hf (i + 1) (Nat.succ_le_succ hi))
        obtain ⟨i, j, hij, he⟩ := ih (L.erase (f 0)) (fun i => f (i + 1)) hlen hg
        exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, he⟩

theorem chain_path (SG : ShapesGraph) (s0 : ShapeId) (h0 : ¬ Acc (DepRel SG) s0) :
    ∀ k i, DepsPlus SG (chain SG s0 h0 i).1 (chain SG s0 h0 (i + k + 1)).1 := by
  intro k
  induction k with
  | zero => intro i; exact DepsPlus.base (chain_step SG s0 h0 i)
  | succ k ih =>
      intro i
      have e : i + (k + 1) + 1 = (i + 1) + k + 1 := by omega
      rw [e]
      exact DepsPlus.trans (chain_step SG s0 h0 i) (ih (i + 1))

/-- General lemma: in a (finite) shapes graph with no recursive shape under the repaired
    definition, the dependency relation is well-founded. -/
theorem acc_of_nonrec {SG : ShapesGraph} (hn : ∀ s, ¬ RecursiveRep SG s) :
    ∀ s, Acc (DepRel SG) s := by
  intro s0
  apply Classical.byContradiction
  intro h0
  let ids := SG.map (·.id)
  have hmem : ∀ i, i ≤ ids.length → (chain SG s0 h0 (i + 1)).1 ∈ ids :=
    fun i _ => declared_of_not_acc (chain SG s0 h0 (i + 1)).2
  obtain ⟨i, j, hij, he⟩ :=
    pigeon ids.length ids (fun i => (chain SG s0 h0 (i + 1)).1) rfl hmem
  have hp := chain_path SG s0 h0 (j - i - 1) (i + 1)
  have e : i + 1 + (j - i - 1) + 1 = j + 1 := by omega
  rw [e] at hp
  have he' : (chain SG s0 h0 (i + 1)).1 = (chain SG s0 h0 (j + 1)).1 := he
  rw [← he'] at hp
  exact hn _ hp

/-- SHACL-1 repair, uniqueness: if no shape is recursive under the repaired definition, any
    two consistent readings coincide. -/
theorem repair_unique {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    (hn : ∀ s, ¬ RecursiveRep SG s) {σ₁ σ₂ : Assignment}
    (h₁ : Consistent G mode SG σ₁) (h₂ : Consistent G mode SG σ₂) :
    ∀ s n, σ₁ s n = σ₂ s n := by
  intro s
  have ha := acc_of_nonrec hn s
  induction ha with
  | intro s _ ih =>
      intro n
      rw [h₁ s n, h₂ s n]
      exact step_congr s n (fun d hd v _ => ih d hd v)

/-- The evaluation defined by well-founded recursion along the repaired dependencies. -/
noncomputable def fixEval (G : Graph) (mode : PathMode) (SG : ShapesGraph)
    (hwf : WellFounded (DepRel SG)) : Assignment :=
  hwf.fix (C := fun _ => Node → Bool) (fun s rec n =>
    step G mode SG (fun d v => if h : d ∈ deps SG s then rec d h v else true) s n)

/-- SHACL-1 repair, existence: if no shape is recursive under the repaired definition, a
    consistent reading exists. -/
theorem repair_exists {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    (hn : ∀ s, ¬ RecursiveRep SG s) :
    Consistent G mode SG (fixEval G mode SG ⟨acc_of_nonrec hn⟩) := by
  intro s n
  have hwf : WellFounded (DepRel SG) := ⟨acc_of_nonrec hn⟩
  show hwf.fix (C := fun _ => Node → Bool) _ s n = _
  rw [WellFounded.fix_eq]
  apply step_congr
  intro d hd v _
  simp only [hd]
  rfl

/-- SHACL-1 repair, headline: under the repaired definition every non-recursive shapes graph
    has exactly one consistent reading, so `sh:conforms` is determined. -/
theorem repair_conforms_determined {G : Graph} {mode : PathMode} {SG : ShapesGraph}
    (hn : ∀ s, ¬ RecursiveRep SG s) {σ₁ σ₂ : Assignment}
    (h₁ : Consistent G mode SG σ₁) (h₂ : Consistent G mode SG σ₂) :
    conformsUnder SG σ₁ = conformsUnder SG σ₂ := by
  have he : σ₁ = σ₂ := funext (fun s => funext (fun n => repair_unique hn h₁ h₂ s n))
  rw [he]

/-- Decidable rank check for the repaired relation. -/
def rankOKRep (SG : ShapesGraph) (rank : ShapeId → Nat) : Bool :=
  allL (fun sh => allL (fun d => decide (rank d < rank sh.id)) (deps SG sh.id)) SG

theorem rankOKRep_sound {SG : ShapesGraph} {rank : ShapeId → Nat}
    (h : rankOKRep SG rank = true) : ∀ s, ¬ RecursiveRep SG s := by
  have hr : ∀ s d, d ∈ refersRep SG s → rank d < rank s := by
    intro s d hd
    cases hl : lookup SG s with
    | none => unfold refersRep deps at hd; rw [hl] at hd; cases hd
    | some sh =>
        have ⟨hm, hid⟩ := lookup_some hl
        have h1 := (allL_iff.mp h) sh hm
        rw [hid] at h1
        have h2 := (allL_iff.mp h1) d hd
        simpa using h2
  have hp : ∀ {s d}, DepsPlus SG s d → rank d < rank s := by
    intro s d hsd
    induction hsd with
    | base hd => exact hr _ _ hd
    | trans hm _ ih => exact Nat.lt_trans ih (hr _ _ hm)
  intro s hs
  exact Nat.lt_irrefl _ (hp hs)

/-- Positive example kept: the spec's own sh:qualifiedValueShapesDisjoint example (4.7.3,
    a hand with one thumb and four fingers; sh:class replaced by sh:in on stand-in nodes,
    since sh:class is not modelled).  Shapes: Hand = 0, thumb property = 1, finger
    property = 2, Thumb = 3, Finger = 4; ex:digit = 30. -/
def handSG : ShapesGraph :=
  [ { id := 0, path := none, constraints := [.property 1, .property 2], targetNodes := [40] },
    { id := 1, path := some (.pred 30), constraints := [.qualified 3 (some 1) (some 1) true] },
    { id := 2, path := some (.pred 30), constraints := [.qualified 4 (some 4) (some 4) true] },
    { id := 3, path := none, constraints := [.inList [41]] },
    { id := 4, path := none, constraints := [.inList [42, 43, 44, 45]] } ]

/-- The hand example is not recursive under the repaired definition (siblings 3 and 4 have
    no constraints referring back). -/
theorem repair_hand_not_recursive : ∀ s, ¬ RecursiveRep handSG s :=
  rankOKRep_sound (rank := fun s => if s = 0 then 2 else if s = 1 ∨ s = 2 then 1 else 0)
    (by decide)

/-- ... so it keeps a unique, existing reading on every data graph. -/
theorem repair_hand_determined (G : Graph) {σ₁ σ₂ : Assignment}
    (h₁ : Consistent G .spec handSG σ₁) (h₂ : Consistent G .spec handSG σ₂) : σ₁ = σ₂ :=
  funext (fun s => funext (fun n => repair_unique repair_hand_not_recursive h₁ h₂ s n))

/-! ### SHACL-3 repair: fix the set of checked datatypes to the RDF-compatible XSD types

  Repaired 4.1.2: "A literal matches a datatype if the literal's datatype has the same IRI
  and, if that datatype is one of the RDF-compatible XSD types listed in RDF 1.1 Concepts
  Section 5.1, the literal is not an ill-typed literal." -/

def rdfXsdTypes : List String :=
  ["xsd:string", "xsd:boolean", "xsd:decimal", "xsd:integer", "xsd:double", "xsd:float",
   "xsd:date", "xsd:time", "xsd:dateTime", "xsd:dateTimeStamp", "xsd:gYear", "xsd:gMonth",
   "xsd:gDay", "xsd:gYearMonth", "xsd:gMonthDay", "xsd:duration", "xsd:yearMonthDuration",
   "xsd:dayTimeDuration", "xsd:byte", "xsd:short", "xsd:int", "xsd:long", "xsd:unsignedByte",
   "xsd:unsignedShort", "xsd:unsignedInt", "xsd:unsignedLong", "xsd:positiveInteger",
   "xsd:nonNegativeInteger", "xsd:negativeInteger", "xsd:nonPositiveInteger", "xsd:hexBinary",
   "xsd:base64Binary", "xsd:anyURI", "xsd:language", "xsd:normalizedString", "xsd:token",
   "xsd:NMTOKEN", "xsd:Name", "xsd:NCName"]

def matchesDatatypeRep (wt : Literal → Bool) (l : Literal) (dt : String) : Bool :=
  matchesDatatype rdfXsdTypes wt l dt

/-- The repaired list contains every type of the strict SPARQL 1.1 reading, so every literal
    rejected under that reading is rejected under the repair. -/
theorem repair_datatype_extends : ∀ t, t ∈ sparql11Types → t ∈ rdfXsdTypes := by decide

/-- The witness: the ill-typed xsd:date literal is rejected. -/
theorem repair_datatype_date_rejected (wt : Literal → Bool)
    (h : wt ⟨"2017-02-30", "xsd:date"⟩ = false) :
    matchesDatatypeRep wt ⟨"2017-02-30", "xsd:date"⟩ "xsd:date" = false := by
  simp [matchesDatatypeRep, matchesDatatype, rdfXsdTypes, h]

/-- The W3C test datatype-ill-formed (xsd:byte) keeps its result. -/
theorem repair_datatype_byte_rejected (wt : Literal → Bool)
    (h : wt ⟨"300", "xsd:byte"⟩ = false) :
    matchesDatatypeRep wt ⟨"300", "xsd:byte"⟩ "xsd:byte" = false :=
  datatype_byte_rejected rdfXsdTypes (by decide) wt h

/-- Well-typed literals still match, and unknown (non-XSD) datatypes still match by IRI. -/
theorem repair_datatype_welltyped (wt : Literal → Bool) (l : Literal) (h : wt l = true) :
    matchesDatatypeRep wt l l.dt = true := by
  simp [matchesDatatypeRep, matchesDatatype, h]

theorem repair_datatype_unknown (wt : Literal → Bool) :
    matchesDatatypeRep wt ⟨"x", "ex:myType"⟩ "ex:myType" = true := by
  simp [matchesDatatypeRep, matchesDatatype, rdfXsdTypes]

/-! ### SHACL-4 repair: map sequence paths through their members

  Repaired 2.3.1.2: "If p is a sequence path in G with list members v[1], v[2], ..., v[n] then
  path(p,G) is a SPARQL SequencePath of path(v[1],G) as elt1, and, if n = 2, path(v[2],G) as
  elt2, otherwise a SPARQL SequencePath constructed in the same way from v[2], ..., v[n] as
  elt2." -/

def seqOfMembers (m : Term → Option SPath) : List Term → Option SPath
  | [] => none
  | [v] => m v
  | v :: vs =>
      match m v, seqOfMembers m vs with
      | some e1, some e2 => some (.seq e1 e2)
      | _, _ => none

def pathMapRep (G : List STriple) : Nat → Term → Option SPath
  | 0, _ => none
  | _ + 1, .iri i => some (.pred i)
  | k + 1, .bnode b =>
      match listMembers G 100 (.bnode b) with
      | some ms@(_ :: _ :: _) => seqOfMembers (pathMapRep G k) ms
      | _ => none

theorem repair_seqPath : pathMapRep seqG 10 (.bnode 1) = some (.seq (.pred 7) (.pred 8)) := by
  decide

theorem repair_seqPath3 :
    pathMapRep seqG3 10 (.bnode 1) = some (.seq (.pred 7) (.seq (.pred 8) (.pred 9))) := by
  decide

/-- General: for a sequence path whose members are IRIs, the repaired mapping is the
    right-nested SequencePath of the predicates (defined for every n ≥ 2). -/
def seqOfIris : List Nat → Option SPath
  | [] => none
  | [i] => some (.pred i)
  | i :: is => (seqOfIris is).map (fun e => .seq (.pred i) e)

theorem repair_seqOfMembers_iris (G : List STriple) (k : Nat) :
    ∀ (is : List Nat), seqOfMembers (pathMapRep G (k + 1)) (is.map Term.iri) = seqOfIris is
  | [] => rfl
  | [i] => rfl
  | i :: j :: is => by
      have ih := repair_seqOfMembers_iris G k (j :: is)
      simp only [List.map] at ih ⊢
      simp only [seqOfMembers, pathMapRep]
      rw [ih]
      cases h : seqOfIris (j :: is) <;> simp [seqOfIris, h]

theorem repair_seqOfIris_defined : ∀ (is : List Nat), is ≠ [] → (seqOfIris is).isSome
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: j :: is, _ => by
      have ih := repair_seqOfIris_defined (j :: is) (by simp)
      simp only [seqOfIris] at ih ⊢
      cases h : seqOfIris (j :: is) with
      | none => rw [h] at ih; cases ih
      | some e => rfl

/-! ### SHACL-2 repair: value nodes evaluated from the focus node as a constant

  Repaired 3.7: "For property shapes with a value for sh:path p the value nodes are the set of
  RDF terms v such that the focus node has value v for the path mapping of p, evaluated with
  the focus node as start term", with 1.1 amended to evaluate `SELECT ?o WHERE { $this p' ?o }`
  with $this pre-bound to n, and 3.4 "Given a focus node in the data graph" replaced by "Given
  a focus node".  In the model this is `PathMode.substitute`. -/

theorem repair_zeroLength_witness :
    evalC zG .substitute [zShape] (fun _ _ => true) zShape zx (.minCount 1) = true := by decide

theorem memB_iff {n : Node} : ∀ {l : List Node}, memB n l = true ↔ n ∈ l
  | [] => by simp [memB]
  | m :: ms => by
      simp only [memB, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      rw [memB_iff]

theorem mem_dedupL {x : Node} : ∀ {l : List Node}, x ∈ dedupL l → x ∈ l
  | [], h => h
  | a :: as, h => by
      simp only [dedupL] at h
      split at h
      · exact List.Mem.tail _ (mem_dedupL h)
      · cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (mem_dedupL h')

theorem flatMap_congr' {f g : Node → List Node} :
    ∀ {l : List Node}, (∀ x, x ∈ l → f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: as, h => by
      simp only [List.flatMap_cons]
      rw [h a (List.Mem.head _), flatMap_congr' (fun x hx => h x (List.Mem.tail _ hx))]

theorem closure_congr {N : List Node} {f₁ f₂ : Node → List Node}
    (hf : ∀ x, x ∈ N → f₁ x = f₂ x) (hout : ∀ x, x ∈ N → ∀ y, y ∈ f₁ x → y ∈ N) :
    ∀ k acc, (∀ x, x ∈ acc → x ∈ N) →
      closure f₁ k acc = closure f₂ k acc ∧ ∀ y, y ∈ closure f₁ k acc → y ∈ N := by
  intro k
  induction k with
  | zero => intro acc hacc; exact ⟨rfl, hacc⟩
  | succ k ih =>
      intro acc hacc
      have hfm : acc.flatMap f₁ = acc.flatMap f₂ := flatMap_congr' (fun x hx => hf x (hacc x hx))
      have hsub : ∀ y, y ∈ dedupL (acc ++ acc.flatMap f₁) → y ∈ N := by
        intro y hy
        have hy' := mem_dedupL hy
        rcases List.mem_append.mp hy' with h | h
        · exact hacc y h
        · obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp h
          exact hout x (hacc x hx) y hyx
      have ⟨e, hs⟩ := ih _ hsub
      refine ⟨?_, hs⟩
      show closure f₁ k (dedupL (acc ++ acc.flatMap f₁)) = closure f₂ k (dedupL (acc ++ acc.flatMap f₂))
      rw [← hfm]; exact e

/-- Under the literal (spec) reading every value lies in the data graph. -/
theorem evalPath_spec_in_graph (G : Graph) :
    ∀ (p : Path) (n v : Node), v ∈ evalPath G .spec p n → v ∈ nodesOf G := by
  intro p
  induction p with
  | pred q =>
      intro n v hv
      simp only [evalPath] at hv
      obtain ⟨t, ht, hto⟩ := List.mem_filterMap.mp hv
      split at hto
      · cases hto
        exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      · cases hto
  | inv q _ =>
      intro n v hv
      simp only [evalPath] at hv
      exact (List.mem_filter.mp hv).1
  | seq a b _ ihb =>
      intro n v hv
      simp only [evalPath] at hv
      obtain ⟨m, _, hvm⟩ := List.mem_flatMap.mp hv
      exact ihb m v hvm
  | alt a b iha ihb =>
      intro n v hv
      simp only [evalPath] at hv
      rcases List.mem_append.mp hv with h | h
      · exact iha n v h
      · exact ihb n v h
  | zeroOrMore a _ =>
      intro n v hv
      simp only [evalPath] at hv
      exact memB_iff.mp (List.mem_filter.mp hv).2

/-- SHACL-2 repair, compatibility: for every focus node that occurs in the data graph, the
    repaired value nodes (focus node as constant) equal the SHACL 2017 value nodes, for every
    path.  The repair only changes results for focus nodes absent from the data graph. -/
theorem repair_zeroLength_compatible (G : Graph) :
    ∀ (p : Path) (n : Node), n ∈ nodesOf G → evalPath G .spec p n = evalPath G .substitute p n := by
  intro p
  induction p with
  | pred q => intro n _; rfl
  | inv q ih =>
      intro n _
      simp only [evalPath]
      apply List.filter_congr
      intro m hm
      rw [ih m hm]
  | seq a b iha ihb =>
      intro n hn
      simp only [evalPath]
      rw [← iha n hn]
      exact flatMap_congr' (fun m hm => ihb m (evalPath_spec_in_graph G a n m hm))
  | alt a b iha ihb =>
      intro n hn
      simp only [evalPath]
      rw [iha n hn, ihb n hn]
  | zeroOrMore a iha =>
      intro n hn
      have hc := closure_congr (N := nodesOf G) (f₁ := evalPath G .spec a)
        (f₂ := evalPath G .substitute a) (fun x hx => iha x hx)
        (fun x _ y hy => evalPath_spec_in_graph G a x y hy) ((nodesOf G).length + 1) [n]
        (fun x hx => by simp at hx; subst hx; exact hn)
      simp only [evalPath]
      rw [← hc.1]
      apply List.filter_eq_self.mpr
      intro y hy
      exact memB_iff.mpr (hc.2 y hy)


/-!
## Headline theorems

* `unique_reading`, `exists_reading`, `conforms_determined` — if the full dependency
  relation (spec "refers" plus sibling shapes) is well-founded, there is exactly one
  consistent reading and `sh:conforms` is determined.
* SHACL-1, first witness (P is its own sibling): `liar_not_recursive`,
  `liar_P_depends_on_itself`, `liar_no_reading`, `liar_not_consistent`,
  `truth_not_recursive`, `truth_P_depends_on_itself`, `truth_closedOn`, `truth_two_readings`.
* SHACL-1, second witness (sibling is a node shape N with sh:property P):
  `var_liar_not_recursive`, `var_siblings`, `var_liar_no_reading`, `var_liar_not_consistent`,
  `var_truth_not_recursive`, `var_truth_closedOn`, `var_truth_two_readings`.
* SHACL-2 (1.1 + 3.7 reading vs substitution reading; the 3.4 "undefined" reading is not
  modelled): `zeroLength_spec`, `zeroLength_substitute`, `zeroLength_minCount_differs`.
* SHACL-3 (two readings of "supported by SPARQL 1.1"): `datatype_date_matches`,
  `datatype_byte_rejected`, `datatype_readings_differ`.
* SHACL-4 (editorial): `seqPath_is_sequence`, `seqPath_literal_undefined`,
  `seqPath3_is_sequence`, `seqPath3_literal_undefined`.
* `rec_not_no_reading`, `rec_node_two_readings` — the recursive region left undefined
  (not a finding).
* Repairs (see defects/logic/repairs/shacl.md):
  SHACL-1: `repair_unique`, `repair_exists`, `repair_conforms_determined` (general: no
  recursive shape under the repaired "refers" ⇒ exactly one consistent reading, via
  `acc_of_nonrec`), `repair_recursive_monotone` (old recursive ⇒ repaired recursive),
  `repair_liar_recursive`, `repair_truth_recursive`, `repair_var_recursive`,
  `repair_var_truth_recursive` (witnesses become recursive), `repair_hand_not_recursive`,
  `repair_hand_determined` (spec example unaffected).
  SHACL-2: `repair_zeroLength_witness`, `repair_zeroLength_compatible` (general: unchanged
  for focus nodes in the data graph, every path).
  SHACL-3: `repair_datatype_date_rejected`, `repair_datatype_byte_rejected`,
  `repair_datatype_extends`, `repair_datatype_welltyped`, `repair_datatype_unknown`.
  SHACL-4: `repair_seqPath`, `repair_seqPath3`, `repair_seqOfMembers_iris`,
  `repair_seqOfIris_defined`.
-/

end LeanSemanticWeb.Logic.Shacl
