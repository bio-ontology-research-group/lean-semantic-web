import Owl2Verify.SemWeb.Full.OwlStructuralFull.Restrictions

/-!
# OWL 2 Structural Specification, Section 11: global restrictions on axioms in OWL 2 DL

Part 3 of `Owl2Verify.SemWeb.Full.OwlStructuralFull`: §11.1 (INV, AllOPE, composite, →, →*,
simple), §11.2 (all five groups of restrictions), and the definition of an OWL 2 DL ontology
(second list of Section 3).

The relation → is computed as a finite edge list; →* and "simple" are given as `Prop`s and are
decided by a closure computation whose result is *checked* to be closed (so the decision is
proved correct whenever the check succeeds; with too little fuel the procedure answers `none`).
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

open ObjectPropertyExpression

/-! ## Finite relations, closures, and a checked transitive-closure computation -/

/-- A finite binary relation given by its list of pairs. -/
abbrev Edges (α : Type) := List (α × α)

/-- The relation of an edge list. -/
def Edges.rel {α} (E : Edges α) (a b : α) : Prop := (a, b) ∈ E

/-- Reflexive-transitive closure (§11.1 "→* is the reflexive-transitive closure of →"). -/
def Star {α} (E : Edges α) (a b : α) : Prop := a = b ∨ Relation.TransGen E.rel a b

/-- One composition step `S ; E`. -/
def compose {α} [DecidableEq α] (S E : Edges α) : Edges α :=
  S.flatMap (fun s => (E.filter (fun e => e.1 == s.2)).map (fun e => (s.1, e.2)))

/-- `n` rounds of closing `E` under composition. Fuel `n`: complete once `n` exceeds the length
of the longest simple path (modelling note); completeness is *checked* by `closedB`. -/
def closureN {α} [DecidableEq α] (E : Edges α) : Nat → Edges α
  | 0 => E
  | n + 1 =>
    let S := closureN E n
    S ++ (compose S E).filter (fun p => !S.contains p)

/-- `S` contains `E` and is closed under composition with `E`. -/
def closedB {α} [DecidableEq α] (E S : Edges α) : Bool :=
  E.all (fun e => S.contains e) && (compose S E).all (fun p => S.contains p)

theorem mem_compose {α} [DecidableEq α] {S E : Edges α} {p : α × α} :
    p ∈ compose S E ↔ ∃ s ∈ S, ∃ e ∈ E, e.1 = s.2 ∧ p = (s.1, e.2) := by
  simp only [compose, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨s, hs, e, ⟨he, h1⟩, rfl⟩; exact ⟨s, hs, e, he, h1, rfl⟩
  · rintro ⟨s, hs, e, he, h1, rfl⟩; exact ⟨s, hs, e, ⟨he, h1⟩, rfl⟩

/-- Soundness of the closure computation: every computed pair is in the transitive closure. -/
theorem closureN_sound {α} [DecidableEq α] (E : Edges α) :
    ∀ n (p : α × α), p ∈ closureN E n → Relation.TransGen E.rel p.1 p.2
  | 0, p, h => Relation.TransGen.single h
  | n + 1, p, h => by
    simp only [closureN, List.mem_append, List.mem_filter] at h
    rcases h with h | ⟨h, _⟩
    · exact closureN_sound E n p h
    · obtain ⟨s, hs, e, he, h1, rfl⟩ := mem_compose.mp h
      exact Relation.TransGen.tail (closureN_sound E n s hs) (by
        show (s.2, e.2) ∈ E
        rw [← h1]; exact he)

/-- Completeness of a closed set: if `S ⊇ E` is closed under composition with `E`, it contains
the transitive closure of `E`. -/
theorem closed_complete {α} [DecidableEq α] {E S : Edges α} (hc : closedB E S = true) :
    ∀ {a b}, Relation.TransGen E.rel a b → (a, b) ∈ S := by
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  intro a b h
  induction h with
  | single h => exact hc.1 _ h
  | tail _ hbc ih =>
    exact hc.2 _ (mem_compose.mpr ⟨_, ih, _, hbc, rfl, rfl⟩)

/-- Checked transitive closure: `some S` with `S` exactly the transitive closure of `E`. -/
def checkedClosure {α} [DecidableEq α] (E : Edges α) (fuel : Nat) : Option (Edges α) :=
  if closedB E (closureN E fuel) then some (closureN E fuel) else none

theorem checkedClosure_spec {α} [DecidableEq α] {E : Edges α} {fuel : Nat} {S : Edges α}
    (h : checkedClosure E fuel = some S) (a b : α) :
    (a, b) ∈ S ↔ Relation.TransGen E.rel a b := by
  unfold checkedClosure at h
  split at h
  · cases h
    exact ⟨fun hm => closureN_sound E fuel (a, b) hm, fun ht => closed_complete (by assumption) ht⟩
  · cases h

/-! ## Section 11.1 Property hierarchy and simple object property expressions -/

/-- §11.1 "If OPE is an object property OP, then INV(OPE) = ObjectInverseOf( OP ). if OPE is of
the form ObjectInverseOf( OP ) for OP an object property, then INV(OPE) = OP." -/
def INV : ObjectPropertyExpression → ObjectPropertyExpression
  | .ObjectProperty p => .ObjectInverseOf p
  | .ObjectInverseOf p => .ObjectProperty p

@[simp] theorem INV_INV (e : ObjectPropertyExpression) : INV (INV e) = e := by
  cases e <;> rfl

/-- §11.1 "The set AllOPE(Ax) of all object property expressions w.r.t. Ax is the smallest set
containing OP and INV(OP) for each object property OP occurring in Ax." -/
def allOPE (Ax : List Axiom) : List ObjectPropertyExpression :=
  ((axiomsEntities Ax).filter (fun e => e.type == .ObjectProperty)).flatMap
    (fun e => [.ObjectProperty e.iri, .ObjectInverseOf e.iri])

/-- `owl:topObjectProperty` as an object property expression. -/
def topOPE : ObjectPropertyExpression := .ObjectProperty owlTopObjectProperty
/-- `owl:bottomObjectProperty` as an object property expression. -/
def bottomOPE : ObjectPropertyExpression := .ObjectProperty owlBottomObjectProperty

/-- §11.1 "An object property expression OPE is composite in the set of axioms Ax if OPE is equal
to owl:topObjectProperty or owl:bottomObjectProperty, or Ax contains an axiom of the form
SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE ) with n > 1, or
SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) INV(OPE) ) with n > 1, or
TransitiveObjectProperty( OPE ), or TransitiveObjectProperty( INV(OPE) )." -/
def composite (Ax : List Axiom) (o : ObjectPropertyExpression) : Bool :=
  o == topOPE || o == bottomOPE ||
  Ax.any (fun
    | .SubObjectPropertyOf _ (.ObjectPropertyChain l) s => decide (1 < l.length) && (s == o || s == INV o)
    | .TransitiveObjectProperty _ s => s == o || s == INV o
    | _ => false)

/-- The two readings of the →-clause for `EquivalentObjectProperties`: `literal` = only
two-argument axioms produce edges (the text "EquivalentObjectProperties( OPE1 OPE2 )");
`pairwise` = every pair of distinct arguments (the reading of OWLSTRUCT-1's repair). -/
inductive EquivReading where
  | literal | pairwise
  deriving DecidableEq, Repr

/-- All ordered pairs of distinct members. -/
def distinctPairs {α} [DecidableEq α] (l : List α) : Edges α :=
  l.flatMap (fun a => (l.filter (fun b => b != a)).map (fun b => (a, b)))

/-- The edges contributed by one axiom to → (first four bullets of §11.1). -/
def baseEdges (rd : EquivReading) : Axiom → Edges ObjectPropertyExpression
  | .SubObjectPropertyOf _ (.ope a) b => [(a, b)]
  | .EquivalentObjectProperties _ l =>
    match rd, l with
    | .literal, [a, b] => [(a, b), (b, a)]
    | .literal, _ => []
    | .pairwise, l => distinctPairs l
  | .InverseObjectProperties _ a b => [(a, INV b), (INV b, a)]
  | .SymmetricObjectProperty _ a => [(a, INV a)]
  | _ => []

/-- §11.1 "The relation → is the smallest relation on AllOPE(Ax) for which the following
conditions hold": the base edges, closed under the fifth bullet "if OPE1 → OPE2 holds, then
INV(OPE1) → INV(OPE2) holds as well". -/
def arrowEdges (rd : EquivReading) (Ax : List Axiom) : Edges ObjectPropertyExpression :=
  let E := Ax.flatMap (baseEdges rd)
  E ++ E.map (fun p => (INV p.1, INV p.2))

/-- The five bullets of §11.1 as conditions on a relation `R`. -/
structure ArrowConditions (rd : EquivReading) (Ax : List Axiom)
    (R : ObjectPropertyExpression → ObjectPropertyExpression → Prop) : Prop where
  sub : ∀ an a b, Axiom.SubObjectPropertyOf an (.ope a) b ∈ Ax → R a b
  equiv : ∀ an l, Axiom.EquivalentObjectProperties an l ∈ Ax → ∀ p ∈ baseEdges rd
    (.EquivalentObjectProperties an l), R p.1 p.2
  inv : ∀ an a b, Axiom.InverseObjectProperties an a b ∈ Ax → R a (INV b) ∧ R (INV b) a
  sym : ∀ an a, Axiom.SymmetricObjectProperty an a ∈ Ax → R a (INV a)
  closed : ∀ a b, R a b → R (INV a) (INV b)

theorem baseEdges_conditions {rd : EquivReading} {Ax : List Axiom}
    {R : ObjectPropertyExpression → ObjectPropertyExpression → Prop}
    (hR : ArrowConditions rd Ax R) {ax : Axiom} (hax : ax ∈ Ax) :
    ∀ p ∈ baseEdges rd ax, R p.1 p.2 := by
  intro p hp
  cases ax with
  | SubObjectPropertyOf an s b =>
    cases s with
    | ope a =>
      simp only [baseEdges, List.mem_singleton] at hp; subst hp; exact hR.sub an a b hax
    | ObjectPropertyChain _ => simp [baseEdges] at hp
  | EquivalentObjectProperties an l => exact hR.equiv an l hax p hp
  | InverseObjectProperties an a b =>
    simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hR.inv an a b hax).1
    · exact (hR.inv an a b hax).2
  | SymmetricObjectProperty an a =>
    simp only [baseEdges, List.mem_singleton] at hp; subst hp; exact hR.sym an a hax
  | _ => simp [baseEdges] at hp

/-- `arrowEdges` satisfies the five conditions of §11.1. -/
theorem arrowEdges_conditions (rd : EquivReading) (Ax : List Axiom) :
    ArrowConditions rd Ax (arrowEdges rd Ax).rel := by
  have base : ∀ ax ∈ Ax, ∀ p ∈ baseEdges rd ax, p ∈ arrowEdges rd Ax := by
    intro ax hax p hp
    simp only [arrowEdges, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨ax, hax, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro an a b h; exact base _ h (a, b) (by simp [baseEdges])
  · intro an l h p hp; exact base _ h p hp
  · intro an a b h
    exact ⟨base _ h (a, INV b) (by simp [baseEdges]), base _ h (INV b, a) (by simp [baseEdges])⟩
  · intro an a h; exact base _ h (a, INV a) (by simp [baseEdges])
  · intro a b h
    simp only [Edges.rel, arrowEdges, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | ⟨q, hq, he⟩
    · exact Or.inr ⟨(a, b), h, rfl⟩
    · cases he; simp only [INV_INV]; exact Or.inl hq

/-- `arrowEdges` is contained in every relation satisfying the conditions: it is the smallest
one, as §11.1 requires. -/
theorem arrowEdges_least (rd : EquivReading) (Ax : List Axiom)
    (R : ObjectPropertyExpression → ObjectPropertyExpression → Prop)
    (hR : ArrowConditions rd Ax R) : ∀ a b, (arrowEdges rd Ax).rel a b → R a b := by
  intro a b h
  simp only [Edges.rel, arrowEdges, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with ⟨ax, hax, hp⟩ | ⟨q, ⟨ax, hax, hq⟩, he⟩
  · exact baseEdges_conditions hR hax (a, b) hp
  · cases he; exact hR.closed _ _ (baseEdges_conditions hR hax q hq)

/-- §11.1 the relation →. -/
def Arrow (rd : EquivReading) (Ax : List Axiom) : ObjectPropertyExpression →
    ObjectPropertyExpression → Prop := (arrowEdges rd Ax).rel

/-- §11.1 "The property hierarchy relation →* is the reflexive-transitive closure of →." -/
def ArrowStar (rd : EquivReading) (Ax : List Axiom) : ObjectPropertyExpression →
    ObjectPropertyExpression → Prop := Star (arrowEdges rd Ax)

/-- §11.1 "An object property expression OPE is simple in Ax if, for each object property
expression OPE' such that OPE' →* OPE holds, OPE' is not composite." -/
def Simple (rd : EquivReading) (Ax : List Axiom) (o : ObjectPropertyExpression) : Prop :=
  ∀ o', ArrowStar rd Ax o' o → composite Ax o' = false

/-- Decision procedure for `Simple` (`none` if the closure did not stabilise within `fuel`). -/
def simpleB (rd : EquivReading) (Ax : List Axiom) (fuel : Nat) (o : ObjectPropertyExpression) :
    Option Bool :=
  match checkedClosure (arrowEdges rd Ax) fuel with
  | none => none
  | some S => some (!composite Ax o && !(S.any (fun p => p.2 == o && composite Ax p.1)))

theorem simpleB_correct {rd : EquivReading} {Ax : List Axiom} {fuel : Nat}
    {o : ObjectPropertyExpression} {b : Bool} (h : simpleB rd Ax fuel o = some b) :
    Simple rd Ax o ↔ b = true := by
  unfold simpleB at h
  split at h
  · cases h
  · rename_i S hS
    cases h
    have spec := checkedClosure_spec hS
    constructor
    · intro hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
        beq_iff_eq, not_and]
      refine ⟨hs o (Or.inl rfl), ?_⟩
      intro p hp hpo
      have ht := (spec p.1 p.2).mp hp
      rw [hpo] at ht
      have := hs p.1 (Or.inr ht)
      simp [this]
    · intro hb o' ho'
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
        beq_iff_eq, not_and] at hb
      rcases ho' with rfl | ht
      · exact hb.1
      · have hm := (spec o' o).mpr ht
        cases hc : composite Ax o'
        · rfl
        · exact absurd hc (by have := hb.2 (o', o) hm rfl; simpa using this)

/-! ## Section 11.2 The restrictions on the axiom closure -/

/-- §11.2 "Restriction on owl:topDataProperty. The owl:topDataProperty property occurs in Ax only
in the superDataPropertyExpression part of SubDataPropertyOf axioms." -/
def topDataPropertyOK (Ax : List Axiom) : Bool :=
  Ax.all (fun ax =>
    let occ : List IRI := match ax with
      | .SubDataPropertyOf _ sub _ => [sub]
      | _ => (ax.entities.filter (fun e => e.type == .DataProperty)).map (·.iri)
    !occ.contains owlTopDataProperty)

/-- Datatypes occurring in `Ax`. -/
def datatypesIn (Ax : List Axiom) : List IRI :=
  ((axiomsEntities Ax).filter (fun e => e.type == .Datatype)).map (·.iri)

/-- Number of datatype definition axioms for `dt` in `Ax`. -/
def definitionCount (Ax : List Axiom) (dt : IRI) : Nat :=
  (Ax.filter (fun | .DatatypeDefinition _ d _ => d == dt | _ => false)).length

/-- §11.2 Restrictions on Datatypes, first bullet: "Each datatype occurring in Ax satisfies
exactly one of the following conditions: it is rdfs:Literal, or it is contained in the OWL 2
datatype map, or it is defined by a single datatype definition axiom in Ax." -/
def datatypesExactlyOneOK (dm : DatatypeMapParam) (Ax : List Axiom) : Bool :=
  (datatypesIn Ax).all (fun dt =>
    ([dt == rdfsLiteral, dm.datatypes.contains dt, definitionCount Ax dt == 1].filter id).length
      == 1)

/-- Datatypes occurring in a data range (including the datatypes of literals in it). -/
def DataRange.datatypes (d : DataRange) : List IRI :=
  ((d.subRanges.flatMap DataRange.localEntities).filter (fun e => e.type == .Datatype)).map
    (·.iri)

/-- The dependency edges "DT1 occurs in DR for DatatypeDefinition( DT DR )". -/
def datatypeDepEdges (Ax : List Axiom) : Edges IRI :=
  Ax.flatMap (fun | .DatatypeDefinition _ dt d => d.datatypes.map (fun dt1 => (dt1, dt)) | _ => [])

/-- §11.2 Restrictions on Datatypes, second bullet: "A strict partial order (i.e., an irreflexive
and transitive relation) < on the set of all datatypes in Ax exists such that, for each axiom of
the form DatatypeDefinition( DT DR ) and each datatype DT1 occurring in DR, we have DT1 < DT." -/
def DatatypeOrderExists (Ax : List Axiom) : Prop :=
  ∃ lt : IRI → IRI → Prop, (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧
    ∀ p ∈ datatypeDepEdges Ax, lt p.1 p.2

/-- The order exists iff datatype definitions are acyclic (the document's explanation "the second
condition ensures that datatype definitions are acyclic"). -/
theorem datatypeOrder_iff_acyclic (Ax : List Axiom) :
    DatatypeOrderExists Ax ↔ ∀ x, ¬ Relation.TransGen (datatypeDepEdges Ax).rel x x := by
  constructor
  · rintro ⟨lt, hirr, htr, hdep⟩ x hx
    have key : ∀ a b, Relation.TransGen (datatypeDepEdges Ax).rel a b → lt a b := by
      intro a b h
      induction h with
      | single h => exact hdep _ h
      | tail _ hbc ih => exact htr _ _ _ ih (hdep _ hbc)
    exact hirr x (key x x hx)
  · intro hacyc
    exact ⟨Relation.TransGen (datatypeDepEdges Ax).rel, hacyc,
      fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2,
      fun p hp => Relation.TransGen.single hp⟩

/-- Decision procedure for `DatatypeOrderExists` (`none` = closure did not stabilise). -/
def datatypeOrderB (Ax : List Axiom) (fuel : Nat) : Option Bool :=
  match checkedClosure (datatypeDepEdges Ax) fuel with
  | none => none
  | some S => some (!(S.any (fun p => p.1 == p.2)))

theorem datatypeOrderB_correct {Ax : List Axiom} {fuel : Nat} {b : Bool}
    (h : datatypeOrderB Ax fuel = some b) : DatatypeOrderExists Ax ↔ b = true := by
  unfold datatypeOrderB at h
  split at h
  · cases h
  · rename_i S hS
    cases h
    rw [datatypeOrder_iff_acyclic]
    have spec := checkedClosure_spec hS
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    constructor
    · intro hac p hp heq
      apply hac p.1
      have := (spec p.1 p.2).mp hp
      rw [← heq] at this; exact this
    · intro hb x hx
      exact hb (x, x) ((spec x x).mpr hx) rfl

/-- Which object property expressions of a class expression must be simple. `own` = the
expression's own property (the intended reading); `contained` = every object property expression
contained anywhere in the class expression (the literal reading of "contains only simple object
properties"). -/
inductive SimpleScope where
  | own | contained
  deriving DecidableEq, Repr

/-- §11.2 Restriction on Simple Roles: the object property expressions of a class expression of
type ObjectMinCardinality, ObjectMaxCardinality, ObjectExactCardinality, ObjectHasSelf that must
be simple, under the chosen scope. -/
def ClassExpression.mustBeSimple (sc : SimpleScope) (c : ClassExpression) :
    List ObjectPropertyExpression :=
  match c with
  | .ObjectMinCardinality _ r _ | .ObjectMaxCardinality _ r _ | .ObjectExactCardinality _ r _
  | .ObjectHasSelf r =>
    match sc with
    | .own => [r]
    | .contained => c.subExprs.flatMap ClassExpression.localOPEs
  | _ => []

/-- §11.2 Restriction on Simple Roles: the object property expressions of an axiom of type
FunctionalObjectProperty, InverseFunctionalObjectProperty, IrreflexiveObjectProperty,
AsymmetricObjectProperty, DisjointObjectProperties that must be simple. -/
def Axiom.mustBeSimple : Axiom → List ObjectPropertyExpression
  | .FunctionalObjectProperty _ r | .InverseFunctionalObjectProperty _ r
  | .IrreflexiveObjectProperty _ r | .AsymmetricObjectProperty _ r => [r]
  | .DisjointObjectProperties _ l => l
  | _ => []

/-- All object property expressions that §11.2 requires to be simple. -/
def mustBeSimple (sc : SimpleScope) (Ax : List Axiom) : List ObjectPropertyExpression :=
  (Ax.flatMap Axiom.classExpressions).flatMap (ClassExpression.mustBeSimple sc) ++
  Ax.flatMap Axiom.mustBeSimple

/-- §11.2 "Restriction on Simple Roles. Each class expression and each axiom in Ax of type from
the following two lists contains only simple object properties." -/
def SimpleRolesOK (rd : EquivReading) (sc : SimpleScope) (Ax : List Axiom) : Prop :=
  ∀ o ∈ mustBeSimple sc Ax, Simple rd Ax o

/-- Decision procedure for `SimpleRolesOK`. -/
def simpleRolesB (rd : EquivReading) (sc : SimpleScope) (Ax : List Axiom) (fuel : Nat) :
    Option Bool :=
  (mustBeSimple sc Ax).foldr (fun o acc =>
    match simpleB rd Ax fuel o, acc with
    | some b, some c => some (b && c)
    | _, _ => none) (some true)

theorem simpleRolesB_correct {rd : EquivReading} {sc : SimpleScope} {Ax : List Axiom}
    {fuel : Nat} {b : Bool} (h : simpleRolesB rd sc Ax fuel = some b) :
    SimpleRolesOK rd sc Ax ↔ b = true := by
  unfold SimpleRolesOK simpleRolesB at *
  generalize mustBeSimple sc Ax = l at *
  induction l generalizing b with
  | nil => simp at h; subst h; simp
  | cons o l ih =>
    simp only [List.foldr_cons] at h
    split at h
    · rename_i b1 c hs hrest
      cases h
      have h1 := simpleB_correct hs
      have h2 := ih hrest
      simp only [List.mem_cons, forall_eq_or_imp, Bool.and_eq_true]
      rw [h1, h2]
    · cases h

/-- §11.2 Restriction on the Property Hierarchy, third bullet for one chain axiom
`SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE )`: "OPE is equal to
owl:topObjectProperty, or n = 2 and OPE1 = OPE2 = OPE, or OPEi < OPE for each 1 ≤ i ≤ n, or
OPE1 = OPE and OPEi < OPE for each 2 ≤ i ≤ n, or OPEn = OPE and OPEi < OPE for each
1 ≤ i ≤ n-1." -/
def ChainOK (lt : ObjectPropertyExpression → ObjectPropertyExpression → Prop)
    (l : List ObjectPropertyExpression) (o : ObjectPropertyExpression) : Prop :=
  o = topOPE ∨ l = [o, o] ∨ (∀ x ∈ l, lt x o) ∨
  (l.head? = some o ∧ ∀ x ∈ l.tail, lt x o) ∨
  (l.getLast? = some o ∧ ∀ x ∈ l.dropLast, lt x o)

/-- §11.2 "Restriction on the Property Hierarchy. A strict partial order (i.e., an irreflexive and
transitive relation) < on AllOPE(Ax) exists that fulfills the following conditions: OP1 < OP2 if
and only if INV(OP1) < OP2 for all object properties OP1 and OP2 occurring in AllOPE(Ax). If
OPE1 < OPE2 holds, then OPE2 →* OPE1 does not hold; Each axiom in Ax of the form
SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE ) with n ≥ 2 fulfills the
following conditions: ..." -/
def PropertyHierarchyOK (rd : EquivReading) (Ax : List Axiom) : Prop :=
  ∃ lt : ObjectPropertyExpression → ObjectPropertyExpression → Prop,
    (∀ a b, lt a b → a ∈ allOPE Ax ∧ b ∈ allOPE Ax) ∧
    (∀ a, ¬ lt a a) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧
    (∀ p q, ObjectPropertyExpression.ObjectProperty p ∈ allOPE Ax →
      ObjectPropertyExpression.ObjectProperty q ∈ allOPE Ax →
      (lt (.ObjectProperty p) (.ObjectProperty q) ↔ lt (INV (.ObjectProperty p)) (.ObjectProperty q))) ∧
    (∀ a b, lt a b → ¬ ArrowStar rd Ax b a) ∧
    (∀ an l o, Axiom.SubObjectPropertyOf an (.ObjectPropertyChain l) o ∈ Ax → 2 ≤ l.length →
      ChainOK lt l o)

/-- Boolean version of `ChainOK` for a finite order given as a list of pairs. -/
def chainOKB (lt : Edges ObjectPropertyExpression) (l : List ObjectPropertyExpression)
    (o : ObjectPropertyExpression) : Bool :=
  o == topOPE || l == [o, o] || l.all (fun x => lt.contains (x, o)) ||
  (l.head? == some o && l.tail.all (fun x => lt.contains (x, o))) ||
  (l.getLast? == some o && l.dropLast.all (fun x => lt.contains (x, o)))

theorem chainOKB_sound {lt : Edges ObjectPropertyExpression} {l : List ObjectPropertyExpression}
    {o : ObjectPropertyExpression} (h : chainOKB lt l o = true) : ChainOK lt.rel l o := by
  simp only [chainOKB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  unfold ChainOK
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- A checker for the Restriction on the Property Hierarchy, given a candidate order `lt` as a
finite list of pairs (a certificate). Proved sound by `hierarchyCertificate_sound`. -/
def hierarchyCertificateB (rd : EquivReading) (Ax : List Axiom)
    (lt : Edges ObjectPropertyExpression) (fuel : Nat) : Bool :=
  lt.all (fun p => (allOPE Ax).contains p.1 && (allOPE Ax).contains p.2 && p.1 != p.2) &&
  lt.all (fun p => lt.all (fun q => p.2 != q.1 || lt.contains (p.1, q.2))) &&
  (allOPE Ax).all (fun x => (allOPE Ax).all (fun y =>
    match x, y with
    | .ObjectProperty _, .ObjectProperty _ => lt.contains (x, y) == lt.contains (INV x, y)
    | _, _ => true)) &&
  (match checkedClosure (arrowEdges rd Ax) fuel with
   | none => false
   | some S => lt.all (fun p => !(S.contains (p.2, p.1)))) &&
  Ax.all (fun ax => match ax with
    | .SubObjectPropertyOf _ (.ObjectPropertyChain l) o => decide (l.length < 2) || chainOKB lt l o
    | _ => true)

theorem hierarchyCertificate_sound {rd : EquivReading} {Ax : List Axiom}
    {lt : Edges ObjectPropertyExpression} {fuel : Nat}
    (h : hierarchyCertificateB rd Ax lt fuel = true) : PropertyHierarchyOK rd Ax := by
  unfold hierarchyCertificateB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at h1
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h2
  refine ⟨lt.rel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; exact ⟨(h1 _ hxy).1.1, (h1 _ hxy).1.2⟩
  · intro x hx; exact (h1 _ hx).2 rfl
  · intro x y z hxy hyz
    rcases h2 _ hxy _ hyz with h | h
    · exact absurd rfl h
    · exact h
  · intro p q hp hq
    simp only [List.all_eq_true] at h3
    have := h3 _ hp _ hq
    simp only [beq_iff_eq] at this
    simp only [Edges.rel]
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, this]
  · intro x y hxy hstar
    split at h4
    · cases h4
    · rename_i S hS
      simp only [List.all_eq_true, Bool.not_eq_true'] at h4
      rcases hstar with heq | ht
      · subst heq; exact (h1 _ hxy).2 rfl
      · have hm := (checkedClosure_spec hS y x).mpr ht
        have hc := h4 _ hxy
        rw [List.contains_iff_mem.mpr hm] at hc
        cases hc
  · intro an l o hax hl
    simp only [List.all_eq_true] at h5
    have := h5 _ hax
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · exact chainOKB_sound h

/-! ### Restrictions on the Usage of Anonymous Individuals -/

/-- §11.2 first bullet: "No anonymous individual occurs in Ax in an axiom of type from the
following list: SameIndividual, DifferentIndividuals, NegativeObjectPropertyAssertion, or
NegativeDataPropertyAssertion." (Occurrence includes the axiom's annotations.) -/
def anonAxiomTypesOK (Ax : List Axiom) : Bool :=
  Ax.all (fun ax => match ax with
    | .SameIndividual .. | .DifferentIndividuals .. | .NegativeObjectPropertyAssertion ..
    | .NegativeDataPropertyAssertion .. => ax.anons.isEmpty
    | _ => true)

/-- §11.2 second bullet: "No anonymous individual occurs in Ax in a class expression of type
from the following list: ObjectOneOf or ObjectHasValue." -/
def anonClassExpressionsOK (Ax : List Axiom) : Bool :=
  (Ax.flatMap Axiom.classExpressions).all (fun c =>
    (c.localIndividuals.flatMap Individual.anons).isEmpty)

/-- §11.2 "The anonymous individual graph for Ax is the undirected graph F whose vertices are
anonymous individuals occurring in Ax": the vertices. -/
def anonVertices (Ax : List Axiom) : List String := (Ax.flatMap Axiom.anons).eraseDups

/-- "... and that contains an (undirected) edge between each pair of anonymous individuals _:x
and _:y for each assertion in Ax of the form ObjectPropertyAssertion( OPE _:x _:y )": the edges
(as ordered pairs; the graph is read as undirected). -/
def anonEdges (Ax : List Axiom) : Edges String :=
  Ax.filterMap (fun
    | .ObjectPropertyAssertion _ _ (.AnonymousIndividual x) (.AnonymousIndividual y) => some (x, y)
    | _ => none)

/-- Undirected adjacency. -/
def adjacent (E : Edges String) (x y : String) : Bool :=
  E.any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))

/-- Neighbours of `x` among `vs` (simple graph: parallel edges collapse). -/
def neighbours (E : Edges String) (vs : List String) (x : String) : List String :=
  vs.filter (fun y => y != x && adjacent E x y)

/-- Leaf peeling: repeatedly delete a vertex with at most one remaining neighbour. A finite
simple graph without loops is a forest iff this deletes every vertex. Fuel = number of vertices
(each round removes one vertex). -/
def peel (E : Edges String) : Nat → List String → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, vs =>
    match vs.find? (fun x => (neighbours E vs x).length ≤ 1) with
    | none => false
    | some x => peel E n (vs.filter (· != x))

/-- §11.2 "F is a forest — that is, it should be possible to partition F into zero or more
disjoint undirected trees". Executable characterisation (no self-loop, leaf peeling succeeds). -/
def anonForest (Ax : List Axiom) : Bool :=
  let E := anonEdges Ax
  !(E.any (fun e => e.1 == e.2)) && peel E (anonVertices Ax).length (anonVertices Ax)

/-- Connected component of `x` (BFS; fuel = number of vertices). -/
def component (E : Edges String) (vs : List String) : Nat → List String → List String →
    List String
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, x :: rest, seen =>
    if seen.contains x then component E vs n rest seen
    else component E vs n (rest ++ neighbours E vs x) (seen ++ [x])

/-- The trees of F: its connected components. -/
def anonTrees (Ax : List Axiom) : List (List String) :=
  let vs := anonVertices Ax
  let E := anonEdges Ax
  vs.foldl (fun acc x =>
    if acc.any (fun t => t.contains x) then acc
    else acc ++ [component E vs (vs.length * vs.length + 1) [x] []]) []

/-- Number of assertions `ObjectPropertyAssertion( OPE _:x _:y )` or `( OPE _:y _:x )`. -/
def anonPairCount (Ax : List Axiom) (x y : String) : Nat :=
  (Ax.filter (fun
    | .ObjectPropertyAssertion _ _ (.AnonymousIndividual a) (.AnonymousIndividual b) =>
        (a == x && b == y) || (a == y && b == x)
    | _ => false)).length

/-- §11.2 "for each pair of anonymous individuals _:x and _:y connected by an edge in F, the set
Ax contains at most one assertion of the form ObjectPropertyAssertion( OPE _:x _:y ) or
ObjectPropertyAssertion( OPE _:y _:x )". -/
def anonPairsOK (Ax : List Axiom) : Bool :=
  (anonEdges Ax).all (fun e => anonPairCount Ax e.1 e.2 ≤ 1)

/-- Assertions `ObjectPropertyAssertion( OPE _:x a )` or `( OPE a _:x )` with `a` named, whose
named individual satisfies `p`. -/
def namedLinkCount (Ax : List Axiom) (x : String) (p : IRI → Bool) : Nat :=
  (Ax.filter (fun
    | .ObjectPropertyAssertion _ _ (.AnonymousIndividual a) (.NamedIndividual n)
    | .ObjectPropertyAssertion _ _ (.NamedIndividual n) (.AnonymousIndividual a) => a == x && p n
    | _ => false)).length

/-- Readings of the third condition: `literal` = "at most one assertion ... with a a named
individual" counted over all named `a`; `perNamed` = at most one per named individual (the only
reading under which the document's Francis example passes; OWLSTRUCT-4). -/
inductive AnonCond3Reading where
  | literal | perNamed
  deriving DecidableEq, Repr

/-- Named individuals linked to `_:x`. -/
def namedLinks (Ax : List Axiom) (x : String) : List IRI :=
  Ax.filterMap (fun
    | .ObjectPropertyAssertion _ _ (.AnonymousIndividual a) (.NamedIndividual n)
    | .ObjectPropertyAssertion _ _ (.NamedIndividual n) (.AnonymousIndividual a) =>
        if a == x then some n else none
    | _ => none)

/-- §11.2 "each tree in F contains at least one anonymous individual _:x such that the set Ax
contains at most one assertion of the form ObjectPropertyAssertion( OPE _:x a ) or
ObjectPropertyAssertion( OPE a _:x ) with a a named individual." -/
def anonRootOK (rd : AnonCond3Reading) (Ax : List Axiom) : Bool :=
  (anonTrees Ax).all (fun t => t.any (fun x =>
    match rd with
    | .literal => namedLinkCount Ax x (fun _ => true) ≤ 1
    | .perNamed => (namedLinks Ax x).all (fun a => namedLinkCount Ax x (· == a) ≤ 1)))

/-- §11.2 Restrictions on the Usage of Anonymous Individuals (all three bullets). -/
def anonymousIndividualsOK (rd : AnonCond3Reading) (Ax : List Axiom) : Bool :=
  anonAxiomTypesOK Ax && anonClassExpressionsOK Ax && anonForest Ax && anonPairsOK Ax &&
  anonRootOK rd Ax

/-- The readings chosen for the ambiguous points of Section 11 (see Observations in the
coverage file). `default` = the literal text everywhere except where the literal reading is
plainly unintended (`SimpleScope.own`). -/
structure Readings where
  equiv : EquivReading := .literal
  scope : SimpleScope := .own
  cond3 : AnonCond3Reading := .literal

/-- §11.2 "The set of axioms Ax satisfies the global restrictions of OWL 2 DL if all of the
following conditions hold." -/
def GlobalRestrictions (rs : Readings) (dm : DatatypeMapParam) (Ax : List Axiom) : Prop :=
  topDataPropertyOK Ax = true ∧
  datatypesExactlyOneOK dm Ax = true ∧ DatatypeOrderExists Ax ∧
  SimpleRolesOK rs.equiv rs.scope Ax ∧
  PropertyHierarchyOK rs.equiv Ax ∧
  anonymousIndividualsOK rs.cond3 Ax = true

/-! ## Section 3, second list: OWL 2 DL ontologies -/

/-- The conditions of the second list of Section 3 that concern one ontology `O` with axiom
closure `Ax`: "The ontology IRI and the version IRI (if present) of O MUST satisfy the
restrictions on usage of the reserved vocabulary from Section 3.1. Each datatype and each literal
in O MUST satisfy the restrictions from Section 5.2 and Section 5.7, respectively. Each entity
in O MUST have an IRI satisfying the restrictions on the usage of the reserved vocabulary from
Sections 5.1–5.6. O MUST satisfy the typing constraints from Section 5.8.1. Each
DatatypeRestriction in O MUST satisfy the restriction on the usage of constraining facets from
Section 7.5, respectively. O MUST satisfy the global restriction from Section 11." -/
def LocalDL (rs : Readings) (dm : DatatypeMapParam) (Ax : List Axiom) (O : Ontology) : Prop :=
  O.reservedIRIsOK = true ∧
  O.literals.all (Literal.lexicalOK dm) = true ∧
  O.entities.all (Entity.reservedOK dm) = true ∧
  typingConstraints dm Ax = true ∧
  O.dataRanges.all (DataRange.facetsOK dm) = true ∧
  GlobalRestrictions rs dm Ax

/-- Section 3: "The following list summarizes all the conditions that an OWL 2 ontology O is
required to satisfy to be an OWL 2 DL ontology ... Each O' directly imported into O MUST satisfy
all of these restrictions as well." Axiom closures are computed with `axiomClosure store fuel`. -/
def IsOWL2DLOntology (rs : Readings) (dm : DatatypeMapParam) (store : Store) (fuel : Nat)
    (O : Ontology) : Prop :=
  IsOWL2Ontology store O ∧
  ∀ O', InImportClosure store O O' → LocalDL rs dm (axiomClosure store fuel O') O'

end Owl2Verify.SemWeb.Full.OwlStructuralFull
