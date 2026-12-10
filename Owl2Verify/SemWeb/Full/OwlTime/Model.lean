import Owl2Verify.SemWeb.Full.OwlTime.Semantics
import Owl2Verify.SemWeb.Full.OwlTime.Composition
/-!
# Time Ontology in OWL: a concrete model of the temporal-topology axioms

The time line `T` (any `Timeline`, in particular the rationals `Frac`) gives an interpretation of the
vocabulary of Sections 4.1.8 to 4.1.13 and 4.2.1 to 4.2.35: the entities are the instants and the
proper intervals over `T`, `before`, `after`, `hasBeginning`, `hasEnd`, `hasTime`, `inside` and the
fifteen interval properties are interpreted by the definitions of the document.  It is proved that
this interpretation satisfies every axiom of the ontology file/document that concerns these
classes and properties (`topologicalAxioms`, 95 axioms), so the definitions of the Allen relations
are consistent with the axioms.

The remaining axioms (calendar descriptions, durations, individuals) are about classes that are empty
in this model, or about individuals, and are not part of this model theorem (see the coverage file).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline Axiom ClassExpr

/-- The sections of Section 4 whose axioms are about the temporal topology. -/
def topoSecs : List String :=
  ["4.1.2", "4.1.8", "4.1.9", "4.1.11", "4.1.13", "4.2.1", "4.2.2", "4.2.7", "4.2.11", "4.2.13", "4.2.19",
   "4.2.21", "4.2.22", "4.2.23", "4.2.24", "4.2.25", "4.2.26", "4.2.27", "4.2.28", "4.2.29", "4.2.30",
   "4.2.31", "4.2.32", "4.2.33", "4.2.34", "4.2.35"]

/-- The axioms of `timeEntries` in those sections (written out). -/
def topologicalAxioms : List Axiom :=
  [ .subClassOf (.named "time:DateTimeInterval") (.named "time:ProperInterval"),
  .subClassOf (.named "time:Instant") (.named "time:TemporalEntity"),
  .subClassOf (.named "time:Interval") (.named "time:TemporalEntity"),
  .subClassOf (.named "time:ProperInterval") (.named "time:Interval"),
  .disjointClasses (.named "time:ProperInterval") (.named "time:Instant"),
  .equivalentClasses (.named "time:TemporalEntity") (.unionOf (.named "time:Instant") (.named "time:Interval")),
  .subClassOf (.named "time:TemporalEntity") .thing,
  .declObjProp "time:after",
  .objPropDomain "time:after" (.named "time:TemporalEntity"),
  .objPropRange "time:after" (.named "time:TemporalEntity"),
  .declObjProp "time:before",
  .objPropDomain "time:before" (.named "time:TemporalEntity"),
  .objPropRange "time:before" (.named "time:TemporalEntity"),
  .declObjProp "time:hasBeginning",
  .objPropDomain "time:hasBeginning" (.named "time:TemporalEntity"),
  .objPropRange "time:hasBeginning" (.named "time:Instant"),
  .declObjProp "time:hasEnd",
  .objPropDomain "time:hasEnd" (.named "time:TemporalEntity"),
  .objPropRange "time:hasEnd" (.named "time:Instant"),
  .declObjProp "time:hasTime",
  .objPropRange "time:hasTime" (.named "time:TemporalEntity"),
  .declObjProp "time:inside",
  .objPropDomain "time:inside" (.named "time:Interval"),
  .objPropRange "time:inside" (.named "time:Instant"),
  .declObjProp "time:intervalAfter",
  .objPropDomain "time:intervalAfter" (.named "time:ProperInterval"),
  .objPropRange "time:intervalAfter" (.named "time:ProperInterval"),
  .declObjProp "time:intervalBefore",
  .objPropDomain "time:intervalBefore" (.named "time:ProperInterval"),
  .objPropRange "time:intervalBefore" (.named "time:ProperInterval"),
  .declObjProp "time:intervalContains",
  .objPropDomain "time:intervalContains" (.named "time:ProperInterval"),
  .objPropRange "time:intervalContains" (.named "time:ProperInterval"),
  .declObjProp "time:intervalDisjoint",
  .objPropDomain "time:intervalDisjoint" (.named "time:ProperInterval"),
  .objPropRange "time:intervalDisjoint" (.named "time:ProperInterval"),
  .declObjProp "time:intervalDuring",
  .objPropDomain "time:intervalDuring" (.named "time:ProperInterval"),
  .objPropRange "time:intervalDuring" (.named "time:ProperInterval"),
  .declObjProp "time:intervalEquals",
  .objPropDomain "time:intervalEquals" (.named "time:ProperInterval"),
  .objPropRange "time:intervalEquals" (.named "time:ProperInterval"),
  .declObjProp "time:intervalFinishedBy",
  .objPropDomain "time:intervalFinishedBy" (.named "time:ProperInterval"),
  .objPropRange "time:intervalFinishedBy" (.named "time:ProperInterval"),
  .declObjProp "time:intervalFinishes",
  .objPropDomain "time:intervalFinishes" (.named "time:ProperInterval"),
  .objPropRange "time:intervalFinishes" (.named "time:ProperInterval"),
  .declObjProp "time:intervalIn",
  .objPropDomain "time:intervalIn" (.named "time:ProperInterval"),
  .objPropRange "time:intervalIn" (.named "time:ProperInterval"),
  .declObjProp "time:intervalMeets",
  .objPropDomain "time:intervalMeets" (.named "time:ProperInterval"),
  .objPropRange "time:intervalMeets" (.named "time:ProperInterval"),
  .declObjProp "time:intervalMetBy",
  .objPropDomain "time:intervalMetBy" (.named "time:ProperInterval"),
  .objPropRange "time:intervalMetBy" (.named "time:ProperInterval"),
  .declObjProp "time:intervalOverlappedBy",
  .objPropDomain "time:intervalOverlappedBy" (.named "time:ProperInterval"),
  .objPropRange "time:intervalOverlappedBy" (.named "time:ProperInterval"),
  .declObjProp "time:intervalOverlaps",
  .objPropDomain "time:intervalOverlaps" (.named "time:ProperInterval"),
  .objPropRange "time:intervalOverlaps" (.named "time:ProperInterval"),
  .declObjProp "time:intervalStartedBy",
  .objPropDomain "time:intervalStartedBy" (.named "time:ProperInterval"),
  .objPropRange "time:intervalStartedBy" (.named "time:ProperInterval"),
  .declObjProp "time:intervalStarts",
  .objPropDomain "time:intervalStarts" (.named "time:ProperInterval"),
  .objPropRange "time:intervalStarts" (.named "time:ProperInterval"),
  .inverseObjProps "time:after" "time:before",
  .inverseObjProps "time:before" "time:after",
  .subObjPropertyOf "time:intervalAfter" "time:after",
  .subObjPropertyOf "time:intervalAfter" "time:intervalDisjoint",
  .inverseObjProps "time:intervalAfter" "time:intervalBefore",
  .subObjPropertyOf "time:intervalBefore" "time:before",
  .subObjPropertyOf "time:intervalBefore" "time:intervalDisjoint",
  .inverseObjProps "time:intervalBefore" "time:intervalAfter",
  .inverseObjProps "time:intervalContains" "time:intervalDuring",
  .inverseObjProps "time:intervalDuring" "time:intervalContains",
  .disjointObjProps "time:intervalEquals" "time:intervalIn",
  .inverseObjProps "time:intervalFinishedBy" "time:intervalFinishes",
  .subObjPropertyOf "time:intervalFinishes" "time:intervalIn",
  .inverseObjProps "time:intervalFinishes" "time:intervalFinishedBy",
  .disjointObjProps "time:intervalIn" "time:intervalEquals",
  .inverseObjProps "time:intervalMeets" "time:intervalMetBy",
  .inverseObjProps "time:intervalMetBy" "time:intervalMeets",
  .inverseObjProps "time:intervalOverlappedBy" "time:intervalOverlaps",
  .inverseObjProps "time:intervalOverlaps" "time:intervalOverlappedBy",
  .inverseObjProps "time:intervalStartedBy" "time:intervalStarts",
  .subObjPropertyOf "time:intervalStarts" "time:intervalIn",
  .inverseObjProps "time:intervalStarts" "time:intervalStartedBy",
  .transitiveObjProp "time:before",
  .subObjPropertyOf "time:hasBeginning" "time:hasTime",
  .subObjPropertyOf "time:hasEnd" "time:hasTime",
  .subObjPropertyOf "time:intervalDuring" "time:intervalIn" ]

theorem topologicalAxioms_sub : ∀ a ∈ topologicalAxioms, a ∈ timeAxioms := by decide

/-- Nothing in the topological sections is missing from the written-out list. -/
theorem topologicalAxioms_complete :
    ∀ e ∈ timeEntries, e.sec ∈ topoSecs → e.ax ∈ topologicalAxioms := by decide

/-- A toy datatype map, showing that the fields of `DatatypeMap` are satisfiable: values are datatype
names, a literal denotes the name of its datatype, `xsd:nonNegativeInteger` values are decimal values
and `xsd:dateTimeStamp` values are `xsd:dateTime` values. -/
def toyDatatypes : DatatypeMap IRI where
  ext := fun d v => v = d ∨ (d = xs "decimal" ∧ v = xs "nonNegativeInteger") ∨
    (d = xs "dateTime" ∧ v = xs "dateTimeStamp")
  lit := fun l => l.dt
  str := fun _ => none
  patOk := fun _ _ => False
  lit_ext := fun l => Or.inl rfl
  disjoint_string_gMonth := by
    intro v h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> first | (rw [h1] at h2; revert h2; decide) | (obtain ⟨hh, _⟩ := h1; revert hh; decide) | (obtain ⟨hh, _⟩ := h2; revert hh; decide)
  nonNeg_decimal := fun v h => by
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  dateTimeStamp_dateTime := fun v h => by
    rcases h with h | h | h
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)

section model
variable (T : Type) [Timeline T] [Inhabited T]

/-- The relation `intervalX` between entities: both are proper intervals standing in `r`. -/
def ivRel (r : Allen13) : Ent T → Ent T → Prop
  | .proper i, .proper j => r.holds i j
  | _, _ => False
def ivIn : Ent T → Ent T → Prop
  | .proper i, .proper j => Iv.inside' i j
  | _, _ => False
def ivDisjoint : Ent T → Ent T → Prop
  | .proper i, .proper j => Iv.disjoint i j
  | _, _ => False

/-- Classes. -/
def topoCls (n : IRI) (x : Ent T) : Prop :=
  match n with
  | "time:Instant" => x.isInstant
  | "time:Interval" => x.isProper
  | "time:ProperInterval" => x.isProper
  | "time:TemporalEntity" => True
  | _ => False

/-- Object properties. -/
def topoOp (n : IRI) (x y : Ent T) : Prop :=
  match n with
  | "time:before" => Ent.before x y
  | "time:after" => Ent.after x y
  | "time:hasBeginning" => y = .instant x.beg
  | "time:hasEnd" => y = .instant x.fin
  | "time:hasTime" => y = .instant x.beg ∨ y = .instant x.fin
  | "time:inside" => ∃ i t, x = .proper i ∧ y = .instant t ∧ Ent.inside i t
  | "time:intervalBefore" => ivRel T .before x y
  | "time:intervalAfter" => ivRel T .after x y
  | "time:intervalMeets" => ivRel T .meets x y
  | "time:intervalMetBy" => ivRel T .metBy x y
  | "time:intervalOverlaps" => ivRel T .overlaps x y
  | "time:intervalOverlappedBy" => ivRel T .overlappedBy x y
  | "time:intervalStarts" => ivRel T .starts x y
  | "time:intervalStartedBy" => ivRel T .startedBy x y
  | "time:intervalDuring" => ivRel T .during x y
  | "time:intervalContains" => ivRel T .contains x y
  | "time:intervalFinishes" => ivRel T .finishes x y
  | "time:intervalFinishedBy" => ivRel T .finishedBy x y
  | "time:intervalEquals" => ivRel T .equals x y
  | "time:intervalIn" => ivIn T x y
  | "time:intervalDisjoint" => ivDisjoint T x y
  | _ => False

/-- The interpretation. -/
def topoInterp : Interp toyDatatypes where
  Δ := Ent T
  cls := topoCls T
  op := topoOp T
  dp := fun _ _ _ => False
  ind := fun _ => .instant default

/-! ### The model theorem -/

theorem ivRel_inv (r : Allen13) (x y : Ent T) : ivRel T r.inv y x ↔ ivRel T r x y := by
  cases x <;> cases y <;> first | exact Iff.rfl | skip
  all_goals first | exact Iv.holds_inv r _ _ | exact Iff.rfl

theorem topo_models : (topoInterp T).Models topologicalAxioms := by
  intro a ha
  simp only [topologicalAxioms, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro x hx; cases x <;> first | exact True.intro | exact hx | exact False.elim hx
  · intro x hx; cases x <;> first | exact True.intro | exact hx | exact False.elim hx
  · intro x hx; cases x <;> first | exact True.intro | exact hx | exact False.elim hx
  · intro x hx; cases x <;> first | exact True.intro | exact hx | exact False.elim hx
  · intro x hx; obtain ⟨h1, h2⟩ := hx; cases x <;> first | exact False.elim h1 | exact False.elim h2
  · intro x; cases x with
    | instant t => exact ⟨fun _ => Or.inl True.intro, fun _ => True.intro⟩
    | proper i => exact ⟨fun _ => Or.inr True.intro, fun _ => True.intro⟩
  · intro x hx; exact True.intro
  · exact True.intro
  · intro x y h; exact True.intro
  · intro x y h; exact True.intro
  · exact True.intro
  · intro x y h; exact True.intro
  · intro x y h; exact True.intro
  · exact True.intro
  · intro x y h; exact True.intro
  · intro x y h; have h' : y = _ := h; subst h'; exact True.intro
  · exact True.intro
  · intro x y h; exact True.intro
  · intro x y h; have h' : y = _ := h; subst h'; exact True.intro
  · exact True.intro
  · intro x y h; exact True.intro
  · exact True.intro
  · intro x y h; obtain ⟨i, t, rfl, -, -⟩ := h; exact True.intro
  · intro x y h; obtain ⟨i, t, -, rfl, -⟩ := h; exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact True.intro
  · intro x y; exact Iff.rfl
  · intro x y; exact Iff.rfl
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y; exact ivRel_inv T .before y x
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y; exact ivRel_inv T .after y x
  · intro x y; exact ivRel_inv T .during y x
  · intro x y; exact ivRel_inv T .contains y x
  · intro x y hx; obtain ⟨h1, h2⟩ := hx; cases x <;> cases y <;> first | exact False.elim h1 | exact False.elim h2 | exact Iv.equals_not_in h1 h2 | exact Iv.equals_not_in h2 h1
  · intro x y; exact ivRel_inv T .finishes y x
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y; exact ivRel_inv T .finishedBy y x
  · intro x y hx; obtain ⟨h1, h2⟩ := hx; cases x <;> cases y <;> first | exact False.elim h1 | exact False.elim h2 | exact Iv.equals_not_in h1 h2 | exact Iv.equals_not_in h2 h1
  · intro x y; exact ivRel_inv T .metBy y x
  · intro x y; exact ivRel_inv T .meets y x
  · intro x y; exact ivRel_inv T .overlaps y x
  · intro x y; exact ivRel_inv T .overlappedBy y x
  · intro x y; exact ivRel_inv T .starts y x
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y; exact ivRel_inv T .startedBy y x
  · intro x y z h1 h2; exact Ent.before_trans h1 h2
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h
  · intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact h | exact Or.inl h | exact Or.inr h | exact Iv.during_sub_in h | exact Iv.finishes_sub_in h | exact Iv.starts_sub_in h

end model

end Owl2Verify.SemWeb.Full.OwlTime
