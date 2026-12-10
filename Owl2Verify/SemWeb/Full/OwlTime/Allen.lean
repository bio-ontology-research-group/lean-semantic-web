/-!
# Time Ontology in OWL: temporal entities and the Allen relations over a model of time

Sections 3.1, 4.1.8 to 4.1.13, 4.2.1, 4.2.2, 4.2.7, 4.2.11, 4.2.19, 4.2.21 to 4.2.35 and 6.

The document defines the interval relations by comparing beginnings and ends with "before",
"after" and "coincident".  The time line is therefore a parameter: a strict weak order `≺` on a
type of instants (`Timeline`), "coincident" being incomparability.  A concrete model is given
(`Frac`, rational instants).

Modelling notes.
* An `Instant` has beginning = end = itself (3.1: "it is generally safe to think of an instant as an
  interval with zero length, where the beginning and end are the same"; this is non-normative).
* Intervals of the model are exactly the proper intervals: beginning strictly before end (4.1.11).
  The class `Interval` of the ontology is then interpreted by the proper intervals; the document
  allows non-proper intervals (an `Interval` that is not a `ProperInterval`) but gives no relations
  for them.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Owl2Verify.SemWeb.Full.OwlTime

/-- A time line: instants with a strict weak order `lt`; two instants are *coincident* when neither is
before the other.  (Section 4.2: "coincident with".) -/
class Timeline (T : Type) where
  lt : T → T → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  incomp_trans : ∀ a b c, ¬ lt a b → ¬ lt b a → ¬ lt b c → ¬ lt c b → ¬ lt a c ∧ ¬ lt c a

namespace Timeline
variable {T : Type} [Timeline T]

scoped infix:50 " ≺ " => Timeline.lt

/-- "coincident" -/
def co (a b : T) : Prop := ¬ a ≺ b ∧ ¬ b ≺ a

theorem co_refl (a : T) : co a a := ⟨irrefl a, irrefl a⟩
theorem co_symm {a b : T} (h : co a b) : co b a := ⟨h.2, h.1⟩
theorem co_trans {a b c : T} (h1 : co a b) (h2 : co b c) : co a c :=
  incomp_trans a b c h1.1 h1.2 h2.1 h2.2

/-- Trichotomy (classical). -/
theorem tri (a b : T) : a ≺ b ∨ co a b ∨ b ≺ a := by
  by_cases h1 : a ≺ b
  · exact Or.inl h1
  · by_cases h2 : b ≺ a
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

theorem lt_of_lt_of_co {a b c : T} (h1 : a ≺ b) (h2 : co b c) : a ≺ c := by
  rcases tri a c with h | h | h
  · exact h
  · exact absurd h1 (co_trans h (co_symm h2)).1
  · exact absurd (trans _ _ _ h h1) h2.2

theorem lt_of_co_of_lt {a b c : T} (h1 : co a b) (h2 : b ≺ c) : a ≺ c := by
  rcases tri a c with h | h | h
  · exact h
  · exact absurd h2 (co_trans (co_symm h1) h).1
  · exact absurd (trans _ _ _ h2 (lt_of_lt_of_co h h1)) (irrefl _)

/-- `a ≼ b`: `a` is before or coincident with `b`. -/
def le (a b : T) : Prop := ¬ b ≺ a

theorem lt_of_le_of_lt {a b c : T} (h1 : le a b) (h2 : b ≺ c) : a ≺ c := by
  rcases tri a b with h | h | h
  · exact trans _ _ _ h h2
  · exact lt_of_co_of_lt h h2
  · exact absurd h h1

theorem lt_of_lt_of_le {a b c : T} (h1 : a ≺ b) (h2 : le b c) : a ≺ c := by
  rcases tri b c with h | h | h
  · exact trans _ _ _ h1 h
  · exact lt_of_lt_of_co h1 h
  · exact absurd h h2

end Timeline

open Timeline

/-! ## Temporal entities (4.1.8 to 4.1.13) -/

/-- A proper interval (4.1.11): "the value of the beginning and end are different", i.e. the
beginning is before the end. -/
structure PInterval (T : Type) [Timeline T] where
  b : T
  e : T
  h : b ≺ e

/-- `time:TemporalEntity` = `Instant ⊔ Interval` (4.1.13); the intervals are the proper ones. -/
inductive Ent (T : Type) [Timeline T] where
  | instant (t : T)
  | proper (i : PInterval T)

namespace Ent
variable {T : Type} [Timeline T]

/-- `time:hasBeginning` (4.2.7); an instant begins at itself (3.1, non-normative). -/
def beg : Ent T → T
  | instant t => t
  | proper i => i.b

/-- `time:hasEnd` (4.2.11). -/
def fin : Ent T → T
  | instant t => t
  | proper i => i.e

theorem beg_le_fin (x : Ent T) : le x.beg x.fin := by
  cases x with
  | instant t => exact irrefl t
  | proper i => exact fun h => irrefl _ (trans _ _ _ i.h h)

/-- 4.1.8 `Instant`. -/
def isInstant : Ent T → Prop | instant _ => True | _ => False
/-- 4.1.9/4.1.11 `Interval`, `ProperInterval`. -/
def isProper : Ent T → Prop | proper _ => True | _ => False

/-- 4.2.2 `time:before`: "the end of T1 is before the beginning of T2". -/
def before (x y : Ent T) : Prop := x.fin ≺ y.beg
/-- 4.2.1 `time:after`: "the beginning of T1 is after the end of T2". -/
def after (x y : Ent T) : Prop := y.fin ≺ x.beg

/-- 4.2.1/4.2.2: `after` is the inverse of `before`. -/
theorem after_iff_before (x y : Ent T) : after x y ↔ before y x := Iff.rfl

/-- The ontology file declares `before` transitive. -/
theorem before_trans {x y z : Ent T} (h1 : before x y) (h2 : before y z) : before x z :=
  trans _ _ _ (lt_of_lt_of_le h1 (beg_le_fin y)) h2

theorem after_trans {x y z : Ent T} (h1 : after x y) (h2 : after y z) : after x z :=
  before_trans h2 h1

/-- 4.1.11 `ProperInterval` is disjoint with `Instant`. -/
theorem not_instant_and_proper (x : Ent T) : ¬ (x.isInstant ∧ x.isProper) := by
  cases x <;> simp [isInstant, isProper]

/-- 4.2.19 `time:inside`: "An instant that falls inside the interval. It is not intended to include
beginnings and ends of intervals." -/
def inside (x : PInterval T) (t : T) : Prop := x.b ≺ t ∧ t ≺ x.e

theorem inside_not_beginning (x : PInterval T) : ¬ inside x x.b := fun h => irrefl _ h.1
theorem inside_not_end (x : PInterval T) : ¬ inside x x.e := fun h => irrefl _ h.2

/-- An instant inside an interval is after the beginning and before the end, as entities. -/
theorem inside_between (x : PInterval T) (t : T) (h : inside x t) :
    before (instant x.b) (instant t) ∧ before (instant t) (instant x.e) := ⟨h.1, h.2⟩

end Ent

/-! ## The Allen relations on proper intervals (4.2.21 to 4.2.35) -/

namespace Iv
variable {T : Type} [Timeline T] (x y : PInterval T)

/-- 4.2.22 `intervalBefore`: "the end of T1 is before the beginning of T2". -/
def before : Prop := x.e ≺ y.b
/-- 4.2.21 `intervalAfter`: "the beginning of T1 is after the end of T2". -/
def after : Prop := y.e ≺ x.b
/-- 4.2.30 `intervalMeets`: "the end of T1 is coincident with the beginning of T2". -/
def meets : Prop := co x.e y.b
/-- 4.2.31 `intervalMetBy`: "the beginning of T1 is coincident with the end of T2". -/
def metBy : Prop := co x.b y.e
/-- 4.2.33 `intervalOverlaps`: "beginning of T1 before the beginning of T2, the end of T1 after the
beginning of T2, and the end of T1 before the end of T2". -/
def overlaps : Prop := x.b ≺ y.b ∧ y.b ≺ x.e ∧ x.e ≺ y.e
/-- 4.2.32 `intervalOverlappedBy`: "beginning of T1 after the beginning of T2, beginning of T1 before
the end of T2, and end of T1 after the end of T2". -/
def overlappedBy : Prop := y.b ≺ x.b ∧ x.b ≺ y.e ∧ y.e ≺ x.e
/-- 4.2.35 `intervalStarts`: "beginning of T1 coincident with the beginning of T2, end of T1 before the
end of T2". -/
def starts : Prop := co x.b y.b ∧ x.e ≺ y.e
/-- 4.2.34 `intervalStartedBy`: "beginning coincident, end of T1 after the end of T2". -/
def startedBy : Prop := co x.b y.b ∧ y.e ≺ x.e
/-- 4.2.25 `intervalDuring`: "beginning of T1 after the beginning of T2, end of T1 before the end of T2". -/
def during : Prop := y.b ≺ x.b ∧ x.e ≺ y.e
/-- 4.2.23 `intervalContains`: "beginning of T1 before the beginning of T2, end of T1 after the end of T2". -/
def contains : Prop := x.b ≺ y.b ∧ y.e ≺ x.e
/-- 4.2.28 `intervalFinishes`: "beginning of T1 after the beginning of T2, end coincident". -/
def finishes : Prop := y.b ≺ x.b ∧ co x.e y.e
/-- 4.2.27 `intervalFinishedBy`: "beginning of T1 before the beginning of T2, end coincident". -/
def finishedBy : Prop := x.b ≺ y.b ∧ co x.e y.e
/-- 4.2.26 `intervalEquals`: "beginning coincident with beginning and end coincident with end". -/
def equals : Prop := co x.b y.b ∧ co x.e y.e
/-- 4.2.29 `intervalIn`: "the beginning of T1 is after the beginning of T2 or is coincident with the
beginning of T2, and the end of T1 is before the end of T2 or is coincident with the end of T2,
except that end of T1 may not be coincident with the end of T2 if the beginning of T1 is coincident
with the beginning of T2". -/
def inside' : Prop := (y.b ≺ x.b ∨ co x.b y.b) ∧ (x.e ≺ y.e ∨ co x.e y.e) ∧ (co x.b y.b → ¬ co x.e y.e)
/-- 4.2.24 `intervalDisjoint`: "the beginning of T1 is after the end of T2, or the end of T1 is before
the beginning of T2". -/
def disjoint : Prop := y.e ≺ x.b ∨ x.e ≺ y.b

end Iv

/-- The thirteen elementary relations (3.1, Figure 2). -/
inductive Allen13 | before | meets | overlaps | starts | during | finishes | equals
  | finishedBy | contains | startedBy | overlappedBy | metBy | after
deriving DecidableEq, Repr

/-- The IRI of the property of each elementary relation. -/
def Allen13.prop : Allen13 → String
  | .before => "time:intervalBefore" | .meets => "time:intervalMeets"
  | .overlaps => "time:intervalOverlaps" | .starts => "time:intervalStarts"
  | .during => "time:intervalDuring" | .finishes => "time:intervalFinishes"
  | .equals => "time:intervalEquals" | .finishedBy => "time:intervalFinishedBy"
  | .contains => "time:intervalContains" | .startedBy => "time:intervalStartedBy"
  | .overlappedBy => "time:intervalOverlappedBy" | .metBy => "time:intervalMetBy"
  | .after => "time:intervalAfter"

/-- The converse of an elementary relation (Allen's inverse; the `Inverse of` axioms of 4.2.21 to 4.2.35). -/
def Allen13.inv : Allen13 → Allen13
  | .before => .after | .after => .before | .meets => .metBy | .metBy => .meets
  | .overlaps => .overlappedBy | .overlappedBy => .overlaps | .starts => .startedBy
  | .startedBy => .starts | .during => .contains | .contains => .during
  | .finishes => .finishedBy | .finishedBy => .finishes | .equals => .equals

theorem Allen13.inv_inv (r : Allen13) : r.inv.inv = r := by cases r <;> rfl

/-- Semantics of the thirteen relations. -/
def Allen13.holds {T : Type} [Timeline T] : Allen13 → PInterval T → PInterval T → Prop
  | .before, x, y => Iv.before x y | .meets, x, y => Iv.meets x y
  | .overlaps, x, y => Iv.overlaps x y | .starts, x, y => Iv.starts x y
  | .during, x, y => Iv.during x y | .finishes, x, y => Iv.finishes x y
  | .equals, x, y => Iv.equals x y | .finishedBy, x, y => Iv.finishedBy x y
  | .contains, x, y => Iv.contains x y | .startedBy, x, y => Iv.startedBy x y
  | .overlappedBy, x, y => Iv.overlappedBy x y | .metBy, x, y => Iv.metBy x y
  | .after, x, y => Iv.after x y

namespace Iv
variable {T : Type} [Timeline T]

/-- The `Inverse of` axioms: `r x y ↔ r.inv y x`, for all thirteen relations. -/
theorem holds_inv (r : Allen13) (x y : PInterval T) : r.inv.holds y x ↔ r.holds x y := by
  cases r <;>
  first
  | exact Iff.rfl
  | exact ⟨fun h => co_symm h, fun h => co_symm h⟩
  | skip
  all_goals
    simp only [Allen13.inv, Allen13.holds, before, after, meets, metBy, overlaps, overlappedBy,
      starts, startedBy, during, contains, finishes, finishedBy, equals]
  all_goals
    first
    | exact ⟨fun h => ⟨co_symm h.1, h.2⟩, fun h => ⟨co_symm h.1, h.2⟩⟩
    | exact ⟨fun h => ⟨h.1, co_symm h.2⟩, fun h => ⟨h.1, co_symm h.2⟩⟩
    | exact ⟨fun h => ⟨co_symm h.1, co_symm h.2⟩, fun h => ⟨co_symm h.1, co_symm h.2⟩⟩
    | exact ⟨fun h => co_symm h, fun h => co_symm h⟩
    | exact Iff.rfl

/-- 4.2.29 and 3.1: `In` is exactly the union of `During`, `Starts` and `Finishes`. -/
theorem in_iff (x y : PInterval T) : inside' x y ↔ during x y ∨ starts x y ∨ finishes x y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact absurd h2 (h3 h1)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, Or.inl h2, fun hc _ => hc.2 h1⟩
    · exact ⟨Or.inr h1, Or.inl h2, fun _ hc => hc.1 h2⟩
    · exact ⟨Or.inl h1, Or.inr h2, fun hc _ => hc.2 h1⟩

/-- 3.1: `Disjoint` is the union of `Before` and `After`. -/
theorem disjoint_iff (x y : PInterval T) : disjoint x y ↔ after x y ∨ before x y := Iff.rfl

end Iv
end Owl2Verify.SemWeb.Full.OwlTime
