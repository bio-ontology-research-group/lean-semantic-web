import Owl2Verify.SemWeb.Full.OwlTime.Examples
/-!
# Time Ontology in OWL: further checks (units, Section 6 descriptions, relations on rational instants)
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Owl2Verify.SemWeb.Full.OwlTime
open Timeline

/-! ## 4.1.15: the unit individuals carry their length (ontology file) -/

/-- The length of a unit as a duration description (`time:unitDay time:days 1`, others 0). -/
def unitDur : TUnit → Option DurDesc
  | .second => some { seconds := some 1 }
  | .minute => some { minutes := some 1 }
  | .hour => some { hours := some 1 }
  | .day => some { days := some 1 }
  | .week => some { weeks := some 1 }
  | .month => some { months := some 1 }
  | .year => some { years := some 1 }
  | _ => none

/-- Units with a fixed length: the description in seconds equals `fixedSeconds`; month and year have no
length in seconds ("the length of the month is not fixed"). -/
theorem unit_lengths :
    (∀ u ∈ [TUnit.second, .minute, .hour, .day, .week],
      ((unitDur u).bind DurDesc.toSeconds).map (fun f => f.num) = u.fixedSeconds.map (fun n => (n : Int))) ∧
    ((unitDur .month).bind DurDesc.toSeconds).isNone = true ∧
    ((unitDur .year).bind DurDesc.toSeconds).isNone = true := by decide

/-- 3.4: "An interval can be 1 day 2 hours, or 26 hours, or 1560 minutes": the three descriptions
agree, and an inconsistent description is detected. -/
theorem ex34_durations_agree :
    durationsAgree [{ days := some 1, hours := some 2 }, { hours := some 26 }, { minutes := some 1560 }] [] ∧
    ¬ durationsAgree [{ days := some 1, hours := some 2 }, { hours := some 27 }] [] := by
  unfold durationsAgree; constructor <;> decide

/-- 3.4: "2 days, 48 hours" agree (a `Duration` and a `DurationDescription`). -/
theorem ex34_two_days :
    durationsAgree [{ hours := some 48 }] [⟨2, .day⟩] := by
  unfold durationsAgree; decide

/-- 4.1.5: "2.5 months cannot be exactly compared" with weeks or days: no length in seconds. -/
theorem months_not_comparable :
    ({ months := some (Frac.decimal 25 1) } : DurDesc).toSeconds = none := by decide

/-! ## Section 6 against 4.2 on rational instants -/

def ivA : PInterval Frac := ⟨Frac.ofInt 1, Frac.ofInt 2, by decide⟩
def ivB : PInterval Frac := ⟨Frac.ofInt 0, Frac.ofInt 3, by decide⟩

/-- 6.13 "intervalOverlaps" is weaker than 4.2.33: context `[1,2]` and resource `[0,3]` satisfy the
description of 6.13 (the resource begins before the end and ends after the end of the context) but
`[1,2] intervalOverlaps [0,3]` is false (the beginning of T1 is not before the beginning of T2). -/
theorem iana_overlaps_weaker : Iana.overlaps ivA ivB ∧ ¬ Iv.overlaps ivA ivB := by
  unfold Iana.overlaps Iv.overlaps ivA ivB; decide

/-- 6.12 "intervalOverlappedBy" is weaker than 4.2.32: it omits "the end of T1 is after the end of T2". -/
theorem iana_overlappedBy_weaker : Iana.overlappedBy ivA ivB ∧ ¬ Iv.overlappedBy ivA ivB := by
  unfold Iana.overlappedBy Iv.overlappedBy ivA ivB; decide

/-- 6.9 "intervalIn" admits equal intervals; 4.2.29 does not (`intervalIn` is disjoint with
`intervalEquals`). -/
theorem iana_in_admits_equals : Iana.inside' ivA ivA ∧ ¬ Iv.inside' ivA ivA := Iana.in_not_implied ivA

/-- The thirteen relations on rational instants: `[1,2]` is during `[0,3]`, and exactly that one holds. -/
theorem rational_example :
    Iv.during ivA ivB ∧ ∀ r : Allen13, r.holds ivA ivB → r = .during := by
  refine ⟨by unfold Iv.during ivA ivB; decide, fun r hr => ?_⟩
  exact Iv.exclusive hr (show Allen13.during.holds ivA ivB by unfold Allen13.holds Iv.during ivA ivB; decide)

/-- Inverse axioms, instance: `[0,3] intervalContains [1,2]`. -/
theorem rational_inverse : Allen13.contains.holds ivB ivA :=
  (Iv.holds_inv .during ivA ivB).2 (show Allen13.during.holds ivA ivB by unfold Allen13.holds Iv.during ivA ivB; decide)

/-- `time:inside`: an instant strictly inside `[1,2]` (3/2), and the limits are not inside. -/
theorem rational_inside :
    Ent.inside ivA ⟨3, 2, by decide⟩ ∧ ¬ Ent.inside ivA ivA.b := by
  refine ⟨by unfold Ent.inside ivA; decide, Ent.inside_not_beginning ivA⟩

/-! ## Further observations stated as theorems -/

/-- 5.4: `dc:date "2015-04-21T14:14:03.00"^^xsd:dateTimeStamp` has no time-zone field, which
`xsd:dateTimeStamp` makes mandatory ("in which the time-zone field is mandatory", 4.2.39). -/
theorem ex54_dc_date_invalid : (parseDateTimeStamp "2015-04-21T14:14:03.00").isSome = false := by decide

/-- 4.1.10 says "Membership of the class :MonthOfYear is open, to allow for alternative annual
calendars and different month names".  But `MonthOfYear ⊑ DateTimeDescription`, which restricts `month`
to `xsd:gMonth`, while `generalMonth` is derived from `xsd:string` (4.3.2) and the value spaces of
`xsd:string` and `xsd:gMonth` are disjoint: in every model, no `MonthOfYear` individual has a
`time:month` value of type `time:generalMonth`.  A month of a calendar with more than 12 months
(`--13` .. `--20`) therefore cannot be a `MonthOfYear`. -/
theorem MonthOfYear_no_generalMonth_value :
    ∀ (Val : Type) (D : DatatypeMap Val) (I : Interp D), I.Models timeAxioms →
      ∀ (x : I.Δ) (v : Val), I.cls (tm "MonthOfYear") x → I.dp (tm "month") x v →
        ¬ D.ext (tm "generalMonth") v := by
  intro Val D I hm x v hx hv hg
  have h1 := hm (.subClassOf (tc "MonthOfYear") (tc "DateTimeDescription")) (by decide)
  have h2 := hm (.subClassOf (tc "DateTimeDescription")
    (.dataAllValuesFrom (tm "month") (xs "gMonth"))) (by decide)
  have h3 := hm (.datatypeDefinition (tm "generalMonth") (xs "string") generalMonthPattern) (by decide)
  exact D.disjoint_string_gMonth v ((h3 v).1 hg).1 (h2 x (h1 x hx) v hv)

end Owl2Verify.SemWeb.Full.OwlTime
