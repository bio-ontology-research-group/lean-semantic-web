import Owl2Verify.SemWeb.Full.SparqlExpressions.Values
/-
  SPARQL 1.1 Query Language, 17.1 and 17.3: the order of xsd:dateTime values.

  The operator mapping table of 17.3 sends `=`, `<`, `>` on two xsd:dateTime operands to
  op:dateTime-equal, op:dateTime-less-than and op:dateTime-greater-than of XQuery 1.0 and XPath 2.0
  Functions and Operators.  That document (section "op:dateTime-equal", quoted in the checks) says:
  "If either $arg1 or $arg2 has no timezone component, the effective value of the argument is obtained
  by substituting the implicit timezone from the dynamic evaluation context", and then compares the
  instants on the time line (XML Schema Part 2, "Order relation on dateTime", for values with
  timezones).  Here this is transcribed as a function of the implicit timezone (in minutes), which
  is a parameter of the dynamic context.  `Params.dtCompare` can be instantiated with it.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-- Days from 1970-01-01 to the date in the proleptic Gregorian calendar (civil-from-days
algorithm; year 0 is the astronomical year 0, i.e. 1 BCE). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := Int.fdiv y' 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The instant of a dateTime on the time line, in seconds from 1970-01-01T00:00:00Z, using the
implicit timezone (minutes) when the value has none. -/
def DateTime.instant (implicitTz : Int) (x : DateTime) : Dec :=
  let tz : Int := x.tz.getD implicitTz
  Dec.add ⟨daysFromCivil x.year x.month x.day * 86400 + (x.hour : Int) * 3600 + (x.minute : Int) * 60 - tz * 60, 0⟩
    x.second

/-- Three-way comparison of exact decimals. -/
def Dec.cmp (a b : Dec) : Ordering := if Dec.lt a b then .lt else if Dec.eq a b then .eq else .gt

/-- op:dateTime-equal / -less-than / -greater-than: comparison of the effective values.  Total, since
every dateTime has an effective value once an implicit timezone is fixed. -/
def dtCompareImplicit (implicitTz : Int) (a b : DateTime) : Option Ordering :=
  some (Dec.cmp (a.instant implicitTz) (b.instant implicitTz))

theorem Dec.aligned_swap (a b : Dec) : Dec.aligned b a = ((Dec.aligned a b).2, (Dec.aligned a b).1) := by
  unfold Dec.aligned
  rw [Nat.max_comm]

theorem Dec.cmp_swap (a b : Dec) : Dec.cmp b a = (Dec.cmp a b).swap := by
  unfold Dec.cmp Dec.lt Dec.eq
  rw [Dec.aligned_swap]
  simp only
  generalize (Dec.aligned a b).1 = x
  generalize (Dec.aligned a b).2 = y
  by_cases h1 : x < y
  · have h2 : ¬ y < x := by omega
    have h3 : ¬ (y = x) := by omega
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : y < x
    · have h4 : ¬ (x = y) := by omega
      simp [h1, h2, h4, Ordering.swap]
    · have h4 : x = y := by omega
      subst h4
      simp [Ordering.swap]

/-- The law `dtCompare_swap` of `Params.Laws` holds for `dtCompareImplicit`. -/
theorem dtCompareImplicit_swap (tz : Int) (a b : DateTime) (o : Ordering)
    (h : dtCompareImplicit tz a b = some o) : dtCompareImplicit tz b a = some o.swap := by
  unfold dtCompareImplicit at *
  rw [Dec.cmp_swap]
  injection h with h
  rw [h]

end Owl2Verify.SemWeb.Full.SparqlExpressions
