import Owl2Verify.SemWeb.Full.RifDtb.Validation

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckDateTime
  Executable checks of dates, times and durations (Sec. 4.8): the examples of the document and of the XPath functions the
  built-ins are adapted from, and structural theorems.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

/-! ## 4.8 Dates, times, durations (F&O Sections 9 and 10 examples) -/

def dtx (s : String) : Obj := lx .dateTime s
def dx (s : String) : Obj := lx .date s
def tx (s : String) : Obj := lx .time s
def dtd (s : String) : Obj := lx .dayTimeDuration s
def ymd (s : String) : Obj := lx .yearMonthDuration s

example : okF "year-from-dateTime" [dtx "1999-05-31T13:20:00-05:00"] (oi 1999) = true := by decide +kernel
example : okF "month-from-dateTime" [dtx "1999-05-31T13:20:00-05:00"] (oi 5) = true := by decide +kernel
example : okF "day-from-dateTime" [dtx "1999-05-31T13:20:00-05:00"] (oi 31) = true := by decide +kernel
example : okF "hours-from-dateTime" [dtx "1999-05-31T21:30:00-05:00"] (oi 21) = true := by decide +kernel
example : okF "hours-from-dateTime" [dtx "1999-12-31T24:00:00"] (oi 0) = true := by decide +kernel
example : okF "minutes-from-dateTime" [dtx "1999-05-31T13:20:00-05:00"] (oi 20) = true := by decide +kernel
example : okF "seconds-from-dateTime" [dtx "1999-05-31T13:20:00-05:00"] (oi 0) = true := by decide +kernel
example : okF "year-from-date" [dx "1999-05-31"] (oi 1999) = true := by decide +kernel
example : okF "month-from-date" [dx "1999-05-31-05:00"] (oi 5) = true := by decide +kernel
example : okF "day-from-date" [dx "1999-05-31-05:00"] (oi 31) = true := by decide +kernel
example : okF "hours-from-time" [tx "11:23:00"] (oi 11) = true := by decide +kernel
example : okF "minutes-from-time" [tx "13:00:00Z"] (oi 0) = true := by decide +kernel
example : okF "seconds-from-time" [tx "13:20:10.5"] (lx .decimal "10.5") = true := by decide +kernel
example : okF "years-from-duration" [ymd "P20Y15M"] (oi 21) = true := by decide +kernel
example : okF "months-from-duration" [ymd "P20Y15M"] (oi 3) = true := by decide +kernel
example : okF "months-from-duration" [ymd "-P20Y18M"] (oi (-6)) = true := by decide +kernel
example : okF "days-from-duration" [dtd "P3DT10H"] (oi 3) = true := by decide +kernel
example : okF "days-from-duration" [dtd "-P3DT10H"] (oi (-3)) = true := by decide +kernel
example : okF "hours-from-duration" [dtd "P3DT12H32M12S"] (oi 12) = true := by decide +kernel
example : okF "hours-from-duration" [dtd "-P3DT10H"] (oi (-10)) = true := by decide +kernel
example : okF "minutes-from-duration" [dtd "P3DT12H32M12S"] (oi 32) = true := by decide +kernel
example : okF "seconds-from-duration" [dtd "P3DT12H32M12.5S"] (lx .decimal "12.5") = true := by decide +kernel
/-- timezone functions: domain restricted to values *with* a timezone -/
example : okF "timezone-from-dateTime" [dtx "1999-05-31T13:20:00-05:00"] (dtd "-PT5H") = true := by decide +kernel
example : unspecF "timezone-from-dateTime" [dtx "1999-05-31T13:20:00"] = true := by decide +kernel
example : okF "timezone-from-date" [dx "1999-05-31-05:00"] (dtd "-PT5H") = true := by decide +kernel
example : unspecF "timezone-from-date" [dx "1999-05-31"] = true := by decide +kernel
example : okF "timezone-from-time" [tx "13:20:00Z"] (dtd "PT0S") = true := by decide +kernel
example : okF "subtract-dateTimes" [dtx "2000-10-30T06:12:00-05:00", dtx "1999-11-28T09:00:00Z"]
    (dtd "P337DT2H12M") = true := by decide +kernel
example : unspecF "subtract-dateTimes" [dtx "2000-10-30T06:12:00", dtx "1999-11-28T09:00:00Z"] = true := by decide +kernel
example : okF "subtract-dates" [dx "2000-10-30Z", dx "1999-11-28Z"] (dtd "P337D") = true := by decide +kernel
example : okF "subtract-times" [tx "11:12:00Z", tx "04:00:00Z"] (dtd "PT7H12M") = true := by decide +kernel
example : okF "add-yearMonthDurations" [ymd "P2Y11M", ymd "P3Y3M"] (ymd "P6Y2M") = true := by decide +kernel
example : okF "subtract-yearMonthDurations" [ymd "P2Y11M", ymd "P3Y3M"] (ymd "-P4M") = true := by decide +kernel
example : okF "multiply-yearMonthDuration" [ymd "P2Y11M", lx .decimal "2.3"] (ymd "P6Y9M") = true := by decide +kernel
example : okF "divide-yearMonthDuration" [ymd "P2Y11M", lx .decimal "1.5"] (ymd "P1Y11M") = true := by decide +kernel
example : okF "divide-yearMonthDuration-by-yearMonthDuration" [ymd "P3Y4M", ymd "-P1Y4M"]
    (lx .decimal "-2.5") = true := by decide +kernel
example : okF "add-dayTimeDurations" [dtd "P2DT12H5M", dtd "P5DT12H"] (dtd "P8DT5M") = true := by decide +kernel
example : okF "subtract-dayTimeDurations" [dtd "P2DT12H", dtd "P1DT10H30M"] (dtd "P1DT1H30M") = true := by decide +kernel
example : okF "multiply-dayTimeDuration" [dtd "PT2H10M", lx .decimal "2.1"] (dtd "PT4H33M") = true := by decide +kernel
example : okF "divide-dayTimeDuration" [dtd "P1DT2H30M10.5S", lx .decimal "1.5"]
    (dtd "PT17H0M7S") = false := by decide +kernel
example : okF "divide-dayTimeDuration" [dtd "P1DT2H30M10S", lx .decimal "2"] (dtd "PT13H15M5S") = true := by decide +kernel
example : okF "add-yearMonthDuration-to-dateTime" [dtx "2000-10-30T11:12:00", ymd "P1Y2M"]
    (dtx "2001-12-30T11:12:00") = true := by decide +kernel
example : okF "add-yearMonthDuration-to-date" [dx "2004-10-30Z", ymd "P2Y2M"] (dx "2006-12-30Z") = true := by decide +kernel
example : okF "add-dayTimeDuration-to-dateTime" [dtx "2000-10-30T11:12:00", dtd "P3DT1H15M"]
    (dtx "2000-11-02T12:27:00") = true := by decide +kernel
example : okF "add-dayTimeDuration-to-date" [dx "2004-10-30Z", dtd "P2DT2H30M0S"] (dx "2004-11-01Z") = true := by decide +kernel
example : okF "add-dayTimeDuration-to-time" [tx "11:12:00", dtd "P3DT1H15M"] (tx "12:27:00") = true := by decide +kernel
example : okF "subtract-yearMonthDuration-from-dateTime" [dtx "2000-10-30T11:12:00", ymd "P1Y2M"]
    (dtx "1999-08-30T11:12:00") = true := by decide +kernel
example : okF "subtract-yearMonthDuration-from-date" [dx "2000-10-30", ymd "P1Y2M"] (dx "1999-08-30") = true := by decide +kernel
example : okF "subtract-dayTimeDuration-from-dateTime" [dtx "2000-10-30T11:12:00", dtd "P3DT1H15M"]
    (dtx "2000-10-27T09:57:00") = true := by decide +kernel
example : okF "subtract-dayTimeDuration-from-date" [dx "2000-10-30", dtd "P3DT1H15M"] (dx "2000-10-26") = true := by decide +kernel
example : okF "subtract-dayTimeDuration-from-time" [tx "11:12:00", dtd "P3DT1H15M"] (tx "09:57:00") = true := by decide +kernel
/-- end-of-month clamping (XSD 1.1 Appendix E) -/
example : okF "add-yearMonthDuration-to-date" [dx "2000-01-31", ymd "P1M"] (dx "2000-02-29") = true := by decide +kernel
example : okF "add-yearMonthDuration-to-date" [dx "2001-01-31", ymd "P1M"] (dx "2001-02-28") = true := by decide +kernel
/-- year range beyond the minimal-conformance bound is outside the domain -/
example : unspecF "add-yearMonthDuration-to-date" [dx "9999-12-01", ymd "P1Y"] = true := by decide +kernel
/-- predicates: examples of F&O 10.4 -/
example : okP "dateTime-equal" [dtx "2002-04-02T12:00:00-01:00", dtx "2002-04-02T17:00:00+04:00"] true = true := by decide +kernel
example : okP "dateTime-less-than" [dtx "2002-04-02T12:00:00-01:00", dtx "2002-04-02T17:00:00+04:00"] false = true := by decide +kernel
example : okP "dateTime-greater-than" [dtx "2002-04-02T12:00:00", dtx "2002-04-01T17:00:00"] true = true := by decide +kernel
example : okP "date-equal" [dx "2004-12-25Z", dx "2004-12-25+07:00"] false = true := by decide +kernel
example : okP "date-less-than" [dx "2004-12-25Z", dx "2004-12-25-12:00"] true = true := by decide +kernel
example : okP "date-greater-than" [dx "2004-12-25Z", dx "2004-12-25+07:00"] true = true := by decide +kernel
example : okP "time-equal" [tx "08:00:00+09:00", tx "17:00:00-06:00"] false = true := by decide +kernel
example : okP "time-less-than" [tx "12:00:00", tx "13:00:00"] true = true := by decide +kernel
example : okP "time-greater-than" [tx "12:00:00", tx "13:00:00"] false = true := by decide +kernel
example : okP "duration-equal" [ymd "P1Y", ymd "P12M"] true = true := by decide +kernel
example : okP "duration-equal" [dtd "PT24H", dtd "P1D"] true = true := by decide +kernel
example : okP "duration-equal" [ymd "P1Y", dtd "P1D"] false = true := by decide +kernel
example : okP "dayTimeDuration-less-than" [dtd "P1D", dtd "PT25H"] true = true := by decide +kernel
example : okP "dayTimeDuration-greater-than" [dtd "P1D", dtd "PT25H"] false = true := by decide +kernel
example : okP "yearMonthDuration-less-than" [ymd "P1Y", ymd "P13M"] true = true := by decide +kernel
example : okP "yearMonthDuration-greater-than" [ymd "P1Y", ymd "P11M"] true = true := by decide +kernel
example : okP "dateTime-not-equal" [dtx "2002-04-02T12:00:00-01:00", dtx "2002-04-02T17:00:00+04:00"] false = true := by decide +kernel
example : okP "dateTime-less-than-or-equal" [dtx "2002-04-02T12:00:00", dtx "2002-04-02T12:00:00"] true = true := by decide +kernel
example : okP "dateTime-greater-than-or-equal" [dtx "2002-04-02T12:00:00", dtx "2002-04-02T12:00:01"] false = true := by decide +kernel
example : okP "date-not-equal" [dx "2004-12-25Z", dx "2004-12-25+07:00"] true = true := by decide +kernel
example : okP "time-less-than-or-equal" [tx "12:00:00", tx "12:00:00"] true = true := by decide +kernel
example : okP "duration-not-equal" [ymd "P1Y", ymd "P12M"] false = true := by decide +kernel
example : okP "dayTimeDuration-less-than-or-equal" [dtd "P1D", dtd "PT24H"] true = true := by decide +kernel
example : okP "dayTimeDuration-greater-than-or-equal" [dtd "P1D", dtd "PT25H"] false = true := by decide +kernel
example : okP "yearMonthDuration-less-than-or-equal" [ymd "P1Y", ymd "P12M"] true = true := by decide +kernel
example : okP "yearMonthDuration-greater-than-or-equal" [ymd "P1Y", ymd "P13M"] false = true := by decide +kernel
/-- the implicit timezone is a parameter: a timezone-less dateTime compares as if it had it -/
example : okP "dateTime-equal" [dtx "2002-04-02T12:00:00", dtx "2002-04-02T12:00:00Z"] true = true := by decide +kernel
example : okP "dateTime-equal" [dtx "2002-04-02T12:00:00", dtx "2002-04-02T12:00:00Z"] true =
    (R.implicitTz == 0) := by decide +kernel


end Validation
end Owl2Verify.SemWeb.Full.RifDtb
