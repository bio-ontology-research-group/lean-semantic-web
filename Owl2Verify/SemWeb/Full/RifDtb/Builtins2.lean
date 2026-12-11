import Owl2Verify.SemWeb.Full.RifDtb.Builtins1

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Builtins2
  RIF-DTB Section 4.8: functions and predicates on dates, times and durations.

  The XPath functions and operators of F&O Sections 9 and 10 are re-implemented over the
  seven-property model of `DTV`/`DateV`/`TimeV` and the (months, seconds) model of `Dur`.
  Instants are exact rationals (seconds since 1970-01-01T00:00:00Z); a value without timezone
  uses `Params.implicitTz` when compared (F&O 10.4).  The restriction of the domains to values
  within XSD 5.4 minimal conformance is `dtConf` / `durConf` (transcribed from the saved XSD 1.1 text
  in the completion pass).
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-! ### Arguments and instants -/

def argDT (P : Params) (o : Obj) : Option DTV :=
  match argIn P .dateTime o with | some (.dateTime x) => some x | _ => none
def argDTS (P : Params) (o : Obj) : Option DTV :=
  match argIn P .dateTimeStamp o with | some (.dateTime x) => some x | _ => none
def argDate (P : Params) (o : Obj) : Option DateV :=
  match argIn P .date o with | some (.date x) => some x | _ => none
def argTime (P : Params) (o : Obj) : Option TimeV :=
  match argIn P .time o with | some (.time x) => some x | _ => none
def argDayTime (P : Params) (o : Obj) : Option Dur :=
  match argIn P .dayTimeDuration o with | some (.dur x) => some x | _ => none
def argYearMonth (P : Params) (o : Obj) : Option Dur :=
  match argIn P .yearMonthDuration o with | some (.dur x) => some x | _ => none

/-- The instant of a dateTime value in seconds since the epoch (timezone-less values use the
    implicit timezone). -/
def dtInstant (P : Params) (d : DTV) : Q :=
  Q.ofInt (daysFromCivil d.year d.month d.day * 86400 + ((d.hour * 3600 + d.minute * 60 : Nat) : Int)
      - (d.tz.getD P.implicitTz) * 60) + d.second
def dateInstant (P : Params) (d : DateV) : Q := dtInstant P ⟨d.year, d.month, d.day, 0, 0, 0, d.tz⟩
/-- F&O 10.4: times are compared as `xs:dateTime`s on the date 1972-12-31. -/
def timeInstant (P : Params) (t : TimeV) : Q := dtInstant P ⟨1972, 12, 31, t.hour, t.minute, t.second, t.tz⟩

/-- XSD 1.1 Sec. 5.4 (transcribed): "All minimally conforming processors must support
    fractional-second duration values to milliseconds ... duration values with months values in
    the range -119999 to 119999 months (9999 years and 11 months) and seconds values in the range
    -31622400 to 31622400 seconds (one leap-year)." -/
def durConf (d : Dur) : Bool :=
  -119999 ≤ d.months && d.months ≤ 119999 &&
  Q.ble (Q.abs d.secs) (Q.ofNat' 31622400) && msConf d.secs

/-- `dateTime + duration` (XSD 1.1 Appendix E / F&O 10.6): months first (day clamped to the end of
    the month), then seconds with carry. -/
def addDurDT (d : DTV) (u : Dur) : DTV :=
  let tm : Int := (d.month : Int) - 1 + u.months
  let y' := d.year + Int.fdiv tm 12
  let m' := (Int.emod tm 12).toNat + 1
  let dd := Nat.min d.day (daysInMonth y' m')
  let tod : Q := Q.ofNat' (d.hour * 3600 + d.minute * 60) + d.second + u.secs
  let carry := Q.floor (Q.div tod 86400)
  let rem := tod - Q.ofInt (carry * 86400)
  let (y2, m2, d2) := civilFromDays (daysFromCivil y' m' dd + carry)
  let h := (Q.floor (Q.div rem 3600)).toNat
  let r1 := rem - Q.ofNat' (h * 3600)
  let mi := (Q.floor (Q.div r1 60)).toNat
  ⟨y2, m2, d2, h, mi, r1 - Q.ofNat' (mi * 60), d.tz⟩

def negDur (u : Dur) : Dur := ⟨-u.months, Q.neg u.secs⟩

/-- `xs:date` plus a duration: add at midnight, keep the date part. -/
def addDurDate (d : DateV) (u : Dur) : DateV :=
  let r := addDurDT ⟨d.year, d.month, d.day, 0, 0, 0, d.tz⟩ u
  ⟨r.year, r.month, r.day, r.tz⟩

/-- `xs:time` plus a dayTimeDuration: wraps around at midnight. -/
def addDurTime (t : TimeV) (u : Dur) : TimeV :=
  let r := addDurDT ⟨1972, 12, 31, t.hour, t.minute, t.second, t.tz⟩ u
  ⟨r.hour, r.minute, r.second, r.tz⟩

/-! ### Component extraction (4.8.1.1 - 4.8.1.21) -/

def extractDT (name : String) (f : DTV → Val) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 1, fun P args =>
    match args with | [a] => (argDT P a).map (fun x => Obj.val (f x)) | _ => none⟩
def extractDate (name : String) (f : DateV → Val) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 1, fun P args =>
    match args with | [a] => (argDate P a).map (fun x => Obj.val (f x)) | _ => none⟩
def extractTime (name : String) (f : TimeV → Val) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 1, fun P args =>
    match args with | [a] => (argTime P a).map (fun x => Obj.val (f x)) | _ => none⟩
def extractYM (name : String) (f : Dur → Val) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 1, fun P args =>
    match args with | [a] => (argYearMonth P a).map (fun x => Obj.val (f x)) | _ => none⟩
def extractDay (name : String) (f : Dur → Val) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 1, fun P args =>
    match args with | [a] => (argDayTime P a).map (fun x => Obj.val (f x)) | _ => none⟩

def tzDur (t : Int) : Val := .dur ⟨0, Q.ofInt (t * 60)⟩

def durSign (d : Dur) : Int := if d.months < 0 || d.secs.num < 0 then -1 else 1
/-- days / hours / minutes / seconds of a dayTimeDuration, all carrying the sign of the duration. -/
def durDays (d : Dur) : Int := durSign d * Q.floor (Q.div (Q.abs d.secs) 86400)
def durRem1 (d : Dur) : Q := Q.abs d.secs - Q.ofInt (Q.floor (Q.div (Q.abs d.secs) 86400) * 86400)
def durHours (d : Dur) : Int := durSign d * Q.floor (Q.div (durRem1 d) 3600)
def durRem2 (d : Dur) : Q := durRem1 d - Q.ofInt (Q.floor (Q.div (durRem1 d) 3600) * 3600)
def durMinutes (d : Dur) : Int := durSign d * Q.floor (Q.div (durRem2 d) 60)
def durSeconds (d : Dur) : Q :=
  (if durSign d < 0 then Q.neg else id) (durRem2 d - Q.ofInt (Q.floor (Q.div (durRem2 d) 60) * 60))

def funcsExtract : List FuncSpec :=
  [ extractDT "year-from-dateTime" (fun x => Val.int x.year)
  , extractDT "month-from-dateTime" (fun x => Val.int x.month)
  , extractDT "day-from-dateTime" (fun x => Val.int x.day)
  , extractDT "hours-from-dateTime" (fun x => Val.int x.hour)
  , extractDT "minutes-from-dateTime" (fun x => Val.int x.minute)
  , extractDT "seconds-from-dateTime" (fun x => Val.dec x.second)
  , extractDate "year-from-date" (fun x => Val.int x.year)
  , extractDate "month-from-date" (fun x => Val.int x.month)
  , extractDate "day-from-date" (fun x => Val.int x.day)
  , extractTime "hours-from-time" (fun x => Val.int x.hour)
  , extractTime "minutes-from-time" (fun x => Val.int x.minute)
  , extractTime "seconds-from-time" (fun x => Val.dec x.second)
  , extractYM "years-from-duration" (fun d => Val.int (Int.tdiv d.months 12))
  , extractYM "months-from-duration" (fun d => Val.int (Int.tmod d.months 12))
  , extractDay "days-from-duration" (fun d => Val.int (durDays d))
  , extractDay "hours-from-duration" (fun d => Val.int (durHours d))
  , extractDay "minutes-from-duration" (fun d => Val.int (durMinutes d))
  , extractDay "seconds-from-duration" (fun d => Val.dec (durSeconds d))
  -- 4.8.1.19-21: timezone, domain restricted to values that have a timezone
  , ⟨Dt.funcNs ++ "timezone-from-dateTime", .exactly 1, fun P args =>
      match args with
      | [a] => (argDTS P a).bind (fun x => x.tz.map (fun t => Obj.val (tzDur t)))
      | _ => none⟩
  , ⟨Dt.funcNs ++ "timezone-from-date", .exactly 1, fun P args =>
      match args with
      | [a] => (argDate P a).bind (fun x => x.tz.map (fun t => Obj.val (tzDur t)))
      | _ => none⟩
  , ⟨Dt.funcNs ++ "timezone-from-time", .exactly 1, fun P args =>
      match args with
      | [a] => (argTime P a).bind (fun x => x.tz.map (fun t => Obj.val (tzDur t)))
      | _ => none⟩ ]

/-! ### Subtraction and duration arithmetic (4.8.1.22 - 4.8.1.34) -/

def durFunc2 (name : String) (f : Params → List Obj → Option Dur) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 2, fun P args => (f P args).bind (fun r =>
    if durConf r then some (Obj.val (.dur r)) else none)⟩

/-- A real number (finite) for duration multiplication/division. -/
def Num.finQ? : Num → Option Q
  | .dec q => some q
  | .flt f | .dbl f => f.toQ?

/-- The second argument of `op:multiply-*Duration` / `op:divide-*Duration` is an `xs:double`
    (F&O 10.6.3, 10.6.4, 10.6.8, 10.6.9); DTB lets integers, decimals and floats be passed and
    they are promoted to `xs:double` (rounding by the parameter `Params.dbl`). -/
def argDouble (P : Params) (o : Obj) : Option FVal := do
  let n ← argNum P o
  match n.toDbl P with
  | .dbl f => some f
  | _ => none

/-- A month count as a double (exact: counts are below 2^53 in the conformance range). -/
def monthsF (m : Int) : FVal := if m == 0 then .zero false else .fin (Q.ofInt m)
/-- A seconds value as a double. -/
def secsF (P : Params) (q : Q) : FVal := if q.num == 0 then .zero false else P.dbl.round q

def funcsDuration : List FuncSpec :=
  [ -- 4.8.1.22-24: differences, domain: values with timezone
    ⟨Dt.funcNs ++ "subtract-dateTimes", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let x ← argDTS P a
        let y ← argDTS P b
        -- 4.8.1.22: the domain is the value space of xs:dateTimeStamp; no conformance clause
        some (Obj.val (.dur ⟨0, dtInstant P x - dtInstant P y⟩))
      | _ => none⟩
  , ⟨Dt.funcNs ++ "subtract-dates", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let x ← argDate P a
        let y ← argDate P b
        if x.tz.isSome && y.tz.isSome then
          some (Obj.val (.dur ⟨0, dateInstant P x - dateInstant P y⟩))
        else none
      | _ => none⟩
  , ⟨Dt.funcNs ++ "subtract-times", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let x ← argTime P a
        let y ← argTime P b
        if x.tz.isSome && y.tz.isSome then
          some (Obj.val (.dur ⟨0, timeInstant P x - timeInstant P y⟩))
        else none
      | _ => none⟩
  , durFunc2 "add-yearMonthDurations" (fun P args => match args with
      | [a, b] => do let x ← argYearMonth P a; let y ← argYearMonth P b; some ⟨x.months + y.months, 0⟩
      | _ => none)
  , durFunc2 "subtract-yearMonthDurations" (fun P args => match args with
      | [a, b] => do let x ← argYearMonth P a; let y ← argYearMonth P b; some ⟨x.months - y.months, 0⟩
      | _ => none)
  , durFunc2 "multiply-yearMonthDuration" (fun P args => match args with
      | [a, b] => do
        let x ← argYearMonth P a
        let d ← argDouble P b
        -- F&O 10.6.3: rounded to the nearest month; +-0 gives the zero duration; +-INF
        -- overflows and NaN raises FOCA0005 (both outside the domain)
        match fMul P.dbl (monthsF x.months) d with
        | .zero _ => some ⟨0, 0⟩
        | .fin r => some ⟨Q.roundHalfUp r, 0⟩
        | _ => none
      | _ => none)
  , durFunc2 "divide-yearMonthDuration" (fun P args => match args with
      | [a, b] => do
        let x ← argYearMonth P a
        let d ← argDouble P b
        -- F&O 10.6.4: +-INF gives the zero duration; +-0 overflows; NaN raises FOCA0005
        match d with
        | .inf _ => some ⟨0, 0⟩
        | _ =>
          match fDiv P.dbl (monthsF x.months) d with
          | .zero _ => some ⟨0, 0⟩
          | .fin r => some ⟨Q.roundHalfUp r, 0⟩
          | _ => none
      | _ => none)
  , ⟨Dt.funcNs ++ "divide-yearMonthDuration-by-yearMonthDuration", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let x ← argYearMonth P a
        let y ← argYearMonth P b
        if y.months == 0 then none else
        let q := Q.div (Q.ofInt x.months) (Q.ofInt y.months)
        if decOk q then some (Obj.val (.dec q)) else none
      | _ => none⟩
  , durFunc2 "add-dayTimeDurations" (fun P args => match args with
      | [a, b] => do let x ← argDayTime P a; let y ← argDayTime P b; some ⟨0, x.secs + y.secs⟩
      | _ => none)
  , durFunc2 "subtract-dayTimeDurations" (fun P args => match args with
      | [a, b] => do let x ← argDayTime P a; let y ← argDayTime P b; some ⟨0, x.secs - y.secs⟩
      | _ => none)
  , durFunc2 "multiply-dayTimeDuration" (fun P args => match args with
      | [a, b] => do
        let x ← argDayTime P a
        let d ← argDouble P b
        -- F&O 10.6.8: +-0 gives the zero duration; +-INF overflows; NaN raises FOCA0005
        match fMul P.dbl (secsF P x.secs) d with
        | .zero _ => some ⟨0, 0⟩
        | .fin r => some ⟨0, r⟩
        | _ => none
      | _ => none)
  , durFunc2 "divide-dayTimeDuration" (fun P args => match args with
      | [a, b] => do
        let x ← argDayTime P a
        let d ← argDouble P b
        -- F&O 10.6.9: +-INF gives the zero duration; +-0 overflows; NaN raises FOCA0005
        match d with
        | .inf _ => some ⟨0, 0⟩
        | _ =>
          match fDiv P.dbl (secsF P x.secs) d with
          | .zero _ => some ⟨0, 0⟩
          | .fin r => some ⟨0, r⟩
          | _ => none
      | _ => none)
  , ⟨Dt.funcNs ++ "divide-dayTimeDuration-by-dayTimeDuration", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let x ← argDayTime P a
        let y ← argDayTime P b
        if y.secs.num == 0 then none else
        let q := Q.div x.secs y.secs
        if decOk q then some (Obj.val (.dec q)) else none
      | _ => none⟩ ]

/-! ### Duration added to / subtracted from dateTime, date, time (4.8.1.35 - 4.8.1.44) -/

def addToDT (name : String) (sign : Int) (dur : Params → Obj → Option Dur) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 2, fun P args =>
    match args with
    | [a, b] => do
      let x ← argDT P a
      let u ← dur P b
      let r := addDurDT x (if sign < 0 then negDur u else u)
      if dtConf r && r.valid then some (Obj.val (.dateTime r)) else none
    | _ => none⟩
def addToDate (name : String) (sign : Int) (dur : Params → Obj → Option Dur) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 2, fun P args =>
    match args with
    | [a, b] => do
      let x ← argDate P a
      let u ← dur P b
      let r := addDurDate x (if sign < 0 then negDur u else u)
      if dateConf r && r.valid then some (Obj.val (.date r)) else none
    | _ => none⟩
def addToTime (name : String) (sign : Int) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 2, fun P args =>
    match args with
    | [a, b] => do
      let x ← argTime P a
      let u ← argDayTime P b
      let r := addDurTime x (if sign < 0 then negDur u else u)
      if timeConf r && r.valid then some (Obj.val (.time r)) else none
    | _ => none⟩

def funcsAddDur : List FuncSpec :=
  [ addToDT "add-yearMonthDuration-to-dateTime" 1 argYearMonth
  , addToDate "add-yearMonthDuration-to-date" 1 argYearMonth
  , addToDT "add-dayTimeDuration-to-dateTime" 1 argDayTime
  , addToDate "add-dayTimeDuration-to-date" 1 argDayTime
  , addToTime "add-dayTimeDuration-to-time" 1
  , addToDT "subtract-yearMonthDuration-from-dateTime" (-1) argYearMonth
  , addToDate "subtract-yearMonthDuration-from-date" (-1) argYearMonth
  , addToDT "subtract-dayTimeDuration-from-dateTime" (-1) argDayTime
  , addToDate "subtract-dayTimeDuration-from-date" (-1) argDayTime
  , addToTime "subtract-dayTimeDuration-from-time" (-1) ]

/-- All 44 functions of Sec. 4.8.1, in document order. -/
def funcsDateTime : List FuncSpec := funcsExtract ++ funcsDuration ++ funcsAddDur

/-! ### Predicates (4.8.2) -/

/-- Binary predicate on an ordering of two decoded arguments. -/
def ordPred {α : Type} (name : String) (arg : Params → Obj → Option α)
    (cmp : Params → α → α → Ordering) (g : Ordering → Bool) : PredSpec :=
  ⟨Dt.predNs ++ name, .exactly 2, fun P args =>
    match args with
    | [a, b] => do
      let x ← arg P a
      let y ← arg P b
      some (g (cmp P x y))
    | _ => none⟩

def argDuration (P : Params) (o : Obj) : Option Dur :=
  match argDayTime P o with
  | some d => some d
  | none => argYearMonth P o

def isEq : Ordering → Bool := fun o => o == .eq
def isLt : Ordering → Bool := fun o => o == .lt
def isGt : Ordering → Bool := fun o => o == .gt
def isNe : Ordering → Bool := fun o => o != .eq
def isLe : Ordering → Bool := fun o => o != .gt
def isGe : Ordering → Bool := fun o => o != .lt

/-- The 28 predicates of Sec. 4.8.2, in document order.  `-not-equal`, `-less-than-or-equal` and
    `-greater-than-or-equal` are defined from the base predicates exactly as the document says
    ("true whenever ... is false", "... is true or ... is true"). -/
def predsDateTime : List PredSpec :=
  let dtc := fun P x y => Q.cmp (dtInstant P x) (dtInstant P y)
  let dc := fun P x y => Q.cmp (dateInstant P x) (dateInstant P y)
  let tc := fun P x y => Q.cmp (timeInstant P x) (timeInstant P y)
  let drc : Params → Dur → Dur → Ordering := fun _ x y =>
    if x.months == y.months && x.secs == y.secs then .eq else .gt   -- equality only
  let dtd : Params → Dur → Dur → Ordering := fun _ x y => Q.cmp x.secs y.secs
  let ymd : Params → Dur → Dur → Ordering := fun _ x y => compare x.months y.months
  [ ordPred "dateTime-equal" argDT dtc isEq
  , ordPred "dateTime-less-than" argDT dtc isLt
  , ordPred "dateTime-greater-than" argDT dtc isGt
  , ordPred "date-equal" argDate dc isEq
  , ordPred "date-less-than" argDate dc isLt
  , ordPred "date-greater-than" argDate dc isGt
  , ordPred "time-equal" argTime tc isEq
  , ordPred "time-less-than" argTime tc isLt
  , ordPred "time-greater-than" argTime tc isGt
  , ordPred "duration-equal" (fun P o => match argDuration P o with
        | some d => if d.months == 0 || d.secs.num == 0 then some d else none
        | none => none) drc isEq
  , ordPred "dayTimeDuration-less-than" argDayTime dtd isLt
  , ordPred "dayTimeDuration-greater-than" argDayTime dtd isGt
  , ordPred "yearMonthDuration-less-than" argYearMonth ymd isLt
  , ordPred "yearMonthDuration-greater-than" argYearMonth ymd isGt
  , ordPred "dateTime-not-equal" argDT dtc isNe
  , ordPred "dateTime-less-than-or-equal" argDT dtc isLe
  , ordPred "dateTime-greater-than-or-equal" argDT dtc isGe
  , ordPred "date-not-equal" argDate dc isNe
  , ordPred "date-less-than-or-equal" argDate dc isLe
  , ordPred "date-greater-than-or-equal" argDate dc isGe
  , ordPred "time-not-equal" argTime tc isNe
  , ordPred "time-less-than-or-equal" argTime tc isLe
  , ordPred "time-greater-than-or-equal" argTime tc isGe
  , ordPred "duration-not-equal" (fun P o => match argDuration P o with
        | some d => if d.months == 0 || d.secs.num == 0 then some d else none
        | none => none) drc isNe
  , ordPred "dayTimeDuration-less-than-or-equal" argDayTime dtd isLe
  , ordPred "dayTimeDuration-greater-than-or-equal" argDayTime dtd isGe
  , ordPred "yearMonthDuration-less-than-or-equal" argYearMonth ymd isLe
  , ordPred "yearMonthDuration-greater-than-or-equal" argYearMonth ymd isGe ]

end Owl2Verify.SemWeb.Full.RifDtb
