import Owl2Verify.SemWeb.Full.XpathFunctions.Casting

/-!
# F&O 3.1 §19: the examples, and the §19.1.4 string recipes read literally

Every example of §19 is checked against `castAs`, `castUnion` and `castList`. User-defined types
of the examples (my:boolean, my:height, my:distance, U, V, W, my:coordinates) are written as
targets; their pattern facets are matched with the test regular-expression engine.

§19.1.4 defines the date/time casts through string recipes using the eg: functions. `castDT`
copies the components, which is what the recipes intend; the recipes read character for
character are transcribed here as `*Lit` functions, and the theorems show where the two differ
(Observations in the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-- A pattern facet: the whole string matches the XSD regular expression (implicitly anchored),
using the test engine. -/
def pat (p : String) : Str → Bool :=
  fun s => fnMatches testEngineF (some s) ("^(?:" ++ p ++ ")$").toList == .ok true

/-- A string value. -/
def sv (s : String) : AV := AV.ofString s

/-! ## §19 intro, §19.1 general rules -/

/-- §19 "xs:date("2003-01-01") means exactly the same as "2003-01-01" cast as xs:date?"; §19
empty-sequence rule; §19.1 XPST0080 for xs:NOTATION and xs:anyAtomicType, XPTY0004 where the table
says N. -/
theorem cast_general_examples :
    castAs testCast (sv "2003-01-01") (bt .date) = .ok ⟨.date, .dt (dA "2003-01-01")⟩ ∧
    castOptional testCast none (bt .date) true = .ok none ∧
    castOptional testCast none (bt .date) false = .err .XPTY0004 ∧
    castAs testCast (sv "x") (bt .NOTATION) = .err .XPST0080 ∧
    castAs testCast (AV.ofInt 1) (bt .anyAtomicType) = .err .XPST0080 ∧
    castAs testCast (AV.ofBool true) (bt .date) = .err .XPTY0004 ∧
    castAs testCast (AV.ofInt 1) (bt .anyURI) = .err .XPTY0004 := by
  decide +kernel

/-! ## §19.1.1 – §19.1.2 -/

/-- §19.1.1 / §19.1.2 examples and rules: casting 3.1456 returns 3, −17.89 returns −17, 3.124E1
returns 31; NaN and INF to xs:decimal / xs:integer raise FOCA0002; xs:float("-0.0E0") is negative
zero; booleans to numbers; numbers to strings. -/
theorem numeric_cast_examples :
    castAs testCast (AV.ofDec (31456/10000)) (bt .integer) = .ok (AV.ofInt 3) ∧
    castAs testCast (AV.ofDec (-1789/100)) (bt .integer) = .ok (AV.ofInt (-17)) ∧
    castAs testCast (AV.ofDouble (.finite (3124/100))) (bt .integer) = .ok (AV.ofInt 31) ∧
    castAs testCast (AV.ofDouble .nan) (bt .decimal) = .err .FOCA0002 ∧
    castAs testCast (AV.ofDouble .posInf) (bt .integer) = .err .FOCA0002 ∧
    castAs testCast (AV.ofDouble (.finite (1/8))) (bt .decimal) = .ok (AV.ofDec (1/8)) ∧
    castAs testCast (sv "-0.0E0") (bt .float) = .ok ⟨.float, .fp (.zero true)⟩ ∧
    castAs testCast (AV.ofBool true) (bt .double) = .ok (AV.ofDouble (.finite 1)) ∧
    castAs testCast (AV.ofBool false) (bt .decimal) = .ok (AV.ofDec 0) ∧
    castAs testCast (AV.ofDec (1/10)) (bt .float) = .ok ⟨.float, .fp (.finite (1/10))⟩ ∧
    castAs testCast (AV.ofDouble (.finite 10000000)) (bt .string) = .ok (sv "1.0E7") ∧
    castAs testCast (AV.ofDec 3) (bt .untypedAtomic) = .ok ⟨.untypedAtomic, .str "3".toList⟩ := by
  decide +kernel

/-! ## §19.1.3 – §19.1.8 -/

/-- §19.1.3: "removing the day, hour, minute and second components", "removing the year and month
components", "If ST is xs:yearMonthDuration and TT is xs:dayTimeDuration, the cast is permitted
and returns a xs:dayTimeDuration with value 0.0 seconds", and the converse. -/
theorem duration_cast_examples :
    castAs testCast ⟨.duration, .dur (du "P1Y2M3DT4H")⟩ (bt .yearMonthDuration)
      = .ok ⟨.yearMonthDuration, .dur (du "P1Y2M")⟩ ∧
    castAs testCast ⟨.duration, .dur (du "P1Y2M3DT4H")⟩ (bt .dayTimeDuration)
      = .ok ⟨.dayTimeDuration, .dur (du "P3DT4H")⟩ ∧
    castAs testCast (AV.ofYMD 14) (bt .dayTimeDuration) = .ok ⟨.dayTimeDuration, .dur ⟨0, 0⟩⟩ ∧
    castAs testCast (AV.ofDTD 60) (bt .yearMonthDuration) = .ok ⟨.yearMonthDuration, .dur ⟨0, 0⟩⟩ ∧
    castAs testCast (AV.ofYMD 14) (bt .duration) = .ok ⟨.duration, .dur ⟨14, 0⟩⟩ ∧
    castAs testCast (sv "P1Y") (bt .dayTimeDuration) = .err .FORG0001 := by
  decide +kernel

/-- §19.1.4: the component effect of the date/time casts. -/
theorem datetime_cast_examples :
    castAs testCast ⟨.date, .dt (dA "2002-03-07Z")⟩ (bt .dateTime)
      = .ok ⟨.dateTime, .dt (dT "2002-03-07T00:00:00Z")⟩ ∧
    castAs testCast ⟨.dateTime, .dt (dT "2002-03-07T10:20:30.5-05:00")⟩ (bt .time)
      = .ok ⟨.time, .dt (tI "10:20:30.5-05:00")⟩ ∧
    castAs testCast ⟨.dateTime, .dt (dT "2002-03-07T10:20:30-05:00")⟩ (bt .date)
      = .ok ⟨.date, .dt (dA "2002-03-07-05:00")⟩ ∧
    castAs testCast ⟨.dateTime, .dt (dT "2002-03-07T10:20:30")⟩ (bt .gYearMonth)
      = .ok ⟨.gYearMonth, .dt (pDT .gYearMonth "2002-03")⟩ ∧
    castAs testCast ⟨.date, .dt (dA "2002-03-07Z")⟩ (bt .gYear) = .ok ⟨.gYear, .dt (pDT .gYear "2002Z")⟩ ∧
    castAs testCast ⟨.date, .dt (dA "2002-12-25")⟩ (bt .gMonthDay)
      = .ok ⟨.gMonthDay, .dt (pDT .gMonthDay "--12-25")⟩ ∧
    castAs testCast ⟨.dateTime, .dt (dT "2002-12-25T00:00:00")⟩ (bt .gDay)
      = .ok ⟨.gDay, .dt (pDT .gDay "---25")⟩ ∧
    castAs testCast ⟨.date, .dt (dA "2002-12-25")⟩ (bt .gMonth) = .ok ⟨.gMonth, .dt (pDT .gMonth "--12")⟩ ∧
    castAs testCast ⟨.time, .dt (tI "10:00:00")⟩ (bt .date) = .err .XPTY0004 := by
  decide +kernel

/-- §19.1.4 item 1 read literally: "TV is xs:dateTime( fn:concat( SYR , '-', SMO , '-', SDA ,
'T00:00:00 ', STZ ) )" (the literal contains a space after the seconds). -/
def dateToDateTimeLit (C : CastParams) (v : DT7) : Res AV :=
  castFromString C .dateTime (convertYearToString (v.year.getD 0) ++ ['-'] ++
    convertTo2CharString (v.month.getD 0) ++ ['-'] ++ convertTo2CharString (v.day.getD 0) ++
    "T00:00:00 ".toList ++ convertTZtoString (timezoneFrom v))

/-- §19.1.4 item 6 read literally (with the missing comma restored): "TV is xs:gYearMonth(
fn:concat( '--', SMO '-', SDA, STZ ) )". -/
def dateTimeToGMonthDayLit (C : CastParams) (v : DT7) : Res AV :=
  castFromString C .gYearMonth ("--".toList ++ convertTo2CharString (v.month.getD 0) ++ ['-'] ++
    convertTo2CharString (v.day.getD 0) ++ convertTZtoString (timezoneFrom v))

/-- §19.1.4 item 3 read literally: "TV is xs:date( fn:concat( SYR , '-', SMO , '-', SDA, STZ ) )". -/
def dateTimeToDateLit (C : CastParams) (v : DT7) : Res AV :=
  castFromString C .date (convertYearToString (v.year.getD 0) ++ ['-'] ++
    convertTo2CharString (v.month.getD 0) ++ ['-'] ++ convertTo2CharString (v.day.getD 0) ++
    convertTZtoString (timezoneFrom v))

/-- Where the literal recipes and the intended component casts differ: (1) the space in
'T00:00:00 ' is removed by whitespace collapsing when there is no timezone, but makes the string
invalid when there is one, so a date with a timezone would not cast to xs:dateTime; (2) the
gMonthDay recipe calls xs:gYearMonth, which rejects "--12-25"; (3) eg:convertTZtoString turns the
timezone −00:30 into "+00:30". In each case `castAs` gives the intended value. -/
theorem literal_recipe_differences :
    dateToDateTimeLit testCast (dA "2002-03-07") = .ok ⟨.dateTime, .dt (dT "2002-03-07T00:00:00")⟩ ∧
    dateToDateTimeLit testCast (dA "2002-03-07Z") = .err .FORG0001 ∧
    castAs testCast ⟨.date, .dt (dA "2002-03-07Z")⟩ (bt .dateTime)
      = .ok ⟨.dateTime, .dt (dT "2002-03-07T00:00:00Z")⟩ ∧
    dateTimeToGMonthDayLit testCast (dT "2002-12-25T10:00:00") = .err .FORG0001 ∧
    dateTimeToDateLit testCast (dT "2002-03-07T10:00:00-00:30")
      = .ok ⟨.date, .dt (dA "2002-03-07+00:30")⟩ ∧
    castAs testCast ⟨.dateTime, .dt (dT "2002-03-07T10:00:00-00:30")⟩ (bt .date)
      = .ok ⟨.date, .dt (dA "2002-03-07-00:30")⟩ := by
  decide +kernel

/-- §19.1.5 – §19.1.9: booleans ("0, +0, -0, 0.0, 0.0E0 or NaN, then TV is false"), binary
("Values of type xs:base64Binary can be cast as xs:hexBinary and vice versa"), anyURI ("only from
the same type, xs:untypedAtomic or xs:string"), NOTATION to QName ("the same prefix, local name,
and namespace URI parts"), ENTITY ("no check is made that the values correspond to declared
unparsed entities"). -/
theorem other_primitive_cast_examples :
    castAs testCast (AV.ofDouble .nan) (bt .boolean) = .ok (AV.ofBool false) ∧
    castAs testCast (AV.ofDouble (.zero true)) (bt .boolean) = .ok (AV.ofBool false) ∧
    castAs testCast (AV.ofInt 0) (bt .boolean) = .ok (AV.ofBool false) ∧
    castAs testCast (AV.ofDec (1/2)) (bt .boolean) = .ok (AV.ofBool true) ∧
    castAs testCast (sv "1") (bt .boolean) = .ok (AV.ofBool true) ∧
    castAs testCast (sv "false") (bt .boolean) = .ok (AV.ofBool false) ∧
    castAs testCast ⟨.hexBinary, .bin [0, 255]⟩ (bt .base64Binary) = .ok ⟨.base64Binary, .bin [0, 255]⟩ ∧
    castAs testCast (sv "0fB8") (bt .hexBinary) = .ok ⟨.hexBinary, .bin [15, 184]⟩ ∧
    castAs testCast (sv "TWFu TQ==") (bt .base64Binary) = .ok ⟨.base64Binary, .bin [77, 97, 110, 77]⟩ ∧
    castAs testCast (sv "0fB") (bt .hexBinary) = .err .FORG0001 ∧
    castAs testCast (sv " http://example.org/ ") (bt .anyURI) = .ok ⟨.anyURI, .str "http://example.org/".toList⟩ ∧
    castAs testCast ⟨.NOTATION, .qname (some "p".toList) (some "urn:n".toList) "l".toList⟩ (bt .QName)
      = .ok ⟨.QName, .qname (some "p".toList) (some "urn:n".toList) "l".toList⟩ ∧
    castAs testCast (sv "local") (bt .QName) = .ok ⟨.QName, .qname none none "local".toList⟩ ∧
    castAs testCast (sv "undeclared") (bt .ENTITY) = .ok ⟨.ENTITY, .str "undeclared".toList⟩ := by
  decide +kernel

/-! ## §19.2 and §19.3 -/

/-- my:boolean: "derived by restriction from xs:boolean and specifies the pattern facet
value="0|1"". -/
def myBoolean : AtomicTarget := { base := .boolean, user := true, pattern := some (pat "0|1") }
/-- my:height: "a restriction of xs:integer with the facet <maxInclusive value="84"/>". -/
def myHeight : AtomicTarget :=
  { base := .integer, user := true, facets := fun v => match v with | .num q => q ≤ 84 | _ => false }
/-- my:distance: "a restriction of xs:decimal with a pattern that requires two digits after the
decimal point". -/
def myDistance : AtomicTarget := { base := .decimal, user := true, pattern := some (pat "-?\\d+\\.\\d\\d") }

/-- §19.2 examples: ""13" cast as xs:unsignedInt returns the xs:unsignedInt typed value 13";
""true" cast as my:boolean would fail with a dynamic error [err:FORG0001]"; ""100" cast as
my:height would fail with a dynamic error [err:FORG0001]"; and the facet checks of built-in
derived types. -/
theorem string_cast_examples :
    castAs testCast (sv "13") (bt .unsignedInt) = .ok ⟨.unsignedInt, .num 13⟩ ∧
    castAs testCast (sv "true") myBoolean = .err .FORG0001 ∧
    castAs testCast (sv "1") myBoolean = .ok (AV.ofBool true) ∧
    castAs testCast (sv "100") myHeight = .err .FORG0001 ∧
    castAs testCast (sv " 84 ") myHeight = .ok (AV.ofInt 84) ∧
    castAs testCast (sv "-1") (bt .unsignedInt) = .err .FORG0001 ∧
    castAs testCast (sv " a  b ") (bt .token) = .ok ⟨.token, .str "a b".toList⟩ ∧
    castAs testCast (sv "en-GB") (bt .language) = .ok ⟨.language, .str "en-GB".toList⟩ ∧
    castAs testCast (sv "a:b") (bt .NCName) = .err .FORG0001 := by
  decide +kernel

/-- §19.3.2 "it is possible to cast an xs:unsignedShort to an xs:unsignedInt, to an xs:integer, to
an xs:decimal, or to a union type whose member types are xs:integer and xs:double"; §19.3.3 "an
instance of xs:byte can be cast as xs:unsignedShort, provided the value is not negative"; "casting
of an xs:integer to my:distance will always fail". -/
theorem derived_cast_examples :
    let us : AV := ⟨.unsignedShort, .num 7⟩
    castAs testCast us (bt .unsignedInt) = .ok ⟨.unsignedInt, .num 7⟩ ∧
    castAs testCast us (bt .integer) = .ok ⟨.integer, .num 7⟩ ∧
    castAs testCast us (bt .decimal) = .ok ⟨.decimal, .num 7⟩ ∧
    castUnion testCast us { members := [bt .integer, bt .double] } = .ok ⟨.integer, .num 7⟩ ∧
    castAs testCast ⟨.byte, .num 5⟩ (bt .unsignedShort) = .ok ⟨.unsignedShort, .num 5⟩ ∧
    castAs testCast ⟨.byte, .num (-5)⟩ (bt .unsignedShort) = .err .FORG0001 ∧
    castAs testCast (AV.ofInt 5) myDistance = .err .FORG0001 ∧
    castAs testCast (AV.ofInt 500) myDistance = .err .FORG0001 ∧
    castAs testCast (sv "5.00") myDistance = .ok (AV.ofDec 5) ∧
    castAs testCast (AV.ofDec (125/100)) myDistance = .ok (AV.ofDec (125/100)) ∧
    castAs testCast (AV.ofDouble (.finite 40000)) (bt .short) = .err .FORG0001 := by
  decide +kernel

/-- The union types of §19.3.5: "a type U whose member types are xs:integer and xs:date"; "a type V
whose member types are xs:short and xs:negativeInteger"; "a type W that is derived from the above
type V by restriction, with a pattern facet of -?\d\d". -/
def unionU : UnionTarget := { members := [bt .integer, bt .date] }
/-- V. -/
def unionV : UnionTarget := { members := [bt .short, bt .negativeInteger] }
/-- W. -/
def unionW : UnionTarget := { unionV with restricted := true, pattern := some (pat "-?\\d\\d") }

/-- §19.3.5 examples ("cast as V" in the W examples read as W). -/
theorem union_cast_examples :
    castUnion testCast (sv "123") unionU = .ok (AV.ofInt 123) ∧
    castUnion testCast ⟨.date, .dt (dA "2026-12-11")⟩ unionU = .ok ⟨.date, .dt (dA "2026-12-11")⟩ ∧
    castUnion testCast (AV.ofDec (231/10)) unionU = .ok (AV.ofInt 23) ∧
    castUnion testCast (sv "-123") unionV = .ok ⟨.short, .num (-123)⟩ ∧
    castUnion testCast (sv "-100000") unionV = .ok ⟨.negativeInteger, .num (-100000)⟩ ∧
    castUnion testCast (AV.ofDec (937/10)) unionV = .ok ⟨.short, .num 93⟩ ∧
    castUnion testCast (sv "93.7") unionV = .err .FORG0001 ∧
    castUnion testCast (sv "12") unionW = .ok ⟨.short, .num 12⟩ ∧
    castUnion testCast (sv "123") unionW = .err .FORG0001 := by
  decide +kernel

/-- §19.3.6 examples: "cast "A B C D" as xs:NMTOKENS produces a sequence of four xs:NMTOKEN
values"; my:coordinates ("a list of xs:integer with the facet <xs:length value="2"/>"): ("2 -1")
gives (2, −1), ("1 2 3") and ("1.0 3.0") fail; a non-string source is a type error. -/
theorem list_cast_examples :
    let nm (s : String) : AV := ⟨.NMTOKEN, .str s.toList⟩
    let coords : ListTarget := { item := bt .integer, lengthOK := (· == 2) }
    castList testCast (sv "A B C D") { item := bt .NMTOKEN } = .ok [nm "A", nm "B", nm "C", nm "D"] ∧
    castList testCast (sv "2 -1") coords = .ok [AV.ofInt 2, AV.ofInt (-1)] ∧
    castList testCast (sv "1 2 3") coords = .err .FORG0001 ∧
    castList testCast (sv "1.0 3.0") coords = .err .FORG0001 ∧
    castList testCast (AV.ofInt 1) coords = .err .XPTY0004 := by
  decide +kernel

/-- §19.3.6 with a union item type: a list of integers or dates ("7 2026-12-11" gives an integer and a
date; "x" is in neither lexical space). -/
theorem list_union_cast_examples :
    let L : ListTargetU := { item := .union { members := [bt .integer, bt .date] } }
    castListU testCast (sv "7 2026-12-11") L = .ok [AV.ofInt 7, ⟨.date, .dt (dA "2026-12-11")⟩] ∧
    castListU testCast (sv "7 x") L = .err .FORG0001 ∧
    castListU testCast (AV.ofInt 1) L = .err .XPTY0004 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
