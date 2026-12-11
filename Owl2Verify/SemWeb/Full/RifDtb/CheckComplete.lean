import Owl2Verify.SemWeb.Full.RifDtb.Complete
import Owl2Verify.SemWeb.Full.RifDtb.CheckDateTime
import Owl2Verify.SemWeb.Full.RifDtb.CheckGuards
import Owl2Verify.SemWeb.Full.RifDtb.CheckLists

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckComplete
  Checks added in the completion pass (December 2026): the grammars of RFC 3987, RFC 5646 and
  the constant syntax of Section 2.2.2, RFC 3986 resolution (all 42 examples of its Section 5.4),
  RFC 4647 extended filtering, XSD 1.1 Section 5.4 minimal conformance, duration arithmetic,
  and the examples of the F&O sections the built-ins are adapted from.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

def unspecC (d : Dt) (arg : Obj) : Bool := (callCast R d [arg]).isNone

/-! ## RFC 3987: lexical space of rif:iri; SPARQL A.5 examples -/

example : isAbsIri "http://www.example.org/xyz" = true := by decide +kernel
example : isAbsIri "http://www.w3.org/2007/rif#iri" = true := by decide +kernel
example : isAbsIri "urn:isbn:0451450523" = true := by decide +kernel
example : isAbsIri "http://[2001:db8::7]/c" = true := by decide +kernel
example : isAbsIri "http://[::1]:80/x" = true := by decide +kernel
example : isAbsIri "http://[v7.a:b]/x" = true := by decide +kernel
example : isAbsIri "http://192.168.0.1:8080/a?b#c" = true := by decide +kernel
example : isAbsIri "http://résumé.example.org/" = true := by decide +kernel
example : isAbsIri "foo" = false := by decide +kernel
example : isAbsIri "http://a b" = false := by decide +kernel
example : isAbsIri "http://a/%zz" = false := by decide +kernel
example : isAbsIri ":x" = false := by decide +kernel
example : isAbsIri "http://a/b#c#d" = false := by decide +kernel
/-- SPARQL A.5: `abc#def` is an IRI reference, `abc##def` is not -/
example : isIriReference "abc#def" = true := by decide +kernel
example : isIriReference "abc##def" = false := by decide +kernel
example : isIriReference "./xyz" = true := by decide +kernel

/-! ## RFC 5646 `langtag` (RDF-PLAINLITERAL: "en-fubar" is well-formed, "12" is not) -/

example : bcp47WF "en" = true := by decide +kernel
example : bcp47WF "en-US" = true := by decide +kernel
example : bcp47WF "de-Latn-DE" = true := by decide +kernel
example : bcp47WF "zh-cmn-Hans-CN" = true := by decide +kernel
example : bcp47WF "sl-rozaj-biske" = true := by decide +kernel
example : bcp47WF "de-DE-1901-x-private" = true := by decide +kernel
example : bcp47WF "en-a-bbb-x-a-ccc" = true := by decide +kernel
example : bcp47WF "en-fubar" = true := by decide +kernel
example : bcp47WF "12" = false := by decide +kernel
example : bcp47WF "i-klingon" = false := by decide +kernel
example : bcp47WF "x-private" = false := by decide +kernel
example : bcp47WF "abcdefghi" = false := by decide +kernel
example : bcp47WF "en-" = false := by decide +kernel
example : bcp47WF "" = false := by decide +kernel
example : okF "PlainLiteral-from-string-lang" [os "abc", os "en-fubar"] (lx .plainLiteral "abc@en-fubar") = true := by decide +kernel
example : unspecF "PlainLiteral-from-string-lang" [os "abc", os "12"] = true := by decide +kernel

/-! ## RFC 4647 Section 3.3.2: extended filtering, the examples of the RFC -/

example : ["de-DE", "de-de", "de-Latn-DE", "de-Latf-DE", "de-DE-x-goethe", "de-Latn-DE-1996", "de-Deva-DE"].all
    (extendedFilter "de-*-DE") = true := by decide +kernel
example : ["de", "de-x-DE", "de-Deva"].any (extendedFilter "de-*-DE") = false := by decide +kernel
example : okP "matches-language-range" [lx .plainLiteral "abc@de-Latn-DE", os "de-DE"] true = true := by decide +kernel
example : okP "matches-language-range" [lx .plainLiteral "abc@de-x-DE", os "de-DE"] false = true := by decide +kernel
example : okP "matches-language-range" [os "abc", os "de"] false = true := by decide +kernel

/-! ## RFC 3986 Section 5.4: all normal and abnormal examples, base `http://a/b/c/d;p?q` -/

example : resolveRfc3986 "http://a/b/c/d;p?q" "g:h" = "g:h" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g" = "http://a/b/c/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "./g" = "http://a/b/c/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g/" = "http://a/b/c/g/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "/g" = "http://a/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "//g" = "http://g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "?y" = "http://a/b/c/d;p?y" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g?y" = "http://a/b/c/g?y" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "#s" = "http://a/b/c/d;p?q#s" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g#s" = "http://a/b/c/g#s" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g?y#s" = "http://a/b/c/g?y#s" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" ";x" = "http://a/b/c/;x" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g;x" = "http://a/b/c/g;x" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g;x?y#s" = "http://a/b/c/g;x?y#s" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "" = "http://a/b/c/d;p?q" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "." = "http://a/b/c/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "./" = "http://a/b/c/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" ".." = "http://a/b/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../" = "http://a/b/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../g" = "http://a/b/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../.." = "http://a/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../../" = "http://a/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../../g" = "http://a/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../../../g" = "http://a/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "../../../../g" = "http://a/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "/./g" = "http://a/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "/../g" = "http://a/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g." = "http://a/b/c/g." := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" ".g" = "http://a/b/c/.g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g.." = "http://a/b/c/g.." := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "..g" = "http://a/b/c/..g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "./../g" = "http://a/b/g" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "./g/." = "http://a/b/c/g/" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g/./h" = "http://a/b/c/g/h" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g/../h" = "http://a/b/c/h" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g;x=1/./y" = "http://a/b/c/g;x=1/y" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g;x=1/../y" = "http://a/b/c/y" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g?y/./x" = "http://a/b/c/g?y/./x" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g?y/../x" = "http://a/b/c/g?y/../x" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g#s/./x" = "http://a/b/c/g#s/./x" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "g#s/../x" = "http://a/b/c/g#s/../x" := by decide +kernel
example : resolveRfc3986 "http://a/b/c/d;p?q" "http:g" = "http:g" := by decide +kernel

/-- RIF-DTB 2.2.3 example: `<./xyz>` under `Base(<http://www.example.org>)` -/
example : resolveRfc3986 "http://www.example.org" "./xyz" = "http://www.example.org/xyz" := by decide +kernel

/-! ## 2.2.2 the EBNF of constants -/

def dirsX : Directives := ⟨some "http://www.example.org", [("ex", "http://www.example.org/"), ("rif", Dt.rifNs)]⟩
def expT (s : String) : Option Const := dirsX.expandText R s

example : expT "\"http://www.example.org\"^^rif:iri" = some ⟨"http://www.example.org", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expT "\"http://www.example.org\"^^<http://www.w3.org/2007/rif#iri>" = some ⟨"http://www.example.org", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expT "<http://www.example.org/xyz>" = some ⟨"http://www.example.org/xyz", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expT "ex:xyz" = some ⟨"http://www.example.org/xyz", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expT "<./xyz>" = some ⟨"http://www.example.org/xyz", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expT "\"My String!\"" = some ⟨"My String!", Dt.xsNs ++ "string"⟩ := by decide +kernel
example : expT "1" = some ⟨"1", Dt.xsNs ++ "integer"⟩ := by decide +kernel
example : expT "1.2" = some ⟨"1.2", Dt.xsNs ++ "decimal"⟩ := by decide +kernel
example : expT "-1.2e3" = some ⟨"-1.2e3", Dt.xsNs ++ "double"⟩ := by decide +kernel
example : expT "_myLocalConstant" = some ⟨"myLocalConstant", Dt.rifNs ++ "local"⟩ := by decide +kernel
example : expT "\"abc\"@en-US" = some ⟨"abc@en-US", Dt.rdfNs ++ "text"⟩ := by decide +kernel
/-- escapes of UNICODESTRING -/
example : expT "\"a\\tb\\u0041\\\"\"" = some ⟨"a\tbA\"", Dt.xsNs ++ "string"⟩ := by decide +kernel
/-- a `rif:local` constant of this form cannot be abbreviated, the long form is needed -/
example : expT "_http://x" = none := by decide +kernel
example : expT "\"abc\"@12" = none := by decide +kernel
example : expT "ex:" = some ⟨"http://www.example.org/", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expT "unknown:x" = none := by decide +kernel
example : expT "\"abc" = none := by decide +kernel

/-! ## XSD 1.1 Section 5.4 minimal conformance (transcribed) -/

example : decOk (Q.mk' 1 10) = true := by decide +kernel
example : decOk (Q.ofInt 9999999999999999) = true := by decide +kernel
example : decOk (Q.ofInt 10000000000000000) = false := by decide +kernel
example : decOk (Q.mk' 1 (10 ^ 16)) = true := by decide +kernel
example : decOk (Q.mk' 1 (10 ^ 17)) = false := by decide +kernel
example : decOk (Q.mk' 1 3) = false := by decide +kernel
example : okF "numeric-add" [lx .decimal "9999999999999998", oi 1] (lx .decimal "9999999999999999") = true := by decide +kernel
example : unspecF "numeric-add" [lx .decimal "9999999999999999", oi 1] = true := by decide +kernel
example : unspecF "numeric-divide" [oi 1, oi 3] = true := by decide +kernel
example : yearConf 0 = true := by decide
example : yearConf 9999 = true := by decide
example : yearConf 10000 = false := by decide
example : yearConf (-1) = false := by decide
example : unspecC .date (os "10000-01-01") = true := by decide +kernel
example : unspecC .dateTime (os "2000-01-01T00:00:00.0001") = true := by decide +kernel
example : unspecC .dateTime (os "-0001-01-01T00:00:00") = true := by decide +kernel
example : unspecC .dateTimeStamp (os "2000-01-01T00:00:00") = true := by decide +kernel
example : okC .dateTime (os "2000-01-01T00:00:00.001") (lx .dateTime "2000-01-01T00:00:00.001") = true := by decide +kernel
example : okC .date (lx .dateTime "2000-03-04T05:06:07") (lx .date "2000-03-04") = true := by decide +kernel
example : okC .decimal (os "1.5") (lx .decimal "1.5") = true := by decide +kernel
example : unspecC .decimal (os "12345678901234567") = true := by decide +kernel
example : unspecC .integer (os "12345678901234567") = true := by decide +kernel
/-- durations: months within +-119999, seconds within +-31622400 -/
example : durConf ⟨119999, 0⟩ = true := by decide +kernel
example : durConf ⟨120000, 0⟩ = false := by decide +kernel
example : durConf ⟨0, Q.ofInt 31622400⟩ = true := by decide +kernel
example : durConf ⟨0, Q.ofInt 31622401⟩ = false := by decide +kernel
example : durConf ⟨0, Q.mk' 1 10000⟩ = false := by decide +kernel
example : unspecF "add-yearMonthDurations" [ymd "P9999Y11M", ymd "P1M"] = true := by decide +kernel
example : okF "add-yearMonthDurations" [ymd "P2Y11M", ymd "P3Y3M"] (ymd "P6Y2M") = true := by decide +kernel
example : unspecF "add-dayTimeDurations" [dtd "P300D", dtd "P300D"] = true := by decide +kernel
example : unspecF "add-yearMonthDuration-to-dateTime" [dtx "9999-12-31T00:00:00", ymd "P1M"] = true := by decide +kernel
/-- `func:subtract-dateTimes` has no conformance clause in its domain (4.8.1.22):
    the difference of two dateTimeStamps more than a leap year apart is defined -/
example : okF "subtract-dateTimes" [lx .dateTimeStamp "2005-01-01T00:00:00Z", lx .dateTimeStamp "2000-01-01T00:00:00Z"]
    (lx .dayTimeDuration "P1827D") = true := by decide +kernel

/-! ## F&O 10.6, 10.8 examples -/

example : okF "multiply-yearMonthDuration" [ymd "P2Y11M", lx .decimal "2.3"] (ymd "P6Y9M") = true := by decide +kernel
example : okF "divide-yearMonthDuration" [ymd "P2Y11M", lx .decimal "1.5"] (ymd "P1Y11M") = true := by decide +kernel
example : okF "divide-yearMonthDuration" [ymd "P2Y11M", lx .double "INF"] (ymd "P0M") = true := by decide +kernel
example : unspecF "divide-yearMonthDuration" [ymd "P2Y11M", lx .double "0"] = true := by decide +kernel
example : unspecF "multiply-yearMonthDuration" [ymd "P2Y11M", lx .double "NaN"] = true := by decide +kernel
example : okF "multiply-yearMonthDuration" [ymd "P2Y11M", lx .double "0"] (ymd "P0M") = true := by decide +kernel
example : okF "divide-yearMonthDuration-by-yearMonthDuration" [ymd "P3Y4M", ymd "-P1Y4M"] (lx .decimal "-2.5") = true := by decide +kernel
example : okF "multiply-dayTimeDuration" [dtd "PT2H10M", lx .decimal "2.1"] (dtd "PT4H33M") = true := by decide +kernel
example : okF "divide-dayTimeDuration" [dtd "P1DT2H30M10.5S", lx .decimal "1.5"] (dtd "PT17H40M7S") = true := by decide +kernel
example : okF "divide-dayTimeDuration" [dtd "PT1H", lx .double "INF"] (dtd "PT0S") = true := by decide +kernel
example : okF "add-dayTimeDurations" [dtd "P2DT12H5M", dtd "P5DT12H"] (dtd "P8DT5M") = true := by decide +kernel
example : okF "subtract-dayTimeDurations" [dtd "P2DT12H", dtd "P1DT10H30M"] (dtd "P1DT1H30M") = true := by decide +kernel

def R5 : Params := { R with implicitTz := -300 }
example : callFunc R5 "subtract-dateTimes" [lx .dateTimeStamp "2000-10-30T06:12:00-05:00", lx .dateTimeStamp "1999-11-28T09:00:00Z"]
    == some (lx .dayTimeDuration "P337DT2H12M") := by decide +kernel
example : callFunc R "subtract-dates" [lx .date "2000-10-30Z", lx .date "1999-11-28Z"] == some (lx .dayTimeDuration "P337D") := by decide +kernel
example : callFunc R "subtract-dates" [lx .date "2000-10-15-05:00", lx .date "2000-10-10+02:00"]
    == some (lx .dayTimeDuration "P5DT7H") := by decide +kernel
example : callFunc R "subtract-times" [lx .time "11:12:00Z", lx .time "09:00:00Z"] == some (lx .dayTimeDuration "PT2H12M") := by decide +kernel
example : callFunc R "subtract-times" [lx .time "11:00:00-05:00", lx .time "21:30:00+05:30"] == some (lx .dayTimeDuration "PT0S") := by decide +kernel
/-- subtract-dates on dates without timezone is outside the domain (4.8.1.23) -/
example : unspecF "subtract-dates" [lx .date "2000-10-30", lx .date "1999-11-28Z"] = true := by decide +kernel

/-! ## 4.11.2 item comparison is RIF equality, not datatype equality -/

example : itemEq (lx .double "1") (oi 1) = false := by decide +kernel
example : okP "numeric-equal" [lx .double "1", oi 1] true = true := by decide +kernel
example : okF "index-of" [Obj.lst [lx .double "1"], oi 1] (Obj.lst []) = true := by decide +kernel
example : okF "index-of" [Obj.lst [oi 1, oi 2, oi 1], oi 1] (Obj.lst [oi 0, oi 2]) = true := by decide +kernel

/-! ## Sample of the RIF WG test suite (transcribed by hand from the presentation syntax of
    `Builtins_List`, `Builtins_PlainLiteral`, `Builtins_String`,
    http://www.w3.org/2005/rules/test/repository/tc/), each conjunct of the rule body as a check -/

/-- Builtins_List: every conjunct. -/
example : okP "is-list" [ol [oi 0, oi 1, oi 2, li [3, 4]]] true = true := by decide +kernel
example : okP "list-contains" [ol [oi 0, oi 1, oi 2, oi 3, li [7, 8]], li [7, 8]] true = true := by decide +kernel
example : okF "make-list" [oi 0, oi 1, oi 2] (li [0, 1, 2]) = true := by decide +kernel
example : okF "count" [li [0, 1, 2, 3, 4]] (oi 5) = true := by decide +kernel
example : okF "get" [li [0, 1, 2, 3, 4], oi (-1)] (oi 4) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi 5] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "append" [li [0, 1, 2], oi 3, oi 4] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "concatenate" [li [0, 1, 2], li [3, 4, 5]] (li [0, 1, 2, 3, 4, 5]) = true := by decide +kernel
example : okF "insert-before" [li [0, 1, 2, 3, 4], oi (-1), oi 99] (li [0, 1, 2, 3, 99, 4]) = true := by decide +kernel
example : okF "remove" [li [0, 1, 2, 3, 4], oi (-5)] (li [1, 2, 3, 4]) = true := by decide +kernel
example : okF "reverse" [li [0, 1, 2, 3, 4]] (li [4, 3, 2, 1, 0]) = true := by decide +kernel
example : okF "index-of" [li [0, 1, 2, 3, 4, 5, 2, 2], oi 2] (li [2, 6, 7]) = true := by decide +kernel
example : okF "union" [li [0, 1, 2, 3], li [4]] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "distinct-values" [li [3, 3, 3]] (li [3]) = true := by decide +kernel
example : okF "intersect" [li [0, 1, 2, 3, 4], li [3, 1]] (li [1, 3]) = true := by decide +kernel
example : okF "except" [li [0, 1, 2, 3, 4], li [1, 3]] (li [0, 2, 4]) = true := by decide +kernel

/-- Builtins_PlainLiteral. -/
example : okP "is-literal-PlainLiteral" [lx .plainLiteral "Hello world@en"] true = true := by decide +kernel
example : okP "is-literal-PlainLiteral" [lx .plainLiteral "Hello world@"] true = true := by decide +kernel
example : okP "is-literal-not-PlainLiteral" [oi 1] true = true := by decide +kernel
example : ((callCast R .plainLiteral [oi 1]).bind (fun o => callPred R "is-literal-PlainLiteral" [o]))
    = some true := by decide +kernel
example : okF "PlainLiteral-from-string-lang" [os "Hello World!", os "en"] (lx .plainLiteral "Hello World!@en") = true := by decide +kernel
example : okF "string-from-PlainLiteral" [lx .plainLiteral "Hello World!@en"] (os "Hello World!") = true := by decide +kernel
example : okF "string-from-PlainLiteral" [os "Hello World!@en"] (os "Hello World!@en") = true := by decide +kernel
example : okF "lang-from-PlainLiteral" [lx .plainLiteral "Hello World!@en"] (os "en") = true := by decide +kernel
example : okF "lang-from-PlainLiteral" [os "Hello World!@en"] (os "") = true := by decide +kernel
example : okF "PlainLiteral-compare" [lx .plainLiteral "hallo@de", lx .plainLiteral "welt@de"] (oi (-1)) = true := by decide +kernel
example : okF "PlainLiteral-compare" [lx .plainLiteral "welt@de", lx .plainLiteral "hallo@de"] (oi 1) = true := by decide +kernel
example : okF "PlainLiteral-compare" [lx .plainLiteral "hallo@de", lx .plainLiteral "hallo@de"] (oi 0) = true := by decide +kernel
/-- The test's last conjunct uses the range `de-*`, which is not a well-formed language tag, so
    by the domain of 4.10.2.1 the truth value is unspecified (Observations 12, 33); extended
    filtering itself would accept it. -/
example : unspecP "matches-language-range"
    [lx .plainLiteral "Schlagobers ist dasselbe wie Schlagsahne.@de-at", os "de-*"] = true := by decide +kernel
example : extendedFilter "de-*" "de-at" = true := by decide +kernel

/-- Builtins_String (the conjuncts that do not need the regular-expression or case parameters). -/
example : okP "is-literal-string" [lx .plainLiteral "Hello world@"] true = true := by decide +kernel
example : okP "is-literal-token" [os "Hello world"] true = true := by decide +kernel
example : okP "is-literal-language" [lx .language "en"] true = true := by decide +kernel
example : okP "is-literal-NCName" [lx .NCName "Hello"] true = true := by decide +kernel
example : okP "is-literal-not-NMTOKEN" [oi 1] true = true := by decide +kernel
example : ((callCast R .string [oi 1]).bind (fun o => callPred R "is-literal-string" [o])) = some true := by decide +kernel
example : ((callCast R .NCName [lx .hexBinary "de"]).bind (fun o => callPred R "is-literal-NCName" [o])) = some true := by decide +kernel
/-- F&O 17.5 casting across the hierarchy (corrected in the completion pass): to xs:string, then down. -/
example : okC .NCName (lx .hexBinary "de") (os "DE") = true := by decide +kernel
example : okC .token (oi 5) (os "5") = true := by decide +kernel
example : unspecC .NCName (oi 5) = true := by decide +kernel
example : okP "iri-string" [R.iriDenot "http://www.example.org", os "http://www.example.org"] true = true := by decide +kernel
example : okF "compare" [os "bar", os "foo"] (oi (-1)) = true := by decide +kernel
example : okF "concat" [os "foo", os "bar"] (os "foobar") = true := by decide +kernel
example : okF "string-join" [os "foo", os "bar", os ","] (os "foo,bar") = true := by decide +kernel
example : okF "substring" [os "foobar", oi 0, oi 3] (os "fo") = true := by decide +kernel
/-- The test expects `func:substring("foobar" 3) = "bar"`; by 4.7.1.4 ("the first character of a
    string is located at position 1") and F&O the value is `"obar"` (Observation 37). -/
example : okF "substring" [os "foobar", oi 3] (os "obar") = true := by decide +kernel
example : okF "string-length" [os "foo"] (oi 3) = true := by decide +kernel
example : okF "encode-for-uri" [os "RIF Basic Logic Dialect"] (os "RIF%20Basic%20Logic%20Dialect") = true := by decide +kernel
example : okF "iri-to-uri" [os "http://www.example.com/~bébé"] (os "http://www.example.com/~b%C3%A9b%C3%A9") = true := by decide +kernel
example : okF "substring-before" [os "foobar", os "bar"] (os "foo") = true := by decide +kernel
example : okF "substring-after" [os "foobar", os "foo"] (os "bar") = true := by decide +kernel
example : okP "contains" [os "foobar", os "foo"] true = true := by decide +kernel
example : okP "starts-with" [os "foobar", os "foo"] true = true := by decide +kernel
example : okP "ends-with" [os "foobar", os "bar"] true = true := by decide +kernel

/-! ## XSD 1.1 3.3.4/3.3.5: edges of the xs:double and xs:float value spaces (`xsdDouble`,
    `xsdFloat`) -/

-- largest finite double (2^53 - 1) * 2^971
example : xsdDouble.isFinite (Q.ofNat' ((2 ^ 53 - 1) * 2 ^ 971)) = true := by decide +kernel
example : xsdDouble.round (Q.ofNat' (2 ^ 1024)) = .inf false := by decide +kernel
-- smallest subnormal 2^-1074; half of it rounds to zero (tie to even)
example : xsdDouble.isFinite (Q.mk' 1 (2 ^ 1074)) = true := by decide +kernel
example : xsdDouble.round (Q.mk' 1 (2 ^ 1075)) = .zero false := by decide +kernel
example : xsdDouble.round (Q.mk' 3 (2 ^ 1076)) = .fin (Q.mk' 1 (2 ^ 1074)) := by decide +kernel
example : xsdDouble.isFinite (Q.ofNat' (2 ^ 53 + 1)) = false := by decide +kernel
example : xsdFloat.isFinite (Q.ofNat' ((2 ^ 24 - 1) * 2 ^ 104)) = true := by decide +kernel
example : xsdFloat.round (Q.ofNat' (2 ^ 128)) = .inf false := by decide +kernel
example : xsdFloat.isFinite (Q.mk' 1 (2 ^ 149)) = true := by decide +kernel
example : xsdFloat.round (Q.mk' 1 (2 ^ 150)) = .zero false := by decide +kernel

end Validation
end Owl2Verify.SemWeb.Full.RifDtb
