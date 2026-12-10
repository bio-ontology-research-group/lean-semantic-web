import Owl2Verify.SemWeb.Full.RifDtb.Validation

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckGuards
  Executable checks of guards, negative guards, casting and pred:iri-string (Sec. 4.1 - 4.4): the examples of the document and of the XPath functions the
  built-ins are adapted from, and structural theorems.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

/-! ## 4.1 - 4.3 Guards and negative guards -/

example : okP "is-literal-integer" [oi 1] true = true := by decide +kernel
example : okP "is-literal-integer" [os "1"] false = true := by decide +kernel
example : okP "is-literal-integer" [lx .decimal "1.5"] false = true := by decide +kernel
/-- integers are decimals -/
example : okP "is-literal-decimal" [oi 1] true = true := by decide +kernel
example : okP "is-literal-byte" [oi 128] false = true := by decide +kernel
example : okP "is-literal-double" [oi 1] false = true := by decide +kernel
example : okP "is-literal-string" [os "x"] true = true := by decide +kernel
/-- the value space of xs:string is included in that of rdf:PlainLiteral -/
example : okP "is-literal-PlainLiteral" [os "x"] true = true := by decide +kernel
example : okP "is-literal-PlainLiteral" [lx .plainLiteral "x@en"] true = true := by decide +kernel
example : okP "is-literal-string" [lx .plainLiteral "x@en"] false = true := by decide +kernel
example : okP "is-literal-boolean" [lx .boolean "1"] true = true := by decide +kernel
example : okP "is-literal-XMLLiteral" [lx .xmlLiteral "<a/>"] true = true := by decide +kernel
/-- lists are never datatype values: "Ilist(Dind) is disjoint from the value spaces of all
    data types" -/
example : okP "is-literal-integer" [ol [oi 1]] false = true := by decide +kernel
example : okP "is-literal-not-string" [oi 5] true = true := by decide +kernel
example : okP "is-literal-not-string" [os "x"] false = true := by decide +kernel
example : okP "is-literal-not-integer" [os "x"] true = true := by decide +kernel
example : okP "is-literal-not-integer" [oi 1] false = true := by decide +kernel
/-- negative guards are false on non-literals: "Is this a literal, and ... something other
    than a String?" -/
example : okP "is-literal-not-string" [ol []] false = true := by decide +kernel
example : okP "is-literal-not-PlainLiteral" [oi 1] true = true := by decide +kernel
example : okP "is-literal-not-XMLLiteral" [oi 1] true = true := by decide +kernel
/-- `literal-not-identical`: different points of the value space, also of disjoint types -/
example : okP "literal-not-identical" [oi 1, os "1"] true = true := by decide +kernel
example : okP "literal-not-identical" [oi 1, oi 1] false = true := by decide +kernel
example : okP "literal-not-identical" [lx .decimal "1.0", lx .integer "1"] false = true := by decide +kernel
example : okP "literal-not-identical" [oi 1, ol []] false = true := by decide +kernel

/-- A negative guard is the complement of the guard on values of `DTS` (Sec. 4.3). -/
theorem negGuard_eq_not_guard (P : Params) (d : Dt) (v : Val) (h : v.inDTS P = true) :
    (negGuardPred d).eval P [.val v] = some (!(d.inVS P v)) := by
  simp [negGuardPred, h]

/-- Guards are total on single arguments (Sec. 4.2: no domain restriction). -/
theorem guard_total (P : Params) (d : Dt) (o : Obj) : ((guardPred d).eval P [o]).isSome = true := by
  cases o <;> simp [guardPred]
theorem negGuard_total (P : Params) (d : Dt) (o : Obj) : ((negGuardPred d).eval P [o]).isSome = true := by
  cases o <;> simp [negGuardPred]

/-- Lists satisfy no guard and no negative guard. -/
theorem list_no_guard (P : Params) (d : Dt) (l : List Obj) :
    (guardPred d).eval P [.lst l] = some false ∧ (negGuardPred d).eval P [.lst l] = some false := by
  simp [guardPred, negGuardPred]

/-! ## 4.4 Casting -/

def okC (d : Dt) (arg : Obj) (r : Obj) : Bool := callCast R d [arg] == some r
example : okC .integer (os "42") (oi 42) = true := by decide +kernel
example : okC .integer (lx .decimal "1.9") (oi 1) = true := by decide +kernel
example : okC .integer (lx .decimal "-1.9") (oi (-1)) = true := by decide +kernel
example : (callCast R .integer [os "abc"]).isNone = true := by decide +kernel
example : okC .boolean (os "1") (.val (.bool true)) = true := by decide +kernel
example : okC .boolean (oi 0) (.val (.bool false)) = true := by decide +kernel
example : okC .string (oi 5) (os "5") = true := by decide +kernel
example : okC .string (lx .decimal "1.50") (os "1.5") = true := by decide +kernel
example : okC .string (.val (.bool true)) (os "true") = true := by decide +kernel
example : okC .decimal (os "1.50") (lx .decimal "1.5") = true := by decide +kernel
example : okC .decimal (.val (.bool true)) (oi 1) = true := by decide +kernel
example : okC .double (oi 1) (lx .double "1") = true := by decide +kernel
example : okC .dateTime (lx .date "2000-01-02Z") (lx .dateTime "2000-01-02T00:00:00Z") = true := by decide +kernel
example : okC .date (lx .dateTime "2000-01-02T13:00:00") (lx .date "2000-01-02") = true := by decide +kernel
example : okC .time (lx .dateTime "2000-01-02T13:00:00") (lx .time "13:00:00") = true := by decide +kernel
example : (callCast R .dateTimeStamp [lx .dateTime "2000-01-02T13:00:00"]).isNone = true := by decide +kernel
example : okC .dayTimeDuration (lx .yearMonthDuration "P1Y") (lx .dayTimeDuration "PT0S") = true := by decide +kernel
example : okC .hexBinary (lx .base64Binary "TWFu") (lx .hexBinary "4D616E") = true := by decide +kernel
example : okC .token (os "  a   b ") (os "a b") = true := by decide +kernel
example : okC .normalizedString (os "a\tb") (os "a b") = true := by decide +kernel
example : (callCast R .byte [oi 200]).isNone = true := by decide +kernel
example : okC .unsignedByte (oi 200) (oi 200) = true := by decide +kernel
example : okC .anyURI (os "http://a/b") (.val (.anyURI "http://a/b")) = true := by decide +kernel
example : okC .xmlLiteral (os "<a/>") (lx .xmlLiteral "<a/>") = true := by decide +kernel
example : (callCast R .xmlLiteral [oi 3]).isNone = true := by decide +kernel
example : okC .plainLiteral (oi 5) (os "5") = true := by decide +kernel
/-- xs:string of an rdf:XMLLiteral is its lexical (canonical) string (Sec. 4.4.1) -/
example : okC .string (lx .xmlLiteral "<a/>") (os "<a/>") = true := by decide +kernel
/-- a pair <s, l> is not in the domain of the casts to xs:string -/
example : (callCast R .string [lx .plainLiteral "x@en"]).isNone = true := by decide +kernel
/-- Sec. 4.4.4 `pred:iri-string` -/
example : okP "iri-string" [R.iriDenot "http://a.org/x", os "http://a.org/x"] true = true := by decide +kernel
example : okP "iri-string" [R.iriDenot "http://a.org/x", os "http://a.org/y"] false = true := by decide +kernel
example : okP "iri-string" [R.iriDenot "http://a.org/x", os "not an iri"] false = true := by decide +kernel
example : unspecP "iri-string" [R.iriDenot "http://a.org/x", oi 3] = true := by decide +kernel


end Validation
end Owl2Verify.SemWeb.Full.RifDtb
