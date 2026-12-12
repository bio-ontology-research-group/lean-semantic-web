import Owl2Verify.SemWeb.Full.WebRfcs.Linking
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.Prefer

  RFC 7240 "Prefer Header for HTTP" (IETF Standards Track, June 2014; updated by RFC 8144, which
  is not translated), with its verified errata 4439 (the `preference` grammar uses
  `preference-parameter = parameter / token`, RFC 7231 `parameter`) and 4316 (`delay-seconds`
  of RFC 7231 7.1.3 instead of `delta-seconds`).

  * 2: the `Prefer` grammar, both as printed (with `word = token / quoted-string`, since RFC 7230
    defines no `word`) and as corrected by erratum 4439; the semantic rules (empty value = no
    value, case-insensitive names, case-sensitive values, first occurrence counts, several
    fields = one comma-joined field, unknown preferences ignored, `Vary`, proxies forward).
  * 3: `Preference-Applied`.
  * 4: the four preferences `respond-async`, `return`, `wait`, `handling`, and the "mutually
    exclusive" rule.
  * 5.2: the initial registry.
  The RFC 7230 rules are reused from `Linking` (token, quoted-string, OWS).
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Prefer

open Owl2Verify.SemWeb.Full.WebRfcs
open Owl2Verify.SemWeb.Full.WebRfcs.Linking

/-! ## 2 Syntax -/

/-- A parsed preference: name, value, parameters (values unquoted). -/
structure Preference where
  name : List Char
  value : Option (List Char)
  params : List (List Char × Option (List Char))
  deriving DecidableEq, Repr

/-- `word = token / quoted-string` (RFC 2616 2.2; RFC 7230 has no `word`, erratum 4439):
returns the unquoted value. -/
def parseWord : List Char → Option (List Char × List Char)
  | '"' :: r => parseQuotedBody r
  | l => let (t, r) := spanToken l; if t.isEmpty then none else some (t, r)

/-- As printed: `token [ BWS "=" BWS word ]` (used by `preference`, `parameter`,
`applied-pref`). -/
def parseTokenWord (l : List Char) : Option ((List Char × Option (List Char)) × List Char) :=
  let (t, r) := spanToken l
  if t.isEmpty then none else
  match skipOWS r with
  | '=' :: r1 => (parseWord (skipOWS r1)).map fun p => ((t, some p.1), p.2)
  | _ => some ((t, none), r)

/-- Erratum 4439: `preference-parameter = parameter / token` with RFC 7231 3.1.1.1
`parameter = token "=" ( token / quoted-string )` (no whitespace around "="). -/
def parsePrefParam (l : List Char) : Option ((List Char × Option (List Char)) × List Char) :=
  let (t, r) := spanToken l
  if t.isEmpty then none else
  match r with
  | '=' :: r1 => (parseWord r1).map fun p => ((t, some p.1), p.2)
  | _ => some ((t, none), r)

/-- `*( OWS ";" [ OWS parameter ] )` with a parameter parser (fuel = length). -/
def parseParamTail (pp : List Char → Option ((List Char × Option (List Char)) × List Char)) :
    Nat → List Char → Option (List (List Char × Option (List Char)) × List Char)
  | 0, l => some ([], l)
  | f + 1, l =>
    match skipOWS l with
    | ';' :: r =>
      let r' := skipOWS r
      match pp r' with
      | some (p, r2) => (parseParamTail pp f r2).map fun q => (p :: q.1, q.2)
      | none => parseParamTail pp f r'   -- the parameter is optional
    | _ => some ([], l)

/-- One `preference`: printed grammar (`errata = false`) or erratum 4439 (`errata = true`). -/
def parsePreference (errata : Bool) (l : List Char) : Option (Preference × List Char) :=
  let pp := if errata then parsePrefParam else parseTokenWord
  match pp l with
  | some ((n, v), r) =>
    (parseParamTail pp r.length r).map fun q => ({ name := n, value := v, params := q.1 }, q.2)
  | none => none

/-- The recipient form of `1#preference` (RFC 7230 7: empty elements accepted), fuel =
length. -/
def parsePrefList (errata : Bool) : Nat → List Char → Option (List Preference)
  | 0, l => if (skipOWS l).isEmpty then some [] else none
  | f + 1, l =>
    match skipOWS l with
    | [] => some []
    | ',' :: r => parsePrefList errata f r
    | l' =>
      match parsePreference errata l' with
      | some (p, r) =>
        match skipOWS r with
        | [] => some [p]
        | ',' :: r2 => (parsePrefList errata f r2).map (p :: ·)
        | _ => none
      | none => none

/-- 2 `Prefer = "Prefer" ":" 1#preference`, field value only. -/
def parsePrefer (errata : Bool) (v : List Char) : Option (List Preference) :=
  match parsePrefList errata (v.length + 1) v with
  | some [] => none     -- `1#`: at least one preference
  | r => r

/-! ## 2 Semantics -/

/-- "Empty or zero-length values on both the preference token and within parameters are
equivalent to no value being specified at all"; "For both preference token names and parameter
names, comparison is case insensitive while values are case sensitive": names lower-cased,
empty values removed. -/
def Preference.normalize (p : Preference) : Preference :=
  let nv (v : Option (List Char)) : Option (List Char) := match v with
    | some [] => none
    | x => x
  { name := lowerL p.name, value := nv p.value,
    params := p.params.map fun q => (lowerL q.1, nv q.2) }

/-- "If any preference is specified more than once, only the first instance is to be
considered.  All subsequent occurrences SHOULD be ignored" (names already lower-cased). -/
def firstOccurrences : List (List Char) → List Preference → List Preference
  | _, [] => []
  | seen, p :: r => if seen.contains p.name then firstOccurrences seen r
                    else p :: firstOccurrences (p.name :: seen) r

/-- "If multiple Prefer header fields are used, it is equivalent to a single Prefer header field
with the comma-separated concatenation of all of the tokens": the preferences of a header list
(fields named "Prefer", case-insensitively), normalised, first occurrences only. -/
def preferencesOf (errata : Bool) (headers : List (List Char × List Char)) : Option (List Preference) :=
  let fields := (headers.filter fun h => ciEq h.1 "prefer".toList).map (·.2)
  let parsed := fields.map (parsePrefer errata)
  if parsed.any Option.isNone then none
  else some (firstOccurrences [] ((parsed.filterMap id).flatten.map Preference.normalize))

/-- The comma-joined single field of several Prefer fields. -/
def joinFields : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: r => x ++ ", ".toList ++ joinFields r

/-! ## 4 The defined preferences -/

/-- 4.2 `return = "return" BWS "=" BWS ("representation" / "minimal")`. -/
inductive ReturnPref where | representation | minimal
  deriving DecidableEq, Repr

/-- 4.4 `handling = "handling" BWS "=" BWS ("strict" / "lenient")`. -/
inductive HandlingPref where | strict | lenient
  deriving DecidableEq, Repr

/-- The preferences of Section 4 as understood by a server; everything else is ignored ("A
server that does not recognize or is unable to comply with particular preference tokens ...
MUST ignore those tokens and continue processing instead of signaling an error"). -/
structure Understood where
  respondAsync : Bool
  ret : Option ReturnPref
  wait : Option Nat
  handling : Option HandlingPref
  deriving DecidableEq, Repr

/-- 4.3 `wait = "wait" BWS "=" BWS delta-seconds` (erratum 4316: RFC 7231 `delay-seconds =
1*DIGIT`). -/
def parseDelaySeconds (v : List Char) : Option Nat :=
  if !v.isEmpty && v.all isDIGIT then some (v.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0) else none

/-- First preference with a given name. -/
def findPref (ps : List Preference) (n : String) : Option Preference :=
  ps.find? fun p => p.name == n.toList

/-- 4.1 - 4.4: the server's reading of the (normalised, deduplicated) preferences.  Values are
compared case-sensitively. -/
def understand (ps : List Preference) : Understood :=
  { respondAsync := (findPref ps "respond-async").isSome
    ret := (findPref ps "return").bind fun p =>
      if p.value == some "representation".toList then some .representation
      else if p.value == some "minimal".toList then some .minimal else none
    wait := (findPref ps "wait").bind fun p => p.value.bind parseDelaySeconds
    handling := (findPref ps "handling").bind fun p =>
      if p.value == some "strict".toList then some .strict
      else if p.value == some "lenient".toList then some .lenient else none }

/-- The names a server understands. -/
def knownNames : List (List Char) :=
  ["respond-async".toList, "return".toList, "wait".toList, "handling".toList]

/-- 2 "MUST ignore those tokens": appending a preference the server does not know does not
change what it understands. -/
theorem unknown_ignored (ps : List Preference) (q : Preference) (hq : ¬ q.name ∈ knownNames) :
    understand (ps ++ [q]) = understand ps := by
  simp only [knownNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have key : ∀ n : String, n.toList ∈ knownNames → findPref (ps ++ [q]) n = findPref ps n := by
    intro n hn
    unfold findPref
    rw [List.find?_append]
    have : List.find? (fun p => p.name == n.toList) [q] = none := by
      simp only [List.find?_cons, List.find?_nil]
      have : (q.name == n.toList) = false := by
        simp only [knownNames, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with h | h | h | h <;> rw [h] <;> simp_all
      simp [this]
    rw [this]; cases List.find? (fun p => p.name == n.toList) ps <;> rfl
  unfold understand
  rw [key "respond-async" (by simp [knownNames]), key "return" (by simp [knownNames]),
      key "wait" (by simp [knownNames]), key "handling" (by simp [knownNames])]

/-- 4.2 / 4.4: "a request containing both preferences can be treated as though neither were
specified" — applied to the raw preference list (before the first-occurrence rule of 2), as a
server option.  (Observation 10: after the first-occurrence rule the second `return` or
`handling` is already ignored.) -/
def understandExclusive (raw : List Preference) : Understood :=
  let u := understand (firstOccurrences [] raw)
  let vals (n : String) := (raw.filter fun p => p.name == n.toList).map (·.value)
  let both (n a b : String) := (vals n).contains (some a.toList) && (vals n).contains (some b.toList)
  { u with
    ret := if both "return" "representation" "minimal" then none else u.ret
    handling := if both "handling" "strict" "lenient" then none else u.handling }

/-! ## 2 Requirements on responses and proxies -/

/-- 2: "If a server supports the optional application of a preference that might result in a
variance to a cache's handling of a response entity, a Vary header field MUST be included in
the response listing the Prefer header field ... Alternatively, the server MAY include a Vary
header with the special value "*"". -/
def varyOk (mayVary : Bool) (respHeaders : List (List Char × List Char)) : Bool :=
  !mayVary ||
  (respHeaders.filter fun h => ciEq h.1 "vary".toList).any fun h =>
    ((h.2.splitOn ',').map fun x => lowerL (skipOWS (skipOWS x.reverse).reverse)).any
      fun x => x == "prefer".toList || x == "*".toList

/-- 2: "The Prefer header field is end to end and MUST be forwarded by a proxy if the request is
forwarded unless Prefer is explicitly identified as being hop by hop using the Connection
header field". -/
def proxyForwardsOk (incoming forwarded : List (List Char × List Char)) : Bool :=
  let hopByHop := (incoming.filter fun h => ciEq h.1 "connection".toList).any fun h =>
    ((h.2.splitOn ',').map fun x => lowerL (skipOWS (skipOWS x.reverse).reverse)).contains "prefer".toList
  let pref (hs : List (List Char × List Char)) := (hs.filter fun h => ciEq h.1 "prefer".toList).map (·.2)
  hopByHop || pref forwarded == pref incoming

/-! ## 3 Preference-Applied -/

/-- 3 `Preference-Applied = "Preference-Applied" ":" 1#applied-pref`,
`applied-pref = token [ BWS "=" BWS word ]` ("parameters are not included"). -/
def parseAppliedList : Nat → List Char → Option (List (List Char × Option (List Char)))
  | 0, l => if (skipOWS l).isEmpty then some [] else none
  | f + 1, l =>
    match skipOWS l with
    | [] => some []
    | ',' :: r => parseAppliedList f r
    | l' =>
      match parseTokenWord l' with
      | some (p, r) =>
        match skipOWS r with
        | [] => some [p]
        | ',' :: r2 => (parseAppliedList f r2).map (p :: ·)
        | _ => none
      | none => none

/-- 3: "an indication as to which Prefer tokens were honored by the server": every applied
preference occurs in the request's preferences (names case-insensitive, values exact). -/
def appliedOk (req : List Preference) (applied : List (List Char × Option (List Char))) : Bool :=
  applied.all fun a => req.any fun p => p.name == lowerL a.1 && p.value == (match a.2 with
    | some [] => none
    | x => x)

/-! ## 5.2 Initial registry -/

/-- 5.2 initial contents: (preference, values). -/
def initialRegistry : List (String × List String) :=
  [("respond-async", []), ("return", ["minimal", "representation"]), ("wait", []),
   ("handling", ["strict", "lenient"])]

/-- 5.1: "the requested preference name conforms to the token rule in Section 2 and ... is not
identical to any other registered preference name". -/
theorem registry_names_ok :
    initialRegistry.all (fun e => isToken e.1.toList) = true ∧
    (initialRegistry.map (·.1)).Nodup := by decide

/-! ## Examples -/

/-- A request header list from strings. -/
def H (hs : List (String × String)) : List (List Char × List Char) :=
  hs.map fun h => (h.1.toList, h.2.toList)

/-- 2: "The following, then, are equivalent examples of a "foo" preference with a single "bar"
parameter: Prefer: foo; bar / Prefer: foo; bar="" / Prefer: foo=""; bar" (both grammars). -/
theorem ex_equivalent_forms :
    ∀ e ∈ [false, true],
      preferencesOf e (H [("Prefer", "foo; bar")]) = preferencesOf e (H [("Prefer", "foo; bar=\"\"")]) ∧
      preferencesOf e (H [("Prefer", "foo; bar")]) = preferencesOf e (H [("Prefer", "foo=\"\"; bar")]) ∧
      preferencesOf e (H [("Prefer", "foo; bar")]) =
        some [{ name := "foo".toList, value := none, params := [("bar".toList, none)] }] := by
  decide +kernel

/-- 2: the two requests (several fields; one field) "are equivalent" — same set of preferences
(the order differs and is not significant). -/
theorem ex_multiple_fields :
    let a := preferencesOf true (H [("Host", "example.org"), ("Prefer", "respond-async, wait=100"),
      ("Prefer", "handling=lenient"), ("Date", "Tue, 20 Dec 2011 12:34:56 GMT")])
    let b := preferencesOf true (H [("Host", "example.org"), ("Prefer", "handling=lenient, wait=100, respond-async"),
      ("Date", "Tue, 20 Dec 2011 12:34:56 GMT")])
    a.map understand = b.map understand ∧
    a.map understand = some { respondAsync := true, ret := none, wait := some 100, handling := some .lenient } := by
  decide +kernel

/-- 2.1 example 1: respond-async, wait 10, and an undefined "priority" preference (ignored). -/
theorem ex_2_1_1 :
    (preferencesOf true (H [("Prefer", "respond-async, wait=10"), ("Prefer", "priority=5")])).map understand =
      some { respondAsync := true, ret := none, wait := some 10, handling := none } := by decide +kernel

/-- 2.1 example 2 "Use lenient processing: Prefer: Lenient" is, by the grammar, a preference
named "lenient" without value, not `handling=lenient` (Observation 11; erratum 4955,
"Reported"). -/
theorem ex_2_1_2 :
    preferencesOf true (H [("Prefer", "Lenient")]) =
      some [{ name := "lenient".toList, value := none, params := [] }] ∧
    (preferencesOf true (H [("Prefer", "Lenient")])).map (fun ps => (understand ps).handling) = some none := by
  decide +kernel

/-- 2.1 example 3: "an optional, undefined parameter on the return=minimal preference". -/
theorem ex_2_1_3 :
    preferencesOf true (H [("Prefer", "return=minimal; foo=\"some parameter\"")]) =
      some [{ name := "return".toList, value := some "minimal".toList,
              params := [("foo".toList, some "some parameter".toList)] }] := by decide +kernel

/-- 3 and 4.x examples: the applied preference of the PATCH example is one of the request's;
4.1, 4.2, 4.3, 4.4 requests are understood as described. -/
theorem ex_sections_3_4 :
    (match preferencesOf true (H [("Prefer", "return=representation")]),
           parseAppliedList 30 "return=representation".toList with
     | some req, some ap => appliedOk req ap
     | _, _ => false) = true ∧
    (preferencesOf true (H [("Prefer", "respond-async")])).map (·.length) = some 1 ∧
    (preferencesOf true (H [("Prefer", "return=minimal")])).map (fun ps => (understand ps).ret) = some (some .minimal) ∧
    (preferencesOf true (H [("Prefer", "respond-async, wait=10")])).map (fun ps => (understand ps).wait) = some (some 10) ∧
    (preferencesOf true (H [("Prefer", "handling=strict")])).map (fun ps => (understand ps).handling) = some (some .strict) := by
  decide +kernel

/-- Names are case-insensitive, values case-sensitive; the first occurrence counts. -/
theorem case_and_first :
    (preferencesOf true (H [("PREFER", "RETURN=minimal, return=representation")])).map
      (fun ps => (understand ps).ret) = some (some .minimal) ∧
    (preferencesOf true (H [("Prefer", "return=MINIMAL")])).map (fun ps => (understand ps).ret) = some none := by
  decide +kernel

/-- Erratum 4439: the printed grammar admits whitespace around "=" in parameters, the corrected
one does not; both admit the examples. -/
theorem erratum_4439 :
    (parsePrefer false "foo; bar = 1".toList).isSome = true ∧
    (parsePrefer true "foo; bar = 1".toList).isSome = false ∧
    (parsePrefer true "return=minimal; foo=\"some parameter\"".toList).isSome = true := by decide +kernel

/-- 4.2 / 4.4 mutual exclusion: under the first-occurrence rule the first value wins; with the
"treated as though neither were specified" option neither applies (Observation 10). -/
theorem mutual_exclusion :
    (preferencesOf true (H [("Prefer", "return=minimal, return=representation")])).map
      (fun ps => (understand ps).ret) = some (some .minimal) ∧
    ((parsePrefer true "return=minimal, return=representation".toList).map
      (fun ps => (understandExclusive (ps.map Preference.normalize)).ret)) = some none := by decide +kernel

/-- Vary and proxy rules. -/
theorem vary_and_proxy :
    varyOk true (H [("Vary", "Accept, Prefer")]) = true ∧ varyOk true (H [("Vary", "*")]) = true ∧
    varyOk true (H [("Vary", "Accept")]) = false ∧
    proxyForwardsOk (H [("Prefer", "wait=10")]) (H [("Prefer", "wait=10")]) = true ∧
    proxyForwardsOk (H [("Prefer", "wait=10")]) [] = false ∧
    proxyForwardsOk (H [("Connection", "Prefer"), ("Prefer", "wait=10")]) [] = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebRfcs.Prefer
