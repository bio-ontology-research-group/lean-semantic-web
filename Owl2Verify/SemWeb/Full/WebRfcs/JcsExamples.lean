import Owl2Verify.SemWeb.Full.WebRfcs.Jcs
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.JcsExamples

  The test vectors of RFC 8785: every row of Appendix B (Table 1), the sample of 3.2.2 (both
  the `JSON.stringify` output and the canonical output of 3.2.3), the UTF-8 bytes of 3.2.4, the
  sorting test of 3.2.3, Appendix C, D and E; and the error cases of 3.2.2.2, 3.2.2.3, 3.1 and
  erratum 7920.  Expected values are copied from the RFC.
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Jcs

/-- The error of a failed computation. -/
def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

/-- Appendix B as data: (IEEE 754 pattern, JSON representation); NaN and Infinity have no
representation (`none`). -/
def appendixB : List (Nat × Option String) :=
  [(0x0000000000000000, some "0"), (0x8000000000000000, some "0"),
   (0x0000000000000001, some "5e-324"), (0x8000000000000001, some "-5e-324"),
   (0x7fefffffffffffff, some "1.7976931348623157e+308"),
   (0xffefffffffffffff, some "-1.7976931348623157e+308"),
   (0x4340000000000000, some "9007199254740992"), (0xc340000000000000, some "-9007199254740992"),
   (0x4430000000000000, some "295147905179352830000"),
   (0x7fffffffffffffff, none), (0x7ff0000000000000, none),
   (0x44b52d02c7e14af5, some "9.999999999999997e+22"), (0x44b52d02c7e14af6, some "1e+23"),
   (0x44b52d02c7e14af7, some "1.0000000000000001e+23"),
   (0x444b1ae4d6e2ef4e, some "999999999999999700000"),
   (0x444b1ae4d6e2ef4f, some "999999999999999900000"), (0x444b1ae4d6e2ef50, some "1e+21"),
   (0x3eb0c6f7a0b5ed8c, some "9.999999999999997e-7"), (0x3eb0c6f7a0b5ed8d, some "0.000001"),
   (0x41b3de4355555553, some "333333333.3333332"), (0x41b3de4355555554, some "333333333.33333325"),
   (0x41b3de4355555555, some "333333333.3333333"), (0x41b3de4355555556, some "333333333.3333334"),
   (0x41b3de4355555557, some "333333333.33333343"),
   (0xbecbf647612f3696, some "-0.0000033333333333333333"),
   (0x43143ff3c1cb0959, some "1424953923781206.2")]

/-- JCS number serialisation of a pattern as a string, `none` on error. -/
def jcsNumber (b : Nat) : Option String :=
  match serializeNumber b with
  | .ok cps => some (String.ofList (cps.map Char.ofNat))
  | .error _ => none

/-- Appendix B, Table 1: every row (including NaN and Infinity, which must be errors, 3.2.2.3).
Row "Round to even (4)": 1424953923781206.25 is serialised as 1424953923781206.2 by Note 2. -/
theorem appendix_B : appendixB.all (fun r => jcsNumber r.1 == r.2) = true := by decide +kernel

/-- Appendix B note (4): the pattern 43143ff3c1cb0959 is exactly 1424953923781206.25. -/
theorem appendix_B_note4 : decode 0x43143ff3c1cb0959 = .finite false 5699815695124825 (-2) ∧
    5699815695124825 * 25 = 142495392378120625 := by decide +kernel

/-- The NaN and Infinity rows: NumberToString itself gives "NaN" and "Infinity" (steps 1 and 4),
JCS refuses them. -/
theorem nan_infinity :
    numberToString 0x7fffffffffffffff = some "NaN".toList ∧
    numberToString 0x7ff0000000000000 = some "Infinity".toList ∧
    errOf (serializeNumber 0x7fffffffffffffff) = some .nanOrInfinity ∧
    errOf (serializeNumber 0x7ff0000000000000) = some .nanOrInfinity := by decide +kernel

/-- The input text of the 3.2.2 sample. -/
def sample322 : String :=
  "{\n  \"numbers\": [333333333.33333329, 1E30, 4.50,\n              2e-3, 0.000000000000000000000000001],\n  \"string\": \"\\u20ac$\\u000F\\u000aA'\\u0042\\u0022\\u005c\\\\\\\"\\/\",\n  \"literals\": [null, true, false]\n}"

/-- 3.2.2: "If the parsed data is subsequently serialized using a serializer compliant with
ECMAScript's "JSON.stringify()", the result would ... be":
`{"numbers":[333333333.3333333,1e+30,4.5,0.002,1e-27],"string":"€$\u000f\nA'B\"\\\\\"/","literals":[null,true,false]}`. -/
theorem sample_3_2_2_stringify :
    ((parseJson sample322).bind stringifyString) =
      some "{\"numbers\":[333333333.3333333,1e+30,4.5,0.002,1e-27],\"string\":\"€$\\u000f\\nA'B\\\"\\\\\\\\\\\"/\",\"literals\":[null,true,false]}" := by
  decide +kernel

/-- 3.2.3: "a properly canonicalized version should ... read as":
`{"literals":[null,true,false],"numbers":[333333333.3333333,1e+30,4.5,0.002,1e-27],"string":"€$\u000f\nA'B\"\\\\\"/"}`. -/
theorem sample_3_2_3_canonical :
    jcsOfText sample322 =
      some "{\"literals\":[null,true,false],\"numbers\":[333333333.3333333,1e+30,4.5,0.002,1e-27],\"string\":\"€$\\u000f\\nA'B\\\"\\\\\\\\\\\"/\"}" := by
  decide +kernel

/-- 3.2.4: the UTF-8 bytes of the canonical sample, copied from the RFC. -/
def bytes324 : List Nat :=
  [0x7b, 0x22, 0x6c, 0x69, 0x74, 0x65, 0x72, 0x61, 0x6c, 0x73, 0x22, 0x3a, 0x5b, 0x6e, 0x75, 0x6c, 0x6c, 0x2c, 0x74, 0x72,
   0x75, 0x65, 0x2c, 0x66, 0x61, 0x6c, 0x73, 0x65, 0x5d, 0x2c, 0x22, 0x6e, 0x75, 0x6d, 0x62, 0x65, 0x72, 0x73, 0x22, 0x3a,
   0x5b, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x2e, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x2c, 0x31,
   0x65, 0x2b, 0x33, 0x30, 0x2c, 0x34, 0x2e, 0x35, 0x2c, 0x30, 0x2e, 0x30, 0x30, 0x32, 0x2c, 0x31, 0x65, 0x2d, 0x32, 0x37,
   0x5d, 0x2c, 0x22, 0x73, 0x74, 0x72, 0x69, 0x6e, 0x67, 0x22, 0x3a, 0x22, 0xe2, 0x82, 0xac, 0x24, 0x5c, 0x75, 0x30, 0x30,
   0x30, 0x66, 0x5c, 0x6e, 0x41, 0x27, 0x42, 0x5c, 0x22, 0x5c, 0x5c, 0x5c, 0x5c, 0x5c, 0x22, 0x2f, 0x22, 0x7d]

/-- 3.2.4: UTF-8 generation yields exactly the bytes shown. -/
theorem sample_3_2_4_bytes :
    ((parseJson sample322).map fun v => match canonicalize v with
      | .ok b => b | .error _ => []) = some bytes324 := by decide +kernel

/-- The sorting test data of 3.2.3. -/
def sortTest : String :=
  "{\n  \"\\u20ac\": \"Euro Sign\",\n  \"\\r\": \"Carriage Return\",\n  \"\\ufb33\": \"Hebrew Letter Dalet With Dagesh\",\n  \"1\": \"One\",\n  \"\\ud83d\\ude00\": \"Emoji: Grinning Face\",\n  \"\\u0080\": \"Control\",\n  \"\\u00f6\": \"Latin Small Letter O With Diaeresis\"\n}"

/-- The string values of an object after 3.2.3 sorting. -/
def sortedValues : JValue → List (List Nat)
  | .object ps => (sortProps ps).filterMap fun p => match p.2 with
    | .string u => some u
    | _ => none
  | _ => []

/-- 3.2.3: "Expected argument order after sorting property strings": Carriage Return, One,
Control, Latin Small Letter O With Diaeresis, Euro Sign, Emoji: Grinning Face, Hebrew Letter
Dalet With Dagesh.  (U+1F600 sorts before U+FB33 because its first UTF-16 unit is 0xD83D.) -/
theorem sort_test :
    (parseJson sortTest).map sortedValues =
      some (["Carriage Return", "One", "Control", "Latin Small Letter O With Diaeresis",
        "Euro Sign", "Emoji: Grinning Face", "Hebrew Letter Dalet With Dagesh"].map
          fun x => x.toList.map Char.toNat) := by decide +kernel

/-- 3.2.3 "In plain English": "", "a", "aa", "ab" are in ascending order. -/
theorem sort_plain : sortedNames [[], [0x61], [0x61, 0x61], [0x61, 0x62]] = true ∧
    (sortProps [([0x61, 0x62], ()), ([], ()), ([0x61, 0x61], ()), ([0x61], ())]).map (·.1) =
      [[], [0x61], [0x61, 0x61], [0x61, 0x62]] := by decide +kernel

/-- Appendix C: "the properties above would be output in the order "address", "city", "name",
"state", and "zip"". -/
theorem appendix_C :
    ((parseJson "{\n  \"name\": \"John Doe\",\n  \"address\": \"2000 Sunset Boulevard\",\n  \"city\": \"Los Angeles\",\n  \"zip\": \"90001\",\n  \"state\": \"CA\"\n}").map
      fun v => match v with
        | .object ps => (sortProps ps).map (·.1)
        | _ => []) =
      some (["address", "city", "name", "state", "zip"].map fun x => x.toList.map Char.toNat) := by
  decide +kernel

/-- Appendix D: `1.4e+9999` is not expressible as a binary64 value (3.1); it becomes Infinity
and canonicalisation fails, so the I-JSON check fails too. -/
theorem appendix_D :
    ((parseJson "{\"giantNumber\": 1.4e+9999, \"payMeThis\": 26000.33, \"int64Max\": 9223372036854775807}").map
      fun v => (IJson v, (canonicalize v).toOption.isSome)) = some (false, false) := by decide +kernel

/-- Appendix E: "Canonicalization of "object" ... would return the following string:
{"big":"055","time":"2019-01-28T07:45:10Z","val":3.5}". -/
theorem appendix_E :
    jcsOfText "{\n  \"time\": \"2019-01-28T07:45:10Z\",\n  \"big\": \"055\",\n  \"val\": 3.5\n}" =
      some "{\"big\":\"055\",\"time\":\"2019-01-28T07:45:10Z\",\"val\":3.5}" := by decide +kernel

/-- 3.2.2.2 Note: a lone surrogate (U+DEAD) is an error; 3.1: duplicate property names are an
error; 3.2.2.2: control characters use \b \t \n \f \r or lowercase \u00hh. -/
theorem errors_and_escapes :
    (parseJson "\"\\udead\"").map (fun v => errOf (canonicalCodePoints v)) = some (some .loneSurrogate) ∧
    (parseJson "{\"a\":1,\"a\":2}").map (fun v => errOf (canonicalCodePoints v)) =
      some (some .duplicateProperty) ∧
    jcsOfText "\"\\u0008\\u0009\\u000a\\u000c\\u000d\\u001f\\u007f\"" =
      some "\"\\b\\t\\n\\f\\r\\u001f\u007f\"" := by decide +kernel

/-- Erratum 7920: -0 is a valid JSON number serialised as 0; a parser following the erratum
rejects it. -/
theorem erratum_7920 :
    jcsOfText "[-0]" = some "[0]" ∧ parseJson "-0" (rejectNegZero := true) = none := by
  decide +kernel

/-- 3.2.1: no whitespace is emitted between tokens, nested objects are sorted, array order is
kept. -/
theorem nested : jcsOfText "[ {\"b\" : [ {\"d\":1, \"c\":2} ], \"a\" : true}, 3 ]" =
    some "[{\"a\":true,\"b\":[{\"c\":2,\"d\":1}]},3]" := by decide +kernel

/-- `numberValueFor` and `decode` agree with Appendix B round trips for two rows: the Number
value of the printed decimal is the original pattern (Note 1: "ToNumber(ToString(x)) is exactly
the same Number value as x"). -/
theorem roundtrip_rows :
    numberOfDecimal false 17976931348623157 292 = 0x7fefffffffffffff ∧
    numberOfDecimal false 5 (-324) = 0x0000000000000001 ∧
    numberOfDecimal false 33333333333333325 (-8) = 0x41b3de4355555554 := by decide +kernel

/-- Appendix C: the canonical form "is fully valid JSON"; parsing it and canonicalising again
gives it back (checked on the 3.2.2 sample and Appendix E). -/
theorem canonical_idempotent_samples :
    ((jcsOfText sample322).bind jcsOfText) = jcsOfText sample322 ∧
    ((jcsOfText "{\"time\": \"2019-01-28T07:45:10Z\", \"big\": \"055\", \"val\": 3.5}").bind jcsOfText) =
      some "{\"big\":\"055\",\"time\":\"2019-01-28T07:45:10Z\",\"val\":3.5}" := by decide +kernel

end Owl2Verify.SemWeb.Full.WebRfcs.Jcs
