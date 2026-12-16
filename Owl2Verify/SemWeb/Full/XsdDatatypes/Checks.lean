import Owl2Verify.SemWeb.Full.XsdDatatypes.XmlRepresentation

/-!
# XSD 1.1 Part 2 — checks added in the completion pass

* RFC 3548 §3 Base64 (the source 3.3.16.2 delegates to), transcribed bit by bit from its Table 1
  and encoding description, and compared with `base64BinaryMap` / `base64BinaryCanonical`;
* the regular expression of 3.3.16.2 claimed equivalent to the Base64Binary production;
* the worked examples of section 4 not yet checked (productCode, non-empty-string, form-input,
  better-us-zipcode, holidays, token, the four bound examples, celsiusBodyTemp, nonZeroInteger,
  both "triple" definitions, both "bare-date" definitions, SKU, listOfFloat, the maxOccurs union);
* the constraints added in `Components` and `XmlRepresentation`;
* a hand-transcribed sample of the W3C XML Schema test suite (w3c/xsdtests, IBM test sets for
  Datatypes 3.3.13, 4.3.16 explicitTimezone and Structures 3.16.2 unions);
* the review findings NRDFM-37 and NRDFM-48 restated.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-! ## RFC 3548 §3: Base 64 encoding -/

/-- RFC 3548 "Table 1: The Base 64 Alphabet", values 0 … 63 in order. -/
def rfc3548Alphabet : Str := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

/-- Split a list into pieces of `k` (the last may be shorter); fuel is the length. -/
def chunksOf {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, xs => xs.take k :: chunksOf k f (xs.drop k)

/-- The 8 bits of an octet, most significant first. -/
def octetBits (o : Nat) : List Bool := (List.range 8).reverse.map fun i => (o / 2 ^ i) % 2 == 1

/-- The number denoted by a bit string, most significant first. -/
def bitsValue (bs : List Bool) : Nat := bs.foldl (fun n b => 2 * n + if b then 1 else 0) 0

/-- The 6 bits of a value below 64. -/
def sixBits (v : Nat) : List Bool := (List.range 6).reverse.map fun i => (v / 2 ^ i) % 2 == 1

/-- The position of a character in a list. -/
def positionIn (c : Char) : Str → Nat
  | [] => 0
  | x :: xs => if x == c then 0 else positionIn c xs + 1

/-- RFC 3548 §3: "a 24-bit input group is formed by concatenating 3 8-bit input groups. These 24
bits are then treated as 4 concatenated 6-bit groups, each of which is translated into a single
digit in the base 64 alphabet"; "When fewer than 24 input bits are available in an input group,
zero bits are added (on the right) to form an integral number of 6-bit groups. Padding at the end
of the data is performed using the '=' character": "(2) ... exactly 8 bits; ... two characters
followed by two "=" padding characters, or (3) ... exactly 16 bits; ... three characters followed
by one "=" padding character". -/
def rfcEncodeGroup (g : List Nat) : Str :=
  let bits := g.flatMap octetBits
  let padded := bits ++ List.replicate ((6 - bits.length % 6) % 6) false
  let chars := (chunksOf 6 padded.length padded).map fun c => rfc3548Alphabet.getD (bitsValue c) '='
  chars ++ List.replicate (4 - chars.length) '='

/-- RFC 3548 §3 encoding of a whole octet sequence, "Proceeding from left to right". -/
def rfcEncode (o : Octets) : Str := (chunksOf 3 o.length o).flatMap rfcEncodeGroup

/-- RFC 3548 §3 decoding, the reverse of the encoding: drop the spaces (3.3.16.2 allows single
spaces) and the padding, translate each character to its 6-bit value by Table 1, concatenate, and
cut into octets, discarding the zero bits added at the end. -/
def rfcDecode (s : Str) : Octets :=
  let cs := (s.filter (· != ' ')).filter (· != '=')
  let bits := cs.flatMap fun c => sixBits (positionIn c rfc3548Alphabet)
  ((chunksOf 8 bits.length bits).filter (·.length == 8)).map bitsValue

/-- RFC 4648 §10 (the successor of RFC 3548) test vectors: BASE64("") = "", "f" = "Zg==", "fo" =
"Zm8=", "foo" = "Zm9v", "foob" = "Zm9vYg==", "fooba" = "Zm9vYmE=", "foobar" = "Zm9vYmFy";
both the bit-level transcription and the arithmetic `base64BinaryCanonical` give them, and both
decoders invert them. -/
theorem rfc_base64_test_vectors :
    let v : List (String × String) := [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"),
      ("foob", "Zm9vYg=="), ("fooba", "Zm9vYmE="), ("foobar", "Zm9vYmFy")]
    v.all (fun (p, e) =>
      let o := p.toList.map Char.toNat
      rfcEncode o == e.toList && base64BinaryCanonical o == e.toList &&
      rfcDecode e.toList == o && base64BinaryMap e.toList == o && base64BinaryRep e.toList) = true := by
  decide +kernel

/-- The bit-level RFC transcription and the arithmetic mapping agree on every one-octet value and
on sample longer values (so the lexical mapping of 3.3.16.2 is the RFC's). -/
theorem rfc_base64_agrees :
    (List.range 256).all (fun a => rfcEncode [a] == base64BinaryCanonical [a] &&
      rfcDecode (base64BinaryCanonical [a]) == [a]) = true ∧
    ([[0, 0], [255, 255], [1, 254], [128, 1, 7], [3, 200, 100, 50], [9, 8, 7, 6, 5]] : List Octets).all
      (fun o => rfcEncode o == base64BinaryCanonical o && rfcDecode (rfcEncode o) == o &&
        base64BinaryMap (rfcEncode o) == o) = true := by
  decide +kernel

/-- 3.3.16.2 "The Base64Binary production is equivalent to the following regular expression":
'((([A-Za-z0-9+/] ?){4})*(([A-Za-z0-9+/] ?){3}[A-Za-z0-9+/]|([A-Za-z0-9+/] ?){2}[AEIMQUYcgkosw048]
?=|[A-Za-z0-9+/] ?[AQgw] ?= ?=))?' — checked on sample literals, in and out of the lexical space. -/
theorem base64_regex_equivalent_sample :
    let R := "((([A-Za-z0-9+/] ?){4})*(([A-Za-z0-9+/] ?){3}[A-Za-z0-9+/]|([A-Za-z0-9+/] ?){2}[AEIMQUYcgkosw048] ?=|[A-Za-z0-9+/] ?[AQgw] ?= ?=))?"
    (["", "TWFu", "TW Fu", "TWE=", "TQ==", "TQ= =", "TWF", "TWFu ", "TR==", "TWF=", "T===",
      "TW  Fu", "TWFuTWFu", "T W F u T Q = =", "Zm9vYg==", "Zm9vYh==", "Zm9vYmE=", "Zm9vYmF="].all
      fun s => base64BinaryRep s.toList == regexMatches asciiParams R s.toList) = true := by
  decide +kernel

/-! ## Helpers for the examples -/

/-- The mapping environment of the examples (ASCII Unicode parameters, `exampleEnv`). -/
def X0 : XmlEnv := { env := exampleEnv }

/-- `<simpleType name=n><restriction base=b> facets </restriction></simpleType>`. -/
def rst (n b : String) (fs : List XFacet) : XSimpleType := .restriction (some n) none (some b) none fs

/-- A facet element without `fixed`. -/
def fct (k : FacetKind) (v : String) : XFacet := { kind := k, value := v }

/-- A facet element with `fixed`. -/
def fctF (k : FacetKind) (v fx : String) : XFacet := { kind := k, value := v, fixed := some fx }

/-- Validate a literal against a named definition of a mapped schema. -/
def validIn (X : XmlEnv) (R : Except MapError Schema) (n L : String) : Bool :=
  match R with
  | .ok S => match S.lookup n with
    | some T => (validateLiteralChecked X.env S T L.toList).isSome
    | none => false
  | .error _ => false

/-- Whether a mapped schema is free of errors. -/
def isOK (R : Except MapError Schema) : Bool := match R with | .ok _ => true | .error _ => false

/-- The built-in definitions satisfy the component constraints of 4.1.1 and 2.4.1.3. -/
theorem builtin_component_constraints : builtinSchema.componentErrors = [] := by
  decide +kernel

/-! ## Examples of section 4 -/

/-- 4.3.1 productCode ("exactly 8 characters in length"; "types derived from productCode can
change or set the values of other facets, such as pattern, but cannot change the length"),
4.3.2 non-empty-string ("the empty string is not in the ·value space·"), 4.3.3 form-input
(maxLength 50). -/
def lengthExamples : Except MapError Schema :=
  mapSchema X0 [rst "productCode" "string" [fctF .length "8" "true"],
    rst "non-empty-string" "string" [fct .minLength "1"],
    rst "form-input" "string" [fct .maxLength "50"]]

theorem length_facet_examples :
    validIn X0 lengthExamples "productCode" "ABCD1234" = true ∧
    validIn X0 lengthExamples "productCode" "ABC" = false ∧
    validIn X0 lengthExamples "non-empty-string" "" = false ∧
    validIn X0 lengthExamples "non-empty-string" "a" = true ∧
    validIn X0 lengthExamples "form-input" (String.ofList (List.replicate 50 'x')) = true ∧
    validIn X0 lengthExamples "form-input" (String.ofList (List.replicate 51 'x')) = false := by
  decide +kernel

theorem productCode_derivations :
    mapsOK X0 [rst "productCode" "string" [fctF .length "8" "true"],
      rst "pc2" "productCode" [fct .pattern "[A-Z]{4}[0-9]{4}"]] = true ∧
    mapsOK X0 [rst "productCode" "string" [fctF .length "8" "true"],
      rst "pc3" "productCode" [fct .length "9"]] = false := by
  decide +kernel

/-- 4.3.4 better-us-zipcode and 4.1.2 SKU through the XML mapping. -/
def patternExamples : Except MapError Schema :=
  mapSchema X0 [rst "better-us-zipcode" "string" [fct .pattern "[0-9]{5}(-[0-9]{4})?"],
    rst "SKU" "string" [fct .pattern "\\d{3}-[A-Z]{2}"]]

theorem pattern_facet_examples :
    validIn X0 patternExamples "better-us-zipcode" "12345" = true ∧
    validIn X0 patternExamples "better-us-zipcode" "12345-6789" = true ∧
    validIn X0 patternExamples "better-us-zipcode" "1234" = false ∧
    validIn X0 patternExamples "SKU" "123-AB" = true ∧
    validIn X0 patternExamples "SKU" "123-ab" = false := by
  decide +kernel

/-- 4.3.4.2 "·pattern· facets specified on the same step in a type derivation are ORed together,
while ·pattern· facets specified on different steps of a type derivation are ANDed together". -/
def patternStepsExample : Except MapError Schema :=
  mapSchema X0 [rst "ab" "string" [fct .pattern "a+", fct .pattern "b+"],
    rst "ab2" "ab" [fct .pattern "a"]]

theorem pattern_or_and :
    validIn X0 patternStepsExample "ab" "aa" = true ∧ validIn X0 patternStepsExample "ab" "bb" = true ∧
    validIn X0 patternStepsExample "ab" "ab" = false ∧
    validIn X0 patternStepsExample "ab2" "a" = true ∧ validIn X0 patternStepsExample "ab2" "aa" = false ∧
    validIn X0 patternStepsExample "ab2" "b" = false := by
  decide +kernel

/-- 4.3.5 holidays: "limits the values of dates to the three US holidays enumerated". -/
def holidaysExample : Except MapError Schema :=
  mapSchema X0 [rst "holidays" "gMonthDay"
    [fct .enumeration "--01-01", fct .enumeration "--07-04", fct .enumeration "--12-25"]]

theorem holidays_example :
    validIn X0 holidaysExample "holidays" "--07-04" = true ∧
    validIn X0 holidaysExample "holidays" " --12-25 " = true ∧
    validIn X0 holidaysExample "holidays" "--07-05" = false ∧
    mapsOK X0 [rst "h2" "gMonthDay" [fct .enumeration "--13-01"]] = false := by
  decide +kernel

/-- 4.3.6 "the Simple Type Definition for the ·built-in· token datatype": restricting
normalizedString with whiteSpace collapse gives token's facets. -/
theorem token_example :
    (match mapSchema X0 [rst "myToken" "normalizedString" [fct .whiteSpace "collapse"]] with
     | .ok S => (S.lookup "myToken").map (·.facets) == (builtinSchema.lookup "token").map (·.facets)
     | .error _ => false) = true := by
  decide +kernel

/-- 4.3.7 – 4.3.10: one-hundred-or-less (maxInclusive 100), less-than-one-hundred-and-one
(maxExclusive 101; "the ·value space· of this datatype is identical to the previous one"),
more-than-ninety-nine (minExclusive 99; "identical to the following one"), one-hundred-or-more
(minInclusive 100): agreement on sample integers. -/
def boundExamples : Except MapError Schema :=
  mapSchema X0 [rst "one-hundred-or-less" "integer" [fct .maxInclusive "100"],
    rst "less-than-one-hundred-and-one" "integer" [fct .maxExclusive "101"],
    rst "more-than-ninety-nine" "integer" [fct .minExclusive "99"],
    rst "one-hundred-or-more" "integer" [fct .minInclusive "100"]]

theorem bound_examples :
    (["-5", "0", "99", "100", "+100", "101", "102", "1000"].all fun L =>
      validIn X0 boundExamples "one-hundred-or-less" L == validIn X0 boundExamples "less-than-one-hundred-and-one" L &&
      validIn X0 boundExamples "more-than-ninety-nine" L == validIn X0 boundExamples "one-hundred-or-more" L) = true ∧
    validIn X0 boundExamples "one-hundred-or-less" "100" = true ∧
    validIn X0 boundExamples "one-hundred-or-less" "101" = false ∧
    validIn X0 boundExamples "one-hundred-or-more" "100" = true ∧
    validIn X0 boundExamples "one-hundred-or-more" "99" = false := by
  decide +kernel

/-- 4.3.12 celsiusBodyTemp: fractionDigits 1, minInclusive 32, maxInclusive 41.7. -/
def celsiusExample : Except MapError Schema :=
  mapSchema X0 [rst "celsiusBodyTemp" "decimal"
    [fct .fractionDigits "1", fct .minInclusive "32", fct .maxInclusive "41.7"]]

theorem celsius_example :
    validIn X0 celsiusExample "celsiusBodyTemp" "36.6" = true ∧
    validIn X0 celsiusExample "celsiusBodyTemp" "32" = true ∧
    validIn X0 celsiusExample "celsiusBodyTemp" "41.7" = true ∧
    validIn X0 celsiusExample "celsiusBodyTemp" "36.65" = false ∧
    validIn X0 celsiusExample "celsiusBodyTemp" "41.8" = false ∧
    validIn X0 celsiusExample "celsiusBodyTemp" "31.9" = false := by
  decide +kernel

/-- A stand-in for the XPath 2.0 parameter that knows the two tests of the 4.3.13 examples
('$value ne 0', '$value mod 3 eq 0') on a single decimal value. -/
def exampleXPath : XPathEval := fun t x =>
  match x with
  | [.decimal q] =>
    if t == "$value ne 0" then some (q != 0)
    else if t == "$value mod 3 eq 0" then some (q.num % 3 == 0)
    else none
  | _ => none

/-- The example environment with that XPath stand-in. -/
def XA : XmlEnv := { env := { exampleEnv with xpath := exampleXPath } }

/-- The printed pattern of the second "triple" definition (4.3.13), verbatim. -/
def triplePatternPrinted : String :=
  "([0369]|[147][0369]*[258]|(([258]|[147][0369]*[147])([0369]|[258][0369]*[147])*([147]|[258][0369]*[258]))*"

/-- The same pattern with the unmatched '(' before '([258]' removed. -/
def triplePatternRepaired : String :=
  "([0369]|[147][0369]*[258]|([258]|[147][0369]*[147])([0369]|[258][0369]*[147])*([147]|[258][0369]*[258]))*"

/-- 4.3.13 nonZeroInteger ('$value ne 0') and triple ('$value mod 3 eq 0', "whose ·value space· is
the set of integers evenly divisible by three"). -/
def assertionExamples : Except MapError Schema :=
  mapSchema XA [rst "nonZeroInteger" "integer" [fct .assertions "$value ne 0"],
    rst "triple" "integer" [fct .assertions "$value mod 3 eq 0"]]

theorem assertion_examples :
    validIn XA assertionExamples "nonZeroInteger" "0" = false ∧
    validIn XA assertionExamples "nonZeroInteger" "-7" = true ∧
    validIn XA assertionExamples "triple" "9" = true ∧
    validIn XA assertionExamples "triple" "-3" = true ∧
    validIn XA assertionExamples "triple" "4" = false := by
  decide +kernel

/-- 4.3.13: "The same datatype can be defined without the use of assertions, but the pattern
necessary to represent the set of triples is long and error-prone". The printed pattern has five
'(' and four ')' and is not a ·regular expression· of Appendix G, so the definition violates
4.3.4.3 Pattern value. With the extra '(' removed, the pattern accepts exactly the multiples of 3
among 0 … 59, but no literal with a sign, so its value space lacks the negative multiples of 3
that the assertion version contains (Observation 24). -/
theorem triple_pattern_example :
    (parseRegex triplePatternPrinted.toList).isNone = true ∧
    mapsOK X0 [rst "tripleP" "integer" [fct .pattern triplePatternPrinted]] = false ∧
    (List.range 60).all (fun n => rx triplePatternRepaired (toString n) == (n % 3 == 0)) = true ∧
    rx triplePatternRepaired "-3" = false ∧
    validIn X0 (mapSchema X0 [rst "tripleR" "integer" [fct .pattern triplePatternRepaired]]) "tripleR" "-3" = false := by
  decide +kernel

/-- 4.3.14 bare-date: explicitTimezone prohibited, and "The same effect could also be achieved
using the pattern facet" '[^:Z]*': agreement on sample date literals. -/
def bareDateExamples : Except MapError Schema :=
  mapSchema X0 [rst "bare-date" "date" [fct .explicitTimezone "prohibited"],
    rst "bare-date-p" "date" [fct .pattern "[^:Z]*"]]

theorem bare_date_examples :
    (["2002-10-10", "2002-10-10Z", "2002-10-10+05:00", "2002-10-10-05:00", "-0001-01-01",
      "-0001-01-01Z", "2000-02-29", "2001-02-29"].all fun L =>
      validIn X0 bareDateExamples "bare-date" L == validIn X0 bareDateExamples "bare-date-p" L) = true ∧
    validIn X0 bareDateExamples "bare-date" "2002-10-10" = true ∧
    validIn X0 bareDateExamples "bare-date" "2002-10-10Z" = false := by
  decide +kernel

/-- 4.1.2 listOfFloat ("store lists of floating point values"), and the 2.4.1.3 maxOccurs union
("a union of nonNegativeInteger and an enumeration with the single member, the string
"unbounded""). -/
def listUnionExamples : Except MapError Schema :=
  mapSchema X0 [.list (some "listOfFloat") none (some "float") none,
    .union (some "maxOccurs") none none
      [.restriction none none (some "nonNegativeInteger") none [],
       .restriction none none (some "string") none [fct .enumeration "unbounded"]]]

theorem list_union_examples :
    validIn X0 listUnionExamples "listOfFloat" "1.0 2E3 -INF" = true ∧
    validIn X0 listUnionExamples "listOfFloat" "1.0 abc" = false ∧
    validIn X0 listUnionExamples "maxOccurs" "5" = true ∧
    validIn X0 listUnionExamples "maxOccurs" "unbounded" = true ∧
    validIn X0 listUnionExamples "maxOccurs" "-1" = false ∧
    validIn X0 listUnionExamples "maxOccurs" "Unbounded" = false := by
  decide +kernel

/-! ## 4.1.3, 4.3.x constraints through the XML mapping -/

/-- 4.1.3 the three Schema Representation Constraints, 4.3.5.3 Enumeration value, 4.3.x value
types of facets, and "maxInclusive valid restriction" through the mapping. -/
theorem representation_constraints :
    mapsOK X0 [.list (some "l") none (some "float") (some (.restriction none none (some "float") none []))] = false ∧
    mapsOK X0 [.list (some "l") none none none] = false ∧
    mapsOK X0 [.restriction (some "r") none none none []] = false ∧
    mapsOK X0 [.restriction (some "r") none (some "string") (some (.restriction none none (some "string") none [])) []] = false ∧
    mapsOK X0 [.union (some "u") none (some []) []] = false ∧
    mapsOK X0 [.union (some "u") none (some ["integer"]) []] = true ∧
    mapsOK X0 [rst "b" "byte" [fct .enumeration "300"]] = false ∧
    mapsOK X0 [rst "b" "byte" [fct .maxInclusive "200"]] = false ∧
    mapsOK X0 [rst "s" "string" [fct .length "-1"]] = false ∧
    mapsOK X0 [rst "d" "decimal" [fct .totalDigits "0"]] = false ∧
    mapsOK X0 [rst "s" "string" [fct .whiteSpace "trim"]] = false ∧
    mapsOK X0 [rst "s" "string" [fct .pattern "a{2,1}"]] = false ∧
    mapsOK X0 [rst "t" "anyAtomicType" []] = false := by
  decide +kernel

/-- 4.3.1.4 "length and minLength or maxLength" clauses 1.2 / 2.2: length with minLength in one
step is an error; minLength first and length in a later step is allowed. -/
theorem length_history_examples :
    mapsOK X0 [rst "s" "string" [fct .length "5", fct .minLength "2"]] = false ∧
    mapsOK X0 [rst "s1" "string" [fct .minLength "2"], rst "s2" "s1" [fct .length "5"]] = true ∧
    mapsOK X0 [rst "s" "string" [fct .length "5", fct .maxLength "9"]] = false ∧
    mapsOK X0 [rst "s1" "string" [fct .maxLength "9"], rst "s2" "s1" [fct .length "5"]] = true ∧
    mapsOK X0 [rst "s1" "string" [fct .maxLength "4"], rst "s2" "s1" [fct .length "5"]] = false := by
  decide +kernel

/-- G.4.2.4 the user option: an unrecognised block name is accepted by default (and denotes all
characters) and is a schema error when the user asks for it; the warning lists the name. -/
theorem unknown_block_option :
    mapsOK X0 [rst "s" "string" [fct .pattern "\\p{IsNoSuchBlock}+"]] = true ∧
    mapsOK { X0 with unknownBlocksAreErrors := true } [rst "s" "string" [fct .pattern "\\p{IsNoSuchBlock}+"]] = false ∧
    mapsOK { X0 with unknownBlocksAreErrors := true } [rst "s" "string" [fct .pattern "\\p{IsBasicLatin}+"]] = true ∧
    (parseRegex "[a-z-[\\P{IsFoo}]]|\\p{IsBasicLatin}".toList).map (unrecognizedBlockNames asciiParams) = some ["Foo".toList] ∧
    (parseRegex "(\\p{IsFoo})*\\p{IsBasicLatin}".toList).map (unrecognizedBlockNames asciiParams) = some ["Foo".toList] := by
  decide +kernel

/-- 3.3.19 enumeration facet value required for NOTATION: with a notation 'png' declared, NOTATION
itself cannot validate a literal, a restriction enumerating 'png' can, and the enumeration literal
is validated directly against NOTATION (the stated exception). -/
def notationEnv : XmlEnv :=
  { env := { exampleEnv with declaredNotations := fun q => q.localPart == "png".toList } }

theorem notation_enumeration_required :
    validIn notationEnv (mapSchema notationEnv []) "NOTATION" "png" = false ∧
    validIn notationEnv (mapSchema notationEnv [rst "pics" "NOTATION" [fct .enumeration "png"]]) "pics" "png" = true ∧
    validIn notationEnv (mapSchema notationEnv [rst "pics" "NOTATION" [fct .enumeration "png"]]) "pics" "gif" = false ∧
    mapsOK notationEnv [rst "pics" "NOTATION" [fct .enumeration "gif"]] = false := by
  decide +kernel

/-- 4.3.4.5 / 4.3.13.4 valid restriction of pattern and of assertions: the overlay keeps the
base's values (here for the built-ins and the size / font examples), and a born-binary step that
drops one is caught. -/
theorem pattern_assertion_restriction_checks :
    ordinaryBuiltins.all (fun T => match T.base.bind builtinSchema.lookup with
      | some B => patternRestrictionValid B.facets T.facets && assertionsRestrictionValid B.facets T.facets
      | none => false) = true ∧
    patternRestrictionValid [.pattern ["a", "b"]] [.pattern ["a"]] = false ∧
    assertionsRestrictionValid [.assertions ["x", "y"]] [.assertions ["y", "x"]] = false ∧
    assertionsRestrictionValid [.assertions ["x"]] [.assertions ["x", "y"]] = true := by
  decide +kernel

/-- 4.3.5.5 enumeration valid restriction (born-binary): values in byte's value space pass the
sound check; 300 does not. -/
theorem enumeration_restriction_examples :
    let byte := (builtinSchema.lookup "byte").getD anySimpleTypeSTD
    enumerationRestrictionCheck exampleEnv builtinSchema byte [.atom (.decimal 5), .atom (.decimal (-128))] = true ∧
    enumerationRestrictionCheck exampleEnv builtinSchema byte [.atom (.decimal 300)] = false := by
  decide +kernel

/-- The sound check proves the 4.3.5.5 property for an enumeration of byte. -/
example : enumerationValidRestriction exampleEnv builtinSchema
    ((builtinSchema.lookup "byte").getD anySimpleTypeSTD) [.atom (.decimal 5)] :=
  enumerationRestrictionCheck_sound _ _ _ _ (by decide +kernel)

/-- 4.3.13.3 ·nearest built-in datatype· and dynamic types of the ·XDM representation·:
one-hundred-or-less ↦ integer; a list of float ↦ float per item; the maxOccurs union ↦ the active
basic member's nearest built-in. -/
theorem xdm_dynamic_types_examples :
    (match boundExamples with
     | .ok S => (S.lookup "one-hundred-or-less").bind (fun T => xdmDynamicTypes exampleEnv S 16 T "5".toList)
     | .error _ => none) = some ["integer"] ∧
    (match listUnionExamples with
     | .ok S => ((S.lookup "listOfFloat").bind (fun T => xdmDynamicTypes exampleEnv S 16 T "1 2".toList),
                 (S.lookup "maxOccurs").bind (fun T => xdmDynamicTypes exampleEnv S 16 T "unbounded".toList),
                 (S.lookup "maxOccurs").bind (fun T => xdmDynamicTypes exampleEnv S 16 T "7".toList))
     | .error _ => (none, none, none)) = (some ["float", "float"], some ["string"], some ["nonNegativeInteger"]) := by
  decide +kernel

/-! ## 2.4.1.3 transitive membership and cycles -/

/-- Transitive membership, basic members and intervening unions of a nested union. -/
def nestedUnionSchema : Schema :=
  builtinSchema ++ [unionSTD "inner" ["integer", "boolean"], unionSTD "outer" ["string", "inner"]]

theorem transitive_membership_examples :
    ((nestedUnionSchema.lookup "outer").map fun U =>
      ((transitiveMembership nestedUnionSchema 8 U).map (·.name),
       (basicMembersTM nestedUnionSchema 8 U).map (·.name),
       interveningUnions nestedUnionSchema 8 U "integer",
       interveningUnions nestedUnionSchema 8 U "string")) =
      some (["string", "inner", "integer", "boolean"], ["string", "integer", "boolean"],
            [["inner"]], [[]]) ∧
    nestedUnionSchema.componentErrors = [] := by
  decide +kernel

/-! ## W3C XML Schema test suite sample (w3c/xsdtests, ibmMeta) -/

/-- ibmData/valid/D3_3_13/d3_3_13v01 (expected: schema valid, instance valid): gMin restricts
gMonthDay with minInclusive '--12-12+13:00'; the instance '--12-12+11:00'. -/
theorem xsdtests_d3_3_13v01 :
    validIn X0 (mapSchema X0 [rst "gMin" "gMonthDay" [fct .minInclusive "--12-12+13:00"]]) "gMin" "--12-12+11:00" = true := by
  decide +kernel

/-- ibmData/valid/D4_3_16/d4_3_16v01 (all valid) and instance_invalid/D4_3_16/d4_3_16ii01 ("The
2nd,3rd,4th and last element have invalid dateTime values"). -/
def d4_3_16v01 : Except MapError Schema :=
  mapSchema X0 [rst "dTimeType" "dateTime" [],
    rst "dTimeExplicitTimezoneProhibited" "dateTime" [fct .explicitTimezone "prohibited"],
    rst "dTimeExplicitTimezoneRequired" "dateTime" [fct .explicitTimezone "required"],
    rst "dTimeExplicitTimezoneOptional" "dateTime" [fct .explicitTimezone "optional"],
    rst "dTimeEnumeration" "dateTime" [fct .enumeration "2001-01-09T12:00:00",
      fct .enumeration "2002-02-10T12:00:00Z", fct .enumeration "2007-11-12T23:00:00-05:00",
      fct .enumeration "2004-12-13T00:00:00+09:00"]]

theorem xsdtests_d4_3_16v01_ii01 :
    ([("dTimeType", "1999-11-23T12:00:00.123Z"),
      ("dTimeExplicitTimezoneProhibited", "2000-11-23T12:00:00"),
      ("dTimeExplicitTimezoneRequired", "2001-11-23T12:00:00Z"),
      ("dTimeExplicitTimezoneRequired", "2002-11-23T12:00:00-05:00"),
      ("dTimeExplicitTimezoneRequired", "2003-11-23T12:00:00+05:00"),
      ("dTimeExplicitTimezoneOptional", "2004-11-23T12:00:00Z"),
      ("dTimeExplicitTimezoneOptional", "2005-11-23T12:00:00-05:00"),
      ("dTimeExplicitTimezoneOptional", "2006-11-23T12:00:00+05:00"),
      -- ii01, valid elements
      ("dTimeType", "2000-01-09T12:00:00"),
      ("dTimeExplicitTimezoneOptional", "2004-02-10T12:00:00Z"),
      ("dTimeExplicitTimezoneOptional", "2005-01-09T12:00:00")].all
      fun (n, L) => validIn X0 d4_3_16v01 n L) = true ∧
    ([("dTimeEnumeration", "2005-11-12T23:00:00-05:00"),
      ("dTimeExplicitTimezoneProhibited", "2002-11-12T23:00:00Z"),
      ("dTimeExplicitTimezoneRequired", "2003-01-09T12:00:00"),
      ("dTimeExplicitTimezoneOptional", "9999-99-99t99:99:99")].all
      fun (n, L) => !validIn X0 d4_3_16v01 n L) = true := by
  decide +kernel

/-- ibmData/valid/D4_3_16/d4_3_16v04 (all valid) and instance_invalid/D4_3_16/d4_3_16ii04 ("the
2nd, 3rd, 4th and 5th element are invalid"): explicitTimezone in union members. -/
def d4_3_16v04 : Except MapError Schema :=
  mapSchema X0 [rst "dTimeETRequired" "dateTime" [fct .explicitTimezone "required"],
    rst "dTimeETProhibited" "dateTime" [fct .explicitTimezone "prohibited"],
    rst "dTimeETOptional" "dateTime" [fct .explicitTimezone "optional"],
    .union (some "dTimeUnionA") none (some ["dTimeETRequired", "string"]) [],
    .union (some "dTimeUnionB") none none
      [.restriction none none (some "dTimeETProhibited") none [],
       .restriction none none (some "integer") none []],
    .union (some "dTimeUnionC") none (some ["string", "integer", "dTimeETOptional"]) []]

theorem xsdtests_d4_3_16v04_ii04 :
    ([("dTimeUnionA", "1999-10-12T12:00:00Z"), ("dTimeUnionA", "2000-10-12T12:00:00-05:00"),
      ("dTimeUnionA", "2001-10-12T12:00:00+05:00"), ("dTimeUnionA", "2002-10-12T12:00:00-5:00"),
      ("dTimeUnionB", "2003-10-12T12:00:00"), ("dTimeUnionB", "2004"),
      ("dTimeUnionC", "2005-10-12T12:00:00Z"), ("dTimeUnionC", "2006-10-12T12:00:00+5:00"),
      ("dTimeUnionC", "2009-10-12T12:00:00"), ("dTimeUnionC", "12345"),
      -- ii04, valid elements
      ("dTimeUnionA", "1999-10-12T12:00:00")].all fun (n, L) => validIn X0 d4_3_16v04 n L) = true ∧
    (["2003-10-12T12:00:00Z", "2003-10-12T12:00:00-5:00", "2003-10-12T12:00:00+05:00",
      "2003-10-12T12:00:00-05:00"].all fun L => !validIn X0 d4_3_16v04 "dTimeUnionB" L) = true := by
  decide +kernel

/-- ibmData/valid/D4_3_16/d4_3_16v06 (all valid) and instance_invalid/D4_3_16/d4_3_16ii06 ("all
the elements are invalid"): a pattern on dateTime and explicitTimezone in later steps. -/
def d4_3_16v06 : Except MapError Schema :=
  mapSchema X0 [rst "dTimePattern" "dateTime" [fct .pattern "[2][0][0][0-9][-][0-1][1-2][-][0-2][1-8][T]*.*"],
    rst "dTimeETRequired" "dTimePattern" [fct .explicitTimezone "required"],
    rst "dTimeETOptional" "dTimePattern" [fct .explicitTimezone "optional"],
    rst "dTimeETProhibited" "dTimePattern" [fct .explicitTimezone "prohibited"],
    rst "dTimeETOptionalDerReq" "dTimeETOptional" [fct .explicitTimezone "required"],
    rst "dTimeETOptionalDerPro" "dTimeETOptional" [fct .explicitTimezone "prohibited"]]

theorem xsdtests_d4_3_16v06_ii06 :
    ([("dTimePattern", "2000-12-28T12:00:00"), ("dTimeETRequired", "2001-12-28T12:00:00Z"),
      ("dTimeETRequired", "2003-12-28T12:00:00-02:00"), ("dTimeETOptional", "2004-12-28T12:00:00"),
      ("dTimeETOptional", "2003-12-28T12:00:00Z"), ("dTimeETProhibited", "2005-12-28T12:00:00"),
      ("dTimeETOptionalDerReq", "2002-12-28T12:00:00+02:00"),
      ("dTimeETOptionalDerPro", "2003-12-28T12:00:00")].all fun (n, L) => validIn X0 d4_3_16v06 n L) = true ∧
    ([("dTimePattern", "2000-03-28T12:00:00"), ("dTimeETRequired", "2001-04-28T12:00:00Z"),
      ("dTimeETRequired", "2002-12-28T12:00:00"), ("dTimeETOptional", "2003-05-28T12:00:00+02:00"),
      ("dTimeETProhibited", "2005-06-28T12:00:00"), ("dTimeETProhibited", "2005-12-28T12:00:00Z"),
      ("dTimeETProhibited", "2005-12-28T12:00:00-03:00"), ("dTimeETOptionalDerReq", "2000-07-28T12:00:00"),
      ("dTimeETOptionalDerReq", "2001-12-28T12:00:00"), ("dTimeETOptionalDerPro", "2003-12-28T12:00:00Z"),
      ("dTimeETOptionalDerPro", "2003-12-28T12:00:00+06:00")].all
      fun (n, L) => !validIn X0 d4_3_16v06 n L) = true := by
  decide +kernel

/-- schema_invalid/D4_3_16/d4_3_16si01 (value 'something'), si02 ("more than one explicitTimezone
for the same type definition"), si03 and si04 (the derivations their comments mark "invalid",
each next to the valid base it restricts; and the ones marked "valid"). -/
theorem xsdtests_d4_3_16_schema_invalid :
    mapsOK X0 [rst "dTimeETzone" "dateTime" [fct .explicitTimezone "something"]] = false ∧
    mapsOK X0 [rst "dTimeOP" "dateTime" [fct .explicitTimezone "optional", fct .explicitTimezone "prohibited"]] = false ∧
    mapsOK X0 [rst "P" "dateTime" [fct .explicitTimezone "prohibited"], rst "PR" "P" [fct .explicitTimezone "required"]] = false ∧
    mapsOK X0 [rst "P" "dateTime" [fct .explicitTimezone "prohibited"], rst "PO" "P" [fct .explicitTimezone "optional"]] = false ∧
    mapsOK X0 [rst "R" "dateTime" [fct .explicitTimezone "required"], rst "RO" "R" [fct .explicitTimezone "optional"]] = false ∧
    mapsOK X0 [rst "R" "dateTime" [fct .explicitTimezone "required"], rst "RP" "R" [fct .explicitTimezone "prohibited"]] = false ∧
    mapsOK X0 [rst "O" "dateTime" [fct .explicitTimezone "optional"], rst "OO" "O" [fct .explicitTimezone "optional"],
      rst "OR" "O" [fct .explicitTimezone "required"], rst "OP" "O" [fct .explicitTimezone "prohibited"],
      rst "PP" "OP" [fct .explicitTimezone "prohibited"], rst "RR" "OR" [fct .explicitTimezone "required"]] = true ∧
    mapsOK X0 [rst "OF" "dateTime" [fctF .explicitTimezone "optional" "false"],
      rst "OFO" "OF" [fctF .explicitTimezone "optional" "true"],
      rst "OFR" "OF" [fctF .explicitTimezone "required" "true"],
      rst "OFP" "OF" [fctF .explicitTimezone "prohibited" "true"]] = true ∧
    mapsOK X0 [rst "OF" "dateTime" [fctF .explicitTimezone "optional" "false"],
      rst "OFO" "OF" [fctF .explicitTimezone "optional" "true"],
      rst "OFO1" "OFO" [fctF .explicitTimezone "required" "true"]] = false ∧
    mapsOK X0 [rst "OF" "dateTime" [fctF .explicitTimezone "optional" "false"],
      rst "OFO" "OF" [fctF .explicitTimezone "optional" "true"],
      rst "OFO2" "OFO" [fctF .explicitTimezone "prohibited" "true"]] = false ∧
    mapsOK X0 [rst "OF" "dateTime" [fctF .explicitTimezone "optional" "false"],
      rst "OFR" "OF" [fctF .explicitTimezone "required" "true"],
      rst "OFR1" "OFR" [fctF .explicitTimezone "optional" "true"]] = false := by
  decide +kernel

/-- ibmData/valid/S3_16_2/s3_16_2v01 ("tests restriction facet in intervening union") and v02
("Types derived by restriction from a union type"). -/
theorem xsdtests_s3_16_2_valid :
    let v01 := mapSchema X0 [rst "fltminInclusive" "float" [fct .minInclusive "-12"],
      rst "fltUnionD" "fltminInclusive" [fct .maxInclusive "12"],
      .union (some "fltUnionC") none (some ["fltUnionD"]) [], rst "UnionDerived" "fltUnionC" []]
    let v02 := mapSchema X0 [.union (some "u1") none (some ["string"]) [],
      rst "u2" "u1" [fct .pattern "[0-9][0-9]"], .union (some "u3") none (some ["u2"]) []]
    (["-12.0", "12.0", "1.0", "0.0"].all fun L => validIn X0 v01 "UnionDerived" L) = true ∧
    validIn X0 v02 "u3" "12" = true := by
  decide +kernel

/-- schema_invalid/S3_16_2/s3_16_2si01 – si05: unions in their own transitive membership, directly
or through restriction links ("Cyclicity of union types"). The XML mapping cannot resolve them;
the same cycles built directly as components are caught by the 2.4.1.3 rule. -/
theorem xsdtests_s3_16_2_schema_invalid :
    mapsOK X0 [.union (some "u1") none (some ["u1"]) []] = false ∧
    mapsOK X0 [rst "u1" "u1_base" [], .union (some "u1_base") none (some ["u1"]) []] = false ∧
    mapsOK X0 [rst "u1" "u1_base" [], rst "u1_base" "u1_base_base" [],
      .union (some "u1_base_base") none (some ["string", "integer", "u1"]) []] = false ∧
    mapsOK X0 [rst "u1" "u6" [], rst "u2" "u1" [], .union (some "u3") none (some ["u2"]) [],
      rst "u4" "u3" [], .union (some "u5") none (some ["u4"]) [], rst "u6" "u5" []] = false ∧
    mapsOK X0 [.union (some "u1") none (some ["u6"]) [], .union (some "u2") none (some ["u1"]) [],
      .union (some "u3") none (some ["u2"]) [], .union (some "u4") none (some ["u3"]) [],
      .union (some "u5") none (some ["u4"]) [], .union (some "u6") none (some ["u5"]) []] = false ∧
    -- born-binary components: si01, si02, si05
    unionCycleError (builtinSchema ++ [unionSTD "u1" ["u1"]]) (unionSTD "u1" ["u1"]) = true ∧
    (let u1 : STD := { name := "u1", base := some "u1_base", variety := some .union, memberTypes := ["u1"] }
     unionCycleError (builtinSchema ++ [u1, unionSTD "u1_base" ["u1"]]) (unionSTD "u1_base" ["u1"])) = true ∧
    (let S := builtinSchema ++ [unionSTD "u1" ["u6"], unionSTD "u2" ["u1"], unionSTD "u3" ["u2"],
       unionSTD "u4" ["u3"], unionSTD "u5" ["u4"], unionSTD "u6" ["u5"]]
     (S.componentErrors.map (·.1)).contains "u3") = true ∧
    unionCycleError nestedUnionSchema ((nestedUnionSchema.lookup "outer").getD anySimpleTypeSTD) = false := by
  decide +kernel

/-! ## The overlay rule of Part 1 (Simple Type Restriction (Facets), §3.16.6.4) -/

/-- XSD 1.1 Part 1 §3.16.6.4: "the result of overlaying B with S is the set of facets R for which
all of the following are true: 1 Every facet in S is in R. 2 Every facet in B is in R, unless it is
of the same kind as some facet in S, in which case it is not included in R. 3 Every facet in R is
required by clause 1 or clause 2 above." -/
def overlayPart1 (B S : List Facet) : List Facet :=
  S ++ B.filter fun b => !S.any (·.kind == b.kind)

/-- The facets of one `<restriction>` step as Part 2 maps them: the pattern {value} is "the union
of that pattern facet's {value} and {·R·}" when the base has a pattern facet (4.3.4.2), and the
assertions {value} starts with "the Assertions which appear in the {value} of that assertions
facet" of the base (4.3.13.2). -/
def stepWithInherited (B S : List Facet) : List Facet :=
  S.map fun s => match s with
    | .pattern rs => .pattern (patternValues B ++ rs)
    | .assertions ts => .assertions (assertionValues B ++ ts)
    | x => x

/-- `overlayFacets` (the model's {facets} for a restriction) is, as a set, Part 1's overlay of the
base facets with the step's facets as Part 2 maps them; checked for every built-in restriction
and for steps adding patterns and assertions on top of inherited ones. -/
theorem overlay_agrees_with_part1 :
    let sameSet (l r : List Facet) : Bool := l.all r.contains && r.all l.contains
    let cases : List (List Facet × List Facet) :=
      (ordinaryBuiltins.filterMap fun T => (T.base.bind builtinSchema.lookup).map fun B => (B.facets, T.facets)) ++
      [([.pattern ["a"], .assertions ["x"], .maxLength 5 false], [.pattern ["b"], .assertions ["y"], .maxLength 3 false]),
       ([.pattern ["a"]], [.enumeration [.atom (.string "a".toList)]]),
       ([.whiteSpace .collapse true], [.pattern ["c"], .assertions ["z"]])]
    cases.all (fun (B, S) => sameSet (overlayFacets B S) (overlayPart1 B (stepWithInherited B S))) = true := by
  decide +kernel

/-! ## Review findings restated (NRDFM-37, NRDFM-48) -/

/-- NRDFM-37 (Observation 12): the normative sentence of 3.4.26.1 already implies that the zero
yearMonthDuration has no canonical representation: "The ·canonical mapping· is that of duration
restricted in its range to the ·lexical space·", and duration's canonical form of the zero value,
'PT0S', is not in that lexical space; E.2 gives 'P0M'. -/
theorem yearMonthDuration_zero_restricted_range :
    durationCanonicalMap ⟨0, 0⟩ = "PT0S".toList ∧
    yearMonthDurationLexicalRep "PT0S".toList = false ∧
    yearMonthDurationCanonicalMap ⟨0, 0⟩ = "P0M".toList := by
  decide +kernel

/-- NRDFM-48 (Observation 23): minExclusive = maxExclusive = 5 is allowed in one step
("minExclusive <= maxExclusive"), but the same empty type split over two steps is an error
(maxExclusive valid restriction clause 4, "{value} is less than or equal to the {value} of that
minExclusive"); minInclusive = maxExclusive = 5 is an error in one step. -/
theorem exclusive_bounds_asymmetry :
    mapsOK X0 [rst "e" "integer" [fct .minExclusive "5", fct .maxExclusive "5"]] = true ∧
    validIn X0 (mapSchema X0 [rst "e" "integer" [fct .minExclusive "5", fct .maxExclusive "5"]]) "e" "5" = false ∧
    mapsOK X0 [rst "e1" "integer" [fct .minExclusive "5"], rst "e2" "e1" [fct .maxExclusive "5"]] = false ∧
    mapsOK X0 [rst "e" "integer" [fct .minInclusive "5", fct .maxExclusive "5"]] = false := by
  decide +kernel

/-! ## 5 Conformance (5.1 host languages, 5.2 independent implementations, 5.3 data) -/

/-- 5.2: what an independent implementation does, as the functions the conformance clauses
speak about: the built-in datatypes it supports, the errors it reports for the constraints on
schemas, its datatype-validity verdict on a literal, and (schema-document-aware) its mapping of
the XML representation of simple type definitions to components. -/
structure Implementation where
  supports : String → Bool
  schemaErrors : Schema → List (String × String)
  validate : Schema → STD → Str → Option SimpleValue
  mapXml : List XSimpleType → Except MapError Schema

/-- 5.2 "Implementations claiming minimal conformance ... must do all of the following: 1 Support
all the built-in datatypes defined in this specification. 2 Completely and correctly implement
all of the constraints on schemas defined in this specification. 3 Completely and correctly
implement all of the Validation Rules ..., when checking the datatype validity of literals
against datatypes."  "Completely and correctly" is read as agreeing with the definitions of this
translation: the component constraints (`Schema.componentErrors`) and datatype validity
(`validateLiteralChecked`). -/
def MinimallyConforming (E : ValidationEnv) (I : Implementation) : Prop :=
  (∀ n, n ∈ builtinNames → I.supports n = true) ∧
  (∀ S, I.schemaErrors S = S.componentErrors) ∧
  (∀ S T L, I.validate S T L = validateLiteralChecked E S T L)

/-- 5.2 "Implementations claiming schema-document-aware conformance ... must be minimally
conforming. In addition, they must ... 1 Accept simple type definitions in the form specified in
Datatype components (§4). 2 Completely and correctly implement all of rules governing the XML
representation ... 3 Map the XML representations of simple type definitions to simple type
definition components as specified in the mapping rules": its mapping is `mapSchema`. -/
def SchemaDocumentAware (E : ValidationEnv) (X : XmlEnv) (I : Implementation) : Prop :=
  MinimallyConforming E I ∧ ∀ xs, I.mapXml xs = mapSchema X xs

/-- 5.1 what the document asks of a host language ("these are indicated in the normative text by
the use of the verbs 'must', etc., with the phrase "host language" as the subject"; the Note
lists the most important): the built-in datatypes it makes automatically available, whether it
supports user-defined datatypes and then how it specifies their definition and availability,
and whether it requires conforming implementations to obey all constraints and rules. -/
structure HostLanguage where
  autoAvailable : List String
  supportsUserDefined : Bool
  specifiesUserDefined : Bool
  requiresConstraints : Bool

/-- 5.1 "Host languages should specify that all of the datatypes described here as built-ins are
automatically available"; "If user-defined datatypes are to be supported in the host language,
then the host language must specify how user-defined datatypes are defined and made available for
use"; "host languages must require conforming implementations of the host language to obey all of
the constraints and rules specified here". ("Host languages may specify that additional
datatypes are also made available automatically" is a permission.) -/
def HostLanguage.ok (H : HostLanguage) : Prop :=
  (∀ n, n ∈ builtinNames → n ∈ H.autoAvailable) ∧
  (H.supportsUserDefined = true → H.specifiesUserDefined = true) ∧
  H.requiresConstraints = true

/-- 5.3 "Abstract representations of simple type definitions conform to this specification if
and only if they obey all of the constraints on schemas": the schema has no component error. -/
def AbstractConforms (S : Schema) : Prop := S.componentErrors = []

/-- 5.3 "XML representations of simple type definitions conform to this specification if they
obey all of the applicable rules defined in this specification": the mapping of 4.1.2 succeeds,
which checks the rules of the XML representation and the component constraints of the new
definitions (the Note: this does not guarantee conformance in the context of other components). -/
def XmlConforms (X : XmlEnv) (xs : List XSimpleType) : Prop := mapsOK X xs = true

/-- The reference implementation: the definitions of this translation. -/
def refImplementation (E : ValidationEnv) (X : XmlEnv) : Implementation where
  supports n := builtinNames.contains n
  schemaErrors S := S.componentErrors
  validate := validateLiteralChecked E
  mapXml := mapSchema X

theorem refImplementation_conforming (E : ValidationEnv) (X : XmlEnv) :
    SchemaDocumentAware E X (refImplementation E X) := by
  refine ⟨⟨?_, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => rfl⟩
  intro n h
  simpa [refImplementation] using h

/-- An implementation that does not support one built-in is not minimally conforming. -/
theorem missing_builtin_not_conforming (E : ValidationEnv) (I : Implementation)
    (h : I.supports "integer" = false) : ¬ MinimallyConforming E I := by
  intro ⟨h1, _, _⟩
  have : "integer" ∈ builtinNames := by decide +kernel
  have := h1 _ this
  simp [h] at this

/-- The built-in schema conforms (5.3 abstract representations). -/
theorem builtins_abstract_conform : AbstractConforms builtinSchema := by
  unfold AbstractConforms; decide +kernel

/-- A host language that makes every built-in available, supports no user-defined types and
requires conformance meets the constraints. -/
theorem host_language_example :
    HostLanguage.ok ⟨builtinNames, false, false, true⟩ :=
  ⟨fun _ h => h, fun h => absurd h (by decide), rfl⟩

end Owl2Verify.SemWeb.Full.XsdDatatypes
