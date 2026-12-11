import Owl2Verify.SemWeb.Full.XsdDatatypes.Facets

/-!
# XSD 1.1 Part 2 — the built-in datatypes (3.2, 3.4, 4.1.6, Appendix F)

The 49 built-in Simple Type Definitions (2 special, 19 primitive, 28 ordinary), their
derivation hierarchy, their {facets} as listed in 3.4, and checks: the fundamental facets
computed by the rules of 4.2 agree with the table F.1; every built-in restriction satisfies the
constraints of 4.3; the hierarchy is acyclic and reaches anySimpleType; precisionDecimal is not
a built-in datatype of XSD 1.1.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-- The name of a primitive (3.2). -/
def Primitive.name : Primitive → String
  | .string => "string" | .boolean => "boolean" | .decimal => "decimal" | .float => "float"
  | .double => "double" | .duration => "duration" | .dt .dateTime => "dateTime"
  | .dt .time => "time" | .dt .date => "date" | .dt .gYearMonth => "gYearMonth"
  | .dt .gYear => "gYear" | .dt .gMonthDay => "gMonthDay" | .dt .gDay => "gDay"
  | .dt .gMonth => "gMonth" | .hexBinary => "hexBinary" | .base64Binary => "base64Binary"
  | .anyURI => "anyURI" | .QName => "QName" | .NOTATION => "NOTATION"

/-- 4.1.6 the Simple Type Definition of anySimpleType: "{base type definition} anyType ...
{facets} The empty set ... {variety} absent". -/
def anySimpleTypeSTD : STD := { name := "anySimpleType", base := none, variety := none }

/-- 4.1.6 anyAtomicType: "{base type definition} anySimpleType ... {variety} atomic
{primitive type definition} absent". -/
def anyAtomicTypeSTD : STD := { name := "anyAtomicType", base := some "anySimpleType", variety := some .atomic }

/-- 4.1.6 "Simple Type Definition corresponding to the built-in primitive datatypes": base
anyAtomicType, variety atomic, primitive itself, "{facets} a whiteSpace facet with {value} =
collapse and {fixed} = true in all cases except string, which has {value} = preserve and {fixed}
= false". -/
def primitiveSTD (p : Primitive) : STD :=
  { name := p.name, base := some "anyAtomicType", variety := some .atomic, primitive := some p,
    facets := if p = .string then [.whiteSpace .preserve false] else [.whiteSpace .collapse true] }

/-- An atomic ordinary built-in with its base and its {facets} as listed in 3.4. -/
def ordinarySTD (name base : String) (p : Primitive) (facets : List Facet) : STD :=
  { name, base := some base, variety := some .atomic, primitive := some p, facets }

/-- An integer-family built-in (3.4.13–3.4.25): "fractionDigits = 0 (fixed), whiteSpace =
collapse (fixed), pattern = [\-+]?[0-9]+" plus bounds. -/
def integerSTD (name base : String) (bounds : List Facet) : STD :=
  ordinarySTD name base .decimal
    ([.fractionDigits 0 true, .whiteSpace .collapse true, .pattern ["[\\-+]?[0-9]+"]] ++ bounds)

/-- The NCName pattern '\i\c* ∩ [\i-[:]][\c-[:]]*' as a set of two regular expressions (pattern
valid requires every member to match, which is the intersection). -/
def ncNamePattern : Facet := .pattern ["\\i\\c*", "[\\i-[:]][\\c-[:]]*"]

/-- 3.4.5 / 3.4.10 / 3.4.12 the list built-ins are restrictions of anonymous list types: "an
anonymous list type is defined, whose ·item type· is NMTOKEN; this is the ·base type· of
NMTOKENS, which restricts its value space to lists with at least one item". -/
def listBuiltin (name item : String) : List STD :=
  [listSTD ("#anon-" ++ name) item,
   { name, base := some ("#anon-" ++ name), variety := some .list, itemType := some item,
     facets := [.minLength 1 false, .whiteSpace .collapse false] }]

/-- 3.4 the ordinary built-ins with their {facets} as listed there. -/
def ordinaryBuiltins : List STD :=
  [ ordinarySTD "normalizedString" "string" .string [.whiteSpace .replace false],
    ordinarySTD "token" "normalizedString" .string [.whiteSpace .collapse false],
    ordinarySTD "language" "token" .string
      [.pattern ["[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*"], .whiteSpace .collapse false],
    ordinarySTD "NMTOKEN" "token" .string [.pattern ["\\c+"], .whiteSpace .collapse false],
    ordinarySTD "Name" "token" .string [.pattern ["\\i\\c*"], .whiteSpace .collapse false],
    ordinarySTD "NCName" "Name" .string [ncNamePattern, .whiteSpace .collapse false],
    ordinarySTD "ID" "NCName" .string [ncNamePattern, .whiteSpace .collapse false],
    ordinarySTD "IDREF" "NCName" .string [ncNamePattern, .whiteSpace .collapse false],
    ordinarySTD "ENTITY" "NCName" .string [ncNamePattern, .whiteSpace .collapse false],
    integerSTD "integer" "decimal" [],
    integerSTD "nonPositiveInteger" "integer" [.maxInclusive (.decimal 0) false],
    integerSTD "negativeInteger" "nonPositiveInteger" [.maxInclusive (.decimal (-1)) false],
    integerSTD "long" "integer"
      [.maxInclusive (.decimal 9223372036854775807) false, .minInclusive (.decimal (-9223372036854775808)) false],
    integerSTD "int" "long" [.maxInclusive (.decimal 2147483647) false, .minInclusive (.decimal (-2147483648)) false],
    integerSTD "short" "int" [.maxInclusive (.decimal 32767) false, .minInclusive (.decimal (-32768)) false],
    integerSTD "byte" "short" [.maxInclusive (.decimal 127) false, .minInclusive (.decimal (-128)) false],
    integerSTD "nonNegativeInteger" "integer" [.minInclusive (.decimal 0) false],
    integerSTD "unsignedLong" "nonNegativeInteger"
      [.maxInclusive (.decimal 18446744073709551615) false, .minInclusive (.decimal 0) false],
    integerSTD "unsignedInt" "unsignedLong" [.maxInclusive (.decimal 4294967295) false, .minInclusive (.decimal 0) false],
    integerSTD "unsignedShort" "unsignedInt" [.maxInclusive (.decimal 65535) false, .minInclusive (.decimal 0) false],
    integerSTD "unsignedByte" "unsignedShort" [.maxInclusive (.decimal 255) false, .minInclusive (.decimal 0) false],
    integerSTD "positiveInteger" "nonNegativeInteger" [.minInclusive (.decimal 1) false],
    ordinarySTD "yearMonthDuration" "duration" .duration [.whiteSpace .collapse true, .pattern ["[^DT]*"]],
    ordinarySTD "dayTimeDuration" "duration" .duration [.whiteSpace .collapse true, .pattern ["[^YM]*(T.*)?"]],
    ordinarySTD "dateTimeStamp" "dateTime" (.dt .dateTime)
      [.whiteSpace .collapse true, .explicitTimezone .required true] ] ++
  listBuiltin "NMTOKENS" "NMTOKEN" ++ listBuiltin "IDREFS" "IDREF" ++ listBuiltin "ENTITIES" "ENTITY"

/-- 4.1.6 "Simple type definitions for all the built-in primitive datatypes ... are present by
definition in every schema", and likewise the ordinary ones. -/
def builtinSchema : Schema :=
  [anySimpleTypeSTD, anyAtomicTypeSTD] ++ Primitive.all.map primitiveSTD ++ ordinaryBuiltins

/-- The named built-ins (anonymous list bases excluded). -/
def builtinNames : List String :=
  (builtinSchema.map (·.name)).filter fun n => !n.startsWith "#"

/-- There are 49 named built-in datatypes (2 special, 19 primitive, 28 ordinary), and their
names are distinct. -/
theorem builtin_count : builtinNames.length = 49 ∧ (builtinSchema.map (·.name)).Nodup := by
  decide +kernel

/-- precisionDecimal (an XSD 1.1 draft datatype) is not a built-in of the Recommendation;
2.4.2: "Processors may, for example, support the floating-point decimal datatype specified in
[Precision Decimal]" (as an ·implementation-defined· primitive). -/
theorem precisionDecimal_not_builtin : builtinNames.contains "precisionDecimal" = false := by
  decide +kernel

/-- The chain of {base type definition}s of a definition (fuel 32). -/
def ancestors (S : Schema) : Nat → String → List String
  | 0, _ => []
  | f + 1, n => match (S.lookup n).bind (·.base) with
    | some b => b :: ancestors S f b
    | none => []

/-- 4.1.6 "The definition of anySimpleType is the root of the Simple Type Definition hierarchy
... the other simple type definitions ... all eventually trace back to it via their {base type
definition} properties": every built-in other than anySimpleType has it among its ancestors, and
no built-in is its own ancestor (the hierarchy is acyclic). -/
theorem builtin_hierarchy_rooted_acyclic :
    builtinSchema.all (fun T => T.name == "anySimpleType" ||
      ((ancestors builtinSchema 32 T.name).contains "anySimpleType" &&
       !(ancestors builtinSchema 32 T.name).contains T.name)) = true := by
  decide +kernel

/-- 4.1.6 {primitive type definition} of an ordinary atomic built-in is "the {primitive type
definition} of the {base type definition}", and every primitive has base anyAtomicType. -/
theorem builtin_primitive_inherited :
    builtinSchema.all (fun T => match T.variety, T.base.bind builtinSchema.lookup with
      | some .atomic, some B => T.isPrimitive || B.name == "anyAtomicType" || T.primitive == B.primitive
      | _, _ => true) = true := by
  decide +kernel

/-- F.1 the table of fundamental facets for each built-in, by name. -/
def tableF1 : List (String × FundamentalFacets) :=
  (Primitive.all.map fun p => (p.name, p.fundamentalFacets)) ++
  ([ "normalizedString", "token", "language", "IDREFS", "ENTITIES", "NMTOKEN", "NMTOKENS", "Name",
     "NCName", "ID", "IDREF", "ENTITY"].map fun n => (n, ⟨.false_, false, .countablyInfinite, false⟩)) ++
  ([ "integer", "nonPositiveInteger", "negativeInteger", "nonNegativeInteger", "positiveInteger"].map
      fun n => (n, ⟨.total, false, .countablyInfinite, true⟩)) ++
  ([ "long", "int", "short", "byte", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte"].map
      fun n => (n, ⟨.total, true, .finite, true⟩)) ++
  ([ "yearMonthDuration", "dayTimeDuration", "dateTimeStamp"].map
      fun n => (n, ⟨.partial_, false, .countablyInfinite, false⟩))

/-- Appendix F.1 agrees with the rules of 4.2: for every built-in except the two special ones,
the fundamental facets computed by 4.2.1.1–4.2.4.1 are those of the table. -/
theorem fundamental_facets_match_F1 :
    tableF1.length = 47 ∧
    tableF1.all (fun (n, ff) => match builtinSchema.lookup n with
      | some T => fundamentalFacets builtinSchema 32 T == some ff
      | none => false) = true := by
  decide +kernel

/-- Every built-in ordinary atomic restriction satisfies the constraints of 4.1.5 and 4.3
relative to its base (taking the listed {facets} as the facets of the step). -/
theorem builtin_restrictions_valid :
    ordinaryBuiltins.all (fun T => match T.base.bind builtinSchema.lookup with
      | some B => B.variety != some .atomic || B.primitive.isNone ||
          (restrictSTD B T.name T.facets).2.isEmpty
      | none => false) = true := by
  decide +kernel

/-! ## Datatype validation examples -/

/-- A validation environment for the examples: ASCII Unicode parameters, the XML Schema
namespace bound to 'xs', no notations, and an XPath evaluator that knows nothing. -/
def exampleEnv : ValidationEnv where
  unicode := asciiParams
  namespaces := ⟨fun p => if p == "xs".toList then some "http://www.w3.org/2001/XMLSchema".toList else none, none, true⟩
  declaredNotations := fun _ => false
  xpath := fun _ _ => none

/-- Validate a literal against a named type of a schema. -/
def validateIn (S : Schema) (n : String) (L : String) : Option SimpleValue :=
  match S.lookup n with
  | some T => validateLiteral exampleEnv S T L.toList
  | none => none

/-- Built-in validation: integers and their bounds, whitespace collapse, booleans, the byte
range, negative zero for float. -/
theorem builtin_validation_examples :
    validateIn builtinSchema "integer" " +2 " = some (.atom (.decimal 2)) ∧
    validateIn builtinSchema "byte" "+2" = some (.atom (.decimal 2)) ∧
    validateIn builtinSchema "decimal" "+2" = some (.atom (.decimal 2)) ∧
    validateIn builtinSchema "byte" "128" = none ∧
    validateIn builtinSchema "integer" "1.0" = none ∧
    validateIn builtinSchema "decimal" "1.0" = some (.atom (.decimal 1)) ∧
    validateIn builtinSchema "nonNegativeInteger" "-0" = some (.atom (.decimal 0)) ∧
    validateIn builtinSchema "positiveInteger" "0" = none ∧
    validateIn builtinSchema "boolean" " true" = some (.atom (.boolean true)) ∧
    validateIn builtinSchema "float" "-0" = some (.atom (.float .negativeZero)) ∧
    validateIn builtinSchema "token" "  a   b " = some (.atom (.string "a b".toList)) ∧
    validateIn builtinSchema "normalizedString" "a\tb" = some (.atom (.string "a b".toList)) ∧
    validateIn builtinSchema "string" "a\tb" = some (.atom (.string "a\tb".toList)) := by
  decide +kernel

/-- Date/time built-ins: dateTimeStamp requires a time zone offset (explicitTimezone =
required); the derived durations use their patterns. -/
theorem builtin_datetime_validation :
    (validateIn builtinSchema "dateTimeStamp" "2000-01-01T00:00:00").isNone = true ∧
    (validateIn builtinSchema "dateTimeStamp" "2000-01-01T00:00:00Z").isSome = true ∧
    (validateIn builtinSchema "dateTime" "2000-01-01T00:00:00").isSome = true ∧
    (validateIn builtinSchema "yearMonthDuration" "P1Y2M").isSome = true ∧
    (validateIn builtinSchema "yearMonthDuration" "P1D").isNone = true ∧
    (validateIn builtinSchema "dayTimeDuration" "P1DT2H").isSome = true ∧
    (validateIn builtinSchema "dayTimeDuration" "P1M").isNone = true := by
  decide +kernel

/-- List built-ins: NMTOKENS needs at least one item (minLength = 1). -/
theorem builtin_list_validation :
    validateIn builtinSchema "NMTOKENS" " a b  c " =
      some (.list [.string "a".toList, .string "b".toList, .string "c".toList]) ∧
    validateIn builtinSchema "NMTOKENS" "   " = none ∧
    validateIn builtinSchema "IDREFS" "a 1b" = none := by
  decide +kernel

/-- 2.4.1.2 myRestrictedList: a list of integer restricted by the pattern '123 (\d+\s)*456'
(the pattern applies to the whole list literal); the three example instances are valid. -/
def listExampleSchema : Schema :=
  builtinSchema ++
  [listSTD "myList" "integer",
   (restrictSTD (listSTD "myList" "integer") "myRestrictedList" [.pattern ["123 (\\d+\\s)*456"]]).1]

theorem list_pattern_example :
    (validateIn listExampleSchema "myRestrictedList" "123 456").isSome = true ∧
    (validateIn listExampleSchema "myRestrictedList" "123 987 456").isSome = true ∧
    (validateIn listExampleSchema "myRestrictedList" "123 987 567 456").isSome = true ∧
    (validateIn listExampleSchema "myRestrictedList" "123 987").isNone = true ∧
    (restrictSTD (listSTD "myList" "integer") "myRestrictedList" [.pattern ["123 (\\d+\\s)*456"]]).2 = [] := by
  decide +kernel

/-- 2.4.1.3 the 'size' union of integer and string: "the first instance of the <size> element
validates correctly as an integer (§3.4.13), the second and third as string (§3.3.1)" (the third
uses xsi:type, i.e. validation against string directly). -/
def sizeSchema : Schema :=
  let int := (builtinSchema.lookup "integer").getD anySimpleTypeSTD
  let str := (builtinSchema.lookup "string").getD anySimpleTypeSTD
  builtinSchema ++
  [(restrictSTD int "#sizeInt" []).1, (restrictSTD str "#sizeStr" []).1,
   unionSTD "size" ["#sizeInt", "#sizeStr"]]

theorem union_size_example :
    validateIn sizeSchema "size" "1" = some (.atom (.decimal 1)) ∧
    validateIn sizeSchema "size" "large" = some (.atom (.string "large".toList)) ∧
    validateIn sizeSchema "string" "1" = some (.atom (.string "1".toList)) := by
  decide +kernel

/-- 4.1.2 the font-size union: "an integer between 8 and 72, or with one of the tokens "small",
"medium" or "large"". -/
def fontSchema : Schema :=
  let posInt := (builtinSchema.lookup "positiveInteger").getD anySimpleTypeSTD
  let nmtoken := (builtinSchema.lookup "NMTOKEN").getD anySimpleTypeSTD
  builtinSchema ++
  [(restrictSTD posInt "#fontInt" [.minInclusive (.decimal 8) false, .maxInclusive (.decimal 72) false]).1,
   (restrictSTD nmtoken "#fontTok" [.enumeration [.atom (.string "small".toList),
      .atom (.string "medium".toList), .atom (.string "large".toList)]]).1,
   unionSTD "fontSize" ["#fontInt", "#fontTok"]]

theorem union_font_size_example :
    validateIn fontSchema "fontSize" "large" = some (.atom (.string "large".toList)) ∧
    validateIn fontSchema "fontSize" "12" = some (.atom (.decimal 12)) ∧
    validateIn fontSchema "fontSize" "7" = none ∧
    validateIn fontSchema "fontSize" "huge" = none ∧
    (fontSchema.lookup "fontSize").bind (fundamentalFacets fontSchema 32) =
      some ⟨.partial_, false, .countablyInfinite, false⟩ := by
  decide +kernel

/-- 4.3 constraints on restriction steps: a few violations. -/
theorem restriction_errors_examples :
    let int := (builtinSchema.lookup "integer").getD anySimpleTypeSTD
    let byte := (builtinSchema.lookup "byte").getD anySimpleTypeSTD
    let str := (builtinSchema.lookup "string").getD anySimpleTypeSTD
    let dts := (builtinSchema.lookup "dateTimeStamp").getD anySimpleTypeSTD
    -- maxInclusive valid restriction 1: 200 > byte's maxInclusive 127
    (restrictSTD byte "b2" [.maxInclusive (.decimal 200) false]).2 ≠ [] ∧
    -- fixed fractionDigits of integer cannot be changed
    (restrictSTD int "i2" [.fractionDigits 2 false]).2 ≠ [] ∧
    -- maxInclusive and maxExclusive in the same step
    (restrictSTD int "i3" [.maxInclusive (.decimal 5) false, .maxExclusive (.decimal 6) false]).2 ≠ [] ∧
    -- minLength <= maxLength
    (restrictSTD str "s2" [.minLength 5 false, .maxLength 3 false]).2 ≠ [] ∧
    -- totalDigits is not applicable to string
    (restrictSTD str "s3" [.totalDigits 3 false]).2 ≠ [] ∧
    -- timezone valid restriction
    (restrictSTD dts "d2" [.explicitTimezone .optional false]).2 ≠ [] ∧
    -- a good restriction
    (restrictSTD int "i4" [.minInclusive (.decimal 8) false, .maxInclusive (.decimal 72) false]).2 = [] := by
  decide +kernel

/-- 3.4.26.2 "The lexical space of yearMonthDuration consists of strings which match the regular
expression '-?P((([0-9]+Y)([0-9]+M)?)|([0-9]+M))' or the expression '-?P[0-9]+(Y([0-9]+M)?|M)',
but the formal definition ... uses ... '[^DT]*'", and 3.4.27.2 "'[^YM]*[DT].*'" vs the facet
'[^YM]*(T.*)?': on sample duration literals, [42] / [43] and the expressions agree. -/
theorem derived_duration_patterns_agree :
    (["P1Y", "-P2Y3M", "P5M", "P1D", "PT1H", "-P1DT2M", "P1Y2D", "P1MT1H", "PT1.5S", "P1Y1M1DT1H1M1S"].all fun s =>
      let l := s.toList
      let ym := yearMonthDurationLexicalRep l
      let dt := dayTimeDurationLexicalRep l
      durationLexicalRep l &&
      (ym == regexMatches asciiParams "-?P((([0-9]+Y)([0-9]+M)?)|([0-9]+M))" l) &&
      (ym == regexMatches asciiParams "-?P[0-9]+(Y([0-9]+M)?|M)" l) &&
      (ym == regexMatches asciiParams "[^DT]*" l) &&
      (dt == regexMatches asciiParams "[^YM]*[DT].*" l) &&
      (dt == regexMatches asciiParams "[^YM]*(T.*)?" l)) = true := by
  decide +kernel

/-! ## 5.4 partial implementation of infinite datatypes: the minimal limits -/

/-- 5.4 "must support decimal values whose absolute value can be expressed as i / 10^k, where i
and k are nonnegative integers such that i < 10^16 and k ≤ 16". -/
def minimalDecimalSupported (q : Rat) : Bool := totalDigitsValid 16 q

/-- 5.4 "must support nonnegative ·year· values less than 10000". -/
def minimalYearSupported (y : Int) : Bool := 0 ≤ y && y < 10000

/-- 5.4 "must support ·second· values to milliseconds (i.e. those expressible with three
fraction digits)". -/
def minimalSecondSupported (s : Rat) : Bool := fractionDigitsValid 3 s

/-- 5.4 "fractional-second duration values to milliseconds" and "·months· values in the range
−119999 to 119999 months ... and ·seconds· values in the range −31622400 to 31622400 seconds". -/
def minimalDurationSupported (d : Duration) : Bool :=
  fractionDigitsValid 3 d.seconds && -119999 ≤ d.months && d.months ≤ 119999 &&
    -31622400 ≤ d.seconds && d.seconds ≤ 31622400

theorem minimal_limits_examples :
    minimalDecimalSupported ((9999999999999999 : Rat) / 10000000000000000) = true ∧
    minimalDecimalSupported 10000000000000000 = false ∧
    minimalYearSupported 9999 = true ∧ minimalYearSupported 10000 = false ∧
    minimalSecondSupported ((1234 : Rat) / 1000) = true ∧ minimalSecondSupported ((1 : Rat) / 10000) = false ∧
    minimalDurationSupported (du "P9999Y11M") = true ∧ minimalDurationSupported (du "P10000Y") = false ∧
    minimalDurationSupported (du "P366D") = true ∧ minimalDurationSupported (du "P367D") = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
