# XPath and XQuery Functions and Operators 3.1: Lean translation coverage

## Documents

- XPath and XQuery Functions and Operators 3.1, W3C Recommendation 21 March 2017,
  https://www.w3.org/TR/xpath-functions-31/ (the translated text).
- Errata for F&O 3.1, https://www.w3.org/XML/2017/qt-errata/xpath-functions-31-errata.html
  (draft of 13 October 2017, "must not be considered normative"). It has two entries:
  - FO31.E1 (substantive): the fn:exists example is replaced by `let $break := <br/> return
    fn:exists($break)`. fn:exists is outside the scope below; recorded, nothing to translate.
  - FO31.E2 (editorial): the Properties section is missing for fn:boolean and many op: functions;
    it adds to §1.7.4 "Where the properties of a function are not explicitly listed, the function
    is deterministic, context-independent, and focus-independent". The translation is consistent
    with it: every function is a pure Lean function, and the context it depends on (implicit
    timezone, collations, static base URI, namespaces) is an explicit argument.
- Used to fix the scope: SPARQL 1.1 Query Language §17 (operator mapping table and function
  sections), https://www.w3.org/TR/sparql11-query/ ; RIF Datatypes and Built-Ins 1.0 (second
  edition), https://www.w3.org/TR/rif-dtb/ . SPARQL 1.2 refers to F&O 3.1 for the same set
  (ADJUST maps to fn:adjust-dateTime-to-timezone); SHACL refers to none of these functions
  directly; the SWRL built-ins add math:pow/sin/cos/tan, round-half-to-even, normalize-space,
  translate, tokenize, the g*-equal operators, resolve-uri and the dateTime constructor.
- Used as referenced text: XML Schema Part 2 Datatypes Second Edition (XSD 1.0), Appendix E
  (adding durations to dateTimes) and §3.2.7.4 (order of dateTime values); the XSD 1.1 lexical
  mappings and canonical maps called from §19.

Scope. The functions and operators the four specifications use: §4.2–4.4 numeric operators,
comparisons and rounding; §4.8.6–4.8.10 math:pow, sin, cos, tan; §5.2–5.6 string functions;
§6 URI functions; §7 Boolean functions; §8 durations; §9 dates and times; the sequence functions
behind the RIF list built-ins (§14.1.5–14.1.8, §14.2.1–14.2.2, §14.4.1, string-join); §19
casting (with §18.1 constructors, which are casts). Not in scope: nodes, maps, arrays, higher-order
functions, analyze-string, formatting functions, fn:exists/empty, deep-equal (only its atomic case,
used by distinct-values, is translated), op:union/intersect/except on nodes (RIF's func:union etc.
are RIF list functions, not these operators).

Lean files: `Owl2Verify/SemWeb/Full/XpathFunctions.lean` and the parts `Core`, `Numeric`,
`Lexical`, `DateTime`, `ToString`, `Strings`, `Regex`, `RegexEngine`, `Sequences`, `Casting`,
`CastingExamples` in `Owl2Verify/SemWeb/Full/XpathFunctions/`. No other `Owl2Verify/SemWeb/Full/`
module is imported. Small definitions were copied in spirit from
`Owl2Verify/SemWeb/Full/XsdDatatypes*` (the seven-property record, days in month, the Appendix E
addition and the time-line normalisation), re-typed in this namespace.

## Summary

- 154 items: 129 full, 2 simplified, 22 parameter, 0 omitted, 1 informative.
- 5,260 lines of Lean in 12 part files and the top file; about 95 theorems, 0 `example`s. Every example printed in an
  in-scope section is a conjunct of one of the theorems (about 650 conjuncts in all), proved by
  `decide +kernel` or `decide`.
- The three most important limits:
  1. Floating-point arithmetic, the math functions, Unicode case mappings, collations other than
     the codepoint collation and the regular-expression matcher are parameters. Their examples are
     checked with simple stand-ins (exact arithmetic, ASCII case mapping, a test collation, a small
     backtracking regex engine), not with real IEEE 754, Unicode or UCA tables.
  2. The operations of the main functions use unbounded values. The errors an implementation raises
     when it runs out of range or precision (FOAR0002, FODT0001, FODT0002) are translated in a
     separate layer (`Limits`) whose limits are parameters; the other functions do not apply it.
  3. Atomization and nodes are parameters, not modelled. A cast to a user-defined type gives the
     nearest built-in type as annotation, and casting to a union type with list members in the
     string case is not translated.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.7.4, Errata E2 | Function properties | (all functions) | simplified | Context passed as arguments; properties not represented |
| Errata E1 | fn:exists example | — | informative | the erratum corrects an incomplete example of fn:exists; it states no requirement |
| 2 | Error codes used | `FOError`, `Res` | full | FOAR, FOCA, FOCH, FODT, FONS0005, FORG, FORX, XPTY0004, XPST0080, XPDY0002 |
| 4.1 | Numeric types, subtype substitution | `NumV`, `AV.toNum?` | full | |
| 4.2 | Type promotion | `NumV.promote`, `promotePair` | full | Decimal rounded once to the target |
| 4.2 | Float/double arithmetic, rounding | `FloatModel`, `FVal.add/sub/mul/div/mod` | parameter | IEEE special values transcribed from the Notes |
| 4.2 | Overflow/underflow for integer/decimal | `Limits`, `Limits.num`, `Limits.apply`, `IntMode`, `limit_examples`, `unlimited_apply` | parameter | xs:decimal overflow raises FOAR0002 and underflow gives 0.0; xs:integer outside the representable range raises FOAR0002 or wraps (the two options of the text); what is representable is the implementation-defined `Limits`; float and double overflow and underflow are the rounding of `FloatModel` |
| 4.2.1 | op:numeric-add | `numericAdd` | full | |
| 4.2.2 | op:numeric-subtract | `numericSubtract` | full | |
| 4.2.3 | op:numeric-multiply | `numericMultiply` | full | |
| 4.2.4 | op:numeric-divide | `numericDivide` | full | FOAR0001; decimal precision via `DecimalModel` |
| 4.2.5 | op:numeric-integer-divide | `numericIntegerDivide`, `idivSpec` | full | All 9 examples; see Observation 2 |
| 4.2.6 | op:numeric-mod | `numericMod` | full | |
| 4.2.7 | op:numeric-unary-plus | `numericUnaryPlus` | full | |
| 4.2.8 | op:numeric-unary-minus | `numericUnaryMinus` | full | |
| 4.3.1 | op:numeric-equal | `numericEqual` | full | NaN, ±0 |
| 4.3.2 | op:numeric-less-than | `numericLessThan` | full | |
| 4.3.3 | op:numeric-greater-than | `numericGreaterThan` | full | |
| 4.4.1 | fn:abs | `fnAbs` | full | |
| 4.4.2 | fn:ceiling | `fnCeiling` | full | |
| 4.4.3 | fn:floor | `fnFloor` | full | |
| 4.4.4 | fn:round with precision | `fnRound`, `roundHalfUp` | full | |
| 4.4.5 | fn:round-half-to-even | `fnRoundHalfToEven` | full | |
| 4.8.6 | math:pow | `mathPow` | parameter | `pown`/`pow` of the float model; integer-exponent examples checked |
| 4.8.8 | math:sin | `mathSin` | parameter | Special-value examples checked |
| 4.8.9 | math:cos | `mathCos` | parameter | See Observation 1 |
| 4.8.10 | math:tan | `mathTan` | parameter | |
| 5.2.1 | fn:codepoints-to-string | `codepointsToString`, `xml10Char` | full | XML Char production as argument |
| 5.2.2 | fn:string-to-codepoints | `stringToCodepoints` | full | |
| 5.3.1 | Collations in general | `Collation` | parameter | |
| 5.3.2 | Unicode codepoint collation | `codepointCompare`, `codepointCollation` | full | |
| 5.3.3 | UCA-based collations | `blankedPrimary` (test stand-in) | parameter | Stand-in used for the examples only |
| 5.3.4 | HTML ASCII case-insensitive collation | `htmlAsciiUri`, `htmlAsciiCollation`, `asciiFold`, `htmlCtx`, `html_collation_examples` | full | the URI is recognised; equality matches codepoint for codepoint with A-Z and a-z identified; ordering (implementation-defined in the text) is the codepoint order of the folded strings; each codepoint is a collation unit |
| 5.3.5 | Choosing a collation | `chooseCollation`, `chooseCollationR`, `StrCtx`, `choose_collation_relative` | parameter | rules 1 and 2 exact; a relative collation URI is resolved against the static base URI with FOCH0002 when it cannot be resolved; resolution is the parameter `UriParams` |
| 5.3.6 | fn:compare | `fnCompare` | full | |
| 5.3.7 | fn:codepoint-equal | `codepointEqual` | full | |
| 5.4.1 | fn:concat | `fnConcat` | full | |
| 5.4.2 | fn:string-join | `stringJoin` | full | |
| 5.4.3 | fn:substring | `fnSubstring` | full | Double arguments, NaN and INF examples |
| 5.4.4 | fn:string-length | `stringLength`, `stringLength0`, `Focus`, `zero_arg_examples` | parameter | the zero-argument form is fn:string-length(fn:string(.)) with XPDY0002 for an absent context item; the string value of the context item is the field `Focus.contextItemString` |
| 5.4.5 | fn:normalize-space | `normalizeSpace`, `normalizeSpace0`, `Focus`, `zero_arg_examples` | parameter | as for fn:string-length: the context item string value is the field of `Focus` |
| 5.4.7 | fn:upper-case | `upperCase`, `CaseMap` | parameter | ASCII stand-in for tests |
| 5.4.8 | fn:lower-case | `lowerCase`, `CaseMap` | parameter | |
| 5.4.9 | fn:translate | `translate` | full | |
| 5.5 | Collation units, match, minimal match | `unitMatch`, `minimalMatch`, `substringSetup` | full | UTS #10 DS2/DS4 over the collation's units; FOCH0004 |
| 5.5.1 | fn:contains | `fnContains` | full | |
| 5.5.2 | fn:starts-with | `fnStartsWith` | full | |
| 5.5.3 | fn:ends-with | `fnEndsWith` | full | |
| 5.5.4 | fn:substring-before | `substringBefore` | full | |
| 5.5.5 | fn:substring-after | `substringAfter` | full | |
| 5.6.1 | Regular expression syntax and matching | `RegexEngine` | parameter | Test engine `testEngineF` covers a subset |
| 5.6.1.3 | Capturing groups and their numbering | `RMatch`, `group_numbering_examples` | parameter | Example checked with the test engine |
| 5.6.1.4 | Back-references and their validity | `backrefNumber`, `parseRegex` | parameter | Test engine implements the rule |
| 5.6.2 | Flags: letters, repetition, FORX0001 | `parseFlags` | full | |
| 5.6.2 | q flag: escaping, disables s/m/x | `quotePattern`, `Flags.effective` | full | |
| 5.6.2 | x flag: whitespace removal outside classes | `stripWhitespace` | full | |
| 5.6.2 | s, m, i semantics | `mt` (test engine) | parameter | ASCII case variants in the test engine |
| 5.6.3 | fn:matches | `fnMatches` | full | FORX0001/0002 |
| 5.6.4 | fn:replace, replacement syntax | `fnReplace`, `parseReplacement`, `expandVar` | full | FORX0003, FORX0004, rules 1–4 for $N |
| 5.6.5 | fn:tokenize (1, 2, 3 arguments) | `fnTokenize`, `fnTokenize1` | full | |
| 6.1 | fn:resolve-uri | `resolveUri`, `UriParams` | parameter | RFC 3986 resolution as argument; FONS0005, FORG0002, FORG0009 transcribed |
| 6.2 | fn:encode-for-uri | `encodeForUri` | full | UTF-8, upper-case hex |
| 6.3 | fn:iri-to-uri | `iriToUri` | full | |
| 6.4 | fn:escape-html-uri | `escapeHtmlUri` | full | |
| 7.1.1 | fn:true | `fnTrue` | full | |
| 7.1.2 | fn:false | `fnFalse` | full | |
| 7.2.1 | op:boolean-equal | `booleanEqual` | full | |
| 7.2.2 | op:boolean-less-than | `booleanLessThan` | full | |
| 7.2.3 | op:boolean-greater-than | `booleanGreaterThan` | full | |
| 7.3.1 | fn:boolean | `fnBoolean` | full | FORG0006 |
| 7.3.2 | fn:not | `fnNot` | full | |
| 8.2.1 | op:yearMonthDuration-less-than | `yearMonthDurationLessThan` | full | |
| 8.2.2 | op:yearMonthDuration-greater-than | `yearMonthDurationGreaterThan` | full | |
| 8.2.3 | op:dayTimeDuration-less-than | `dayTimeDurationLessThan` | full | |
| 8.2.4 | op:dayTimeDuration-greater-than | `dayTimeDurationGreaterThan` | full | |
| 8.2.5 | op:duration-equal | `durationEqual` | full | |
| 8.3.1 | fn:years-from-duration | `yearsFromDuration` | full | |
| 8.3.2 | fn:months-from-duration | `monthsFromDuration` | full | |
| 8.3.3 | fn:days-from-duration | `daysFromDuration` | full | |
| 8.3.4 | fn:hours-from-duration | `hoursFromDuration` | full | |
| 8.3.5 | fn:minutes-from-duration | `minutesFromDuration` | full | |
| 8.3.6 | fn:seconds-from-duration | `secondsFromDuration` | full | |
| 8.4.1 | op:add-yearMonthDurations | `addYearMonthDurations` | full | |
| 8.4.2 | op:subtract-yearMonthDurations | `subtractYearMonthDurations` | full | |
| 8.4.3 | op:multiply-yearMonthDuration | `multiplyYearMonthDuration` | full | FOCA0005, zero, INF overflow; see Observation 4 |
| 8.4.4 | op:divide-yearMonthDuration | `divideYearMonthDuration` | full | |
| 8.4.5 | op:divide-yearMonthDuration-by-yearMonthDuration | `divideYearMonthDurationByYearMonthDuration` | full | |
| 8.4.6 | op:add-dayTimeDurations | `addDayTimeDurations` | full | |
| 8.4.7 | op:subtract-dayTimeDurations | `subtractDayTimeDurations` | full | |
| 8.4.8 | op:multiply-dayTimeDuration | `multiplyDayTimeDuration` | full | |
| 8.4.9 | op:divide-dayTimeDuration | `divideDayTimeDuration` | full | See Observation 3 |
| 8.4.10 | op:divide-dayTimeDuration-by-dayTimeDuration | `divideDayTimeDurationByDayTimeDuration` | full | Returns a decimal; see Observation 3 |
| 9.1.1, 9.7.1 | Limits and precision | `Limits`, `Limits.duration`, `Limits.dateTime`, `Limits.SupportsMinimum`, `limit_examples`, `unlimited_supportsMinimum` | parameter | FODT0001 on date/time overflow, 00:00:00 on time underflow, FODT0002 on duration overflow, P0M or PT0S on duration underflow, and the minimum support (4-digit years, millisecond fractions); the digit limits are the implementation-defined fields of `Limits` |
| 9.2 | Seven-property model, 24:00:00 | `DT7`, `lexDT` | full | |
| 9.3.1 | fn:dateTime | `fnDateTime` | full | FORG0008 |
| 9.4.1 | op:dateTime-equal | `dateTimeEqual` | full | Implicit timezone as argument; XSD 1.0 §3.2.7.4 |
| 9.4.2 | op:dateTime-less-than | `dateTimeLessThan` | full | |
| 9.4.3 | op:dateTime-greater-than | `dateTimeGreaterThan` | full | |
| 9.4.4 | op:date-equal | `dateEqual` | full | |
| 9.4.5 | op:date-less-than | `dateLessThan` | full | |
| 9.4.6 | op:date-greater-than | `dateGreaterThan` | full | |
| 9.4.7 | op:time-equal | `timeEqual` | full | |
| 9.4.8 | op:time-less-than | `timeLessThan` | full | |
| 9.4.9 | op:time-greater-than | `timeGreaterThan` | full | |
| 9.4.10 | op:gYearMonth-equal | `gYearMonthEqual` | full | See Observation 5 |
| 9.4.11 | op:gYear-equal | `gYearEqual` | full | |
| 9.4.12 | op:gMonthDay-equal | `gMonthDayEqual` | full | |
| 9.4.13 | op:gMonth-equal | `gMonthEqual` | full | |
| 9.4.14 | op:gDay-equal | `gDayEqual` | full | |
| 9.5.1–9.5.15 | Component extraction (15 functions) | `yearFrom` … `timezoneFrom` | full | One row: the 15 functions share 7 definitions |
| 9.6.1 | fn:adjust-dateTime-to-timezone | `adjustDateTimeToTimezone`, `adjustDateTimeToImplicit` | full | FODT0003 |
| 9.6.2 | fn:adjust-date-to-timezone | `adjustDateToTimezone` | full | |
| 9.6.3 | fn:adjust-time-to-timezone | `adjustTimeToTimezone` | full | |
| 9.7.2 | op:subtract-dateTimes | `subtractDateTimes`, `instantSeconds` | full | See Observation 8 |
| 9.7.3 | op:subtract-dates | `subtractDates` | full | See Observation 6 |
| 9.7.4 | op:subtract-times | `subtractTimes` | full | See Observation 7 |
| 9.7.5–9.7.8 | Add/subtract durations to/from dateTime (4) | `addYearMonthDurationToDateTime` … | full | XSD 1.0 Appendix E |
| 9.7.9–9.7.12 | Add/subtract durations to/from date (4) | `addYearMonthDurationToDate` … | full | |
| 9.7.13 | op:add-dayTimeDuration-to-time | `addDayTimeDurationToTime` | full | |
| 9.7.14 | op:subtract-dayTimeDuration-from-time | `subtractDayTimeDurationFromTime` | full | |
| XSD 1.0 App. E | Adding durations to dateTimes | `addDuration`, `fQuotient3`, `modulo3` | full | |
| XSD 1.0 3.2.7.4 | Order of dateTime values | `xsdOrder` | full | |
| XSD 1.1 | Lexical mappings used by §19.2 | `lexBoolean`, `lexDecimal`, `lexFloating`, `lexDuration*`, `lexDT` | full | |
| 2 / XPath 2.1 | Atomization | `Atomization`, `Atomization.seq`, `Atomization.apply`, `Atomization.identity_seq` | parameter | atomization is defined by XPath and the Data Model; it is the field `Atomization.atomize`, and functions apply to the atomized sequence |
| 14.1.5 | fn:insert-before | `insertBefore` | full | |
| 14.1.6 | fn:remove | `fnRemove` | full | |
| 14.1.7 | fn:reverse | `fnReverse` | full | |
| 14.1.8 | fn:subsequence | `subsequence` | full | |
| 14.2.1 | fn:distinct-values | `distinctValues`, `distinctValuesOK`, `atomicEq` | full | Instance keeps first occurrence; permitted results as a predicate; see Observation 13 |
| 14.2.2 | fn:index-of | `indexOf` | full | |
| 14.4.1 | fn:count | `fnCount` | full | |
| 19 | Cast and constructor, empty sequence | `castAs`, `castOptional` | full | |
| 19.1 | Casting table (as data) | `castTableOrder`, `castTableRows`, `castSupport` | full | |
| 19.1 | Abstract targets, unsupported casts | `castPrim` | full | XPST0080, XPTY0004 |
| 19.1.1 | Casting to xs:string / xs:untypedAtomic | `castToString`, `castToUntypedAtomic`, `fpToString`, `fpStringOK` | full | One permitted float string chosen; the permitted set as a predicate |
| 19.1.2.1 | Casting to xs:float | `castPrim`, `doubleToFloat` | full | Literal truncation; see Observation 11 |
| 19.1.2.2 | Casting to xs:double | `castPrim` | full | |
| 19.1.2.3 | Casting to xs:decimal | `castPrim` | full | FOCA0002; FOCA0001 never (unbounded) |
| 19.1.2.4 | Casting to xs:integer | `castPrim` | full | FOCA0002; FOCA0003 never (unbounded) |
| 19.1.3 | Casting to duration types | `castPrim` | full | |
| 19.1.4 | eg: helper functions | `convertYearToString`, `convertTo2CharString`, `convertSecondsToString`, `convertTZtoString` | full | Transcribed as printed |
| 19.1.4 | Casting to date and time types | `castDT`, `dateToDateTimeLit`, `dateTimeToGMonthDayLit`, `dateTimeToDateLit` | full | Intended component casts plus literal recipes; Observations 9, 10, 12 |
| 19.1.5 | Casting to xs:boolean | `castPrim` | full | |
| 19.1.6 | Casting to base64Binary / hexBinary | `castPrim`, `lexHex`, `lexB64` | full | |
| 19.1.7 | Casting to xs:anyURI | `castPrim`, `castFromString` | full | No lexical validation (implementation-dependent) |
| 19.1.8 | Casting to xs:QName / xs:NOTATION | `castPrim`, `lexQName`, `QNameEnv` | parameter | the static namespaces are the parameter `QNameEnv`; casting between QName and NOTATION keeps prefix, local name and namespace; an unbound prefix gives FORG0001 |
| 19.1.9 | Casting to xs:ENTITY | `ownFacet` | full | |
| 19.2 | Casting from xs:string / xs:untypedAtomic | `castFromString`, `wsNormalize`, `builtinOK`, `nameStart`, `nameChar`, `name_char_examples` | parameter | whitespace normalisation, lexical mappings and facets of the built-in types; Name, NCName and NMTOKEN use the NameStartChar and NameChar productions of XML 1.0 Fifth Edition (as XSD 1.1 allows); pattern facets are matched by the regular-expression parameter |
| 19.3.1 | Casting to derived types (four cases) | `castAs`, `AtomicTarget` | full | |
| 19.3.2 | Derived to parent types | `castAs`, `castUnion` | full | |
| 19.3.3 | Within a branch | `castAs` | full | Pattern on canonical representation |
| 19.3.4 | Across the hierarchy | `castAs`, `castPrim` | full | |
| 19.3.5 | Casting to union types | `castUnion`, `UnionTarget` | simplified | Members given flattened; list members ignored; see Observation 14 |
| 19.3.6 | Casting to list types | `castList`, `castListU`, `ListItem`, `ListTargetU`, `castListU_atomic`, `list_cast_examples`, `list_union_cast_examples` | full | the item type is atomic or a union type (cast by `castUnion`); pattern after whitespace collapse, length facets on the item count, namespace bindings for namespace-sensitive item types |

## Validation

All checks are theorems proved by `decide +kernel` (or `decide`); none uses `native_decide`.
Every example printed in the in-scope sections is checked, with the expected value taken from
the specification text:

- `Numeric`: `integer_divide_examples` (9), `mod_examples`, `divide_examples`,
  `special_value_examples`, `comparison_rules`, `abs_ceiling_floor_examples`, `round_examples`
  (6), `round_half_to_even_examples` (6), `round_double_note`, `pow_integer_examples` (14),
  `trig_special_examples`; `idiv_meets_spec_examples` checks the defining condition of §4.2.5.
- `Core` / `Lexical`: `appendixE_examples` (the three XSD Appendix E examples),
  `appendixE_fQuotient_examples`, `xsd_order_examples`, `datamodel_examples` (§9.2.1),
  `datamodel_date_example`, `lexical_samples`.
- `DateTime`: every example of §8.2.5, §8.3, §8.4, §9.3.1, §9.4, §9.5, §9.6, §9.7, plus
  `subtract_adds_back` (the elapsed time added back with Appendix E gives the original instant)
  and `time_reference_date_agree` (another reference date gives the same results).
- `ToString`: `fp_string_examples` (the 1.26743223E15 note), `duration_string_examples`,
  `dt_string_examples`, `cast_to_string_samples`.
- `Strings`: every example of §5.2, §5.3.6–5.3.7, §5.4, §5.5 (codepoint collation and, with the
  test collation, the UCA examples), §6.2–6.4 and the §6.2/§6.3 notes.
- `Regex` / `RegexEngine`: every example of §5.6.1.3, §5.6.1.4, §5.6.2 (x, q, i flags), §5.6.3
  (including the poem), §5.6.4 and §5.6.5 (including the tokenize note), and the replacement
  rules.
- `Sequences`: every example of §7.1, §7.3, §14.1.5–14.1.8, §14.2.1, §14.2.2, §14.4.1.
- `Casting` / `CastingExamples`: `cast_table_shape`, `double_to_float_examples` and every example
  of §19 (19.1.2.4 numbers, §19.2 my:boolean and my:height, §19.3.2–19.3.3 including my:distance,
  §19.3.5 U, V, W, §19.3.6 NMTOKENS and my:coordinates), plus `literal_recipe_differences`.

Axioms: a scratch file outside the repository ran `#print axioms` on all 82 theorems; each uses
only `propext`, `Classical.choice`, `Quot.sound` (or a subset, or none).

## Stated claims not proved

- The laws of the parameters (`FloatModel.Laws`, `DecimalModel.Laws`) are stated, not proved for
  the test instances; `exactModel` does not round and is not an IEEE model.
- §4.2 "The implementation may adopt a different algorithm provided that it is equivalent"
  and the §4.2.5 Note "the result of $a idiv $b is the same as ($a div $b) cast as xs:integer":
  checked on the examples only.
- §5.6.1.3 "the presence of the optional ?: has no effect on the set of strings that match":
  not proved.
- §6.2 "This function is invertible but not idempotent", §6.3 "The function is idempotent but not
  invertible": checked on the printed instances only.
- §9.4 "Implementations may use other reference xs:dateTime values as long as they yield the same
  results" and §9.7.4 "Any other reference date would work equally well": checked on the examples
  only.
- §9.7.2 that the elapsed time agrees with Appendix E: checked on examples
  (`subtract_adds_back`), not in general.
- §14.2.1 that the chosen representative set satisfies conditions (a) and (b): the predicate is
  stated and checked on the example, not proved for every input.
- §19.3.2 "such a cast is always successful": not proved in general.

## Observations

1. §4.8.9 math:cos, Notes: "If $θ is positive or negative zero, the result is $θ." The
   examples say "math:cos(0) returns 1.0e0" and "math:cos(-0.0e0) returns 1.0e0", and the Rules
   defer to IEEE cos. Choice: follow the Rules and examples. Rating: narrow (a note copied from
   math:sin).
2. §4.2.5 op:numeric-integer-divide: "the largest (furthest from zero) xs:integer value $N such
   that ... fn:compare($N * $arg2, 0) eq fn:compare($arg1, 0)". fn:compare is a string function,
   and for |$arg1| < |$arg2| only N = 0 satisfies the first term, where the second term compares
   0 with a nonzero sign and fails, so no N qualifies (for example 1 idiv 2). Choice: read the
   sign condition as satisfied when N = 0 (`idivSpec`), which gives every printed example and
   agrees with the Note "($a div $b) cast as xs:integer". Rating: possible defect in normative
   text.
3. §8.4.9 Summary: "op:divide-dayTimeDuration Returns the result of multiplying a
   xs:dayTimeDuration by a number." and Operator Mapping "Defines the semantics of the "div"
   operator when applied to two xs:dayTimeDuration values."; §8.4.10 Rules: "The result is the
   xs:dayTimeDuration whose length in seconds is ..." although the signature returns xs:decimal.
   Choice: follow the signatures and the remaining rules. Rating: narrow (copy-paste slips).
4. §8.4.3 and §8.4.8 examples: "op:multiply-yearMonthDuration(xs:yearMonthDuration("P2Y11M"),
   2.3) returns xs:yearMonthDuration("P6Y9M")" and "op:multiply-dayTimeDuration(
   xs:dayTimeDuration("PT2H10M"), 2.1) returns xs:dayTimeDuration("PT4H33M")". The operand is an
   xs:double, and the text does not say how the product is computed. With the exact value of the
   double 2.3, 35 months × 2.3 lies just below 80.5 and fn:round gives 80 months (P6Y8M); with
   the product rounded to a double it is 80.5 and gives P6Y9M. With the exact value of the double
   2.1, PT2H10M × 2.1 is 16380 + 195/2^48 seconds, not PT4H33M. Choice: the test model takes the
   literals as the decimals 2.3 and 2.1, which gives the printed results. Rating: narrow
   (ambiguity shown by examples).
5. §9.4.10 example: "op:gYearMonth-equal(xs:gYearMonth("1986-02"), xs:gYearMonth("1986-03"))
   returns false(). The starting instants are 1986-02-01T00:00:00-05:00 and 1986-03-01T00:00:00,
   respectively." The second instant should also carry the implicit timezone -05:00. Choice: none
   needed (the result is the same). Rating: narrow (example).
6. §9.7 table and §9.7.3: "the elapsed time between the starting instant of $arg2 and the
   starting instant of $arg2". Choice: read the first as $arg1. Rating: narrow (typo).
7. §9.7.4 Rules: "op-subtract-dateTimes(" for op:subtract-dateTimes. Rating: narrow (typo).
8. §9.7.2: "the elapsed time ... computed according to the algorithm given in Appendix E of [XML
   Schema Part 2]". Appendix E defines only the addition of a duration to a dateTime. Choice: the
   elapsed time is the difference of the positions on the time line (day counting), checked to be
   the duration that Appendix E adds back. Rating: narrow (ambiguity).
9. §19.1.4 item 1: "TV is xs:dateTime( fn:concat( SYR , '-', SMO , '-', SDA , 'T00:00:00 ', STZ )
   )". The literal contains a space after the seconds; whitespace collapsing removes it when there
   is no timezone, but with a timezone the string ("2002-03-07T00:00:00 Z") is not a valid
   lexical form, so every xs:date with a timezone would fail to cast to xs:dateTime. Checked in
   `literal_recipe_differences`. Choice: copy the components (`castDT`). Rating: possible defect
   in normative text.
10. §19.1.4 item 6 (cast to xs:gMonthDay): "TV is xs:gYearMonth( fn:concat( '--', SMO '-', SDA,
    STZ ) )" (and the same with xs:gYearMonth for xs:date sources). The constructor should be
    xs:gMonthDay; xs:gYearMonth("--12-25") raises FORG0001, and a comma is missing after SMO.
    Checked in `literal_recipe_differences`. Choice: cast to xs:gMonthDay. Rating: possible
    defect in normative text.
11. §19.1.2.1 double to float: "if m (the mantissa of SV) is outside the permitted range for the
    mantissa of an xs:float value (-2^24-1 to +2^24-1), then it is divided by 2^N ... This is
    integer division (in effect, the binary value of the mantissa is truncated on the right)".
    Truncation gives the double nearest 0.1 as the float 13421772 × 2^-27 (0.0999999940…), not
    the nearest float 13421773 × 2^-27 (0.100000001…) that IEEE 754 conversion and the decimal
    path ("xs:float(SV cast as xs:string)") give, so casting 0.1e0 and 0.1 to xs:float give
    different floats. The range "(-2^24-1 to +2^24-1)" is read as ±(2^24 − 1). The result does
    not depend on which m × 2^e is chosen. Checked in `double_to_float_examples`. Choice:
    literal truncation. Rating: possible defect in normative text.
12. §19.1.4 eg:convertTZtoString: "let $plusMinus := if ($tzh >= 0) then "+" else "-"". For the
    timezone -00:30, fn:hours-from-duration gives 0, so the string is "+00:30" and a cast that uses
    the recipe (for example xs:dateTime to xs:date) changes the timezone. Checked in
    `convertTZ_negative_half_hour` and `literal_recipe_differences`. Choice: copy the timezone.
    Rating: narrow (the eg: functions are declared non-normative: "References to these functions
    from the following text are not normative").
13. §14.2.1 example text: "distinct-values( (xs:float('1.0'), xs:decimal('1.0000000000100000000001',
    xs:double( '1.00000000001'))" has unbalanced parentheses. Rating: narrow (example).
14. §19.3.5 W example: "The expression "12" cast as V returns the xs:short value 12. The
    expression "123" cast as V raises an dynamic error [err:FORG0001] on the grounds that the
    string "123" does not match the pattern facet." The example is about W. Choice: read as W.
    Rating: narrow (typo).
15. §9.2.1 example: "An xs:date with lexical representation 2005-02-28+8:00 is represented by
    {2005, 2, 28, (), (), (), PT8H}". "+8:00" is not a valid timezone lexical form (two hour
    digits are required). Checked in `datamodel_date_example`. Rating: narrow (example).
16. §4.2.1 Notes: "If both operands are INF, INF is returned. If both operands are -INF, -INF is
    returned. If one of the operands is INF and the other is -INF, NaN is returned." These are the
    IEEE rules; the earlier sentence "if one of the operands is a zero or a finite number and the
    other is INF or -INF, INF or -INF is returned" leaves the sign implicit. Choice: the sign of
    the infinite operand. Rating: none.
