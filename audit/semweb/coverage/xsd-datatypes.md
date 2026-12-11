# W3C XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes: Lean translation coverage

## Documents

- W3C XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes, W3C Recommendation, 5 April 2012, https://www.w3.org/TR/xmlschema11-2/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/xsd-datatypes/src/xmlschema11-2.html`, text extract `spec.txt`). The whole document: Sections 1-5, Appendices A-K.
- Errata: https://www.w3.org/XML/XMLSchema/v1.1/1e/errata.html (saved as `src/errata.html`). For Part 2 it says "None integrated into this document to date"; no erratum changes the formal content translated here.
- Delegated to other documents (parameters): the XML `Char`, `NameStartChar`, `NameChar` productions and the Unicode database (general categories, blocks) for Appendix G; Namespaces in XML (QName lexical mapping, in-scope bindings); XSD 1.1 Part 1 (the overlay rule of Simple Type Restriction (Facets), the set of declared notations, the XPath evaluation context); XPath 2.0 (assertions); RFC 2045 / RFC 3548 (base64Binary lexical mapping, implemented as the standard Base64 decoding).
- Lean: `Owl2Verify/SemWeb/Full/XsdDatatypes.lean` (umbrella) and its parts `Owl2Verify/SemWeb/Full/XsdDatatypes/{Core,Numerals,FloatingPoint,DateTime,Duration,Binary,Regex,Strings,Values,Facets,Builtins}.lean`, namespace `Owl2Verify.SemWeb.Full.XsdDatatypes`. No earlier fragment module for XSD exists; the earlier audit touched XSD only in `audit/semweb/owl-structural.md` (dateTime order, float zeros and NaN, disjointness) and `audit/semweb/vocabularies.md` (gMonth in OWL-Time). Neither is imported.

## Summary

- 101 items in the inventory: 78 full, 7 simplified, 7 parameter, 9 omitted.
- 4,394 lines of Lean in 12 files; 82 theorems and 58 `example`s, all closed by `decide +kernel` or by construction; no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by`. `#print axioms` on all 82 theorems: 78 use `propext`, `Classical.choice`, `Quot.sound`; 4 use fewer.
- Limits in plain words:
  1. The Unicode database (categories, blocks, name characters, the XML `Char` production), namespace bindings for QName, the declared notations and the XPath 2.0 evaluator for assertions are parameters; every example uses an ASCII-only stand-in, so nothing is checked for non-ASCII text.
  2. General claims are checked on samples, not proved: that the regex matcher agrees with the set semantics, that canonical mappings invert the lexical mappings for every value, that the dateTime and duration orders are partial orders, and that four reference dateTimes suffice for the duration order.
  3. Schema components are simplified: the XML syntax is not modelled, the Part 1 rule for overlaying facets in a restriction is a modelling choice, a few constraints are not checked (enumeration values in the base value space, the derivation-history clauses of length, the enumeration requirement for NOTATION, cyclic unions), and the base64Binary mapping is standard Base64 rather than a transcription of the RFCs.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction, purpose, requirements, terminology | - | omitted | No formal content. |
| 1.3 | Dependencies on XML / Namespaces / Unicode versions | `UnicodeParams`, `NamespaceContext` | parameter | Which XML version's `Char` is used is a parameter. |
| 2.1 | Datatype: value space, lexical space, lexical mapping, canonical mapping | `Datatype`, `Datatype.ofFunctions` | full | Lexical mapping is a relation; `lexicalMappingIsFunction`, `lexicalMappingOnto` state the properties. |
| 2.2.1 | Identity | `identical`, `SimpleValue.identical` | full | Structural equality; one-item list identical to its item. |
| 2.2.2 | Equality, one equality relation for all datatypes | `AtomicValue.equal`, `SimpleValue.equal` | full | Values of different primitives unequal; float −0 = +0, NaN ≠ NaN. |
| 2.2.3 | Order, incomparable, comparable, weak order | `AtomicValue.compare`, `incomparable`, `comparable`, `leq` | full | Partial order as `Option Ordering`; cross-primitive pairs incomparable. |
| 2.3 | Lexical space and mapping; 2.3.1 canonical mapping | `lexicalRepresentationOf`, `isCanonicalMapping` | full | |
| 2.4 | Atomic / list / union varieties | `Variety`, `SimpleValue` | full | |
| 2.4.1.2 | List datatypes: lexical space, identity, equality, canonical mapping | `listItems`, `listLexicalMap`, `listEqual`, `listDatatype` | full | |
| 2.4.1.2 | Example `sizes` ('8 10.5 12'), `listOfString` (length 18), `myRestrictedList` pattern | `cerealSizes_example`, `listOfString_length_18`, `list_pattern_example` | full | |
| 2.4.1.3 | Union datatypes, transitive membership, basic members, active member, canonical mapping | `unionSTD`, `unionValid`, `basicMembers` | full | Union canonical mapping is the member's (via `AtomicValue.canonical`). The cyclic-membership prohibition is not checked; fuel bounds recursion. |
| 2.4.1.3 | Example `size` union (integer, string) | `union_size_example` | full | |
| 2.4.2 | Special / primitive / ordinary; facet-based restriction; construction by list and union | `STD.isPrimitive`, `restrictSTD`, `listSTD`, `unionSTD` | full | |
| 2.4.3 | Built-in vs user-defined | `builtinSchema` | full | |
| 3.1 | Namespace considerations | `STD.targetNamespace` | full | |
| 3.2 | Special datatypes anySimpleType, anyAtomicType | `anySimpleTypeSTD`, `anyAtomicTypeSTD` | full | Their values are modelled as `AtomicValue.untyped` (the literal). |
| 3.3.1 | string: value space, [1] stringRep, lexical and canonical mappings, facets | `stringRep`, `stringLexicalMap`, `stringCanonicalMap`, `stringDatatype` | full | `Char` is a parameter. |
| 3.3.2 | boolean: [2] booleanRep, mappings | `booleanRep`, `booleanLexicalMap`, `booleanCanonicalMap`, `booleanDatatype` | full | |
| 3.3.3 | decimal: value space, [3] decimalLexicalRep, mappings, order | `decimalValueSpace`, `decimalLexicalRep`, `decimalLexicalMap`, `decimalCanonicalMap`, `decimalCompare`, `decimalDatatype` | full | |
| 3.3.4 | float: value space m × 2^e (absolute value of m below 2^24, −149 ≤ e ≤ 104) plus ±0, ±INF, NaN; order; equality | `FPFormat`, `floatFormat`, `FPValue`, `isFPNumber`, `FPValue.inValueSpace`, `FPValue.compare`, `FPValue.equal`, `floatDatatype` | full | Values are exact rationals. |
| 3.3.4.2 | float lexical space [4] floatRep and mapping (·floatingPointRound·) | `floatRep`, `floatLexicalMap` | full | |
| 3.3.5 | double: as float with 53 / −1074 / 971 | `doubleFormat`, `doubleRep`, `doubleLexicalMap`, `doubleDatatype` | full | |
| 3.3.6 | duration: two-property value space, sign condition, [6]-[15], mappings | `Duration`, `Duration.inValueSpace`, `duYearFrag` … `durationLexicalRep`, `durationMap`, `durationCanonicalMap`, `durationDatatype` | full | |
| 3.3.6.1 | Duration order via the four reference dateTimes | `durationReferencePoints`, `durationCompare` | full | |
| 3.3.7 | dateTime: value space, [16] dateTimeLexicalRep, day-of-month constraint, mappings | `DTKind.dateTime`, `dateTimeLexicalRep`, `dayOfMonthRepOK`, `dateTimeLexicalMap`, `dateTimeCanonicalMap` | full | |
| 3.3.8 | time [17] | `timeLexicalRep`, `timeLexicalMap`, `timeCanonicalMap` | full | |
| 3.3.9 | date [18] | `dateLexicalRep`, `dateLexicalMap`, `dateCanonicalMap` | full | |
| 3.3.10 | gYearMonth [19] | `gYearMonthLexicalRep`, `gYearMonthLexicalMap`, `gYearMonthCanonicalMap` | full | |
| 3.3.11 | gYear [20] | `gYearLexicalRep`, `gYearLexicalMap`, `gYearCanonicalMap` | full | |
| 3.3.12 | gMonthDay [21] (February 29 allowed) | `gMonthDayLexicalRep`, `gMonthDayLexicalMap`, `gMonthDayCanonicalMap` | full | Literal reading of the mapping sends '--02-29' to --03-01 (Observation 1). |
| 3.3.13 | gDay [22] | `gDayLexicalRep`, `gDayLexicalMap`, `gDayCanonicalMap` | full | Garbled printed algorithm (Observation 9). |
| 3.3.14 | gMonth [23] | `gMonthLexicalRep`, `gMonthLexicalMap`, `gMonthCanonicalMapLiteral`, `gMonthCanonicalMap` | full | Printed canonical map uses an absent day (Observation 10). |
| 3.3.15 | hexBinary [24]-[26] | `hexDigit`, `hexOctet`, `hexBinaryRep`, `hexBinaryDatatype` | full | |
| 3.3.16 | base64Binary [27]-[41], canonical grammar, length pseudo-code | `B64quad` … `base64BinaryRep`, `canonicalBase64BinaryRep`, `base64Length`, `base64BinaryDatatype` | full | |
| 3.3.16.2 | base64Binary lexical mapping "as given in [RFC 2045] and [RFC 3548]" | `base64BinaryMap`, `base64BinaryCanonical` | simplified | The RFCs are not translated; standard Base64 decoding/encoding is implemented and checked on RFC test vectors. |
| 3.3.17 | anyURI: value and lexical space `Char*`, identity mapping | `anyURIDatatype` | full | RFC 3987 conditions are only "should"; not checked. |
| 3.3.18 | QName: {namespace name, local part}; mapping depends on in-scope namespaces; no canonical mapping | `QNameValue`, `NamespaceContext`, `qnameLexicalMap`, `qnameDatatype` | parameter | Namespace bindings are a parameter. |
| 3.3.19 | NOTATION: declared notations, enumeration required | `notationDatatype` | parameter | The set of declared notations is a parameter; the "enumeration facet value required" constraint is not checked. |
| 3.3.x | Fundamental facets of each primitive | `Primitive.fundamentalFacets` | full | Checked against F.1. |
| 3.4.1-3.4.2 | normalizedString, token | `isNormalizedString`, `isToken`, `ordinaryBuiltins` | full | Agree with whitespace normalisation (`whitespace_value_spaces_sample`). |
| 3.4.3 | language (pattern) | `isLanguage`, `ordinaryBuiltins` | full | |
| 3.4.4-3.4.12 | NMTOKEN, NMTOKENS, Name, NCName, ID, IDREF, IDREFS, ENTITY, ENTITIES | `isNMTOKEN`, `isName`, `isNCName`, `isID`, `isIDREF`, `isENTITY`, `nmtokensLexicalMap`, `idrefsLexicalMap`, `entitiesLexicalMap`, `listBuiltin` | full | ID uniqueness, IDREF targets and declared unparsed entities belong to the host language and are not modelled. |
| 3.4.13-3.4.25 | integer family (13 types), bounds and patterns | `integerSTD`, `ordinaryBuiltins` | full | |
| 3.4.26 | yearMonthDuration | `yearMonthDurationLexicalRep`, `yearMonthDurationMap`, `yearMonthDurationCanonicalMap`, `yearMonthDurationDatatype` | full | Zero-value canonical claim contradicts E.2 (Observation 12). |
| 3.4.27 | dayTimeDuration | `dayTimeDurationLexicalRep`, `dayTimeDurationMap`, `dayTimeDurationCanonicalMapLiteral`, `dayTimeDurationCanonicalMap`, `dayTimeDurationDatatype` | full | Printed canonical map is wrong (Observation 7). |
| 3.4.28 | dateTimeStamp [44], explicitTimezone required | `dateTimeStampLexicalRep`, `dateTimeStampDatatype` | full | |
| 4.1.1 | Simple Type Definition component | `STD`, `Schema` | simplified | {annotations} and {context} omitted; type references are names; {fundamental facets} computed, not stored. |
| 4.1.2 | XML representation: {final}, {variety}, {facets} for restriction/list/union, {item type}, {member types} | `finalOf`, `restrictSTD`, `listSTD`, `unionSTD`, `overlayFacets` | simplified | The XML element syntax itself is not parsed; the overlay rule is from Part 1 and is a modelling choice. |
| 4.1.3 | Constraints on XML representation (itemType xor simpleType, base xor simpleType, memberTypes non-empty) | - | omitted | Concern the XML syntax, which is not modelled. |
| 4.1.4 | Facet Valid, Datatype Valid (atomic, list, union, active basic member, value-based facets) | `facetValid`, `datatypeValid`, `listValid`, `unionValid`, `validateLiteral` | full | Executable with fuel 64. |
| 4.1.5 | Applicable Facets table | `applicableFacets` | full | |
| 4.1.6 | Built-in Simple Type Definitions | `anySimpleTypeSTD`, `anyAtomicTypeSTD`, `primitiveSTD`, `ordinaryBuiltins`, `builtinSchema` | full | 49 named built-ins. |
| 4.2.1 | ordered (4.2.1.1 rules 1-3.3) | `Ordered`, `fundamentalFacets` | full | |
| 4.2.2 | bounded | `fundamentalFacets` | full | |
| 4.2.3 | cardinality | `Cardinality`, `fundamentalFacets` | full | |
| 4.2.4 | numeric | `fundamentalFacets` | full | |
| 4.3 | pre-lexical / lexical / value-based facets | `FacetKind.isValueBased` | full | |
| 4.3.1 | length: Length Valid; length and minLength or maxLength; length valid restriction | `facetValid`, `valueLength`, `restrictionErrors` | simplified | Clauses 1.2 / 2.2 (derivation history) of "length and minLength or maxLength" are not checked. |
| 4.3.2 | minLength: valid; minLength <= maxLength; valid restriction | `facetValid`, `restrictionErrors` | full | |
| 4.3.3 | maxLength: valid; valid restriction | `facetValid`, `restrictionErrors` | full | |
| 4.3.4 | pattern: pattern valid; valid restriction of pattern | `patternValid`, `overlayFacets` | full | Accumulation of patterns guarantees the restriction constraint by construction. |
| 4.3.5 | enumeration: enumeration valid; valid restriction | `facetValid` | simplified | "enumeration valid restriction" (members in the base value space) is not checked. |
| 4.3.6 | whiteSpace: values, processing, valid restriction | `WhiteSpace`, `applyWhiteSpace`, `whiteSpaceRestrictionError` | full | |
| 4.3.7-4.3.10 | maxInclusive, maxExclusive, minExclusive, minInclusive: validation rules and all constraints | `facetValid`, `restrictionErrors` | full | |
| 4.3.11 | totalDigits: valid; valid restriction | `totalDigitsValid`, `restrictionErrors` | full | |
| 4.3.12 | fractionDigits: valid; ≤ totalDigits; valid restriction | `fractionDigitsValid`, `restrictionErrors` | full | |
| 4.3.13 | Assertions: nearest built-in, XDM representation, Assertions Valid, valid restriction | `XPathEval`, `Validated.xdm`, `facetValid` | parameter | XPath 2.0 is a parameter; the XDM representation is the list of atomic values (dynamic types not tracked). |
| 4.3.14 | explicitTimezone: explicitOffset Valid; timezone valid restriction | `ExplicitTimezone`, `explicitTimezoneValid`, `restrictionErrors` | full | |
| 4.3 | {fixed} on facets | `Facet.fixed`, `Facet.unfix`, `restrictionErrors` | full | |
| 4.3 | XML representations of facet components | - | omitted | XML syntax. |
| 5.1-5.3 | Conformance classes (minimal, schema document aware, host language) | - | omitted | Statements about processors. |
| 5.4 | Partial implementation: minimal limits | `minimalDecimalSupported`, `minimalYearSupported`, `minimalSecondSupported`, `minimalDurationSupported` | full | As data; the processor obligations are not modelled. |
| A | Schema for schema documents | - | omitted | XML document. |
| B | DTD for datatype definitions | - | omitted | XML document. |
| C.1-C.2 | Illustrative XML representations of the built-ins | `ordinaryBuiltins` | simplified | Used as the source of the facet sets of 3.4; the XML itself is not represented. |
| D.1 | ISO 8601 conventions, exact lexical mappings | - | omitted | Informative relation to ISO 8601. |
| D.2.1 | The seven-property model, value constraints | `DT7`, `DT7.propertiesInRange`, `daysInMonth` | full | |
| D.2.2 | Lexical mappings (fragment productions [56]-[63]) | `yearFrag` … `timezoneFrag` | full | [56] read through its unbalanced parentheses (Observation 14). |
| D.3 | Deviations from ISO 8601 | - | omitted | Informative. |
| E.1 | Generic number-related functions and the decimal / float mappings | all of `Numerals`, `floatingPointRound`, `roundE`, `floatApprox`, `fpLexicalMap`, `fpCanonicalMap` | full | Several typos fixed, the literal versions kept where they differ (Observations 2-5). |
| E.2 | Duration-related functions (fragment maps, canonical fragment maps) | `duYearFragmentMap` … `dayTimeDurationCanonicalMap` | full | Typos (Observation 6, 7). |
| E.3.1 | normalizeMonth, normalizeDay, normalizeMinute, normalizeSecond, daysInMonth, newDateTime | `normalizeMonth`, `normalizeDayLoop`, `normalizeDay`, `normalizeMinute`, `normalizeSecond`, `newDateTime` | full | Loop of normalizeDay has fuel |day|+2. |
| E.3.2 | Auxiliary date/time functions (timeOnTimeline) | `timeOnTimeline` | full | |
| E.3.3 | Adding durations to dateTimes; extension to other types | `dateTimePlusDuration`, `dtPlusDuration` | full | |
| E.3.4 | Time on timeline for the order | `dtCompare`, `dtEqual` | full | |
| E.3.5-E.3.6 | Lexical and canonical mappings of the date/time types and their fragments | `yearFragValue` … `timezoneFragValue`, `*LexicalMap`, `*CanonicalFragmentMap`, `*CanonicalMap` | full | Several typos (Observations 8-11). |
| E.4 | hexBinary mappings: hexBinaryMap, hexOctetMap, hexDigitMap, canonical maps | `hexBinaryMap`, `hexOctetMap`, `hexDigitMap`, `hexBinaryCanonical`, `hexOctetCanonical`, `hexDigitCanonical` | full | |
| F.1 | Fundamental facets table | `tableF1`, `fundamental_facets_match_F1` | full | Proved equal to the 4.2 computation for all 47 non-special built-ins. |
| F.2 | Constraining-facet table per built-in | `ordinaryBuiltins`, `applicableFacets` | full | |
| G | Regular expressions: definition, anchoring | `RegExp.matches`, `regexMatches` | full | |
| G.1 | regExp, branch [64]-[65] | `RegExp`, `Branch`, `LRe`, `LBranch`, `parseRegExp`, `parseBranch` | full | |
| G.2 | piece, quantifier [66]-[71] | `Piece`, `Quantifier`, `LPiece`, `LAtomPow`, `parsePiece`, `parseQuantifier` | full | |
| G.3 | atom, NormalChar, metacharacters [72]-[73] | `Atom`, `LAtom`, `isMetaChar`, `parseAtom` | full | |
| G.4 | charClass, charClassExpr, charGroup, subtraction, '^' and hyphen rules [74]-[82] | `CharClass`, `CharGroup`, `CharGroupPart`, `CharGroup.mem`, `parseCharGroup`, `parseParts` | full | |
| G.4.2.1-G.4.2.2 | Single-character escapes, category escapes [83]-[95] | `singleCharEscChar`, `parseEscape`, `CharProp`, `CharProp.mem` | parameter | Unicode general categories are a parameter. |
| G.4.2.3 | Block escapes [96] and normalized block names | `CharProp.block`, `UnicodeParams.inBlock` | parameter | Block table is a parameter. |
| G.4.2.4 | Unrecognised block names: \p{IsX} and \P{IsX} both all characters, or (user option) both none | `UnicodeParams.unknownBlockIsEmpty`, `CharClassEsc.mem` | simplified | The user option of treating unknown block names as schema errors is not modelled. |
| G.4.2.5 | Multi-character escapes [97]-[98], wildcard | `multiEscMem`, `CharClass.mem` | full | |
| G | Executable matcher | `Re`, `Re.deriv`, `Re.matches`, `RegExp.toRe` | full | Agreement with `LRe` not proved (Stated claims). |
| H | Implementation-defined and implementation-dependent features | `UnicodeParams`, `ValidationEnv` | parameter | The listed choices appear as parameters. |
| I-K | Changes, glossary, references, acknowledgements | - | omitted | No formal content. |

## Validation

- Section 2: float/decimal 0.1 warning (`warning_float_point_one`), '+2' as decimal/integer/byte (`plus_two_same_value`, `builtin_validation_examples`), cross-primitive distinctness and incomparability (`cross_primitive_distinct`), float equality vs identity (`float_equality_not_identity`), dateTime equal but not identical (`dateTime_equal_not_identical`), list identity/equality and the single empty list (`list_identity_equality`), the 18-item listOfString and the sizes list.
- Numbers: every worked example after E.1 (`digitRemainderSeq`, `fractionDigitSeq`, `div`/`mod`), the canonical mapping is a right inverse of the lexical mapping for decimal k/100 with |k| ≤ 300, integers −500..500, boolean, every one-octet hexBinary and base64Binary value, a float sample including the extremes, a duration sample and a dateTime sample.
- Float/double hard cases: overflow to ±INF, underflow to ±0, '-0' gives negative zero, round-half-even, NaN ≠ NaN and NaN incomparable, 0 = −0, a NaN bound gives an empty range (`nan_bound_empty`), lexical values lie in the value space.
- Date/time: the 3.3.7 timezone example, mixed-timezone incomparability (`dateTime_mixed_timezone_order`), '24:00:00' and end-of-day, the gDay "anomalous" examples, day-of-month cases, year-fragment cases, the February 29 case.
- Duration: E.3.3 table of additions, the non-commutativity example, P1M <> P30D and P1M <> P31D, P1D = PT24H, equality is identity on a sample, 'PT0S' canonical form.
- Regex: implicit anchoring examples, zipcode and SKU patterns, '[^X]', '[^]' rejected, '[a-k-z]', '[--z]' rejected, subtraction, quantifier bounds, category/block escapes including the unrecognised-block default.
- Section 4: F.1 equals the 4.2 computation for all built-ins; every built-in restriction passes the 4.3 constraints; datatype validation of built-ins (bounds, whitespace, dateTimeStamp needs a timezone, derived durations by pattern, NMTOKENS minLength 1); the size and font-size unions (active member), the myRestrictedList pattern; restriction errors (bound outside base, fixed facet changed, maxInclusive with maxExclusive, minLength > maxLength, inapplicable facet, explicitTimezone loosened); whiteSpace restriction order; precisionDecimal is not a built-in (`precisionDecimal_not_builtin`).

## Stated claims not proved

- 3.3.6.1: that comparing at the four reference dateTimes gives the same result as comparing at all dateTimes ("will always give the same result") — the order is defined by the four points, the sufficiency claim is not proved.
- 2.2.3 / 3.3.7.1: that the dateTime and duration orders are partial orders (transitivity) — checked on examples only.
- E.1: that ·floatingPointRound· returns a value in the value space for every input, and that the canonical mapping is a right inverse of the lexical mapping for every float/double, decimal, duration and date/time value — checked on samples only.
- `isFPNumber` (Prop) and `isFPNumberB` (Bool) agree — checked on samples only.
- G: that `Re.matches` decides `LRe` (matcher correctness), and that the parser accepts exactly the grammar [64]-[98] — checked on examples only.
- 4.1.4 note: that Datatype Valid as rewritten by the clauses equals membership in the lexical space of the defined datatype.
- 4.2: that the fundamental facets describe the value space truthfully (for example that "bounded = true" types really have bounds in the primitive) — only the computation rules are translated.
- 3.3.16.2: "The Base64Binary production is equivalent to the following regular expression" — not checked.

## Observations

| # | Where | Verbatim quote | Choice made | In earlier audit? | Rating |
|---|---|---|---|---|---|
| 1 | E.3.6 ·gMonthDayLexicalMap· with E.3.1 ·newDateTime· | "yr be Yr when Yr is not absent, otherwise 1" … "·normalizeSecond·(yr, mo, da, hr, mi, se)" | Translated literally; `gMonthDay_feb29_literal` proves that '--02-29', which 3.3.12 explicitly allows, maps to month 3, day 1. The intent is surely that it denotes --02-29 (normalisation should use a leap year, or be skipped when the year is absent). | no | possible new specification defect |
| 2 | E.1 ·digitSequenceValue· / ·fractionDigitSequenceValue· | "S_i" indexed from 0 in the sum but 1-based in the definition; "·digitValue·(S_i) − 10^−i" | Read 1-based; read "−" as "×". | no | typo |
| 3 | E.1 ·FractionDigitRemainderSeq· | "s_{j+1} = (s_j − 10) ·mod· 1" (printed "f − 10") | Both kept: the literal version is proved to contradict the document's own example (`fractionDigitRemainderSeq_literal_contradicts_example`); the ×10 reading is used. | no | typo |
| 4 | E.1 ·scientificMap· | "·unsignedDecimalPtMap·(E)" for a possibly signed exponent | Exponent read with ·noDecimalMap·. | no | typo |
| 5 | E.1 ·decimalPtCanonicalMap·, ·scientificCanonicalMap·, ·unsignedScientificCanonicalMap·, ·lastSignificantDigit· | unbound "i"; "log(n) div 1"; "s(i)[j+1]" | i read as n; k = floor(log10 n); index read as j. | no | typo |
| 6 | E.2 fragment maps | "Y is necessarily the letter 'Y' followed by a numeral N"; ·duMonthFragmentMap· argument "matches duYearFrag"; ·duHourFragmentMap· body speaks of D; ·duTimeFragmentMap· uses ·duDayFragmentMap·(H); ·dayTimeDurationMap· argument "a dayTimeDuration value" | Numeral first, designator last; each fragment read with its own production. | no | typo |
| 7 | E.2 ·dayTimeDurationCanonicalMap· | "Let s be dt's ·months·" … "·duYearMonthCanonicalFragmentMap·(\| s \|)" | Both kept; `dayTimeDurationCanonicalMap_literal_wrong` proves the printed one maps PT1H to 'P0M', outside the lexical space; the seconds-based reading is used. | no | defect (evident typo) |
| 8 | E.3.5 ·timeLexicalMap· / ·dateTimeLexicalMap· / ·timezoneFragValue· | variable "M" for minuteFrag "MI"; hourFrag named "Y"; "·unsignedDecimalPtMap·(H)" applied to hourFrag | Read by the productions. | no | typo |
| 9 | E.3.5 ·gDayLexicalMap· | a Return line with eight arguments and an unbound "gD" | The second, well-formed Return line is used. | no | typo |
| 10 | E.3.6 ·gMonthCanonicalMap· | "·monthCanonicalFragmentMap·(gM's ·day·)" | Both kept; month used (`gMonthCanonicalMap`). | no | typo |
| 11 | E.3.6 ·dateTimeCanonicalMap·, ·secondCanonicalFragmentMap· | result "matches dateLexicalRep"; "less than 70" | Result read as dateTimeLexicalRep; 60. | no | typo |
| 12 | 3.4.26.1 vs E.2 | "The yearMonthDuration value whose ·months· and ·seconds· are both zero has no ·canonical representation· in this datatype" | E.2 ·yearMonthDurationCanonicalMap· maps it to 'P0M', which is in the lexical space (`yearMonthDuration_zero_canonical`). E.2 is translated. | no | possible new specification defect (inconsistency) |
| 13 | 3.4.27 | prose regex '[^YM]*[DT].*' vs facet "pattern = [^YM]*(T.*)?" | The facet pattern is used for the built-in. The two expressions differ as languages but agree on the lexical space of duration (checked on samples in `derived_duration_patterns_agree`). | no | editorial |
| 14 | D.2.2 [56] yearFrag | "'-'? (([1-9] digit digit digit+)) \| ('0' digit digit digit))" — unbalanced parentheses | Read as `'-'? ([1-9] digit{3,} \| '0' digit{3})`. | no | typo |
| 15 | 4.3.6 note | "In order of increasing restrictiveness, the legal values for the whiteSpace facet are preserve, collapse, and replace" | The constraint (replace may become collapse, not the reverse) is translated; `whiteSpace_restriction_order` shows the order is preserve, replace, collapse. | no | defect in a note |
| 16 | 4.1.6 | primitive {facets} "a whiteSpace facet … in all cases"; the list of primitives omits QName and NOTATION | Only whiteSpace used; QName and NOTATION given the same definition. 3.3.7.3 and Appendix C give explicitTimezone = optional on date/time primitives, which 4.1.6 omits; it makes no difference to the checks. | no | inconsistency |
| 17 | 4.3.11 | "It also has no effect on the values NaN, INF, and -INF" | Ignored: totalDigits applies only to decimal, which has no such values (leftover from precisionDecimal). | no | editorial |
| 18 | 4.3.14.3 | "A dateTime value V is facet-valid with respect to ·explicitTimezone·" | Applied to all seven date/time primitives. | no | editorial |
| 19 | 4.3.10.4 | "{value} is greater the {value}" | Read "greater than". | no | typo |
| 20 | 3.4.7-3.4.11 | "pattern = \i\c* ∩ [\i-[:]][\c-[:]]*" | '∩' is not in the Appendix G language; read as a set of two patterns (both must match). | no | editorial |
| 21 | 4.2.1 note | "When new datatypes are derived from datatypes with partial orders … The value of the ordered facet is not, however, changed" | Followed: dateTimeStamp etc. keep "partial". | no | stated by the document |
| 22 | 4.2.1.1 | rules 3.1 and 3.2 overlap (a union of members of one unordered primitive) | Rule 3.1 is applied first; both give the same value for built-in primitives. | no | editorial |
| 23 | 4.3.8.4 / 4.3.9.4 | "minExclusive <= maxExclusive" allows equal exclusive bounds | Translated as written (the resulting value space is empty). | no | editorial |
