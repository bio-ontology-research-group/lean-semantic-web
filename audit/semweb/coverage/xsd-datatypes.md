# W3C XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes: Lean translation coverage

## Documents

- W3C XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes, W3C Recommendation, 5 April 2012, https://www.w3.org/TR/xmlschema11-2/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/xsd-datatypes/src/xmlschema11-2.html`, text extract `spec.txt`). The whole document: Sections 1-5, Appendices A-K.
- Errata: https://www.w3.org/XML/XMLSchema/v1.1/1e/errata.html (saved as `src/errata.html`). For Part 2 it says "None integrated into this document to date"; no erratum changes the formal content translated here.
- Delegated to other documents (parameters): the XML `Char`, `NameStartChar`, `NameChar` productions and the Unicode database (general categories, blocks) for Appendix G; Namespaces in XML (QName lexical mapping, in-scope bindings); XSD 1.1 Part 1 (the overlay rule of Simple Type Restriction (Facets), the set of declared notations, the XPath evaluation context); XPath 2.0 (assertions); RFC 2045 / RFC 3548 (base64Binary lexical mapping, implemented as the standard Base64 decoding).
- Completion pass (December 2026): RFC 3548 (The Base16, Base32, and Base64 Data Encodings, July 2003, https://www.rfc-editor.org/rfc/rfc3548.txt), RFC 2045 and RFC 4648 (for its §10 test vectors), XSD 1.1 Part 1: Structures (https://www.w3.org/TR/xmlschema11-1/, for the overlay rule of §3.16.6.4 and the one-facet-per-step rule), and a sample of the W3C XML Schema test suite (https://github.com/w3c/xsdtests: `ibmMeta/{gMonthDay,union,explicitTimezone,dayTimeDuration,yearMonthDuration}.testSet` and the files they name), all saved under `$DATA/semweb-audit-scratch/full/xsd-datatypes/complete/dl/` and read, never executed.
- Lean: `Owl2Verify/SemWeb/Full/XsdDatatypes.lean` (umbrella) and its parts `Owl2Verify/SemWeb/Full/XsdDatatypes/{Core,Numerals,FloatingPoint,DateTime,Duration,Binary,Regex,Strings,Values,Facets,Builtins,Components,XmlRepresentation,Checks}.lean`, namespace `Owl2Verify.SemWeb.Full.XsdDatatypes`. No earlier fragment module for XSD exists; the earlier audit touched XSD only in `audit/semweb/owl-structural.md` (dateTime order, float zeros and NaN, disjointness) and `audit/semweb/vocabularies.md` (gMonth in OWL-Time). Neither is imported.

## Summary

- 111 items in the inventory: 94 full, 2 simplified, 7 parameter, 2 omitted, 6 informative.
- 5,755 lines of Lean in 15 files; 121 theorems and 59 `example`s, all closed by `decide +kernel`, by construction, or (one soundness lemma) by a short `simp` proof; no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by`. `#print axioms` on all 117 theorems: 113 use `propext`, `Classical.choice`, `Quot.sound`; 4 use fewer.
- Limits in plain words:
  1. The Unicode database (categories, blocks, name characters, the XML `Char` production), namespace bindings for QName, the declared notations and the XPath 2.0 evaluator for assertions are parameters; every example uses an ASCII-only stand-in, so nothing is checked for non-ASCII text.
  2. General claims are checked on samples, not proved: that the regex matcher agrees with the set semantics, that canonical mappings invert the lexical mappings for every value, that the dateTime and duration orders are partial orders, and that four reference dateTimes suffice for the duration order.
  3. The XML representation of schema components is abstract syntax: XML parsing, `id`, annotations, foreign attributes, the {context} and {annotations} properties, and the namespace resolution of QName-valued attributes (references are by name) are not modelled; the W3C test suite is checked on a hand-transcribed sample of 18 test groups only.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction, purpose, requirements, terminology | - | informative | No formal content. |
| 1.3 | Dependencies on XML / Namespaces / Unicode versions | `UnicodeParams`, `NamespaceContext` | parameter | Which XML version's `Char` is used is a parameter. |
| 2.1 | Datatype: value space, lexical space, lexical mapping, canonical mapping | `Datatype`, `Datatype.ofFunctions` | full | Lexical mapping is a relation; `lexicalMappingIsFunction`, `lexicalMappingOnto` state the properties. |
| 2.2.1 | Identity | `identical`, `SimpleValue.identical` | full | Structural equality; one-item list identical to its item. |
| 2.2.2 | Equality, one equality relation for all datatypes | `AtomicValue.equal`, `SimpleValue.equal` | full | Values of different primitives unequal; float −0 = +0, NaN ≠ NaN. |
| 2.2.3 | Order, incomparable, comparable, weak order | `AtomicValue.compare`, `incomparable`, `comparable`, `leq` | full | Partial order as `Option Ordering`; cross-primitive pairs incomparable. |
| 2.3 | Lexical space and mapping; 2.3.1 canonical mapping | `lexicalRepresentationOf`, `isCanonicalMapping` | full | |
| 2.4 | Atomic / list / union varieties | `Variety`, `SimpleValue` | full | |
| 2.4.1.2 | List datatypes: lexical space, identity, equality, canonical mapping | `listItems`, `listLexicalMap`, `listEqual`, `listDatatype` | full | |
| 2.4.1.2 | Example `sizes` ('8 10.5 12'), `listOfString` (length 18), `myRestrictedList` pattern | `cerealSizes_example`, `listOfString_length_18`, `list_pattern_example` | full | |
| 2.4.1.3 | Union datatypes, transitive membership, basic members, active member, canonical mapping | `unionSTD`, `unionValid`, `basicMembers` | full | Union canonical mapping is the member's (via `AtomicValue.canonical`). Fuel bounds recursion; the cycle rule is the next row. |
| 2.4.1.3 | ·transitive membership·, ·basic members·, ·intervening unions·; "must not contain the ·union· itself, nor any datatype ·derived· or ·constructed· from the ·union·" | `transitiveMembership`, `basicMembersTM`, `interveningUnions`, `dependsOn`, `unionCycleError` | full | Added in the completion pass; checked on a nested union and on the five cyclic-union cases of the test suite. |
| 2.4.1.3 | Example `size` union (integer, string) | `union_size_example` | full | |
| 2.4.1.3 | Example `maxOccurs` union (nonNegativeInteger, enumeration 'unbounded') | `list_union_examples` | full | Added in the completion pass, through the XML mapping. |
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
| 3.3.16.2 | base64Binary lexical mapping "as given in [RFC 2045] and [RFC 3548]" | `base64BinaryMap`, `base64BinaryCanonical`, `rfc3548Alphabet`, `rfcEncodeGroup`, `rfcEncode`, `rfcDecode` | full | RFC 3548 §3 transcribed bit by bit (Table 1, 24-bit groups, zero-bit padding, '=' padding cases 1-3); decoding is its reverse. Agrees with the arithmetic mapping on every one-octet value and samples, and gives the RFC 4648 §10 test vectors (`rfc_base64_test_vectors`, `rfc_base64_agrees`). |
| 3.3.17 | anyURI: value and lexical space `Char*`, identity mapping | `anyURIDatatype` | full | RFC 3987 conditions are only "should"; not checked. |
| 3.3.18 | QName: {namespace name, local part}; mapping depends on in-scope namespaces; no canonical mapping | `QNameValue`, `NamespaceContext`, `qnameLexicalMap`, `qnameDatatype` | parameter | Namespace bindings are a parameter. |
| 3.3.19 | NOTATION: declared notations | `notationDatatype` | parameter | The set of declared notations is a parameter. |
| 3.3.19 | Schema Component Constraint: enumeration facet value required for NOTATION, and its exception | `notationDirectUseError`, `validateLiteralChecked` | full | Added in the completion pass (`notation_enumeration_required`). |
| 3.3.x | Fundamental facets of each primitive | `Primitive.fundamentalFacets` | full | Checked against F.1. |
| 3.4.1-3.4.2 | normalizedString, token | `isNormalizedString`, `isToken`, `ordinaryBuiltins` | full | Agree with whitespace normalisation (`whitespace_value_spaces_sample`). |
| 3.4.3 | language (pattern) | `isLanguage`, `ordinaryBuiltins` | full | |
| 3.4.4-3.4.12 | NMTOKEN, NMTOKENS, Name, NCName, ID, IDREF, IDREFS, ENTITY, ENTITIES | `isNMTOKEN`, `isName`, `isNCName`, `isID`, `isIDREF`, `isENTITY`, `nmtokensLexicalMap`, `idrefsLexicalMap`, `entitiesLexicalMap`, `listBuiltin` | full | ID uniqueness, IDREF targets and declared unparsed entities belong to the host language and are not modelled. |
| 3.4.13-3.4.25 | integer family (13 types), bounds and patterns | `integerSTD`, `ordinaryBuiltins` | full | |
| 3.4.26 | yearMonthDuration | `yearMonthDurationLexicalRep`, `yearMonthDurationMap`, `yearMonthDurationCanonicalMap`, `yearMonthDurationDatatype` | full | Zero-value canonical claim contradicts E.2 (Observation 12). |
| 3.4.27 | dayTimeDuration | `dayTimeDurationLexicalRep`, `dayTimeDurationMap`, `dayTimeDurationCanonicalMapLiteral`, `dayTimeDurationCanonicalMap`, `dayTimeDurationDatatype` | full | Printed canonical map is wrong (Observation 7). |
| 3.4.28 | dateTimeStamp [44], explicitTimezone required | `dateTimeStampLexicalRep`, `dateTimeStampDatatype` | full | |
| 4.1.1 | Simple Type Definition component | `STD`, `Schema` | simplified | {annotations} and {context} omitted (Annotation components and the declarations a {context} names belong to Part 1); type references are names; {fundamental facets} computed, not stored. |
| 4.1.1 | Constraints stated with the properties ({base type definition} required, {variety} required, {primitive type definition} iff atomic except anyAtomicType, {item type definition} iff list and atomic or union of atomics, {member type definitions} absent unless union and no special types, base of atomic atomic, unique names) | `STD.componentErrors`, `Schema.namesUnique`, `Schema.componentErrors` | full | Added in the completion pass; the built-ins satisfy them (`builtin_component_constraints`). "Present but empty" and "absent" member lists cannot be told apart. |
| 4.1.2 | XML representation `<simpleType>`, `<restriction>`, `<list>`, `<union>` and the property mapping: {name}, {target namespace}, {base type definition}, {final} (with finalDefault), {variety}, {facets}, {primitive type definition}, {item type definition}, {member type definitions} | `XSimpleType`, `XmlEnv`, `mapSimpleType`, `restrictionStep`, `mapRounds`, `mapSchema`, `finalOf`, `restrictSTD`, `listSTD`, `unionSTD`, `overlayFacets` | full | Abstract syntax (no XML parser, `id` and foreign attributes ignored); QName attributes are names. The overlay rule is Part 1 §3.16.6.4, now fetched: `overlayFacets` equals Part 1's overlay of the step's facets as Part 2 maps them (`overlay_agrees_with_part1`). Examples SKU, listOfFloat, font size checked through the mapping. |
| 4.1.2 | {context} and {annotations} mappings | - | omitted | They produce Part 1 components (declarations, Annotation components). |
| 4.1.3 | Constraints on XML representation (itemType xor simpleType, base xor simpleType, memberTypes non-empty) | `mapSimpleType` | full | `representation_constraints`. |
| 4.1.4 | Facet Valid, Datatype Valid (atomic, list, union, active basic member, value-based facets) | `facetValid`, `datatypeValid`, `listValid`, `unionValid`, `validateLiteral` | full | Executable with fuel 64. |
| 4.1.5 | Applicable Facets table | `applicableFacets` | full | |
| 4.1.6 | Built-in Simple Type Definitions | `anySimpleTypeSTD`, `anyAtomicTypeSTD`, `primitiveSTD`, `ordinaryBuiltins`, `builtinSchema` | full | 49 named built-ins. |
| 4.2.1 | ordered (4.2.1.1 rules 1-3.3) | `Ordered`, `fundamentalFacets` | full | |
| 4.2.2 | bounded | `fundamentalFacets` | full | |
| 4.2.3 | cardinality | `Cardinality`, `fundamentalFacets` | full | |
| 4.2.4 | numeric | `fundamentalFacets` | full | |
| 4.3 | pre-lexical / lexical / value-based facets | `FacetKind.isValueBased` | full | |
| 4.3 | ·unknown· constraining facets and datatypes: "It is not possible to perform datatype validation as defined here using ·unknown· datatypes" | `MapError.unresolved`, `mapRounds` | simplified | An unknown base type is an unresolved reference and the schema does not map; ·implementation-defined· facets have no content here, so an unknown facet element cannot be written in the abstract syntax. |
| 4.3.1 | length: Length Valid; length and minLength or maxLength; length valid restriction | `facetValid`, `valueLength`, `restrictionErrors`, `restrictionAncestors`, `lengthHistoryErrors` | full | Clauses 1.2 / 2.2 (derivation history) added in the completion pass (`length_history_examples`). |
| 4.3.2 | minLength: valid; minLength <= maxLength; valid restriction | `facetValid`, `restrictionErrors` | full | |
| 4.3.3 | maxLength: valid; valid restriction | `facetValid`, `restrictionErrors` | full | |
| 4.3.4 | pattern: pattern valid; valid restriction of pattern | `patternValid`, `overlayFacets` | full | Accumulation of patterns guarantees the restriction constraint by construction. |
| 4.3.4.2-4.3.4.3 | Several `<pattern>` in one step joined by '\|' (ORed), across steps ANDed; Schema Representation Constraint: Pattern value | `joinBranches`, `mapFacets`, `patternValueErrors` | full | Added in the completion pass (`pattern_or_and`, `representation_constraints`). |
| 4.3.4.5, 4.3.13.4 | Valid restriction of pattern / of assertions as checks on "born-binary" components | `patternRestrictionValid`, `assertionsRestrictionValid` | full | Added in the completion pass (`pattern_assertion_restriction_checks`). |
| 4.3.5 | enumeration: enumeration valid; enumeration valid restriction | `facetValid`, `enumerationValidRestriction`, `enumerationRestrictionCheck`, `enumerationRestrictionCheck_sound` | full | The restriction constraint is a `Prop` with a sound executable check (proved); through the XML mapping it holds by 4.3.5.3 Enumeration value. |
| 4.3.6 | whiteSpace: values, processing, valid restriction | `WhiteSpace`, `applyWhiteSpace`, `whiteSpaceRestrictionError` | full | |
| 4.3.7-4.3.10 | maxInclusive, maxExclusive, minExclusive, minInclusive: validation rules and all constraints | `facetValid`, `restrictionErrors` | full | |
| 4.3.11 | totalDigits: valid; valid restriction | `totalDigitsValid`, `restrictionErrors` | full | |
| 4.3.12 | fractionDigits: valid; ≤ totalDigits; valid restriction | `fractionDigitsValid`, `restrictionErrors` | full | |
| 4.3.13 | Assertions: Assertions Valid, valid restriction | `XPathEval`, `Validated.xdm`, `facetValid` | parameter | XPath 2.0 is a parameter (a stand-in knowing the two example tests is used in `assertion_examples`). |
| 4.3.13.3 | ·nearest built-in datatype·; ·XDM representation· clauses 1-4 with dynamic types | `nearestBuiltin`, `xdmDynamicTypes`, `xdmListTypes`, `xdmUnionTypes` | full | Added in the completion pass (`xdm_dynamic_types_examples`). The values themselves are `Validated.xdm`. |
| 4.3.14 | explicitTimezone: explicitOffset Valid; timezone valid restriction | `ExplicitTimezone`, `explicitTimezoneValid`, `restrictionErrors` | full | |
| 4.3 | {fixed} on facets | `Facet.fixed`, `Facet.unfix`, `restrictionErrors` | full | |
| 4.3 | XML representations of facet components (4.3.x.2) and Enumeration value (4.3.5.3) | `XFacet`, `mapFacets`, `mapFixed`, `mapNat` | full | Values validated against the base type (bounds, enumeration) or the built-in named in the summary (nonNegativeInteger, positiveInteger, boolean); `representation_constraints`. |
| B (comment) / Part 1 §3.16.2 | At most one facet element of each kind per `<restriction>`, except enumeration, pattern, assertion | `mapFacets` | full | The normative rule is in Part 1; Part 2 has only a DTD comment (Observation 25). Test suite d4_3_16si02. |
| 5.1-5.3 | Conformance classes (minimal, schema document aware, host language) | `Implementation`, `MinimallyConforming`, `SchemaDocumentAware`, `HostLanguage`, `HostLanguage.ok`, `AbstractConforms`, `XmlConforms`, `refImplementation_conforming`, `missing_builtin_not_conforming`, `builtins_abstract_conform`, `host_language_example` | full | Minimal conformance (built-ins supported, constraints on schemas, validation rules) and schema-document-aware conformance (the 4.1.2 mapping) are predicates on an implementation given as functions; "completely and correctly" is read as agreeing with `Schema.componentErrors`, `validateLiteralChecked` and `mapSchema`. Host-language requirements (5.1) and conformance of abstract and XML representations (5.3) are predicates. The reference implementation satisfies them. |
| 5.4 | Partial implementation: minimal limits | `minimalDecimalSupported`, `minimalYearSupported`, `minimalSecondSupported`, `minimalDurationSupported` | full | As data; the processor obligations are not modelled. |
| A | Schema for schema documents | - | omitted | XML document. |
| B | DTD for datatype definitions | - | informative | Non-normative appendix (DTD for datatype definitions). |
| C.1-C.2 | Illustrative XML representations of the built-ins | `ordinaryBuiltins` | informative | Illustrative, non-normative XML representations; the built-in definitions themselves are translated from the normative text (3.4) and `ordinaryBuiltins` gives their facet sets. |
| D.1 | ISO 8601 conventions, exact lexical mappings | - | informative | Informative relation to ISO 8601. |
| D.2.1 | The seven-property model, value constraints | `DT7`, `DT7.propertiesInRange`, `daysInMonth` | full | |
| D.2.2 | Lexical mappings (fragment productions [56]-[63]) | `yearFrag` … `timezoneFrag` | full | [56] read through its unbalanced parentheses (Observation 14). |
| D.3 | Deviations from ISO 8601 | - | informative | Informative. |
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
| G.4.2.4 | Unrecognised block names: \p{IsX} and \P{IsX} both all characters, or (user option) both none; warning; (user option) schema error | `UnicodeParams.unknownBlockIsEmpty`, `CharClassEsc.mem`, `RegExp.blockNames`, `unrecognizedBlockNames`, `patternValueErrors`, `XmlEnv.unknownBlocksAreErrors` | full | Error option and warning added in the completion pass (`unknown_block_option`). |
| G.4.2.5 | Multi-character escapes [97]-[98], wildcard | `multiEscMem`, `CharClass.mem` | full | |
| G | Executable matcher | `Re`, `Re.deriv`, `Re.matches`, `RegExp.toRe` | full | Agreement with `LRe` not proved (Stated claims). |
| H | Implementation-defined and implementation-dependent features | `UnicodeParams`, `ValidationEnv` | parameter | The listed choices appear as parameters. |
| I-K | Changes, glossary, references, acknowledgements | - | informative | No formal content. |

## Validation

- Section 2: float/decimal 0.1 warning (`warning_float_point_one`), '+2' as decimal/integer/byte (`plus_two_same_value`, `builtin_validation_examples`), cross-primitive distinctness and incomparability (`cross_primitive_distinct`), float equality vs identity (`float_equality_not_identity`), dateTime equal but not identical (`dateTime_equal_not_identical`), list identity/equality and the single empty list (`list_identity_equality`), the 18-item listOfString and the sizes list.
- Numbers: every worked example after E.1 (`digitRemainderSeq`, `fractionDigitSeq`, `div`/`mod`), the canonical mapping is a right inverse of the lexical mapping for decimal k/100 with |k| ≤ 300, integers −500..500, boolean, every one-octet hexBinary and base64Binary value, a float sample including the extremes, a duration sample and a dateTime sample.
- Float/double hard cases: overflow to ±INF, underflow to ±0, '-0' gives negative zero, round-half-even, NaN ≠ NaN and NaN incomparable, 0 = −0, a NaN bound gives an empty range (`nan_bound_empty`), lexical values lie in the value space.
- Date/time: the 3.3.7 timezone example, mixed-timezone incomparability (`dateTime_mixed_timezone_order`), '24:00:00' and end-of-day, the gDay "anomalous" examples, day-of-month cases, year-fragment cases, the February 29 case.
- Duration: E.3.3 table of additions, the non-commutativity example, P1M <> P30D and P1M <> P31D, P1D = PT24H, equality is identity on a sample, 'PT0S' canonical form.
- Regex: implicit anchoring examples, zipcode and SKU patterns, '[^X]', '[^]' rejected, '[a-k-z]', '[--z]' rejected, subtraction, quantifier bounds, category/block escapes including the unrecognised-block default.
- Completion pass, section 4 examples through the XML mapping: productCode (and that a derived type may add a pattern but not change the length), non-empty-string, form-input (`length_facet_examples`, `productCode_derivations`); better-us-zipcode, SKU (`pattern_facet_examples`); patterns ORed within a step and ANDed across steps (`pattern_or_and`); holidays (`holidays_example`); the token definition (`token_example`); one-hundred-or-less = less-than-one-hundred-and-one and more-than-ninety-nine = one-hundred-or-more on sample integers (`bound_examples`); celsiusBodyTemp (`celsius_example`); nonZeroInteger and triple with an XPath stand-in (`assertion_examples`); the pattern version of triple (`triple_pattern_example`, Observation 24); both bare-date definitions agree on sample dates (`bare_date_examples`); listOfFloat and the maxOccurs union (`list_union_examples`); nearest built-in and XDM dynamic types (`xdm_dynamic_types_examples`).
- Completion pass, Base64: RFC 4648 §10 test vectors for both the RFC 3548 transcription and the arithmetic mapping (`rfc_base64_test_vectors`); agreement on all one-octet values (`rfc_base64_agrees`); the 3.3.16.2 regular expression equals the Base64Binary production on 18 sample literals (`base64_regex_equivalent_sample`).
- Completion pass, constraints: 4.1.3 and facet value types (`representation_constraints`); length history (`length_history_examples`); unrecognised block names (`unknown_block_option`); NOTATION (`notation_enumeration_required`); valid restriction of pattern and assertions (`pattern_assertion_restriction_checks`); enumeration valid restriction (`enumeration_restriction_examples` and an `example` using the soundness lemma); transitive membership (`transitive_membership_examples`); the built-ins satisfy 4.1.1 (`builtin_component_constraints`); the model's overlay equals Part 1's (`overlay_agrees_with_part1`).
- Completion pass, W3C test suite (w3c/xsdtests, transcribed by hand; expected results from the test-set files and the per-element comments of the instance documents): ibmData D3_3_13 v01 (`xsdtests_d3_3_13v01`); D4_3_16 v01 + ii01, v04 + ii04, v06 + ii06 (`xsdtests_d4_3_16v01_ii01`, `xsdtests_d4_3_16v04_ii04`, `xsdtests_d4_3_16v06_ii06`); D4_3_16 si01-si04, the derivations marked valid and invalid (`xsdtests_d4_3_16_schema_invalid`); S3_16_2 v01, v02 (`xsdtests_s3_16_2_valid`) and si01-si05 (`xsdtests_s3_16_2_schema_invalid`). All 18 groups give the expected result.
- Section 4: F.1 equals the 4.2 computation for all built-ins; every built-in restriction passes the 4.3 constraints; datatype validation of built-ins (bounds, whitespace, dateTimeStamp needs a timezone, derived durations by pattern, NMTOKENS minLength 1); the size and font-size unions (active member), the myRestrictedList pattern; restriction errors (bound outside base, fixed facet changed, maxInclusive with maxExclusive, minLength > maxLength, inapplicable facet, explicitTimezone loosened); whiteSpace restriction order; precisionDecimal is not a built-in (`precisionDecimal_not_builtin`).

## Stated claims not proved

- 3.3.6.1: that comparing at the four reference dateTimes gives the same result as comparing at all dateTimes ("will always give the same result") — the order is defined by the four points, the sufficiency claim is not proved.
- 2.2.3 / 3.3.7.1: that the dateTime and duration orders are partial orders (transitivity) — checked on examples only.
- E.1: that ·floatingPointRound· returns a value in the value space for every input, and that the canonical mapping is a right inverse of the lexical mapping for every float/double, decimal, duration and date/time value — checked on samples only.
- `isFPNumber` (Prop) and `isFPNumberB` (Bool) agree — checked on samples only.
- G: that `Re.matches` decides `LRe` (matcher correctness), and that the parser accepts exactly the grammar [64]-[98] — checked on examples only.
- 4.1.4 note: that Datatype Valid as rewritten by the clauses equals membership in the lexical space of the defined datatype.
- 4.2: that the fundamental facets describe the value space truthfully (for example that "bounded = true" types really have bounds in the primitive) — only the computation rules are translated.
- 3.3.16.2: "The Base64Binary production is equivalent to the following regular expression" — checked on 18 sample literals only (`base64_regex_equivalent_sample`).
- 4.3.7 / 4.3.9: that one-hundred-or-less and less-than-one-hundred-and-one (and more-than-ninety-nine and one-hundred-or-more) have identical value spaces — checked on 8 sample literals only.
- 4.3.14: that the pattern '[^:Z]*' has "the same effect" as explicitTimezone = prohibited on date — checked on 8 sample literals only.
- RFC 3548: that decoding is the inverse of encoding — checked on all one-octet values and samples only.

## Observations

| # | Where | Verbatim quote | Choice made | In earlier audit? | Rating |
|---|---|---|---|---|---|
| 1 | E.3.6 ·gMonthDayLexicalMap· with E.3.1 ·newDateTime· | "yr be Yr when Yr is not absent, otherwise 1" … "·normalizeSecond·(yr, mo, da, hr, mi, se)" | Translated literally; `gMonthDay_feb29_literal` proves that '--02-29', which 3.3.12 explicitly allows, maps to month 3, day 1. The intent is surely that it denotes --02-29 (normalisation should use a leap year, or be skipped when the year is absent). | no | possible new specification defect; Review (2nd round): confirmed-normative, NRDFM-26. The reviewer confirmed it step by step and found no earlier report; Saxon, elementpath, Jena, xmlschema and libxml2 all keep '--02-29' as a value of its own. |
| 2 | E.1 ·digitSequenceValue· / ·fractionDigitSequenceValue· | "S_i" indexed from 0 in the sum but 1-based in the definition; "·digitValue·(S_i) − 10^−i" | Read 1-based; read "−" as "×". | no | typo; Review (2nd round): confirmed-narrow, NRDFM-27. |
| 3 | E.1 ·FractionDigitRemainderSeq· | "s_{j+1} = (s_j − 10) ·mod· 1" (printed "f − 10") | Both kept: the literal version is proved to contradict the document's own example (`fractionDigitRemainderSeq_literal_contradicts_example`); the ×10 reading is used. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-28. |
| 4 | E.1 ·scientificMap· | "·unsignedDecimalPtMap·(E)" for a possibly signed exponent | Exponent read with ·noDecimalMap·. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-29. |
| 5 | E.1 ·decimalPtCanonicalMap·, ·scientificCanonicalMap·, ·unsignedScientificCanonicalMap·, ·lastSignificantDigit· | unbound "i"; "log(n) div 1"; "s(i)[j+1]" | i read as n; k = floor(log10 n); index read as j. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-30. |
| 6 | E.2 fragment maps | "Y is necessarily the letter 'Y' followed by a numeral N"; ·duMonthFragmentMap· argument "matches duYearFrag"; ·duHourFragmentMap· body speaks of D; ·duTimeFragmentMap· uses ·duDayFragmentMap·(H); ·dayTimeDurationMap· argument "a dayTimeDuration value" | Numeral first, designator last; each fragment read with its own production. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-31. |
| 7 | E.2 ·dayTimeDurationCanonicalMap· | "Let s be dt's ·months·" … "·duYearMonthCanonicalFragmentMap·(\| s \|)" | Both kept; `dayTimeDurationCanonicalMap_literal_wrong` proves the printed one maps PT1H to 'P0M', outside the lexical space; the seconds-based reading is used. | no | defect (evident typo); Review (2nd round): confirmed-narrow, NRDFM-32. |
| 8 | E.3.5 ·timeLexicalMap· / ·dateTimeLexicalMap· / ·timezoneFragValue· | variable "M" for minuteFrag "MI"; hourFrag named "Y"; "·unsignedDecimalPtMap·(H)" applied to hourFrag | Read by the productions. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-33. |
| 9 | E.3.5 ·gDayLexicalMap· | a Return line with eight arguments and an unbound "gD" | The second, well-formed Return line is used. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-34. |
| 10 | E.3.6 ·gMonthCanonicalMap· | "·monthCanonicalFragmentMap·(gM's ·day·)" | Both kept; month used (`gMonthCanonicalMap`). | no | typo; Review (2nd round): confirmed-narrow, NRDFM-35. |
| 11 | E.3.6 ·dateTimeCanonicalMap·, ·secondCanonicalFragmentMap· | result "matches dateLexicalRep"; "less than 70" | Result read as dateTimeLexicalRep; 60. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-36. |
| 12 | 3.4.26.1 vs E.2 | "The yearMonthDuration value whose ·months· and ·seconds· are both zero has no ·canonical representation· in this datatype" | E.2 ·yearMonthDurationCanonicalMap· maps it to 'P0M', which is in the lexical space (`yearMonthDuration_zero_canonical`). E.2 is translated. | no | possible new specification defect (inconsistency); Review (2nd round): confirmed-normative, NRDFM-37. The reviewer reads it more strictly: the normative sentence before the Note ("The ·canonical mapping· is that of duration restricted in its range to the ·lexical space·") already implies that the zero value has none, so two normative definitions disagree on one value (`yearMonthDuration_zero_restricted_range`). |
| 13 | 3.4.27 | prose regex '[^YM]*[DT].*' vs facet "pattern = [^YM]*(T.*)?" | The facet pattern is used for the built-in. The two expressions differ as languages but agree on the lexical space of duration (checked on samples in `derived_duration_patterns_agree`). | no | editorial; Review (2nd round): refuted, NRDFM-38 (reason: restricted to duration's lexical space the prose regex and the facet select the same strings). |
| 14 | D.2.2 [56] yearFrag | "'-'? (([1-9] digit digit digit+)) \| ('0' digit digit digit))" — unbalanced parentheses | Read as `'-'? ([1-9] digit{3,} \| '0' digit{3})`. | no | typo; Review (2nd round): confirmed-narrow, NRDFM-39. |
| 15 | 4.3.6 note | "In order of increasing restrictiveness, the legal values for the whiteSpace facet are preserve, collapse, and replace" | The constraint (replace may become collapse, not the reverse) is translated; `whiteSpace_restriction_order` shows the order is preserve, replace, collapse. | no | defect in a note; Review (2nd round): confirmed-narrow, NRDFM-40. |
| 16 | 4.1.6 | primitive {facets} "a whiteSpace facet … in all cases"; the list of primitives omits QName and NOTATION | Only whiteSpace used; QName and NOTATION given the same definition. 3.3.7.3 and Appendix C give explicitTimezone = optional on date/time primitives, which 4.1.6 omits; it makes no difference to the checks. | no | inconsistency; Review (2nd round): confirmed-narrow, NRDFM-41. |
| 17 | 4.3.11 | "It also has no effect on the values NaN, INF, and -INF" | Ignored: totalDigits applies only to decimal, which has no such values (leftover from precisionDecimal). | no | editorial; Review (2nd round): confirmed-narrow, NRDFM-42. |
| 18 | 4.3.14.3 | "A dateTime value V is facet-valid with respect to ·explicitTimezone·" | Applied to all seven date/time primitives. | no | editorial; Review (2nd round): confirmed-narrow, NRDFM-43. |
| 19 | 4.3.10.4 | "{value} is greater the {value}" | Read "greater than". | no | typo; Review (2nd round): confirmed-narrow, NRDFM-44. |
| 20 | 3.4.7-3.4.11 | "pattern = \i\c* ∩ [\i-[:]][\c-[:]]*" | '∩' is not in the Appendix G language; read as a set of two patterns (both must match). | no | editorial; Review (2nd round): confirmed-narrow, NRDFM-45. Appendix A gives NCName's own facet '[\i-[:]][\c-[:]]*', ANDed with Name's pattern by derivation; the two-pattern set used here is the same constraint. |
| 21 | 4.2.1 note | "When new datatypes are derived from datatypes with partial orders … The value of the ordered facet is not, however, changed" | Followed: dateTimeStamp etc. keep "partial". | no | stated by the document; Review (2nd round): refuted, NRDFM-46 (reason: the Note states the behaviour deliberately). |
| 22 | 4.2.1.1 | rules 3.1 and 3.2 overlap (a union of members of one unordered primitive) | Rule 3.1 is applied first; both give the same value for built-in primitives. | no | editorial; Review (2nd round): refuted, NRDFM-47 (reason: the overlapping cases of rules 3.1 and 3.2 always give the same value). |
| 23 | 4.3.8.4 / 4.3.9.4 | "minExclusive <= maxExclusive" allows equal exclusive bounds | Translated as written (the resulting value space is empty). | no | editorial; Review (2nd round): confirmed-narrow, NRDFM-48. The reviewer rates it narrow but real: the rules are asymmetric, since minExclusive = maxExclusive = 5 is allowed in one step but the same empty type split over two steps is an error, and minInclusive = maxExclusive = 5 is an error (`exclusive_bounds_asymmetry`); xmlschema and libxml2 follow the text. |
| 24 | 4.3.13 Example (second "triple") | "The same datatype can be defined without the use of assertions, but the pattern necessary to represent the set of triples is long and error-prone: ... "([0369]\|[147][0369]*[258]\|(([258]\|[147][0369]*[147])([0369]\|[258][0369]*[147])*([147]\|[258][0369]*[258]))*"" | The printed pattern has five '(' and four ')' and is not a ·regular expression· (Pattern value fails; the same text is in the HTML source). With the unmatched '(' removed it accepts exactly the unsigned multiples of 3 (checked 0-59), but no literal with a sign, so its value space lacks -3, -6, …, which the assertion version contains; it is not "the same datatype" (`triple_pattern_example`). | no | possible new specification defect (error in a non-normative example) |
| 25 | Appendix B (DTD comment) | "There should in fact be no more than one of each of minInclusive, minExclusive, maxInclusive, maxExclusive, totalDigits, fractionDigits, length, maxLength, minLength within datatype ... On the other hand, pattern and enumeration and assertion may repeat." | Part 2 states the one-facet-per-step rule only in this non-normative comment, which omits whiteSpace and explicitTimezone; Part 1 (§3.16.2) has the normative rule for every facet except enumeration, pattern, assertion. The Part 1 rule is used; the test suite expects an error for two explicitTimezone elements in one step (d4_3_16si02). | no | editorial |

## Completion pass (December 2026)

Corrections from the review (audit/semweb/newdefects/rdf-more.md, NRDFM-26 to NRDFM-48):

- Every observation 1-23 now ends with its second-round verdict. Three were refuted (13 = NRDFM-38, 21 = NRDFM-46, 22 = NRDFM-47); no Lean theorem presents them as defects (`derived_duration_patterns_agree` only shows agreement on samples; the 4.2.1 rules are applied as written).
- Observation 12 (NRDFM-37) restated more strictly: the normative sentence of 3.4.26.1, not only its Note, conflicts with E.2; new theorem `yearMonthDuration_zero_restricted_range`.
- Observation 23 (NRDFM-48) re-rated from editorial to a narrow but real asymmetry, shown by `exclusive_bounds_asymmetry`.
- Observation 20 (NRDFM-45): noted that Appendix A gives the real NCName facet; the model's two-pattern set is the same constraint. No other part of the translation was reported wrong.

Rows moved to full:

- 3.3.16.2 base64Binary lexical mapping (RFC 3548 §3 transcribed: `rfcEncode`, `rfcDecode`).
- 4.1.2 property mapping of the XML representation (`XSimpleType`, `mapSimpleType`, `mapSchema`); the overlay rule checked against Part 1 §3.16.6.4.
- 4.1.3 the three Schema Representation Constraints.
- 4.3 XML representations of the facet components, with 4.3.5.3 Enumeration value.
- 4.3.1 clauses 1.2 / 2.2 of "length and minLength or maxLength" (`lengthHistoryErrors`).
- 4.3.5 enumeration valid restriction (`enumerationValidRestriction` with a proved-sound check).
- G.4.2.4 the user option of treating unrecognised block names as errors, and the warning.

Rows added (re-inventory): 2.4.1.3 transitive membership / intervening unions / no-cycle rule; 2.4.1.3 maxOccurs example; 3.3.19 enumeration required for NOTATION (split from the NOTATION row, which stays parameter); 4.1.1 property constraints and unique names; 4.1.2 {context} and {annotations} (omitted); 4.3 unknown facets and datatypes (simplified); 4.3.4.2-4.3.4.3 several patterns in one step and Pattern value; 4.3.4.5 / 4.3.13.4 explicit checks; 4.3.13.3 nearest built-in and XDM dynamic types; one facet of each kind per step (Part 1; Observation 25).

New files: `Components.lean` (the new constraints), `XmlRepresentation.lean` (the XML mapping), `Checks.lean` (RFC 3548, the section 4 examples, the test-suite sample, the review restatements). No existing declaration was renamed or deleted, and no existing file was edited apart from the umbrella's import list and summary comment.

New validation: every section-4 example not checked before (18 type definitions), RFC 4648 test vectors, 18 groups from the W3C test suite (all give the expected result); see Validation.

New observations: 24 (the "triple" pattern example is not a regular expression, and even repaired does not define the same datatype: possible new specification defect in a non-normative example); 25 (editorial).

Still simplified or omitted, with reasons:

- 4.1.1 Simple Type Definition: {annotations} and {context} are Part 1 components (Annotation, declarations).
- 4.1.2 {context} and {annotations} mappings: omitted for the same reason.
- 4.3 unknown facets: implementation-defined facets have no content in this document, so they cannot be written in the abstract syntax.
- C.1-C.2: illustrative XML of the built-ins; their facet sets are those of 3.4, already used.
- 1, 5.1-5.3, A, B, D.1, D.3, I-K: no formal content, conformance statements about processors, the schema for schemas and DTD as XML documents, or informative text.
- Parameters unchanged: the Unicode database and XML name characters, namespace bindings for QName, declared notations, XPath 2.0, the implementation-defined choices of Appendix H.
