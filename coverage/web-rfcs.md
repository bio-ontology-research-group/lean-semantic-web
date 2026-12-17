# Web RFCs (URI Template, JSON Canonicalization Scheme, Web Linking, Prefer, PATCH): Lean translation coverage

## Documents

All saved under `$DATA/semweb-audit-scratch/full/web-rfcs/src/` (`$DATA` = `<data>`), fetched 11 December 2026. Each errata page was saved as HTML and as a text copy (`errata-rfcNNNN.html`, `.txt`).

- RFC 6570 "URI Template", IETF Standards Track, March 2012, https://www.rfc-editor.org/rfc/rfc6570.txt (saved `rfc6570.txt`). Errata (https://www.rfc-editor.org/errata/rfc6570): one verified, ID 6937 (Section 2.1, `literals` gains `'`), translated; one rejected, ID 3733 (prefix on lists), not applied. **Main document, covered first.**
- RFC 8785 "JSON Canonicalization Scheme (JCS)", Independent Submission, Informational, June 2020, https://www.rfc-editor.org/rfc/rfc8785.txt (saved `rfc8785.txt`). Verified errata: 7920 (Section 5: a parser SHOULD reject -0) and 6292 (Section 3.2.2.2 cites ECMA-262 24.5.2.2, not 24.3.2.2); both applied. The normative reference ECMA-262 10th edition (2019) was fetched from https://262.ecma-international.org/10.0/index.html (saved `ecma262-10.html`); the three sections used (7.1.12.1 NumberToString with Notes 1 - 3, 24.5.2.2 QuoteJSONString with Table 62, 24.5.2.3 UnicodeEscape) are extracted to `ecma262-excerpts.txt`.
- RFC 8288 "Web Linking", IETF Standards Track, October 2017, https://www.rfc-editor.org/rfc/rfc8288.txt (saved `rfc8288.txt`). Errata: verified 5878 (B.2 steps 15 - 16 act on `target_attributes`) and 5319 (`LOALPHA = %x61-7A`), both applied; held for document update 9381 (B.2 step 18, discard the comma between link-values), translated as an option; reported 9091 (relation types compared ASCII case-insensitively), 5168, 5169 (editorial), not applied but used in Observation 12; rejected 9024.
- RFC 7240 "Prefer Header for HTTP", IETF Standards Track, June 2014 (updated by RFC 8144, not translated), https://www.rfc-editor.org/rfc/rfc7240.txt (saved `rfc7240.txt`). Verified errata 4439 (new `preference` grammar) and 4316 (`delay-seconds`), applied (the printed grammar is kept too); reported 4625, 4955, 5282 noted; rejected 4317.
- RFC 5789 "PATCH Method for HTTP", IETF Standards Track, March 2010, https://www.rfc-editor.org/rfc/rfc5789.txt (saved `rfc5789.txt`). Verified errata 3169 (415 for media types without PATCH semantics), 5521 (2.1 response without Content-Location), 7513 (editorial link), applied; rejected 3419.
- Lean: `LeanSemanticWeb/Specs/WebRfcs.lean` (umbrella) and `LeanSemanticWeb/Specs/WebRfcs/{Common, UriTemplate, UriTemplateExamples, JcsNumber, Jcs, JcsExamples, Linking, LinkingExamples, Prefer, Patch, Gap}.lean` (names written `Gap.x` are in the sub-namespace `Gap`), namespace `LeanSemanticWeb.Specs.WebRfcs` (sub-namespaces `UriTemplate`, `Jcs`, `Linking`, `Prefer`, `Patch`). No other `LeanSemanticWeb` module is imported. The RFC 3986 / 3987 character classes that RFC 6570 imports (`unreserved`, `reserved`, `gen-delims`, `sub-delims`, `pct-encoded`, `ucschar`, `iprivate`) are copied into `Common` from the RFC 6570 text (section 1.5), not imported from the IRI module. There is no earlier fragment module or audit report for these documents, so every observation below is new to this audit (several are already known as RFC errata, as stated).

## Summary

- Inventory: 209 items, one table row each (RFC 6570: 65, RFC 8785: 46, RFC 8288: 51, RFC 7240: 26, RFC 5789: 21). Status: 162 full, 6 simplified, 10 parameter, 4 omitted, 27 informative. The rows still `simplified` or `omitted` need a notion the text leaves undefined ("natural place", "higher precision", "ecosystem", "honoured", "enough information", "adequate precautions") or RFC 7230 2.5; none of the five documents' grammars, algorithms or examples is omitted.
- Lean: 4102 lines in 12 files (the umbrella and the 11 files of `WebRfcs/`; `Gap.lean` holds the predicates and arguments of the items that are statements about senders, clients or implementations); 120 theorems. Most are `decide` checks (almost all `decide +kernel`) on the documents' own examples and test vectors; the others are general proofs (operator characters, the Appendix A table against the 3.2.1 separator table, soundness of the number search, the UTF-16 order, the link-sharing rule of RFC 8288 3.3, the anchor rule, "unknown preferences are ignored", the server's reading invariant under parameter order, PATCH atomicity, entity headers ignored, 415 and 412 behaviour, a signature made as in RFC 8785 Appendix F verifies, a pure subtype reviver changes nothing).
- Checks against the documents: every example of RFC 6570 sections 1.1, 1.2 (all four Level tables), 2.4.1, 2.4.2 and 3.2.1 - 3.2.9 (about 190 template / expansion pairs), each against both the normative expansion of Section 3 and the Appendix A algorithm; every row of RFC 8785 Appendix B (26 rows, including NaN and Infinity), the 3.2.2 sample through `JSON.stringify`, its canonical form (3.2.3) and its exact UTF-8 bytes (3.2.4), the 3.2.3 sorting test, Appendices C, D and E; every example of RFC 8288 3.5 against both the normative reading and Appendix B; the RFC 7240 examples of 2, 2.1, 3 and 4; the RFC 5789 examples of 2.1, 3.1 and 3.2.
- The three most important limits, in plain words: (1) Numbers in JCS are exact: a binary64 value is its bit pattern, decoded to a fraction, and ECMAScript's "Number value for" and NumberToString are computed with whole-number arithmetic, so nothing about floating point is assumed; but the claim that the shortest-digits search finds the least number of digits is proved only for its "the decimal rounds back to the value" half, not for minimality (the 26 Appendix B rows agree). (2) Everything RFC 8288 delegates is a parameter: URI and URI-reference syntax, relative resolution (RFC 3986 5.2), RFC 8187 decoding, language tags, media queries and media types; the reference instance used by the examples has a simplified resolver (no dot-segment removal) and character-set-only URI checks. (3) The HTTP documents (Prefer, PATCH) are translated as header grammars, a server's reading of preferences, and a single-step PATCH server over an abstract resource store; time, caches, proxies and connections are reduced to Boolean checks on header lists, and the patch format is a parameter (a toy format is used for the examples).

## Coverage table

### RFC 6570 URI Template

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1 | Terms: expression, expansion, template processor | `Expression`, `expand`, `appendixA` | full | |
| 1.1 | Overview example `foo{?query,number}` (three variable sets) | `ex_1_1`, `ex_1_1_levels` | full | |
| 1.1 | Expanded before resolution; IRI templates transformed by RFC 3987 3.2 | `Gap.expandThenResolve`, `Gap.expandToIri`, `Gap.expandThenResolve_id`, `Gap.expand_then_resolve_example` | parameter | Expansion comes first, then resolution (RFC 3986 5.2) and the IRI step (RFC 3987 3.2) are arguments; the example resolves against a base with the reference resolver. |
| 1.2 | Levels 1 - 4 | `Expression.level`, `templateLevel`, `levels` | full | |
| 1.2 | Level 1 examples | `ex_1_2_level1` | full | |
| 1.2 | Level 2 examples | `ex_1_2_level2` | full | |
| 1.2 | Level 3 examples | `ex_1_2_level3` | full | |
| 1.2 | Level 4 examples | `ex_1_2_level4a/b/c` | full | |
| 1.3 | Design considerations | - | informative | Informative restatement of Section 3. |
| 1.4 | Limitations, variable matching | - | informative | Informative; no matching algorithm is defined. |
| 1.5 | RFC 2119 keywords | - | informative | Editorial. |
| 1.5 | Imported ABNF: ALPHA, DIGIT, HEXDIG | `isALPHA`, `isDIGIT`, `isHEXDIG` | full | HEXDIG case-insensitive as stated. |
| 1.5 | Imported ABNF: pct-encoded, unreserved, reserved, gen-delims, sub-delims | `startsPct`, `isUnreserved`, `isReserved`, `isGenDelim`, `isSubDelim` | full | Copied, not imported. |
| 1.5 | Imported ABNF: ucschar, iprivate | `isUcschar`, `isIprivate` | full | |
| 1.6 | Terminal values are Unicode code points | `Char` throughout | full | |
| 1.6 | User-provided values SHOULD be NFC | `normalizeVars`, `expandNFC` | parameter | NFC tables not in core Lean. |
| 1.6 | MUST encode as UTF-8 then pct-encode | `utf8Encode`, `pctEncodeChar` | full | |
| 2 | `URI-Template = *( literals / expression )` | `parseTemplateF`, `parseTemplate`, `isURITemplate` | full | |
| 2 | Lower-level processor MAY exclude higher rules; RECOMMENDED full parser | `Gap.LevelLimitedProcessor`, `Gap.LevelLimitedProcessor.recommended`, `Gap.LevelLimitedProcessor.unsupported`, `Gap.level2_identifies_unsupported`; `appendixA` with `implLevel2`, `level2_processor` | full | The MAY (a limited processor may exclude higher rules) is permitted by `implLevel2`; the RECOMMENDED is a predicate: the parser equals the full Level 4 parser, and a well-formed template of a higher level is flagged as unsupported, a malformed one is not. |
| 2.1 | Literals copied or pct-encoded (intent) | `expandLiteral` | full | |
| 2.1 | `literals` production (with erratum 6937) | `isLiteralChar`, `isLiteralCharOrig`, `literal_erratum_ascii`, `erratum_6937` | full | Both versions; the corrected one is used. |
| 2.2 | Optional operator, default simple expansion | `parseExpression`, `expandExpr` | full | |
| 2.2 | `expression`, `operator`, `op-level2`, `op-level3`, `op-reserve` | `Operator`, `opOfChar`, `Operator.char`, `opOfChar_char` | full | |
| 2.2 | Operator meanings `+ # . / ; ? &` | `expandExpr` | full | |
| 2.2 | op-reserve reserved for extensions; `$ ( )` excluded | `reserved_operator`, `grammar_checks` | full | |
| 2.3 | `variable-list`, `varspec`, `varname`, `varchar` | `parseVariableList`, `varlistTail`, `parseVarspec`, `parseVarname`, `varnameTail`, `parseVarchar` | full | |
| 2.3 | Names case-sensitive; pct-encoded triplets not decoded, distinct variables | `lookup`, `varname_pct_distinct` | full | |
| 2.3 | Unknown / undefined variables | `lookup`, `lookupDefined` | full | Absence of a binding = undefined. |
| 2.3 | Empty string is defined | `Value.defined` | full | |
| 2.3 | Composite values (list, associative array) | `Value` | full | Members may be undefined. |
| 2.3 | Empty list undefined; array with no defined value undefined | `Value.defined`, `X{.empty_keys}` in `ex_3_2_5` | full | |
| 2.4 | `modifier-level4` | `Modifier`, `parseModifier` | full | |
| 2.4.1 | `prefix`, `max-length` (< 10000, no leading 0) | `parseMaxLength`, `takeDigits`, `grammar_checks` | full | |
| 2.4.1 | Prefix counts characters; whole value if longer | `expandValue` (`List.take`) | full | |
| 2.4.1 | Prefix not applicable to composite values | `expandValue`, `Gap.modifierApplicable`, `Gap.prefix_inapplicable_ignored` | full | Where the prefix is not applicable (composite values) the expansion equals that without the modifier; the text states only inapplicability (Observation 3). |
| 2.4.1 | Examples (`var`, `semi`) | `ex_2_4_1` | full | |
| 2.4.2 | `explode`; composite expanded member by member | `expandValue` | full | |
| 2.4.2 | Structures as associative arrays with "." hierarchy | `Gap.Struct`, `Gap.Struct.flatten`, `Gap.structValue`, `Gap.struct_hierarchy` | full | A structure is an associative array whose names are `outer.inner` for substructure fields; only defined fields are expanded. |
| 2.4.2 | Only defined fields present | `expandValue` (`filterMap`) | full | |
| 2.4.2 | Examples (`year`, `dom`, `/mapper{?address*}`) | `ex_2_4_2` | full | |
| 3 | Scan, copy literals, replace expressions; values formed before expansion (MUST) | `expandParts`, `expand` | full | The variables are one argument, fixed for the run. |
| 3 | Error outside an expression: cease, keep remainder, report (SHOULD) | `appALoop`, `AErr.badLiteral`, `error_handling` | full | |
| 3 | Error inside an expression: copy unexpanded, continue, report (SHOULD) | `appAExpr`, `appAVarspecs`, `error_handling` | full | |
| 3.1 | Literal expansion | `expandLiteral`, `utf8_encoding` | full | |
| 3.2 | Expression delimiting, no nesting; type from first character; Level 1 / 2 limits | `splitClose`, `parseExpression`, `Expression.level` | full | |
| 3.2 | Variable values used by the examples | `vars32` | full | `undef` is an absent binding. |
| 3.2.1 | Undefined ignored; all undefined gives empty | `definedVars`, `expandExpr` | full | |
| 3.2.1 | Allowed sets U and U+R; `%` MUST become `%25` | `encodeU`, `encodeUR`, `encodeFor` | full | |
| 3.2.1 | Value static over the expansion (MUST) | `expand` | full | By construction. |
| 3.2.1 | String values; prefix by code points | `expandValue` | full | Observation 2. |
| 3.2.1 | Associative arrays, with and without explode | `expandValue`, `explodedPair` | full | |
| 3.2.1 | Separator table | `separator`, `opRow_sep` | full | |
| 3.2.1 | Lists, with and without explode, named types | `expandValue`, `expandsNamed` | full | |
| 3.2.1 | Examples (`count`) | `ex_3_2_1` | full | |
| 3.2.2 | Simple string expansion and examples | `expandSimple`, `ex_3_2_2` | full | |
| 3.2.3 | Reserved expansion and examples | `expandReserved`, `ex_3_2_3` | full | |
| 3.2.4 | Fragment expansion and examples | `expandFragment`, `ex_3_2_4` | full | |
| 3.2.5 | Label expansion and examples | `expandLabel`, `ex_3_2_5` | full | |
| 3.2.6 | Path segment expansion and examples | `expandPath`, `ex_3_2_6` | full | |
| 3.2.7 | Path-style parameters and examples | `expandPathParams`, `ex_3_2_7` | full | |
| 3.2.8 | Form-style query and examples | `expandQuery`, `formPair`, `ex_3_2_8` | full | |
| 3.2.9 | Form-style continuation and examples | `expandQueryCont`, `ex_3_2_9` | full | |
| 4 | Security considerations | - | informative | No formal content. |
| App. A | Value table (first, sep, named, ifemp, allow) | `OpRow`, `opRow`, `opRow_sep` | full | |
| App. A | Left-to-right algorithm with error states | `appendixA`, `appALoop`, `appAExpr`, `appAVarspecs`, `appAValue` | full | Error positions recorded; `{var:}` and `{var:0}` treated as varspec errors (the appendix is silent). Differs from 3.2.1 in two places (Observations 4, 5) and accepts empty varspecs (Observation 6). |

### RFC 8785 JSON Canonicalization Scheme

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction, design rationale | - | informative | Informative. |
| 2 | Terminology (BCP 14) | - | informative | Editorial. |
| 3 | Appendix F is the RECOMMENDED way to add JCS to tools | `Gap.SignatureScheme`, `Gap.signObject`, `Gap.verifyObject`, `Gap.sign_verify` | parameter | Appendix F is read as: canonicalise the serialised data, sign, store the signature as a designated property; verify by removing it, canonicalising and verifying. The signature algorithm and key are the argument `SignatureScheme`; `sign_verify` proves that a signature made this way verifies. |
| 3.1 | Data created by parsing or programmatically | `JValue`, `parseJson` | full | |
| 3.1 | Objects MUST NOT have duplicate property names | `noDupNames`, `IJson`, `JcsError.duplicateProperty`, `errors_and_escapes` | full | |
| 3.1 | Strings MUST be expressible as Unicode | `validUnicode`, `utf16Decode` | full | |
| 3.1 | Numbers MUST be expressible as binary64 | `JValue.number` (bit pattern), `numberOfDecimal`, `appendix_D` | full | Overflow to Infinity makes `IJson` false. |
| 3.1 | Big numbers RECOMMENDED as strings (App. D) | - | omitted | Application guidance; App. D overflow checked. |
| 3.1 | Parsed strings MUST NOT be altered; Unicode preserved "as is", no normalisation | `Gap.PreservesStrings`, `Gap.strings_not_normalised`, `Gap.PureSubtypes`; `parseStringBody`, `serializeString` | full | The MUST is a predicate over any parser and serialiser pair: a string without characters needing an escape comes back unchanged, with no normalisation. The reference pair is checked on a precomposed and a decomposed e-acute (they stay distinct); the predicate is not proved for the reference pair for all strings. |
| 3.2 / App. A | Sample ECMAScript canonicalizer | `serialize`, `serializeList`, `serializeProps` | informative | Sample ECMAScript code (Appendix A); the document states no requirement of its own for it. `serialize` follows the same steps. |
| 3.2.1 | No whitespace between tokens (MUST NOT) | `joinComma`, `nested` | full | |
| 3.2.2 | Sample and its `JSON.stringify` output | `sample322`, `sample_3_2_2_stringify`, `stringifyString` | full | |
| 3.2.2.1 | Literals null, true, false | `serializeLiteral`, `serialize` | full | |
| 3.2.2.2 | U+0000 - U+001F: `\b \t \n \f \r` or lowercase `\u00hh` | `escapeCodePoint`, `hex4`, `errors_and_escapes` | full | |
| 3.2.2.2 | Other code points as is; `\\` and `\"` | `escapeCodePoint` | full | |
| 3.2.2.2 | Enclosed in double quotes | `serializeString` | full | |
| 3.2.2.2 | Lone surrogates MUST be an error | `JcsError.loneSurrogate`, `errors_and_escapes` | full | Observation 14. |
| 3.2.2.2 / erratum 6292 | ECMA-262 24.5.2.2 QuoteJSONString, Table 62, 24.5.2.3 UnicodeEscape | `escapeCodePoint`, `hex4` | full | |
| 3.2.2.3 | Numbers per ECMA-262 7.1.12.1 with Note 2 | `numberToString`, `step5`, `step5AtK`, `choose`, `formatSNK`, `serializeNumber` | full | Exact; search fuel 1100 digits. |
| 3.2.2.3 | ECMA-262 7.1.12.1 steps 1 - 4 (NaN, ±0, negative, Infinity) | `numberToString`, `nan_infinity` | full | |
| 3.2.2.3 | ECMA-262 7.1.12.1 step 5 (without Note 2) | `Step5Admissible` | full | As a relation. |
| 3.2.2.3 | ECMA-262 7.1.12.1 steps 6 - 10 (formatting) | `formatSNK` | full | |
| 3.2.2.3 | ECMA-262 6.1.6 "the Number value for x" | `numberValueFor`, `numberValueForSigned`, `roundHalfEven` | full | Round to nearest, ties to even, 2^1024 as Infinity. |
| 3.2.2.3 | IEEE 754 binary64 encoding | `decode`, `Num64`, `ratOf` | full | |
| 3.2.2.3 | NaN / Infinity MUST be an error | `JcsError.nanOrInfinity`, `nan_infinity` | full | |
| 3.2.2.3 | V8 / Ryu as references | - | informative | Informative. |
| 3.2.3 | Canonical sample | `sample_3_2_3_canonical` | full | |
| 3.2.3 | Sort recursively; scan arrays, keep array order | `serialize` | full | |
| 3.2.3 | Sort on raw (unescaped) names | `serializeProps` (sorts on the name units) | full | |
| 3.2.3 | UTF-16 code units, unsigned, lexicographic rule | `precedes`, `precedes_irrefl`, `precedes_asymm`, `precedes_trans`, `insertProp`, `sortProps`, `sortProps_length` | full | |
| 3.2.3 | "In plain English" order | `sort_plain` | full | |
| 3.2.3 | Sorting test data and expected order | `sortTest`, `sort_test` | full | |
| 3.2.3 | Note on UTF-8 / UTF-32 sorting | - | informative | Informative. |
| 3.2.4 | UTF-8 encoding (MUST) and byte listing | `canonicalize`, `utf8EncodeList`, `bytes324`, `sample_3_2_4_bytes` | full | |
| 4 | IANA | - | informative | "This document has no IANA actions." |
| 5 | Sanity checks on input | - | informative | No formal content. |
| 5 | MUST parse + I-JSON check, ecosystem check, signature check; abort on failure | `verifyReceived`, `Gap.verifyReceivedWith` | simplified | The three steps and the abort are translated; "the conventions defined by the ecosystem" is left undefined by the text and is an argument, the signature check is an argument. |
| 5 / erratum 7920 | Parser SHOULD reject -0 | `parseValue` (`rejectNegZero`), `erratum_7920` | full | |
| App. B | Table 1, all 26 rows | `appendixB`, `appendix_B`, `jcsNumber` | full | |
| App. B | Note (1) SHOULD keep integers within ±(2^53 - 1) | `Gap.safeInteger`, `Gap.safeInteger_rows` | full | The SHOULD is a predicate on a bit pattern: an integer value has absolute value at most 2^53 - 1. Table 1's own integer row 2^53 ("Max pos int (1)") is outside it (Observation 18). |
| App. B | Notes (2) - (4) | `appendix_B`, `appendix_B_note4` | full | |
| App. C | Wire format; property order of the address record | `appendix_C`, `canonical_idempotent_samples` | full | |
| App. D | Numbers without a natural place MUST be wrapped as strings | `appendix_D` | omitted | Application obligation; only the overflow of `1.4e+9999` is checked. |
| App. E | Subtypes MUST be treated as immutable strings; canonical output | `Gap.reviveTop`, `Gap.PureSubtypes`, `Gap.pure_reviver_unchanged`, `Gap.subtype_impure_differs`; `appendix_E` | full | A conversion applied while parsing is a reviver; a pure one leaves every string unchanged (proved: the object is unchanged). The on-the-fly BigInt reading turns "055" into "55" and is shown not pure; the canonical output of the pure reading is the Appendix E string. |
| App. F - I | Implementation guidelines, implementations, other efforts, portal | - | informative | Informative. |
| (RFC 8259) | JSON text parsing (delegated) | `Gap.verifyReceivedWith`, `Gap.verifyReceived_eq`; reference instance `parseJson`, `parseValue`, `parseElements`, `parseMembers`, `parseStringBody`, `parseNumberText` | parameter | RFC 8259 text parsing is the argument `parse` of the verification sequence; `parseJson` is the reference instance (no byte-order mark, no depth limit beyond fuel). The canonicaliser itself works on parsed values. |

### RFC 8288 Web Linking

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | - | informative | Introduction. |
| 1.1 | Imported RFC 7230 rules: token, quoted-string, SP, BWS, OWS, RWS, DIGIT; LOALPHA (erratum 5319) | `isTchar`, `isToken`, `parseQuotedBody`, `isQdtext`, `isObsText`, `skipOWS`, `isLOALPHA` | full | |
| 1.1 | URI, URI-Reference (RFC 3986) | `Delegates.isURI`, `Delegates.isUriReference` | parameter | Reference: character-set checks only. |
| 1.1 | type-name/subtype-name, media-query-list, Language-Tag | `Delegates.isMediaType`, `isMediaQueryList`, `isLanguageTag` | parameter | |
| 1.2 | Conformance and error handling per RFC 7230 2.5 | - | omitted | Delegated, no formal content here. |
| 2 | Link = context, relation type, target, attributes | `Link` | full | Anonymous context = `none`. |
| 2 | Contexts / targets are IRIs; conversion to URIs | `Gap.Link.serialisedTarget` | parameter | The IRI to URI conversion (RFC 3987 3.1) is an argument used when the serialisation does not support IRIs. |
| 2 | Cardinality unrestricted; ordering not significant | `sameLinks` | full | |
| 2 | Serialisations and applications | - | informative | Descriptive: what serialisations and applications are. |
| 2.1 | Relation types SHOULD NOT infer semantics from other links | `Gap.NoCrossLinkSemantics` | full | An interpretation of a link in a set of links depends on that link only, except for the exception relation the argument names (alternate with stylesheet in HTML). |
| 2.1.1 | Registered names conform to `reg-rel-type`; compared case-insensitively | `RelationType`, `isRegRelType`, `RelationType.eqv` | full | Observation 12. |
| 2.1.1 | MUST NOT constrain media types; SHOULD be appropriately specific | `Gap.RelTypeDefinition`, `Gap.RelTypeDefinition.conforms`, `isRegRelType` | simplified | The name rule and the MUST NOT on constraining media types are translated; "appropriate to the specificity" is a judgement the text leaves undefined. |
| 2.1.1 | URI-prefixed registered names NOT RECOMMENDED / MUST NOT in serialisations | `Gap.prefixedRegistered`, `Gap.RecommendedRelationUse`, `Gap.SerialisationUse`, `Gap.prefixed_example` | full | NOT RECOMMENDED: a prefixed registered name; MUST NOT: such a name in a serialisation that does not accommodate it. The application-defined base URI is an argument. |
| 2.1.1.1 - 2.1.1.2 | Registration procedure | - | informative | The registry address and how requests are made ("can be made"); a procedure of IANA, no requirement. |
| 2.1.2 | Extension relation types are URIs; SHOULD NOT dereference; SHOULD be controlled | `classifyRelType`, `RelationType.eqv` | simplified | Syntax and case-insensitive comparison are translated; "clients SHOULD NOT automatically access" is client behaviour over time and "under the control of the person or party defining it" is a social notion. |
| 2.1.2 | Compared as strings, case-insensitively; lower case SHOULD | `RelationType.eqv`, `reg_ext_distinct` | full | |
| 2.2 | Target attributes are key/value pairs | `Link.attrs` | full | |
| 2.2 | Names SHOULD be tokens without `% ' *`; MUST compare case-insensitively | `recommendedAttrName`, `attrNameEq` | full | |
| 2.2 | Attribute definitions SHOULD specify value serialisation and multiplicity | `Gap.AttributeDefinition`, `Gap.AttributeDefinition.wellSpecified`, `Gap.attribute_definition_example` | full | A definition states the value serialisation and the meaning of multiple occurrences, and its name follows `recommendedAttrName`. |
| 3 | `Link = #link-value`, `link-value`, `link-param` | `parseLinkField`, `parseListTail`, `parseLinkValue`, `parseParams`, `parseLinkParam`, `grammar` | full | Exact parser; recipient form of `#rule` (empty elements). |
| 3 | Both token and quoted-string MUST be parsed; equivalent | `ParamValue`, `ParamValue.value`, `token_quoted_equiv` | full | |
| 3 | Established link-params | `firstParam`, `targetAttrs` | full | |
| 3.1 | Target resolved (MUST), content base not applied | `linksOfValue`, `Delegates.resolve` | full | Resolver is a parameter. |
| 3.2 | Default context = representation URL; anchor overrides, resolved (MUST) | `linksOfValue`, `ex_anchor` | full | Observation 9 (which anchor). |
| 3.2 | Applications may ignore anchored links; MUST NOT process without the anchor | `linksIgnoringAnchored`, `ignoring_anchor` | full | |
| 3.2 | Anonymous context | `Link.context = none` | full | |
| 3.3 | rel MUST be present, not more than once; later ignored | `relTypesOf`, `keepFirsts`, `no_rel_no_link`, `cardinality`, `senderOk` | full | |
| 3.3 | Several relation types give several links sharing context, target, attributes | `links_share`, `links_count`, `ex_two_rels` | full | |
| 3.3 | `rev` (reverse direction, deprecated) | `revLinks`, `rev_reading` | full | `rev` is the reverse reading; it is also kept as a target attribute because B.2 step 14 does so (Observation 8). |
| 3.3 | `relation-type`, `reg-rel-type`, `ext-rel-type` ABNF; `*( 1*SP relation-type )` | `classifyRelType`, `isRegRelType`, `splitSP` | full | `URI` delegated. |
| 3.3 | Extension types absolute URIs, quoted when not tokens (MUST) | `senderOk`, `classifyRelType` | full | |
| 3.4 | Target attributes serialised as parameters | `targetAttrs` | full | |
| 3.4.1 | hreflang: Language-Tag, may repeat | `targetAttrs`, `cardinality`, `senderOk` | full | Syntax delegated. |
| 3.4.1 | media: quoted if `;` `,`; at most one; later ignored | `keepFirsts`, `senderOk` | full | |
| 3.4.1 | title: at most one; later ignored | `keepFirsts`, `cardinality` | full | |
| 3.4.1 | title*: RFC 8187, at most one; preferred over title (SHOULD) | `applyStarForms`, `star_forms`, `ex_title_star` | full | Decoder delegated. |
| 3.4.1 | type: at most one; type-name "/" subtype-name | `keepFirsts`, `senderOk`, `cardinality` | full | |
| 3.4.2 | Extension attributes; `*` forms the same attribute (SHOULD), fallback (MAY) | `applyStarForms`, `star_forms` | full | |
| 3.5 | Examples (six fields) | `ex_previous`, `ex_extension`, `ex_anchor`, `ex_title_star`, `ex_two_rels`, `ex_combined`, `appB_examples` | full | |
| 4 | IANA | - | informative | IANA registrations (header field, registries); no requirement on documents or implementations. |
| 5 | Security considerations | - | informative | No formal content. |
| 6 | Internationalisation: anchor and relation types are URIs | `Gap.IriConversionOk`, `Gap.Link.serialisedTarget`; `isRegRelType` | parameter | The conversion of IRIs to URIs is an argument constrained to yield a URI-Reference; relation types are URIs by `classifyRelType`; registered names are lower case by the grammar. |
| App. A | HTML and Atom serialisations | - | informative | Informative. |
| App. B.1 | Header set to links | `b1` | full | |
| App. B.2 | Link field value (errata 5878; 9381 optional) | `b2`, `b2Attrs`, `b2Star`, `appB_combined_field` | full | Observations 7, 13. |
| App. B.3 | Parameters | `b3`, `spanName`, `spanUnquoted` | full | Undecodable `*` value kept as is. |
| App. B.4 | Quoted string | `b4`, `b4Body` | full | |
| App. C | Changes from RFC 5988 | - | informative | Informative. |
| (RFC 8187) | `ext-value` decoding | `Delegates.decodeExtValue`, `refDecodeExtValue`, `pctDecode` | parameter | Reference: UTF-8 and ISO-8859-1. |
| (RFC 3986 5.2) | Relative resolution | `Delegates.resolve`, `refResolve` | parameter | Reference is simplified (no dot segments). |
| - | Rendering a link-value | `renderLinkValue`, `renderLinkField`, `render_parse` | full | Added for round-trip checks. |

### RFC 7240 Prefer

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | - | informative | Introduction. |
| 1.1 | Imported rules token, word, OWS, BWS, #rule; delay-seconds (erratum 4316) | `parseWord`, `skipOWS`, `parseDelaySeconds` | full | `word = token / quoted-string` (Observation 15). |
| 2 | `Prefer`, `preference`, `parameter` as printed | `parseTokenWord`, `parsePreference false`, `parsePrefer false` | full | |
| 2 | Grammar of erratum 4439 | `parsePrefParam`, `parsePreference true`, `erratum_4439` | full | |
| 2 | Unknown preferences MUST be ignored, no error | `understand`, `unknown_ignored` | full | |
| 2 | Empty values equal no value | `Preference.normalize`, `ex_equivalent_forms` | full | |
| 2 | Parameter meaning per preference; parameter order not significant | `Gap.Preference.equiv`, `Gap.EquivLists`, `Gap.understand_param_order` | full | Parameters equal up to order; the server's reading is proved invariant under such equivalence. |
| 2 | Names case-insensitive, values case-sensitive | `Preference.normalize`, `understand`, `case_and_first` | full | |
| 2 | End to end; proxy MUST forward unless Connection lists Prefer | `proxyForwardsOk`, `vary_and_proxy` | full | |
| 2 | Proxies may honour preferences; tokens MAY define intermediary rules | - | informative | No formal content. |
| 2 | Several fields = one comma-joined field | `preferencesOf`, `joinFields`, `ex_multiple_fields` | full | |
| 2 | SHOULD NOT repeat; first instance counts; later SHOULD be ignored | `firstOccurrences`, `case_and_first` | full | |
| 2 | SHOULD NOT be used for content negotiation | `Gap.NoContentNegotiation` | full | The chosen media type does not depend on the preferences. |
| 2 | Vary MUST list Prefer, or MAY be `*` | `varyOk`, `vary_and_proxy` | full | |
| 2 | Prefer vs Expect | - | informative | Informative. |
| 2.1 | Examples 1 - 3 | `ex_2_1_1`, `ex_2_1_2`, `ex_2_1_3` | full | Observation 11. |
| 3 | `Preference-Applied`, `applied-pref`; MAY indicate honoured preferences | `parseAppliedList`, `appliedOk` | simplified | "Honoured" read as "occurs in the request". |
| 3 | Example | `ex_sections_3_4` | full | |
| 4.1 | respond-async | `understand`, `ex_sections_3_4` | full | |
| 4.2 | return=representation / minimal; minimal response at server's discretion | `ReturnPref`, `understand`, `Gap.ResponseKind`, `Gap.ResponseAllowed`, `Gap.return_pref_server_discretion` | full | Parsing of return=representation and return=minimal; the choice of the response is solely at the server's discretion, so no response kind is excluded. |
| 4.2 / 4.4 | Mutually exclusive values "can be treated as though neither were specified" | `understandExclusive`, `mutual_exclusion` | full | Observation 10. |
| 4.3 | wait = delta-seconds | `parseDelaySeconds`, `understand` | full | |
| 4.4 | handling=strict / lenient | `HandlingPref`, `understand` | full | |
| 5, 5.1 | Registration template and expert review | `registry_names_ok`, `Gap.RegistrationRequest`, `Gap.expertChecks`, `Gap.expert_example` | simplified | The template and the expert's checks on token names, uniqueness and token values are translated; "appropriate to the specificity", "do not constrain ... behavior" and "proper and complete" security discussion are judgements the text leaves undefined. |
| 5.2 | Initial registry | `initialRegistry` | full | |
| 6 | Security considerations | - | informative | Security considerations: cost of complying with a preference; "A server can ignore an expressed preference" is a permission. |

### RFC 5789 PATCH

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | - | informative | Introduction. |
| 2 | PATCH applies a patch document identified by a media type; MAY create a resource | `PatchFormat`, `serve` | full | The format decides via `apply` on `none`. |
| 2 | PUT versus PATCH | - | informative | Explanatory comparison of PUT and PATCH. |
| 2 | Side effects MAY occur on other resources | - | informative | "MAY have side effects on other resources": a pure permission; the reference server's lack of side effects is its own choice. |
| 2 | Neither safe nor idempotent | `Method.safe`, `Method.idempotent`, `patch_not_safe_not_idempotent` | full | |
| 2 | Clients SHOULD use conditional requests | `Gap.ClientConditional`, `preconditionFails`, `serve_stale_412` | full | For a patch format that needs a known base-point (argument), the client request carries If-Match or If-Unmodified-Since; the server side rejects a stale If-Match. |
| 2 | Atomic application; MUST NOT apply any change on failure | `serve_atomic` | full | |
| 2 | Cached entries SHOULD be treated as stale | `invalidate` | full | |
| 2 | Cacheable only with freshness and matching Content-Location | `patchResponseCacheable`, `ex_caching` | full | |
| 2 | Cached PATCH response only for GET / HEAD (MUST NOT for others) | `mayServeFromPatchCache` | full | |
| 2 | Entity headers MUST NOT be applied to the resource; SHOULD NOT be stored | `serve_ignores_entity_headers` | full | |
| 2 | Servers MUST ensure the document is appropriate for the resource | `PatchFormat.appropriateFor`, `serve` | full | |
| 2 | POST should be considered for unpredictable changes | - | informative | Advice that POST be considered (lower case "should", not a requirement keyword). |
| 2 / erratum 3169 | Semantics from media type; 415 SHOULD; generic types SHOULD NOT get PATCH semantics | `PatchFormat.definesPatch`, `serve_415` | full | |
| 2.1 | Example (with erratum 5521) | `toyFormat`, `st0`, `ex_2_1` | full | Toy patch format. |
| 2.2 | Status codes 400, 415 + Accept-Patch, 422, 404, 409, 412 | `errorStatus`, `serve`, `ex_2_1` | full | |
| 2.2 | Error body SHOULD say what went wrong | `serve` | simplified | Non-empty body only. |
| 3 | PATCH MAY appear in Allow without Accept-Patch | `patchAllowed` | full | |
| 3.1 | Accept-Patch SHOULD be in OPTIONS; implies PATCH allowed; `1#media-type` | `optionsResponseOk`, `patchAllowed`, `parseAcceptPatch`, `parseMediaType`, `MediaType` | full | |
| 3.1, 3.2 | Examples | `ex_3` | full | |
| 4, 5 | IANA; security (MUST guard against excessive resource use) | - | omitted | No formal content. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |

## Validation

- RFC 6570: `ex_1_1`, `ex_1_1_levels` (1.1); `ex_1_2_level1`, `ex_1_2_level2`, `ex_1_2_level3`, `ex_1_2_level4a`, `ex_1_2_level4b`, `ex_1_2_level4c` (every row of the four tables of 1.2); `ex_2_4_1`, `ex_2_4_2`; `ex_3_2_1` to `ex_3_2_9` (every row of 3.2.1 - 3.2.9). Each check runs `checkBoth`: the normative expansion `expand` and the Appendix A algorithm must both give the RFC's string, and Appendix A must report no error. Further: `grammar_checks`, `erratum_6937`, `literal_erratum_ascii` (all 128 ASCII characters), `reserved_operator`, `varname_pct_distinct`, `utf8_encoding`, `levels`, `error_handling`, `level2_processor`, `appendixA_differs_empty_member`, `appendixA_differs_name_encoding`, `prefix_splits_triplet`, `appendixA_lenient_empty_varspec`.
- RFC 8785: `appendix_B` (all 26 rows of Table 1 through the JCS number serialiser, NaN and Infinity as errors), `appendix_B_note4`, `nan_infinity`; `sample_3_2_2_stringify`, `sample_3_2_3_canonical`, `sample_3_2_4_bytes` (the exact 118 bytes); `sort_test` (3.2.3 expected order), `sort_plain`; `appendix_C`, `appendix_D`, `appendix_E`; `errors_and_escapes` (lone surrogate, duplicate names, escape table), `erratum_7920`, `nested`, `roundtrip_rows` (Note 1 on three rows), `canonical_idempotent_samples`. General: `step5_sound`, `precedes_irrefl`, `precedes_asymm`, `precedes_trans`, `sortProps_length`.
- RFC 8288: `ex_previous`, `ex_extension`, `ex_anchor`, `ex_title_star`, `ex_two_rels`, `ex_combined` (all six examples of 3.5, normative reading); `appB_examples`, `appB_combined_field` (Appendix B on the same examples, with and without erratum 9381); `token_quoted_equiv`, `cardinality`, `star_forms`, `grammar`, `render_parse`, `sender_rules`, `uppercase_rel`, `rev_reading`. General: `links_share`, `links_count`, `no_rel_no_link`, `ignoring_anchor`, `reg_ext_distinct`.
- RFC 7240: `ex_equivalent_forms` (both grammars), `ex_multiple_fields`, `ex_2_1_1`, `ex_2_1_2`, `ex_2_1_3`, `ex_sections_3_4`, `case_and_first`, `erratum_4439`, `mutual_exclusion`, `vary_and_proxy`, `registry_names_ok`; general `unknown_ignored`.
- RFC 5789: `ex_2_1`, `ex_3`, `ex_caching`; general `patch_not_safe_not_idempotent`, `serve_atomic`, `serve_ignores_entity_headers`, `serve_415`, `serve_stale_412`.
- Axioms: the main theorems (`ex_1_2_level4b`, `ex_3_2_7`, `error_handling`, `appendixA_differs_empty_member`, `literal_erratum_ascii`, `opRow_sep`, `appendix_B`, `sample_3_2_4_bytes`, `sort_test`, `step5_sound`, `precedes_trans`, `appendix_D`, `links_share`, `ex_title_star`, `appB_combined_field`, `uppercase_rel`, `unknown_ignored`, `ex_multiple_fields`, `serve_atomic`, `ex_2_1`) depend at most on `propext`, `Classical.choice`, `Quot.sound` (`#print axioms` in a scratch file outside the repository).

## Stated claims not proved

- ECMA-262 7.1.12.1 step 5: that the k found is "as small as possible" and that 10^(k-1) ≤ s < 10^k (only "the Number value for s × 10^(n−k) is m" is proved, `step5_sound`); that 17 digits always suffice for binary64 (the search uses 1,100 digits of fuel; `numberToString` returning `none` is not excluded by a proof).
- ECMA-262 7.1.12.1 Note 1: "ToNumber(ToString(x)) is exactly the same Number value as x" (checked on three rows only, `roundtrip_rows`).
- RFC 8785 Appendix C: the canonical form "is fully valid JSON" (checked on two samples, `canonical_idempotent_samples`); the canonical form is unique for equal data (not stated as a theorem).
- RFC 6570 1.3: "Implementations are able to parse the template and perform the expansions in a single pass" (not proved); 3.2.1 "Variable expansion of a defined, non-empty value results in a substring of allowed URI characters" (not proved); agreement of Appendix A with Section 3 on well-formed templates (false in general, Observations 4 and 5; checked on all RFC examples).
- RFC 8288 Appendix B: "These algorithms are more permissive than the ABNF" (not proved; `appB_combined_field` shows a case where B.2 as published is less permissive).
- RFC 7240 2: the two example requests "are equivalent" is checked for what a server understands, not as an equivalence of header sets.

## Observations

1. RFC 6570 2.1, `literals` as printed: "%x21 / %x23-24 / %x26 / %x28-3B ... ; any Unicode character except: CTL, SP, DQUOTE, "'", ...". The apostrophe is excluded from literals although it is a `sub-delims` character that 3.1 would copy. Choice: the corrected grammar of verified erratum 6937; the printed one is kept as `isLiteralCharOrig` and `literal_erratum_ascii` shows they differ only at `'`. Rating: possible defect in normative text (already fixed by verified erratum 6937).
2. RFC 6570 3.2.1: "A prefix modifier limits the expansion to the first max-length characters of the decoded value." and 2.4.1 "in order to avoid splitting ... within a pct-encoded triplet". For `+` and `#`, a value may contain pct-encoded triplets; the text does not say whether a triplet counts as one character. Choice: count code points of the value as given (as Appendix A does); a prefix may cut a triplet, and the stray `%` is then encoded as `%25` (`prefix_splits_triplet`: `{+v:2}` with `v := "%3Bx"` gives `%253`). Rating: narrow (ambiguity).
3. RFC 6570 2.4.1: "Prefix modifiers are not applicable to variables that have composite values." The text does not say what a processor does with `{list:1}`. Choice: the prefix is ignored for lists and associative arrays (Appendix A applies the prefix only in its string branch). The rejected erratum 3733 asked the same question. Rating: narrow (ambiguity).
4. RFC 6570 3.2.1: "appending each pair that has a defined value as either "name=value" or, if the value is the empty string and the expression type does not indicate form-style parameters ..., simply "name"", against Appendix A, named = false: "append each pair with a defined value to the result string as "name=value"". For `X{.k*}` with `k := [("p","")]`, Section 3.2.1 gives `X.p`, Appendix A gives `X.p=` (`appendixA_differs_empty_member`). Choice: the normative text for `expand`, the appendix literally for `appendixA`. Rating: narrow (non-normative appendix disagrees with the normative text; no RFC example covers it).
5. RFC 6570 3.2.1: exploded pair names "are encoded in the same way as simple string values", against Appendix A: "if this is a pair, append the name to the result string using the same encoding process as for literals". For `{?k*}` with a key `a/b`, 3.2.1 gives `?a%2Fb=1`, Appendix A gives `?a/b=1` (`appendixA_differs_name_encoding`). Choice as in 4. Rating: narrow (as 4).
6. RFC 6570 Appendix A: "If it is the end of the expression and the varname is empty, go back to scan the remainder of the template." The algorithm skips empty varspecs without an error state, so `{x,}` and `{x,,y}`, which do not match `variable-list`, expand without error (`appendixA_lenient_empty_varspec`). Choice: literal translation. Rating: narrow (permissive non-normative algorithm).
7. RFC 8288 Appendix B.3 step 12: "If the next character is "," or the end of input, stop processing input and return parameters", with B.2 step 2.2 "If the first character is not "<", return links." The comma is never consumed, so B.2 returns only the first link of `<https://example.org/>; rel="start", <https://example.org/index>; rel="index"`, which 3.5 says "is equivalent to" two fields giving two links (`appB_combined_field`). Choice: B.2 as published, with erratum 9381's step 18 as an option (`step18 = true` gives both links). Rating: possible defect in (non-normative) Appendix B; already reported as erratum 9381, "Held for Document Update" (December 2026).
8. RFC 8288 3: "This specification establishes the link-params "rel", "anchor", and "rev" (which are part of the general link model)", but Section 2's link model has only context, relation type, target and target attributes, and B.2 step 14 passes `rev` through as a target attribute. Choice: `rev` is kept as a target attribute, and `revLinks` gives its reverse reading separately. Rating: narrow (ambiguity).
9. RFC 8288 3.2: "When present, the anchor parameter overrides this with another URI". Unlike rel, media, title, title* and type, the text states no rule for several anchor parameters. Choice: the first one (as B.2 step 11). Rating: narrow (ambiguity).
10. RFC 7240 2: "If any preference is specified more than once, only the first instance is to be considered." against 4.2: "a request containing both preferences can be treated as though neither were specified" (and the same in 4.4). Since `return=minimal` and `return=representation` are two instances of the one preference `return`, the first rule already discards the second, and the exclusion rule can never apply as written. Choice: both readings (`understand` after the first-occurrence rule; `understandExclusive` on the raw list), shown to differ by `mutual_exclusion`. Rating: narrow (ambiguity).
11. RFC 7240 2.1 example 2: "Use lenient processing: ... Prefer: Lenient". By the grammar this is a preference named `lenient` without a value, which 4.4 does not define; `handling=lenient` is meant (`ex_2_1_2`). Choice: the grammar. Rating: narrow (example); already reported as erratum 4955.
12. RFC 8288 3.3: "reg-rel-type = LOALPHA *( LOALPHA / DIGIT / "." / "-" )" against 2.1.1: registered names "MUST be compared character by character in a case-insensitive fashion". Under the grammar `rel="Next"` is neither a registered type (upper case) nor a URI, so the normative reading conveys no link, while B.2 step 17 lower-cases it and conveys `next` (`uppercase_rel`). Choice: the grammar for `linksOfField`; case-insensitive comparison in `RelationType.eqv`. Rating: narrow (ambiguity); already reported as erratum 9091.
13. RFC 8288 B.2 step 9 - 10: "or the empty string ("") if it is not present. Split relations_string on RWS ... into a list of string relation_types." Splitting the empty string could give one empty relation type, and step 17 would then create a link with an empty type. Choice: empty pieces are dropped, so a link-value without rel gives no link (as 3.3 requires rel). Rating: narrow (ambiguity in a non-normative algorithm).
14. RFC 8785 3.2.2.2: "each Unicode code point MUST be serialized as described below (see Section 24.5.2.2 of [ECMA-262])" (section number per erratum 6292). In ECMA-262 2019, QuoteJSONString escapes a lone surrogate as `\uXXXX` ("if C has the same numeric value as a leading surrogate or trailing surrogate, then ... UnicodeEscape"), whereas the RFC's Note requires that lone surrogates "MUST cause a compliant JCS implementation to terminate with an appropriate error". Choice: the RFC's Note (error). Rating: narrow (the cited algorithm and the RFC differ on an input the RFC excludes).
15. RFC 7240 1.1: "includes, by reference, the "token", "word", "OWS", and "BWS" rules ... as defined within Sections 3.2.1 and 3.2.4 of [RFC7230]". RFC 7230 defines no `word`. Choice: `word = token / quoted-string` (RFC 2616) for the printed grammar, and the grammar of verified erratum 4439, which avoids `word`; both are translated (`erratum_4439`). Rating: possible defect in normative text (already fixed by verified erratum 4439).
16. RFC 8785 3.2.2.3 and ECMA-262 7.1.12.1 step 2: "If m is +0 or -0, return the String "0"". -0 and +0 canonicalise alike, so two different inputs give the same canonical form. Choice: verified erratum 7920's parser option `rejectNegZero` (`erratum_7920`). Rating: none (resolved by verified erratum 7920).
17. RFC 8288 B.2 steps 15 - 16 as printed act on `link_parameters`, whose modified value is never used afterwards, so the `*` handling has no effect on the links returned. Choice: verified erratum 5878 (act on `target_attributes`). Rating: possible defect in (non-normative) Appendix B (already fixed by verified erratum 5878).
18. RFC 8785 Appendix B note (1): "values that are to be interpreted as true integers SHOULD be in the range -9007199254740991 to 9007199254740991", against Table 1's own rows `4340000000000000` = 9007199254740992 and `c340000000000000` = -9007199254740992, labelled "Max pos int (1)" and "Max neg int (1)" with the same note. The table's own examples are outside the range its note recommends. Choice: the range as stated (`safeInteger`); `safeInteger_rows` shows 2^53 - 1 inside and +-2^53 outside. Rating: narrow (the note is a SHOULD and says that number use "does not affect the JCS algorithm").
