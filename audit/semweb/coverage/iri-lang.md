# URI, IRI and language tag foundations (RFC 3986, RFC 3987, BCP 47 = RFC 5646 + RFC 4647): Lean translation coverage

Draft of 11 Dec 2026.

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| Uniform Resource Identifier (URI): Generic Syntax | RFC 3986, STD 66, January 2005 | https://www.rfc-editor.org/rfc/rfc3986.txt | `$DATA/semweb-audit-scratch/full/iri-lang/src/rfc3986.txt` |
| Errata for RFC 3986 | fetched 11 Dec 2026 | https://www.rfc-editor.org/errata/rfc3986 | `src/errata-rfc3986.html`, `.txt` |
| Internationalized Resource Identifiers (IRIs) | RFC 3987, January 2005 | https://www.rfc-editor.org/rfc/rfc3987.txt | `src/rfc3987.txt` |
| Errata for RFC 3987 | fetched 11 Dec 2026 | https://www.rfc-editor.org/errata/rfc3987 | `src/errata-rfc3987.html`, `.txt` |
| Tags for Identifying Languages | RFC 5646, BCP 47, September 2009 | https://www.rfc-editor.org/rfc/rfc5646.txt | `src/rfc5646.txt` |
| Errata for RFC 5646 | fetched 11 Dec 2026 | https://www.rfc-editor.org/errata/rfc5646 | `src/errata-rfc5646.html`, `.txt` |
| Matching of Language Tags | RFC 4647, BCP 47, September 2006 | https://www.rfc-editor.org/rfc/rfc4647.txt | `src/rfc4647.txt` |
| Errata for RFC 4647 | fetched 11 Dec 2026 | https://www.rfc-editor.org/errata/rfc4647 | `src/errata-rfc4647.html`, `.txt` |

Errata used: RFC 3986 verified 2525 (reference only) and 7590 (editorial); held/reported/rejected ones are checked where they make a testable claim (4547, 5428, 9147, 2033, 4789). RFC 3987 verified 631 (XML-notation examples: the semicolon belongs inside the quotes; the Lean `X` notation follows the corrected form) and 629 (spelling). RFC 5646: none verified; reported 5457 is implemented as a variant (`valid5457`). RFC 4647 verified 8838 (editorial section reference); reported 8287 is Observation 6.

Lean: `Owl2Verify/SemWeb/Full/IriLang.lean` and the parts in `Owl2Verify/SemWeb/Full/IriLang/` (Abnf, Uri, Resolve, Normalize, Iri, LangTag, Matching, Registry, RegistryChecks, Advice), namespace `Owl2Verify.SemWeb.Full.IriLang`. No other module of the repository is imported and nothing was copied from one.

Delegated to other documents (parameters): Unicode Normalization Form C (`MapOptions.nfc`, `iriSyntaxNormalize charNorm`), IDNA ToASCII (`MapOptions.toASCII`), the Unicode bidirectional class of a character (`dir : Char → Dir`), the "look-alike/inappropriate" judgment of RFC 3987 §3.2 step 4 (`lookAlike`), per-scheme normalisation rules (`SchemeRules`), the contents of the IANA Language Subtag Registry (`Registry`) and of the Extensions Registry, the validity test of each extension (`extValid`), the canonicalisation of language ranges (`canon`), and the lookup policy for extended ranges (`ExtLookupPolicy`).

## Summary

- 131 items in the inventory: 90 full, 8 simplified, 14 parameter, 6 omitted, 13 informative.
- 3,903 lines of Lean in 11 files; 150 theorems and 17 `example`s (262 theorem constants including auxiliary ones, all audited).
- Main results: `recompose (parse s) = s` for every string (§5.3 inverts Appendix B, `recompose_parse`); every normal and abnormal example of RFC 3986 §5.4 resolves to the stated target, with the exact traces of the two §5.2.4 tables; the four comparison levels of §6 form a ladder (`ladder_*`); the IRI-to-URI mapping is idempotent and the identity on ASCII (`mapStep2_idempotent`, `mapStep2_ascii_id`); under the stability rules of RFC 5646 §3.4 a valid tag stays valid (`valid_stable`); every example of RFC 4647 and of RFC 5646 Appendix A is checked.
- Limits in plain words:
  1. NFC, IDNA, the bidi classes and the language subtag registry are inputs, not implemented; the checks use toy versions (an NFC that composes only "e" + U+0301, a bidi table for the XML notation of §4.3, a sample registry of about 90 records taken from the RFC's text with placeholder dates).
  2. The recognisers are exact ABNF matchers but are proved equal to the grammar only by examples; there is no theorem that, say, `parse` splits only strings accepted by `URI-reference` into grammatical components.
  3. Process sections (registration procedures, IANA considerations, security discussion, the RFC 5646 registry maintenance by the reviewer) are not formalised.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 3986 §1.1-1.2 | Overview, design considerations | - | informative | Non-normative explanation; §1.1.2 examples are checked (`examples_1_1_2`). |
| 3986 §1.3 | ABNF notation of RFC 2234, case-insensitive quoted strings | `pLit`, `eqCI`, `Rec`, `pSeq`, `pAlt`, `pRep` | full | All remainders kept; exact matching (`accepts`). |
| 3986 §2.1 | `pct-encoded`; hex digits case-insensitive, producers SHOULD use upper case | `«pct-encoded»`, `hexDigitU`, `pctEncodeOctet` | full | |
| 3986 §2.2 | `reserved`, `gen-delims`, `sub-delims` | `reserved`, `«gen-delims»`, `«sub-delims»`, `isReserved` | full | |
| 3986 §2.3 | `unreserved`; percent-encoded unreserved are equivalent and SHOULD be decoded | `unreserved`, `decodeUnreservedPct` | full | |
| 3986 §2.4 | When to encode/decode; "%" must be encoded | `encodeText`, `encode_twice_differs` | full | |
| 3986 §2.5 | Text as UTF-8 then percent-encoded ("A" + U+0300 example) | `utf8Encode`, `pctEncodeChar`, `example_2_5` | full | |
| 3986 §3 | `URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ]`, `hier-part`, five components | `URI`, `«hier-part»`, `URIRef`, `parse` | full | Examples `example_3_foo`, `example_3_urn`. |
| 3986 §3.1 | `scheme`, case-insensitive, canonical lower case | `scheme`, `caseNormalize` | full | Erratum 2525 (reference) noted. |
| 3986 §3.2 | `authority`, preceded by "//"; path must be empty or start with "/" | `authority`, `parseAuthority`, `no_double_slash_without_authority` | full | |
| 3986 §3.2.1 | `userinfo`; "user:password" deprecated | `userinfo`, `Deprecated.userPassword`, `passwordOf`, `PasswordBlind`, `maskPassword_blind`, `StorageOk`, `ProducerOk`, `userPassword_examples` | full | Deprecated form = data after the first colon that is not empty; a rendering must not depend on it (proved for `maskPassword`); unencrypted storage is rejected; producers give no password data. |
| 3986 §3.2.2 | `host`, `IP-literal`, `IPvFuture`, `IPv6address` (9 forms), `h16`, `ls32`, `IPv4address`, `dec-octet`, `reg-name`; first-match-wins | `host`, `IPv6address`, `IPv4address`, `«dec-octet»`, `«reg-name»`, `hostKind`, `host_first_match_wins` | full | IPv6 forms written out as the nine ABNF alternatives. |
| 3986 §3.2.2 | reg-name: DNS form, UTF-8 percent-encoding, IDNA | `encodeText`, `MapOptions.toASCII` | parameter | IDNA delegated. |
| 3986 §3.2.3 | `port`; empty port, default port normalisation | `port`, `SchemeRules.defaultPort` | full | |
| 3986 §3.3 | `path` and its five forms, `segment`, `segment-nz`, `segment-nz-nc`, `pchar`; colon rule for relative refs | `path`, `«path-abempty»` ... `«path-empty»`, `example_3_3`, `example_4_2_colon` | full | `path-empty` = `0<pchar>`, read as empty (erratum 2033, held). |
| 3986 §3.4 | `query` | `query` | full | |
| 3986 §3.5 | `fragment`; not used for resolution of the primary resource | `fragment`, `fragment_no_hash`, `stripFragment` | full | Semantics of dereferencing omitted. |
| 3986 §4.1 | `URI-reference` | `«URI-reference»`, `isURIReference` | full | |
| 3986 §4.2 | `relative-ref`, `relative-part`; network-path, absolute-path, relative-path references | `«relative-ref»`, `refKind`, `ref_kinds` | full | |
| 3986 §4.3 | `absolute-URI` | `«absolute-URI»`, `absolute_uri_examples` | full | |
| 3986 §4.4 | Same-document reference | `isSameDocument`, `same_document_examples` | full | |
| 3986 §4.5 | Suffix reference | `IsSuffixReference`, `LongTermOk`, `suffix_examples` | full | A suffix reference (authority and path only, not a URI) has relative-path syntax; long-term contexts admit none. |
| 3986 §5.1 | Establishing a base URI (embedded, encapsulating entity, retrieval URI, application default) | `BaseLayers`, `establishBase`, `establish_base_examples` | simplified | The layers are given as optional inputs. |
| 3986 §5.2.1 | Pre-parse base; base must be absolute (fragment ignored) | `baseOk`, `resolve` | full | |
| 3986 §5.2.2 | Transform references, strict and non-strict parser | `transformCore`, `transform`, `http_g_example`, `nonstrict_agrees` | full | |
| 3986 §5.2.3 | Merge paths | `merge`, `merge_empty_base_path` | full | |
| 3986 §5.2.4 | `remove_dot_segments` rules A-E, both tables | `dotStep`, `removeDotSegments`, `rds_table_1`, `rds_table_2`, `dotStep_decreases` | full | Exact step traces. |
| 3986 §5.3 | Component recomposition | `recompose`, `recompose_parse` | full | Proved inverse of the parse. |
| 3986 §5.4.1 | 23 normal examples | `normal_examples_5_4_1`, `normal_targets_are_URIs` | full | |
| 3986 §5.4.2 | 18 abnormal examples | `abnormal_examples_5_4_2`, `abnormal_targets_are_URIs`, `erratum_4547_not_algorithm` | full | |
| 3986 §6.1 | Equivalence: false negatives allowed, never false positives | `example_6_1`, `ladder_*` | full | |
| 3986 §6.2.1 | Simple string comparison | `eqSimple` | full | |
| 3986 §6.2.2.1 | Case normalisation (scheme, host, hex digits) | `caseNormalize`, `upperPctHex`, `example_6_2_2_1` | full | |
| 3986 §6.2.2.2 | Percent-encoding normalisation | `decodeUnreservedPct`, `pct_unreserved_vs_reserved` | full | |
| 3986 §6.2.2.3 | Path segment normalisation | `syntaxNormalize`, `example_6_2_2` | full | Order of steps: Observation 1. |
| 3986 §6.2.3 | Scheme-based normalisation (default port, empty path to "/", mailto host case) | `SchemeRules`, `schemeNormalize`, `httpRules`, `mailtoRules`, `example_6_2_3_*` | parameter | Rules per scheme are inputs; http and mailto given. |
| 3986 §6.2.4 | Protocol-based normalisation | `eqProtocol`, `example_6_2_4` | parameter | Needs retrieval; an oracle. |
| 3986 §6.2 | The ladder: each level implies the next | `ladder_simple_syntax`, `ladder_syntax_scheme`, `ladder_scheme_protocol` | full | Plus equivalence-relation proofs. |
| 3986 §7 | Security considerations | - | informative | Advice. |
| 3986 §8 | IANA considerations | - | informative | "No IANA actions are required by this document": states no requirement. |
| 3986 App. A | Collected ABNF (every production) | `Uri` part | full | Each production a recogniser of the same name. |
| 3986 App. B | Regular-expression parse | `parse`, `example_appendix_B` | full | |
| 3986 App. C | Delimiting a URI in context | `extractDelimited`, `readings`, `rmBreakHyphen`, `noWsAfterHyphen`, `wrapperOk`, `noUrlPrefix`, `whitespaceDelimited`, `userTyped`, `example_appendix_C`, `appendix_C_hyphen` | full | Quotes, angle brackets and whitespace delimit; whitespace is ignored; a hyphen before a line break gives both readings; producer rules (no whitespace after a hyphen, angle brackets for embedded whitespace, no "URL:" prefix) are predicates. |
| 3986 App. D | Changes from RFC 2396 | - | informative | Informative. |
| 3986 errata | 4547, 5428, 9147 checked against the text | `erratum_4547_not_algorithm`, `erratum_5428_slash`, `erratum_9147_backslash` | full | All three confirm the published text. |
| 3987 §1 | Introduction, applicability, definitions, notation (XML notation `&#x...;`) | `X`, `xmlNotation` | full | Erratum 631 form. |
| 3987 §2.1 | IRI ABNF: every production (`IRI`, `ihier-part`, `IRI-reference`, `absolute-IRI`, `irelative-ref`, `irelative-part`, `iauthority`, `iuserinfo`, `ihost`, `ireg-name`, `ipath*`, `isegment*`, `ipchar`, `iquery`, `ifragment`, `iunreserved`) | `Iri` part, `iri_syntax_examples`, `uris_are_iris` | full | |
| 3987 §2.1 | `ucschar`, `iprivate` ranges | `ucscharRanges`, `iprivateRanges`, `iprivate_only_in_query` | full | |
| 3987 §2.2 | ABNF for IRI references and IRIs; rules from 3986 reused | `«IRI-reference»` | full | |
| 3987 §3.1 | Mapping IRIs to URIs, step 1 (character sequence, NFC for non-Unicode sources) | `mapStep1`, `IriForm`, `example_step1_variants` | parameter | NFC is an input. |
| 3987 §3.1 | Step 2: UTF-8 percent-encode every ucschar/iprivate (optionally disallowed ASCII) | `mapChar`, `mapStep2`, `mapStep2_idempotent`, `mapStep2_ascii_id`, `mapped_are_uris` | full | |
| 3987 §3.1 | ireg-name: convert via ToASCII where the scheme uses DNS | `convertRegName`, `MapOptions.toASCII` | parameter | |
| 3987 §3.1 | Examples (red-car, Old Italic, résumé, validator) | `example_3_1_*` | full | |
| 3987 §3.2 | Converting URIs to IRIs, steps 1-5 (decode valid UTF-8, keep reserved/inappropriate) | `uriToIri`, `uriToIriComponent`, `uriSteps345`, `example_3_2_1_*`, `example_3_2_latin1`, `uri_iri_roundtrip_examples` | full | Look-alike judgment is a parameter. |
| 3987 §3.2 step 4 | "inappropriate" characters (bidi formatting, look-alikes, iprivate outside query) | `appropriateFor`, `isBidiFormatting` | parameter | Observation 3. |
| 3987 §4.1 | Logical storage and visual presentation of bidi IRIs | `BidiIriStored`, `NoBidiFormatting`, `RenderedLtr`, `ProtocolKeepsRendering`, `ltrEmbedded`, `bidi_formatting_examples` | parameter | The Unicode Bidirectional Algorithm [UNIV4], [UNI9] is the argument `uba`; storage in logical order with IRI syntax, no formatting characters, rendering equal to the LRE...PDF embedding, and no protocol override are stated. |
| 3987 §4.2 | Bidi IRI structure: no formatting characters; per component one direction, RTL component starts and ends with RTL | `componentOk`, `bidiOk`, `no_rlo` | parameter | Bidi classes an input. |
| 3987 §4.3 | Examples 1-10 | `bidi_examples`, `bidi_example1_needs_labels` | full | Observation 4. |
| 3987 §5.1 | Equivalence: false negatives, use of comparison ladder | `iriEqSimple` | full | |
| 3987 §5.2 | Preparation for comparison (no mapping before comparing) | `simple_no_mapping`, `example_5_2` | full | |
| 3987 §5.3.1 | Simple string comparison | `iriEqSimple` | full | |
| 3987 §5.3.2 | Syntax-based normalisation (case, character normalisation (NFC), percent, path) | `iriSyntaxNormalize`, `iriCaseNormalize`, `example_5_3_2*` | parameter | NFC an input. |
| 3987 §5.3.3 | Scheme-based normalisation (incl. IDN) | `iriSchemeNormalize`, `example_5_3_3` | full | Relative to `SchemeRules`. |
| 3987 §5.3.4 | Protocol-based normalisation | `eqProtocol` | parameter | Oracle, as in 3986. |
| 3987 §6.1-6.3 | Use of IRIs: limitations, in protocols, in document formats | - | informative | Advice to other specifications. |
| 3987 §6.4 | Use of UTF-8 for encoding original characters (example) | `example_6_4` | full | |
| 3987 §6.5 | Relative IRI references: resolve via mapping to URIs | `example_6_5` | simplified | Checked by example only. |
| 3987 §7 | URI/IRI processing guidelines (informative) | - | informative | Informative. |
| 3987 §8 | Security considerations | - | informative | Advice. |
| 5646 §1 | Introduction | - | informative | Introduction; the only keywords are the RFC 2119 boilerplate. |
| 5646 §2.1 | Language-Tag ABNF (Figure 1), every production | `«Language-Tag»`, `langtag`, `language`, `extlang`, `script`, `region`, `variant`, `extension`, `singleton`, `privateuse`, `alphanum` | full | |
| 5646 §2.1 | `grandfathered = irregular / regular`, all 26 tags | `irregularTags`, `regularTags`, `grandfathered`, `grandfathered_examples` | full | |
| 5646 §2.1 | Case-insensitivity of tags | `eqCI`, `wellFormed` | full | |
| 5646 §2.1.1 | Formatting conventions (case of subtags) | `formatCase`, `case_examples` | full | |
| 5646 §2.2 | Identification of subtag class by length/position | `parseTag`, `parseLangtag`, `appendix_A_parse` | full | |
| 5646 §2.2.1 | Primary language subtag rules; qaa..qtz private use | `isLanguageSubtag`, `isPrivateLanguage` | full | Registry rules in `Registry`. |
| 5646 §2.2.2 | Extended language subtags; at most one; prefix; Preferred-Value equals Subtag | `isExtlangSubtag`, `recordOk`, `valid5457` | full | |
| 5646 §2.2.3 | Script subtags; Qaaa..Qabx | `isScriptSubtag`, `isPrivateScript` | full | |
| 5646 §2.2.4 | Region subtags; private-use regions; UN M.49 | `isRegionSubtag`, `isPrivateRegion` | simplified | The ISO 3166/UN M.49 sourcing rules (registry maintenance) are not modelled. |
| 5646 §2.2.5 | Variant subtags; no duplicates; Prefix use | `isVariantSubtag`, `noDuplicates`, `variant_examples` | full | |
| 5646 §2.2.6 | Extension subtags; singleton once; at least one subtag; 2-8 alphanum; ordering | `parseExts`, `noDuplicates`, `extension_examples` | full | |
| 5646 §2.2.7 | Private use subtags | `parsePriv`, `isPrivateSubtag` | full | |
| 5646 §2.2.8 | Grandfathered and redundant registrations | `RecType.grandfathered`, `RecType.redundant`, `findTag` | full | |
| 5646 §2.2.9 | Well-formed | `wellFormed`, `appendix_A_wellformed` | full | |
| 5646 §2.2.9 | Valid (registry as parameter), valid for an extension | `valid`, `validForExtension`, `validity_examples` | full | |
| 5646 §2.2.9 | RFC 3066 syntax (Figure 2) and well-formed processors | `«obs-language-tag»`, `rfc3066_examples` | full | |
| 5646 §3.1.1 | Registry file format (Figure 3), folding, ".." ranges | `registry`, `field`, `readRecords`, `bodyCovers`, `figure_3_example`, `range_examples` | full | |
| 5646 §3.1.2 | Record definitions, File-Date record first | `Record`, `registryOk`, `toRegistry` | full | |
| 5646 §3.1.3 | Type field | `RecType` | full | |
| 5646 §3.1.4 | Subtag and Tag fields, casing | `subtagCaseOk`, `recordOk` | full | |
| 5646 §3.1.5 | Description field; at least one | `recordOk` | simplified | Character-content rules of descriptions not checked. |
| 5646 §3.1.6 | Deprecated field (full-date) | `isFullDate`, `recordOk` | full | |
| 5646 §3.1.7 | Preferred-Value; implies Deprecated; no chains | `recordOk`, `noPreferredChains` | full | |
| 5646 §3.1.8 | Prefix: only extlang/variant, exactly one for extlang; matching by Extended Filtering; order; conflicts | `recordOk`, `prefixOk`, `prefixConflict`, `prefix_examples` | full | |
| 5646 §3.1.9 | Suppress-Script | `suppressScriptViolation`, `guidance_examples` | full | |
| 5646 §3.1.10 | Macrolanguage field | `Record.macrolanguage`, `recordOk`, `macrolanguageOk`, `macrolanguage_sample` | parameter | The value is a language subtag of the registry and an ISO 639-3 macrolanguage (`iso6393Macro` is the argument); only in language and extlang records. |
| 5646 §3.1.11 | Scope field values | `Scope`, `recordOk` | full | |
| 5646 §3.1.12 | Comments field | `Record.comments` | full | |
| 5646 §3.2 | Language Subtag Reviewer | - | omitted | Process. |
| 5646 §3.3 | Maintenance of the registry (sources ISO 639, 15924, 3166, UN M.49) | - | omitted | Process. |
| 5646 §3.4 | Stability of IANA registry entries (rules 1-17) | `Stable`, `valid_stable`, `stability_example` | simplified | Rules on fields that affect validity and the grandfathered set; source-standard rules omitted. |
| 5646 §3.5 | Registration procedure for subtags | - | omitted | Process. |
| 5646 §3.6 | Possibilities for registration | - | omitted | Process. |
| 5646 §3.7 | Extensions and the Extensions Registry (record, update rule, singleton) | `ExtRecord`, `extUpdateOk`, `extRecordOk`, `extension_update_examples` | full | Observation 9. |
| 5646 §3.8 | Update of the registry from source standards | - | omitted | Process. |
| 5646 §3.9 | Applicability statement | - | informative | Lists limitations of the registry as a data source; no requirement. |
| 5646 §4.1 | Choice of language tag (rules 1-7) | `suppressScriptViolation`, `hasPreferredAlternative`, `prefixOk`, `choosing_ranges_examples` | simplified | Checkable rules only; "most specific tag needed" is a judgment. |
| 5646 §4.2 | Meaning of the language tag | `example_4_2_valid` | simplified | Semantics not formalised. |
| 5646 §4.3 | Lists of languages | - | informative | Advice. |
| 5646 §4.4.1 | Working with limited buffer sizes (35 characters) | `figure_7` | full | |
| 5646 §4.4.2 | Truncation | `truncStep`, `truncate`, `figure_8`, `truncate_examples` | full | Observation 8. |
| 5646 §4.5 | Canonicalisation steps 1-3 | `orderExtensions`, `canonicalize`, `canonical_examples`, `canonical_form_examples`, `example_4_5_extensions` | full | Registry as parameter. |
| 5646 §4.5 | Extlang form | `extlangForm`, `extlang_form_examples` | full | |
| 5646 §4.6 | Considerations for private use subtags | `isPrivateLanguage`, `isPrivateScript`, `isPrivateRegion`, `private_use_examples` | full | |
| 5646 §4.7 | Length of registry field values | - | informative | Advice. |
| 5646 §4.8 | Canonicalisation of extension subtags | `validForExtension` | parameter | Per-extension rules are inputs. |
| 5646 §5, §6, §7 | IANA, security, character set | - | omitted | Process and advice. |
| 5646 App. A | Examples, valid and invalid | `appendixAValid`, `appendix_A_*` | full | |
| 4647 §2.1 | Basic language range ABNF | `«language-range»`, `range_syntax` | full | |
| 4647 §2.2 | Extended language range ABNF | `«extended-language-range»` | full | |
| 4647 §2.3 | Language priority list | `PriorityList`, `WeightedList`, `PriorityList.ofWeighted`, `priority_examples` | parameter | The weight syntax ("q" values of RFC 2616, RFC 3282) is the protocol's; weights are natural numbers sorted descending, ties in the given order. |
| 4647 §2.4 | Prefixes, wildcards, lookup and filtering terminology | - | informative | The section 2.4 on terminology is not in the saved text (RFC 4647 ends section 2 with 2.3). |
| 4647 §3.1 | Choosing a matching scheme | `ExtLookupPolicy` | parameter | Observation 6. |
| 4647 §3.2 | Implementation considerations: extended to basic, canonicalised ranges | `extendedToBasic`, `matchBothForms`, `matchCanonTags`, `canonicalized_range_example` | full | Canonicalisation is a parameter. |
| 4647 §3.3 | Filtering | `filterWith`, `filtering_example_3_3` | full | |
| 4647 §3.3.1 | Basic filtering | `basicMatch`, `basicFilter`, `basic_filtering_examples`, `basicMatch_prefix` | full | |
| 4647 §3.3.2 | Extended filtering, steps 1-4 | `extendedMatch`, `extLoop`, `extended_filtering_examples`, `extended_first_wildcard` | full | |
| 4647 §3.4 | Lookup, fallback, "*" rule, extended ranges in lookup | `fallbackChain`, `lookup`, `lookupExt`, `lookup_*` | full | |
| 4647 §3.4.1 | Default values | `lookupSequence`, `lookup_default_example` | full | |
| 4647 §4 | Other considerations (choosing ranges, meaning, considerations for private use) | `choosing_ranges_examples` | simplified | Examples only. |
| 4647 §5, §6 | Security, IANA | - | informative | Security considerations (no requirement) and character set considerations. |

## Validation

- Every example of RFC 3986 that states a result: §1.1.2, §3 (foo, urn), §3.3, §5.2.4 (two traced tables), §5.4.1 (23), §5.4.2 (18, including "http:g" in strict and non-strict mode), §6.1, §6.2.2, §6.2.3, §6.2.4, Appendix B, Appendix C; IPv6/IPv4/IPvFuture productions checked on positive and negative strings.
- RFC 3987: §3.1 examples (four), §3.2 examples, §4.3 examples 1-10, §5.3.2-§5.3.3 examples, §6.4, §6.5; plus every URI of RFC 3986 §5.4 is an IRI and every mapped IRI is a URI.
- RFC 5646: all Appendix A tags (33 well-formed and valid with the sample registry, 3 invalid), all 26 grandfathered tags, §2.1.1, §2.2.5, §2.2.6, §2.2.9, §3.1.1 range examples, §3.1.8 Prefix examples, §4.4 Figures 7 and 8, §4.5 canonical and extlang form examples. The sample registry (`RegistryChecks.sampleRaw`) passes all per-record rules; 11 broken records are rejected.
- RFC 4647: every example of §3.2, §3.3, §3.3.1, §3.3.2, §3.4, §3.4.1 and §4.1.
- All checks are `decide +kernel` (no `native_decide`); expected values are taken from the RFC text.
- `#print axioms`-style audit over the whole namespace (262 theorem constants): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `opaque`, `partial`, `unsafe`.

## Stated claims not proved

- RFC 3986 §3: the parse of Appendix B yields the grammatical components for every `URI-reference` (only examples, and `recompose_parse` for all strings).
- RFC 3986 §5.2.4: "remove_dot_segments" output never contains "." or ".." complete segments (examples only; termination is proved by `dotStep_decreases`).
- RFC 3986 §5.2: the result of resolution is always a URI (checked on all §5.4 examples only).
- RFC 3986 §6.2.2: syntax-based normalisation preserves equivalence (stated, not provable without a semantics of resources).
- RFC 3987 §3.1: "every IRI maps to a URI" (checked by examples, `mapped_are_uris`); §3.2 round trip URI→IRI→URI (examples only).
- RFC 5646 §2.2.9: every tag valid is well-formed (holds by definition); every well-formed tag parses (`parseTag` checked against the recogniser on Appendix A and other examples only).
- RFC 5646 §4.5: canonicalisation is idempotent (examples only).
- RFC 4647 §3.3: every non-wildcard range subtag appears in matching tags: proved for basic filtering (`basicMatch_prefix`), examples for extended filtering.

## Observations

1. RFC 3986 §6.2.2: "the following three normalizations ... case normalization, percent-encoding normalization, path segment normalization" — the order is not stated, and "%2E" decoded before or after `remove_dot_segments` gives different paths. Choice: case, then percent, then path (`syntaxNormalize`). Rating: narrow (ambiguity).
2. RFC 3986 §5.4.2: held erratum 4547 claims "../../../g" should give "http://a/../g"; the algorithm of §5.2.4, as written, gives "http://a/g", which is the text's own answer (`erratum_4547_not_algorithm`). Choice: follow the text. Rating: none.
3. RFC 3987 §3.2 step 4: "... not appropriate, e.g., ... characters in the iprivate range" — iprivate is appropriate in `iquery` only (§2.2), so step 4 depends on the component, which the per-string algorithm does not track. Choice: convert per component (`uriToIri`). Rating: narrow (ambiguity).
4. RFC 3987 §4.3 Example 1: the authority mixes RTL and LTR labels; it satisfies §4.2 only if `ireg-name` is split into labels at ".", which §4.2 lists among "components" only implicitly. Choice: a flag for splitting labels (`bidi_example1_needs_labels`). Rating: narrow (example).
5. RFC 5646 §2.2.9: "valid" lists four conditions but not §2.2.2 rule 4 ("tags that include those subtags in that position are, and will always remain, invalid"), so "zh-cmn-yue" is valid by §2.2.9 and invalid by §2.2.2 (reported erratum 5457). Choice: both (`valid`, `valid5457`). Rating: possible defect in normative text (already reported).
6. RFC 4647 §3.1 vs §3.4: lookup "MUST" use basic ranges, yet §3.4 then describes extended ranges in lookup (reported erratum 8287). Choice: policy parameter `ExtLookupPolicy`. Rating: possible defect in normative text (already reported).
7. RFC 5646 §4.5 step 2: "Redundant or grandfathered tags are replaced by their 'Preferred-Value'" — whether a redundant tag that is only a prefix of the given tag (e.g. "zh-Hant-TW" with redundant "zh-Hant") is replaced is not said. Choice: whole-tag match only. Rating: narrow (ambiguity).
8. RFC 5646 §4.4.2: truncation removes a trailing single-character subtag, so "x-abc" and "i-klingon" truncate to the empty string. Choice: allowed (`truncStep`). Rating: narrow.
9. RFC 5646 §3.7: "This registry MUST use the record-jar format described by the ABNF in Section 3.1.1", but its own field names 'Contact_Email' and 'Mailing_List' (Figure 6) contain "_", which `field-name = (ALPHA / DIGIT) [*(ALPHA / DIGIT / "-") (ALPHA / DIGIT)]` does not allow (`extension_field_names_not_in_figure_3`). Not among the listed errata on 11 Dec 2026. Choice: the Extensions Registry record is modelled as a structure, not read through Figure 3. Rating: possible defect in normative text.
10. RFC 5646 §3.4 rule 1: records may not have Type, Subtag, Tag or Added changed, but no rule states in so many words that a record may not be removed; removal is excluded only through the promise that valid tags stay valid (§4.1). Choice: `Stable` requires every old record to persist. Rating: narrow (ambiguity).
11. RFC 5646 §3.1.8: "it SHOULD appear following any of these variants in a tag" is the only basis for rejecting "sl-rozaj-1994-biske", which satisfies the first rule (every subtag of one Prefix, "sl-rozaj", precedes '1994'). Choice: both conditions in `prefixOk`. Rating: none.
