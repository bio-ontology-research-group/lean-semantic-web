# HTML+RDFa 1.1 - Second Edition (with RDFa Lite 1.1, XHTML+RDFa 1.1, Microdata to RDF): Lean translation coverage

## Documents

- Main: HTML+RDFa 1.1 - Second Edition, "Support for RDFa in HTML4 and HTML5", W3C Recommendation 17 March 2015, https://www.w3.org/TR/html-rdfa/ (fetched 11 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/html-rdfa/src/html-rdfa.html`, text `html-rdfa.txt`). Whole document: §1-§5, Appendix A (informative), B (references). The HTML+RDFa errata say "None at this time".
- RDFa Lite 1.1 - Second Edition, W3C Recommendation 17 March 2015, https://www.w3.org/TR/rdfa-lite/ (`src/rdfa-lite.html`, `rdfa-lite.txt`).
- XHTML+RDFa 1.1 - Third Edition, W3C Recommendation 17 March 2015, https://www.w3.org/TR/xhtml-rdfa/ (`src/xhtml-rdfa.html`, `xhtml-rdfa.txt`).
- Microdata to RDF - Second Edition, W3C **Interest Group Note** 16 December 2014, https://www.w3.org/TR/microdata-rdf/ (`src/microdata-rdf.html`, `microdata-rdf.txt`). Its status section calls itself "an experimental work in progress" and "This Working Draft"; it is a Note, not a Recommendation. The version saved is translated. The default registry http://www.w3.org/ns/md (`src/microdata-registry.json`) is identical to Appendix D.
- Initial context documents (live, last changed after 2015): http://www.w3.org/2011/rdfa-context/rdfa-1.1, html-rdfa-1.1, xhtml-rdfa-1.1 (`src/rdfa-1.1-context.ttl`, `html-rdfa-context.ttl`, `xhtml-rdfa-context.ttl`, copied from the RDFa Core scratch directory).
- Delegated to other specifications (parameters or stand-ins): RDFa Core 1.1 (its full translation is the separate module `Owl2Verify.SemWeb.Full.Rdfa`, which this module may not import; a stand-in Sequence is written here), HTML5 (parsing, conformance, content models, the infoset coercion and fragment serialisation algorithms, microsyntaxes, URL parsing), HTML Microdata (the item model, transcribed here because the conversion needs it), RFC 3986 resolution, Namespaces in XML, XML Schema 1.1 lexical forms (transcribed, copied from `Rdfa/Xsd.lean`), XHTML Modularization (Appendices A/B of XHTML+RDFa), the URL Standard (canonicalized fragment).
- Lean: `Owl2Verify/SemWeb/Full/HtmlRdfa.lean` importing `Owl2Verify/SemWeb/Full/HtmlRdfa/{Base,Core,Html,Lite,Microdata,ChecksHtml,ChecksLite,ChecksMicrodata}.lean`, namespace `Owl2Verify.SemWeb.Full.HtmlRdfa`. Copied (not imported) from `Owl2Verify/SemWeb/Full/Rdfa/`: the XSD date/time/duration recognisers of `Xsd.lean` (verbatim, renamed macro), the idea of the `List Char` string type and the initial-context data (re-extracted from the `.ttl` files). There is no earlier fragment module or audit report for HTML+RDFa, RDFa Lite, XHTML+RDFa or Microdata; the RDFa Core translation's coverage file (`audit/semweb/coverage/rdfa.md`) and its review (`audit/semweb/newdefects/rdfa.md`, `ext-map.md`) cover some HTML+RDFa points and are cited below where an observation repeats one.

## Summary

- 141 items in the inventory: 95 full, 17 simplified, 10 parameter, 19 omitted. Omitted items are informative sections, user-agent conformance (HTML5/XHTML Modularization), the RDFa 1.0 rules, the XHTML+RDFa schemas and DTD, Microdata web-service rules, and the Microdata test suite (not reached).
- 3,127 lines of Lean in 8 part files plus the module file (Base 444, Core 459, Html 716, Lite 240, Microdata 461, checks 777). 41 theorems: 36 kernel-evaluated checks (`decide +kernel` on Boolean checks; all the printed examples with output of the four documents) and 5 structural lemmas (pattern-copy is monotone, pattern-clean only removes, every conforming RDFa Lite document is a conforming RDFa 1.1 document). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`. `#print axioms` over all 41: 19 use `propext` only, 17 use `propext, Classical.choice, Quot.sound`, 1 uses `propext, Quot.sound`, 4 use none.
- Limits in plain words:
  1. HTML+RDFa is a set of changes to RDFa Core, which this module may not import. The changes run on a stand-in of the RDFa Core Sequence written here (CURIE/term processing and steps 1-13); it leaves out lists (`@inlist`), blank-node predicates and RDFa Core's own processor-graph warnings. The complete RDFa Core translation is the separate `Rdfa` module.
  2. Everything HTML5 does is a parameter or a stand-in: parsing (the DOM is a tree datatype given directly), the infoset coercion and XHTML/HTML fragment serialisation behind XML and HTML literals (stand-in serialisers), HTML5 conformance and content models, URL resolution (a simple resolver without dot-segment removal), the microsyntaxes used by Microdata value typing (approximated by restrictions on the XSD lexical forms), and the language of a node beyond `lang`/`xml:lang` plus a transport-level default.
  3. Loops run on fuel with argued, unproved bounds (property copying, the Microdata property crawl); for Microdata items that refer to each other in a cycle the algorithm as written does not terminate, and the model stops by fuel (Observation 17). Where the text is ambiguous the model makes a stated choice (28 Observations), notably: skipped elements pass `@vocab` on (as HTML+RDFa Examples 7, 8, 10 need), `rdf:HTML` is tested before the typed-literal case, XML literals declare only the namespaces they use, and Microdata step 7 strips a fragment as §3.1 says.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| HTML+RDFa 1 | Introduction | - | omitted | Informative. |
| HTML+RDFa 2 | Conformance keywords, normative/non-normative parts | - | omitted | No formal content. |
| HTML+RDFa 2.1 | Two document conformance types: HTML+RDFa and HTML+RDFa Lite | `Profile`, `Profile.attributes` | full | |
| HTML+RDFa 2.1 | "All document conformance requirements stated as mandatory in the HTML5 specification MUST be met" | `Html5.conforming`, `documentConforms` | parameter | HTML5 conformance is another specification. |
| HTML+RDFa 2.1 | The extensions of §4 "MUST be considered valid and conforming" | `attributeConforms`, `elementFindings`, `treeFindings`, `documentConforms`, `chk_syntax` | full | |
| HTML+RDFa 2.1 | HTML5 elements/attributes and RDFa attributes SHOULD be used as the specs say | `Html5.conforming` | simplified | Only the HTML5 part, through the parameter; RDFa Core usage rules are not checked. |
| HTML+RDFa 2.1 | Examples 1 and 2 | `ex1`, `ex2`, `chk_ex1` | full | |
| HTML+RDFa 2.1 | Non-XML mode SHOULD be labelled `text/html` | `modeFindings` | full | Warning. |
| HTML+RDFa 2.1 | XML mode: SHOULD `application/xhtml+xml`, MUST NOT use the XHTML+RDFa 1.0/1.1 DOCTYPE, SHOULD NOT use `@version` | `modeFindings`, `chk_syntax` | full | |
| HTML+RDFa 2.2 | A processor MUST implement the mandatory features of RDFa Core 1.1 | `runSequence`, `elementStep`, `procNode` | simplified | Stand-in Sequence (limit 1). |
| HTML+RDFa 2.2 | A processor MUST support the mandatory features of this specification | `processHtml`, `ConformingProcessor` | full | Conformance = same graph up to blank-node renaming on the modelled rule sets. |
| HTML+RDFa 2.3 | User agent conformance | - | omitted | HTML5 user agent requirements (rendering etc.). |
| HTML+RDFa 3 | Rules apply to HTML4, HTML5 and XHTML5 DOMs/infosets | `Node`, `processHtml` | full | The processor reads the tree only. |
| HTML+RDFa 3.1 item 1 | "The default vocabulary URI is undefined" | `htmlRules` (`defaultVocab := none`), `chk_context` | full | |
| HTML+RDFa 3.1 item 2 | Initial context html-rdfa-1.1 applied after rdfa-1.1 | `rdfa11Prefixes`, `rdfa11Terms`, `htmlRdfaPrefixes`, `htmlRdfaTerms`, `applyAfter`, `chk_context` | full | Data from the live context documents (Observation 13). |
| HTML+RDFa 3.1 item 3 | Base set by the `base` element | `findBase`, `documentBase`, `chk_base_lang` | full | |
| HTML+RDFa 3.1 item 3 | XHTML5: base also by `@xml:base` | `Rules.xmlBase`, `elementStep`, `chk_xml_base` | full | |
| HTML+RDFa 3.1 item 4 | `@lang`/`@xml:lang`, `@xml:lang` takes precedence | `ownLanguage`, `enterLanguage`, `chk_base_lang` | full | |
| HTML+RDFa 3.1 item 4 | Both on one element MUST have the same value | `langConsistent`, `elementFindings` | full | |
| HTML+RDFa 3.1 item 5 | Rule set for `application/xhtml+xml` by DOCTYPE; no DOCTYPE and no `@version`: XHTML5+RDFa 1.1 | `RuleSet`, `doctypeRdfa10`, `doctypeRdfa11`, `selectRuleSet`, `chk_ruleset` | full | Observation 10. |
| HTML+RDFa 3.1 item 5 | The XHTML1+RDFa 1.0 processing rules | `rulesFor .xhtml1Rdfa10 = none` | omitted | RDFa 1.0 ("RDFa in XHTML", 2008) is another specification. |
| HTML+RDFa 3.1 item 6 | `rdfa:PrefixRedefinition` warning in step 3, triples into the processor graph | `Rules.prefixRedefinitionWarning`, `elementStep`, `MsgClass`, `msgTriples`, `chk_prefix_redef`, `chk_processor_graph` | full | `dc:date` of the message not generated (time stamp). |
| HTML+RDFa 3.1 item 7 | Non-CURIE, non-URI `@rel`/`@rev` values ignored when `@property` present; empty means absent | `Rules.relRevFilter`, `relRevTokens`, `chk_relrev` | full | |
| HTML+RDFa 3.1 item 8 | Steps 5 and 6: `head`/`body` without resource attribute take the parent object | `Rules.headBody`, `isHeadOrBody`, `elementStep`, `chk_headbody` | full | Observation 9. |
| HTML+RDFa 3.1 item 9 | `@datetime` for the property value unless `@content`; `@datatype` as in RDFa Core; otherwise XSD lexical matching in the suggested order; otherwise plain literal with language | `datetimeOf`, `datetimeDatatype`, `propertyValue`, `isDuration` etc., `chk_datetime` | full | Observation 11. |
| HTML+RDFa 3.1 item 10 | `time` without `@datetime`/`@content` acts as if `@datetime` held its text | `Rules.timeElement`, `datetimeOf`, `chk_time` | full | |
| HTML+RDFa 3.1 item 11 | `rdf:HTML` literal: serialise the child nodes | `Rules.htmlLiteral`, `propertyValue`, `serHtmlNode`, `serHtmlList`, `chk_html_literal` | simplified | HTML5 fragment serialisation replaced by a stand-in (void elements, escaping). Observation 1. |
| HTML+RDFa 3.1 item 12 | Property copying after the Sequence | `processHtml`, `propertyCopying` | full | |
| HTML+RDFa 3.1 | `@version`: matching value selects that version's rules; otherwise the most recent RDFa 1.1 rules | `rootVersion`, `versionRuleSet`, `selectRuleSet`, `chk_ruleset` | full | Version strings chosen (Observation 10). |
| HTML+RDFa 3.2 | Input may be corrected before processing; any mechanism building an equivalent DOM may be used | `HtmlParser`, `processSource` | parameter | Parsing is a parameter. |
| HTML+RDFa 3.3 | Language of a node by the HTML5 mechanism | `enterLanguage`, `Document.transportLanguage`, `initCtx` | simplified | `lang`/`xml:lang` on ancestors plus a transport-level default; the HTML5 pragma (`meta http-equiv`) is not derived. Same limit as rdfa.md Obs. 34. |
| HTML+RDFa 3.3 | RECOMMENDED: authors specify both `@lang` and `@xml:lang` with the same value | - | omitted | Authoring advice. |
| HTML+RDFa 3.4 | XML literal: placed in a root element it MUST be well-formed XML | `fragmentWellFormed`, `nsWellFormedNode` | simplified | Tree-level checks only; the serialised string is not re-parsed. |
| HTML+RDFa 3.4 | Active namespaces (`@xmlns`, `@xmlns:`, `@prefix`) MUST be preserved, prefix lower-cased, placed on each top-level element without overwriting | `injectedDecls`, `xmlLiteralStandIn`, `usedPfx`, `declPfx` | simplified | Only the namespaces the fragment uses are placed (as Example 4 says, against the "All active namespaces" sentence; Observation 4). |
| HTML+RDFa 3.4 | Transformation MUST use HTML5 "Coercing an HTML DOM into an infoset" then "Serializing XHTML Fragments" | `Params.serializeXml`, `Rules.serializeXml` | parameter | Stand-in `xmlLiteralStandIn`. |
| HTML+RDFa 3.4 | On error the triple MUST NOT be generated | `propertyValue` (`Option`), `chk_xml_error` | full | |
| HTML+RDFa 3.4 | Not required for text-only data (`datatype=""`) | `propertyValue`, `chk_empty_datatype` | full | |
| HTML+RDFa 3.4 | Examples 3-6 | `ex3`, `ex4`, `ex5`, `ex6`, `chk_ex3`, `chk_ex5` | full | Example 6 as printed drops "The User" (Observation 5). |
| HTML+RDFa 3.5 | Examples 7-11 | `ex7`-`ex11`, `chk_ex7`, `chk_ex8`, `chk_ex10` | full | With `@vocab` passed through skipped elements (Observation 2). |
| HTML+RDFa 3.5 | Copying "operates on the output graph after document processing is complete" | `processHtml` | full | |
| HTML+RDFa 3.5.1 rule 1 | pattern-copy, repeated "until no new triples are added" | `copyPairs`, `patternCopyNew`, `patternCopyIter`, `copyFuel`, `patternCopy`, `patternCopy_mono` | full | Fuel bound argued, not proved. |
| HTML+RDFa 3.5.1 rule 2 | pattern-clean | `patternCleanRemoved`, `patternClean`, `patternClean_subset` | full | Removes `?subject rdf:type rdfa:Pattern` (rdfa.md Obs. 18). |
| HTML+RDFa 3.5.1 Note | Cease pattern-copy when no unique triples are generated (cycles) | `patternCopyIter`, `chk_cycle` | full | |
| HTML+RDFa 3.5.1 Note | Alternate rules allowed if the end result is the same | - | omitted | Permission; no content. |
| HTML+RDFa 4 | Lite: `@vocab @typeof @property @resource @prefix` allowed on all elements | `liteAttributes`, `attributeConforms` | full | |
| HTML+RDFa 4 | Full: also `@content @about @rel @rev @datatype @inlist` | `fullAttributes`, `attributeConforms` | full | |
| HTML+RDFa 4 | `@href`, `@src` etc. only where the HTML5 content model allows | `Html5.attributeAllowed` | parameter | |
| HTML+RDFa 4 | `link`/`meta` with `@property` in the body are flow content | `isFlowContent`, `Html5.flowContent`, `treeFindings`, `chk_syntax` | full | HTML5's flow-content categories for other elements are a parameter. |
| HTML+RDFa 4 | `link` with `@property`: `@rel` not required | `linkConforms` | full | |
| HTML+RDFa 4 | `link` with `@resource`: `@href` not required | `linkConforms` | full | |
| HTML+RDFa 4 | `meta` with `@property`: `@name`/`@http-equiv`/`@charset` not required, `@content` MUST be specified | `metaConforms` | full | |
| HTML+RDFa 5 | Authors SHOULD NOT use `@xmlns:` | `xmlnsFindings` | full | Warning. |
| HTML+RDFa 5.1 | `@xmlns:` mappings MUST be processed by the §5.4.1/§5.5.1 algorithms; `@prefix` by step 3 | `xmlnsDecls`, `Rules.xmlnsMappings`, `elementStep`, `chk_xmlns` | full | Section numbers in the text are wrong (Observation 12). |
| HTML+RDFa 5.1 | Prefixes SHOULD be lower-case | - | omitted | Authoring advice (RDFa Core lower-cases anyway). |
| HTML+RDFa 5.2 | `@xmlns:` attributes MUST be preserved in the DOM | `preservesXmlns` | parameter | A property of the parser. |
| HTML+RDFa 5.2 | They MUST be considered conforming; checkers SHOULD accept, SHOULD warn (deprecated), MAY error | `isXmlnsAttr`, `attributeConforms`, `xmlnsFindings` | full | |
| HTML+RDFa 5.2 | MUST conform to Namespaces in XML §3; otherwise MUST NOT be accepted | `xmlnsAttrConforms`, `isNCName`, `chk_xmlns` | simplified | Unicode name-character classes approximated (non-ASCII accepted). |
| HTML+RDFa 5.3 | Coercion rule: namespace tuples; Example 12 | `NsTuple`, `coerceXmlns`, `chk_xmlns` | full | |
| HTML+RDFa 5.4.1 | Step 1 ([namespace attributes] with a [prefix]) | `infosetStep1Literal`, `infosetStep1`, `chk_xmlns` | full | Literal text maps the prefix `xmlns` (Observation 3); `extractInfoset` uses the [local name]. |
| HTML+RDFa 5.4.1 | Step 2 (unprefixed `xmlns:` local names); Example 13 | `infosetStep2`, `extractInfoset`, `chk_xmlns` | full | |
| HTML+RDFa 5.4.2 | RDFa attributes from unprefixed attribute items | `InfosetAttr`, `InfosetElement`, `infosetRdfaAttr` | full | |
| HTML+RDFa 5.5 | DOM Level 1: `Attr.name` starting `xmlns:` | `extractDom1` | full | |
| HTML+RDFa 5.5.1 | DOM Level 2 steps 1-2; Example 14 | `DomAttr`, `extractDom2`, `chk_xmlns` | full | |
| HTML+RDFa 5.5.2 | RDFa attributes with null namespace prefix | `domRdfaAttr` | full | |
| HTML+RDFa 5.5.2 Note | `@href`/`@src` values may differ via the DOM | - | omitted | HTML5 URL rules. |
| HTML+RDFa A | About this document | - | omitted | Informative. |
| RDFa Core 7.4 (used by 3.1) | CURIE, term, safe CURIE, IRI evaluation; `@prefix` parsing | `Scope`, `curie`, `evalTermOrCurieOrAbsIRI`, `evalIRIs`, `evalSafeCurieOrCurieOrIRI`, `evalIRI`, `parsePrefix`, `isTermSyntax` | simplified | Stand-in; term syntax approximated; no warnings for unresolved CURIEs/terms. |
| RDFa Core 7.2/7.5 (used by 3.1) | Evaluation context and Sequence steps 1-13 | `Ctx`, `St`, `elementStep`, `propertyValue`, `procNode`, `procList`, `initCtx`, `runSequence` | simplified | Stand-in; no lists (steps 8, 9 `@inlist`, 14). |
| Shared | RDF terms, triples, graphs; graph isomorphism for checks | `BNode`, `Resource`, `Literal`, `Term`, `Triple`, `Graph`, `Graph.iso` | full | |
| Shared | HTML DOM as a tree datatype; document | `Node`, `Attrs`, `Node.textContent`, `Document` | full | Comments and processing instructions not represented. |
| Shared | IRI resolution (RFC 3986) and "absolute URL" | `simpleResolve`, `hasScheme`, `isAbsIRI`, `Params.resolve`, `Env.resolve` | parameter | Stand-in resolver (no dot-segment removal). |
| Lite 1, 2 | Introduction; the five attributes; Examples 1-5 | `liteAttributes`, `lite4`, `lite5`, `chk_lite_examples` | full | Informative; Examples 4 and 5 checked against the identifier the text states; 1-3 print no output. |
| Lite 2.3 | Pre-defined prefixes "such as dc, foaf, and schema" | `rdfa11Prefixes`, `chk_lite_examples` | full | |
| Lite 3 | Conformance keywords | - | omitted | No formal content. |
| Lite 3.1 | MUST only require the facilities mandatory in its host language | `LiteHost.onlyMandatoryFacilities` | parameter | |
| Lite 3.1 | MUST NOT use RDFa attributes other than the five; `@href`/`@src` when the host authorizes | `liteAttributeOk`, `liteConforming`, `chk_lite_conformance` | full | |
| Lite 3.1 | `@rel`/`@rev` SHOULD be restricted to non-RDFa usage patterns | `relRevRdfaUsage`, `liteWarnings` | simplified | "RDFa usage" approximated as a token with a colon; the host's definition is delegated (Observation 21). |
| Lite 3.1 | RDFa attributes SHOULD be used as RDFa Core prescribes | `LiteHost.coreConformantUse`, `liteWarnings` | parameter | |
| Lite 3.1 | XML-based languages: `xmlns` not used to declare CURIE prefixes | `curiePrefixesUsed`, `xmlnsNotForCuries`, `chk_lite_conformance` | full | |
| Lite 3.1 | Documents using other RDFa Core attributes MUST be called conforming RDFa 1.1 documents | `Label`, `label`, `rdfa11Conforming` | simplified | RDFa Core document conformance reduced to the attribute set. |
| Lite 3.1 | All conforming RDFa Lite documents MAY be called conforming RDFa 1.1 documents | `liteAttributeOk_core`, `lite_is_rdfa11` | full | Proved. |
| XHTML+RDFa 1 | Introduction | - | omitted | |
| XHTML+RDFa 2.1 item 1 | MUST conform to the schemas of Appendices A and B | `XhtmlSchemas.validates`, `xhtmlStrictlyConforming` | parameter | |
| XHTML+RDFa 2.1 item 2 | Root local part `html` | `localPart`, `xhtmlRootConforms`, `chk_xhtml` | full | |
| XHTML+RDFa 2.1 item 3 | Root start tag MUST declare the XHTML default namespace (MAY `xsi:schemaLocation`) | `xhtmlNamespace`, `xhtmlRootConforms` | full | The permission adds no constraint. |
| XHTML+RDFa 2.1 item 4 | MAY `@version="XHTML+RDFa 1.1"` | `xhtmlRootConforms` | full | No constraint. |
| XHTML+RDFa 2.1 | Example 1 | `xex1`, `chk_xhtml` | full | |
| XHTML+RDFa 2.1 | XML declaration SHOULD/MUST (encoding); media type SHOULD | - | omitted | Below the DOM (serialisation, transport). |
| XHTML+RDFa 2.2 | User agent conformance (XHTML Modularization) | - | omitted | Another specification. |
| XHTML+RDFa 3 | Default vocabulary undefined; xhtml-rdfa-1.1 initial context after rdfa-1.1; `base`; `@lang`/`@xml:lang`; head/body in steps 5 and 6 | `xhtmlRules`, `xhtmlRdfaTerms`, `rulesFor`, `chk_xhtml` | full | Runs on the stand-in Sequence. |
| XHTML+RDFa 3 | `@version` selects a defined XHTML+RDFa version, otherwise the most recent | `xhtmlVersionRuleSet`, `chk_xhtml` | full | The 1.0 rules themselves: omitted (as for HTML+RDFa item 5). |
| XHTML+RDFa 4 | Document type: the modules and their elements | `xhtmlRdfaModules`, `xhtmlRdfaElements`, `xhtmlTreeOk` | full | Data; the module definitions are XHTML Modularization's (parameter `modularization`). |
| XHTML+RDFa 4 | `@href` and the Metainformation attributes on all elements | `xhtmlAttributeAllowed` | full | |
| XHTML+RDFa 4 | `lang` added to I18N; `xml:lang` takes precedence; both MUST be equal | `enterLanguage`, `langConsistent`, `xhtmlTreeOk`, `chk_xhtml` | full | |
| XHTML+RDFa 5, 5.1 | Metainformation Attributes collection (attribute, datatype) | `metainformationAttributes`, `chk_xhtml` | full | The "default value is string" note for `@datatype`: Observation 23. |
| XHTML+RDFa 5.2 | XHTML RDFa initial context | `xhtmlRdfaTerms` | full | Informative; 25 terms. |
| XHTML+RDFa A.1 | Metainformation Attributes schema module | `metainformationAttributes` | simplified | Attribute names and types only; the XSD text is not transcribed. |
| XHTML+RDFa A.2-A.4 | Schema content model, modules, driver | - | omitted | XHTML Modularization machinery. |
| XHTML+RDFa B | DTD modules and catalog | - | omitted | As above. |
| XHTML+RDFa C | Deployment advice (DOCTYPE, GRDDL profile) | `doctypeRdfa11` | full | Informative. |
| Microdata 1 | Introduction, background, use cases, issues | - | omitted | Informative. |
| Microdata 2 | Attributes `itemid`, `itemprop`, `itemref`, `itemscope`, `itemtype` | `aItemid`, `aItemprop`, `aItemref`, `aItemscope`, `aItemtype`, `itemTypes`, `propertyNames`, `isItem` | full | |
| Microdata 2 | Prefix table (`dc`, `md`, `rdf`, `rdfa`, `xsd`) | `rdfNS`, `rdfaNS`, `xsdNS`, `dct` | full | `rdf` listed twice (Observation 26). |
| Microdata 3 | Registry: URI prefix with key-value pairs, `properties` overrides | `PropRule`, `VocabEntry`, `Registry` | full | |
| Microdata 3 | No current type or no matching prefix: MUST use the default values | `generateTriples` (steps 6-7) | full | |
| Microdata 3.1 | Names appended to the URI prefix, `#` added unless it ends in `/` or `#` | `generatePredicateURI` | full | |
| Microdata 3.1 | No registry match: prefix from the first itemtype by stripping the fragment or the last path segment | `vocabFromType` | full | Observation 14. |
| Microdata 3.1 | Examples 2-5 | `chk_md_ex2`, `chk_md_ex3_4`, `chk_md_ex5` | full | |
| Microdata 3.1 | Example 6 (RDF/XML compatibility) | - | omitted | Illustration. |
| Microdata 3.2 | Value typing by element | `propertyValue` | full | See §6.1 rows. |
| Microdata 4 | Vocabulary expansion from `subPropertyOf`/`equivalentProperty` registry keys | `Registry.equivs`, `generateTriples` (step 9.6), `Registry.relationTriples` | full | Two readings (Observation 19). |
| Microdata 4 | Examples 7-9 | `mdEx7`, `mdEx9`, `chk_md_ex7` | full | Example 9's `rdfa:usesVocabulary` not generated (Observation 18). |
| Microdata 4 Note | Every `equivalentProperty` value has its own rule in its vocabulary | `Registry.equivalentsHaveRules`, `Registry.wf`, `chk_md_registry` | full | Reading of "with those values as keys" chosen (Observation 20). |
| Microdata 5 | `registry` option, else MUST load the default registry | `Env.registry`, `registryFor`, `chk_md_registry` | parameter | Loading by URL is a parameter (a registry already read). |
| Microdata 5 | Web service: `registry` query parameter, content negotiation, MUST support N-Triples | - | omitted | HTTP and serialisation. |
| Microdata 6 | Treatment of items per HTML Microdata: the properties of an item (crawl with memory and pending, `itemref`, sort in tree order) | `crawl`, `crawlFuel`, `propertiesOf`, `itemProperties`, `findById`, `sortPaths`, `pathLt` | full | Transcribed from HTML Microdata; fuel argued. |
| Microdata 6.1 | absolute URL | `isAbsIRI` | simplified | Scheme test. |
| Microdata 6.1 | blank node | `BNode`, `MState.next` | full | |
| Microdata 6.1 | canonicalized fragment | `canonFragment` | simplified | Only the characters the text names are escaped (URL Standard delegated). |
| Microdata 6.1 | document base | `documentBase` | simplified | First `base` element and the stand-in resolver. |
| Microdata 6.1 | evaluation context: memory, current type, current vocabulary | `EvalContext`, `MState.memory` | full | Memory shared by copies (Observation 16). |
| Microdata 6.1 | item, item properties, global identifier, property, property names, top-level item, URI reference | `isItem`, `itemProperties`, `generateTriples` step 1, `propertyNames`, `topLevelItems` | full | |
| Microdata 6.1 | property value: item; URL property elements | `PValue`, `propertyValue`, `urlPropertyElements`, `urlAttribute`, `chk_md_values` | full | |
| Microdata 6.1 | property value: `meter`/`data` (xsd:integer, xsd:double, simple literal) | `propertyValue`, `mdInteger`, `mdDouble`, `chk_md_values` | simplified | HTML5 "valid integer/floating-point number" approximated. |
| Microdata 6.1 | property value: `meta` with `@content` (language-tagged or simple) | `propertyValue`, `langLit`, `chk_md_values` | full | |
| Microdata 6.1 | property value: `time` (date, time, dateTime, gYearMonth, gYear, duration, else literal) | `propertyValue`, `mdDate`, `mdTime`, `mdDateTime`, `mdGYearMonth`, `mdGYear`, `mdDuration`, `chk_md_values` | simplified | HTML5 microsyntaxes approximated by restrictions on the XSD forms (Observation 24). |
| Microdata 6.1 | property value: otherwise (text, language of the element) | `propertyValue`, `languageAt` | full | Language as in HTML+RDFa §3.3 (simplified there). |
| Microdata 6.1 | vocabulary; a vocabulary URI is not a prefix of another | `Registry.noPrefixOverlap`, `chk_md_registry` | full | |
| Microdata 6.2 | Conversion: for each top-level item, generate the triples; equivalent triples required | `toRdf` | full | |
| Microdata 6.3 steps 1-2 | Subject from memory, absolute global identifier, or new blank node; record in memory | `generateTriples` | full | |
| Microdata 6.3 step 3 | `rdf:type` for each absolute type | `generateTriples` | full | |
| Microdata 6.3 steps 4-5 | type: first itemtype, otherwise current type | `generateTriples` | full | Observation 15. |
| Microdata 6.3 steps 6-8 | vocab from the registry, otherwise from type; update the context | `Registry.matchPrefix`, `vocabFromType`, `vocabFromPathLiteral`, `Env.vocabOf` | full | Both readings of step 7 (Observation 14). |
| Microdata 6.3 step 9 | For each property element and name: context copy, predicate, value, recursion, triple, registry equivalents | `generateTriples`, `chk_md_ex12`, `chk_md_ex14`, `chk_md_ex16` | full | Recursion on fuel (Observation 17). |
| Microdata 6.3 step 10 | Return subject | `generateTriples` | full | |
| Microdata 6.4 | Generate Predicate URI steps 1-4 | `generatePredicateURI` | full | |
| Microdata A, A.1 | `itemprop-reverse`; reverse properties and reverse property names | `aItempropReverse`, `reverseProperties` | full | |
| Microdata A.2 | Step 10: reverse triples, literal values ignored | `generateTriples` (reverse part), `chk_md_ex10` | full | |
| Microdata B | Test suite | - | omitted | Omitted: not reached (no case of the unofficial test suite was sampled). |
| Microdata C | Examples 12-17 | `mdEx12`-`mdEx17`, `chk_md_ex12`, `chk_md_ex14`, `chk_md_ex16` | full | |
| Microdata D | Default registry | `defaultRegistry`, `chk_md_registry` | full | |

## Validation

All checks are Boolean functions proved `= true` by `decide +kernel` (the processors run inside the kernel). Expected graphs are transcribed from the Turtle printed in the documents and compared up to blank-node renaming (`Graph.iso`, which tries every bijection).

- HTML+RDFa (`ChecksHtml.lean`): Examples 1/2 (`chk_ex1`), 3/4 (`chk_ex3`, exact XML literal string), 5/6 (`chk_ex5`, with "The User" kept; the printed literal is shown not to be produced), 7/9 and 8/9 ("The output for the previous two examples is the same", `chk_ex7`, `chk_ex8`), 10/11 (`chk_ex10`). Rules: XML literal error (`chk_xml_error`), empty `@datatype` (`chk_empty_datatype`), pattern-copy on a cycle (`chk_cycle`), items 9, 10, 11, 7, 8, 6, 3, 4, 1, 2, 5 (`chk_datetime`, `chk_time`, `chk_html_literal`, `chk_relrev`, `chk_headbody`, `chk_prefix_redef`, `chk_base_lang`, `chk_context`, `chk_ruleset`), §4 (`chk_syntax`), §5 including Examples 12-14 (`chk_xmlns`). In `ChecksLite.lean`: `@xml:base` in XHTML5 (`chk_xml_base`) and the processor-graph triples (`chk_processor_graph`).
- RDFa Lite: Examples 4 and 5 (the identifier `http://example.org/people#manu` the text states, the `ov:` expansion), the pre-defined prefixes (`chk_lite_examples`); §3.1 labels and warnings (`chk_lite_conformance`); `lite_is_rdfa11` (proved for all documents).
- XHTML+RDFa: Example 1 root conformance, DOCTYPE rule selection, link-type terms from the xhtml-rdfa-1.1 context, head/body, absence of the HTML+RDFa-only rules, `@version`, the §5.1 collection equals HTML+RDFa §4's full attribute list, `lang`/`xml:lang` agreement (`chk_xhtml`).
- Microdata to RDF (`ChecksMicrodata.lean`): §3.1 Examples 2, 3, 4, 5 (the property URIs the text states), §4 Examples 7/9, Appendix A Examples 10/11, Appendix C Examples 12/13 (with the assumed frbr registry entry), 14/15 (shared `_:a` for the address), 16/17; value typing of `data`, `meter`, `time`, `meta`, `img` and absolute names (`chk_md_values`); registry well-formedness, the default-registry rule and both readings of step 7 (`chk_md_registry`); an `itemref` cycle (`chk_md_cycle`).
- Not checked: HTML+RDFa §3.4 namespace well-formedness beyond the tree; RDFa Lite Examples 1-3 (no output printed); the Microdata and RDFa test suites (the RDFa suite sample is checked in the `Rdfa` module; no Microdata test case was sampled).

## Stated claims not proved

- HTML+RDFa §3.5.1: that iterating pattern-copy reaches a fixpoint. The model's fuel (`copyFuel`: subjects times predicate-object pairs plus one) is argued in the doc comment, not proved; `patternCopy_mono` and `patternClean_subset` are proved.
- HTML+RDFa §3.5.1 Note: "Alternate rules may be used ... as long as the end result is the same" (no claim to prove).
- HTML+RDFa A.1 (informative): authors "can generate markup that produces the same semantic data output in HTML4, HTML5 and XHTML5" (not stated formally).
- RDFa Lite §2: "RDFa 1.1 Lite is completely upwards compatible with the full set of RDFa 1.1 attributes" (informative); the conformance part is `lite_is_rdfa11`.
- Microdata §3.1: the generated property URIs can be split into QNames for RDF/XML (not proved).
- Microdata §6.2: "results in the equivalent triples" (a definition of conformance, not a claim). The fuel bounds of `crawl` and `generateTriples` are argued, not proved.

## Observations

1. HTML+RDFa §3.1 item 11: "In Section 7.5: Sequence, step 11, immediately after sub-step 2, if the @datatype attribute is present and evaluates to http://www.w3.org/1999/02/22-rdf-syntax-ns#HTML". Sub-step 1 (typed literal for any non-empty `@datatype` other than XMLLiteral) already catches `rdf:HTML`, so read literally the rule never applies. Choice: `rdf:HTML` is tested before the typed-literal case. Narrow (the feature is declared non-normative). Already in rdfa.md Obs. 26 / ext-map XMAP-11.
2. RDFa Core §7.5 step 13 (on which HTML+RDFa builds): a skipped element passes on only "the language and list of IRI mappings", so `@vocab` on a bare `div` is lost; HTML+RDFa Examples 7, 8 and 10 rely on it. Choice: skipped elements pass the local default vocabulary on (`Params.skipPassesVocab := true`; the literal reading is available with `false`). Possible defect in normative text (of RDFa Core). Already in rdfa.md Obs. 2.
3. HTML+RDFa §5.4.1 step 1: "For each attribute in the [namespace attributes] list that has a [prefix] value, create an [IRI mapping] by storing the [prefix] as the value to be mapped". In the XML Infoset a declaration `xmlns:ps="..."` has [prefix] `xmlns` and [local name] `ps`, so the step as written maps `xmlns` for every declaration; Example 13 expects `ps`, and the DOM version (§5.5.1 step 1) uses "the [local name]". Choice: `extractInfoset` uses the [local name]; `infosetStep1Literal` is the literal text, and `chk_xmlns` shows it yields `(xmlns, ...)`. Possible defect in normative text. New.
4. HTML+RDFa §3.4: "All active namespaces declared via @xmlns, @xmlns:, and @prefix MUST be placed in each top-level element in the generated XMLLiteral", while Example 4 says "Since the ex and rdf namespaces are not used in either rect element, they are not preserved in the XMLLiteral" (and Example 6 likewise omits `ex` and `rdf`). Choice: only the namespaces the fragment uses are placed (the stand-in serialiser), so the row is simplified. Narrow (example contradicts the normative sentence; the earlier RDFa model made the same choice without recording the conflict, rdfa.md Obs. 32 covers only attribute order and Example 6). New.
5. HTML+RDFa Example 6 prints `<fb:user uid="12345"></fb:user>` for input `<fb:user uid="12345">The User</fb:user>`: the text content is dropped. The check uses the literal with the text and shows the printed one is not produced. Narrow (example). Already in rdfa.md Obs. 32 / XMAP-18.
6. HTML+RDFa Examples 2 and 9 (and RDFa Lite's description of its examples) omit the `<base> rdfa:usesVocabulary <http://schema.org/>` triple that RDFa Core step 2 generates for `@vocab`. The checks add it to the expected graph. Narrow (example). New for these examples (rdfa.md Obs. 17 records the same for RDFa Core Example 11).
7. HTML+RDFa Example 9: `@prefix xsd: http://www.w3.org/2001/XMLSchema#> .` lacks the opening `<`, so the Turtle does not parse. Narrow (example). New.
8. HTML+RDFa Example 10 contains `<p resource="#lennon" typeof="rdfa:Pattern"> ... <p>` with an unclosed paragraph and a second `<p>`; an HTML5 parser makes the second `<p>` an empty sibling, which is the tree used. The intended nesting is clear, and the output is unaffected. Narrow (example). New.
9. HTML+RDFa §3.1 item 8: "In Section 7.5, processing step 5, and processing step 6, if no IRI is provided by a resource attribute ... then first check to see if the element is the head or body element. If it is, then set new subject to parent object." In step 5's first alternative (`@property` without `@content`/`@datatype`) with `@typeof`, the typed resource is taken from `@about`/`@resource`/`@href`/`@src` or a new blank node; the item speaks only of the new subject. Choice: the typed resource is unaffected (a new blank node on `<body property=... typeof=...>`), and the skip flag of step 5's last branch is not set on head/body. Narrow (ambiguity). Related to rdfa.md Obs. 25 / XMAP-8.
10. HTML+RDFa §3.1 `@version`: "If the value matches that of a defined version of RDFa, then the processing rules for that version MUST be used" without listing the values; and for `application/xhtml+xml` both the DOCTYPE rule ("If a DOCTYPE declaration exists, then the processing rules are ...") and the `@version` rule apply, with no precedence. Choice: the values `XHTML+RDFa 1.0`, `XHTML+RDFa 1.1`, `HTML+RDFa 1.1`; a DOCTYPE wins over `@version`. Narrow (ambiguity). New.
11. HTML+RDFa §3.1 item 9: "If @datatype is present, it is to be used as defined in the RDFa Core processing rules" with "The literal value is the value contained in the @datetime attribute". For `@datatype="rdf:XMLLiteral"` (or `rdf:HTML`) together with `@datetime` it is not said whether the serialised children or the `@datetime` value is used. Choice: the XML/HTML literal cases serialise the children; `@datetime` replaces the text only for the typed and plain cases. Also the place of `@datetime` relative to `@resource`/`@typeof` in step 11 is not stated; choice: before them. Narrow. Related to rdfa.md Obs. 27 / XMAP-12.
12. HTML+RDFa §5.1 refers to "section 4.4.1: Extracting URI Mappings from Infosets" and "section 4.5.1" (they are §5.4.1 and §5.5.1); §5.5.2 refers to "[rdfa-core], Section 5.5: Sequence, Step #3 through Step #9" while §5.4.2 says "Step #4 through Step #9" (the Sequence is RDFa Core §7.5). Narrow (editorial). New.
13. The html-rdfa-1.1 initial context document that §3.1 item 2 requires to be applied contains Turtle `@prefix` lines, document metadata and a processor warning ("'stylesheet' is used as a term, but has not been defined as such; ignored"), but no `rdfa:prefix`/`rdfa:term` declaration, so as an RDFa initial context it adds nothing. Choice: empty. Narrow (context document). New.
14. Microdata to RDF §6.3 step 7: "construct vocab by removing everything following the last SOLIDUS U+002F ("/") or NUMBER SIGN U+0023 ("#") from the path component of type". The fragment is not part of the path component, so for `http://purl.org/vocab/frbr/core#Work` the literal result is `http://purl.org/vocab/frbr/`, whereas §3.1 says the prefix is made "by stripping either the fragment content or last path segment, if the value has no fragment" (giving `http://purl.org/vocab/frbr/core#`). Choice: the §3.1 reading (`vocabFromType`); the literal one is `vocabFromPathLiteral`; `chk_md_registry` shows both. Possible defect in normative text (§3.1 is marked non-normative, §6 is the algorithm). New.
15. Microdata §6.3 steps 4-5: "4. Set type to the first value returned from element.itemType ... 5. Otherwise, set type to current type from evaluation context if not empty." Step 4 has no condition for "Otherwise" to negate. Choice: step 5 applies when the item has no itemtype. Narrow (editorial). New.
16. Microdata §6.1 makes "memory" part of the evaluation context, and step 9.1 says "Let context be a copy of evaluation context". If the copy included memory, an item reached from two items (Example 14's address via `itemref`) would get two blank nodes, while Example 15 shows one (`_:a`). Choice: memory is shared state. Narrow (ambiguity). New.
17. Microdata §6.3 step 9.4: "If value is an item, then generate the triples for value using context." There is no guard against items that refer to each other (through `itemref`), so the algorithm does not terminate on such input (HTML Microdata's JSON algorithm has a memory check, "If value is in memory, then let value be the string 'ERROR'", which the Note dropped; memory here only fixes the subject). Choice: recursion on fuel (the number of elements); `chk_md_cycle` shows a finite result. Possible defect in normative text. New.
18. Microdata Examples 9 and 13 print `<> rdfa:usesVocabulary schema:` / `frbr:`; no step of §6 generates such a triple. The checks leave them out. Narrow (example). New.
19. Microdata §4: "Such an entry causes the processor to generate triples associating the source property IRI with the target property IRI using either rdf:subPropertyOf or owl:equivalentProperty predicates" describes schema-level triples (and names `rdf:subPropertyOf`, which does not exist; `rdfs:subPropertyOf` is meant), while §6.3 step 9.6 and Example 9 generate instance triples (`subject equiv value`). Example 8, the output "before expansion", is a state the algorithm never outputs (expansion is unconditional since this edition). Choice: step 9.6; the §4 sentence is `Registry.relationTriples`. Narrow. New.
20. Microdata §4 Note: "all values of a owl:equivalentProperty registry entry have their own rules with those values as keys within the property section of their respective vocabularies". The values are IRIs while property keys are names. Choice: the entry whose prefix starts the IRI has a property named by the rest of the IRI. Narrow (ambiguity). New.
21. RDFa Lite §3.1: "the usage of rel and rev SHOULD be restricted to non-RDFa usage patterns, as defined by the Host Language"; no host language defines such patterns. Choice: a value with a CURIE or IRI token is an RDFa usage. The document's own status section says the conformance section "is not explicit about some conformance expectations". Narrow. New.
22. Microdata §3 is marked "This section is non-normative" but contains requirements: "a conforming processor MUST use the default values defined for these rules", "implementations MUST act as if there is a URI prefix made from the first itemtype value". Translated as requirements. Narrow (editorial). New.
23. XHTML+RDFa §5.1 table: `datatype` "If not specified, then the default value is string as defined in [XMLSCHEMA11-2]". RDFa Core step 11 gives a plain literal (with the current language) when `@datatype` is absent; with a language the two differ (`"x"@en` versus `"x"^^xsd:string`). Choice: RDFa Core's rule (the note is not treated as a processing rule). Narrow. New.
24. Microdata §6.1 time values: "a valid date string having the lexical form of xsd:date" and similar combine an HTML5 microsyntax with an XSD form; HTML5 durations have no year or month components and dates/months/times no time zone. Choice: the XSD recognisers restricted by these HTML5 features (`mdDate` etc.); the exact HTML5 microsyntaxes are not transcribed. Narrow. New.
25. Microdata Example 1 (§3) nests `"http://microformats.org/profile/hcard": {}` inside the `http://schema.org/` object, while the prose ("associates mappings for two URIs") and Appendix D put it at top level; Example 17 has `schema:byArtist "Lynard Skynard" "AC/DC";` (missing comma) and `"AC/DC";;`, which are not valid Turtle. Narrow (examples). New.
26. Microdata §2 lists the prefix `rdf:` twice in its prefix table. Narrow (editorial). New.
27. Microdata §6.1 "canonicalized fragment ... Non-Unicode characters, and characters less than U+0020 SPACE character are subject to percent escaping" refers to a definition in a W3C Working Draft of the URL Standard whose fragment encode set also contains space, `"`, `<`, `>` and backquote. Choice: only what the text names. Narrow. New.
28. HTML+RDFa Example 3 relies on the `xmlns` attribute of `svg` for the default namespace of the literal; an HTML5 parser puts `svg` in the SVG namespace by itself and keeps `xmlns` as an ordinary attribute. The stand-in treats `@xmlns` as the in-scope default namespace, which gives the printed result. Narrow (modelling). New.
