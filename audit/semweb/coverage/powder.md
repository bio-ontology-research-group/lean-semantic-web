# POWDER (Formal Semantics, Grouping of Resources, Description Resources): Lean translation coverage

## Documents

All three are W3C Recommendations of 1 September 2009 (not drafts). The main document is the Formal Semantics; it was covered first and completely.

- POWDER: Formal Semantics, W3C Recommendation 1 September 2009, https://www.w3.org/TR/powder-formal/ (this version REC-powder-formal-20090901). Saved: `$DATA/semweb-audit-scratch/full/powder/src/powder-formal.html` (text `powder-formal.txt`, `powder-formal.compact.txt`). Cited below as FORMAL.
- POWDER: Grouping of Resources, W3C Recommendation 1 September 2009, https://www.w3.org/TR/powder-grouping/ (REC-powder-grouping-20090901). Saved: `.../src/powder-grouping.html` (and `.txt`). Cited as GROUP.
- POWDER: Description Resources, W3C Recommendation 1 September 2009, https://www.w3.org/TR/powder-dr/ (REC-powder-dr-20090901). Saved: `.../src/powder-dr.html` (and `.txt`). Cited as DR.
- Errata: https://www.w3.org/2007/powder/powder-errata (last revised 8 November 2010), saved as `.../src/powder-errata.html`. Two errata, both applied: the media types get an optional `charset` parameter (29 October 2009), and the range `wdrs:Document` of `wdrs:describedby` is removed (8 November 2010).
- Lean files (namespace `Owl2Verify.SemWeb.Full.Powder`): `Owl2Verify/SemWeb/Full/Powder.lean` (umbrella) and `Owl2Verify/SemWeb/Full/Powder/{Regex, Grouping, Document, Base, PowderS, Processor, Linking, Theorems, ExamplesFormal, ExamplesGrouping, ExamplesDR}.lean`. No other `Owl2Verify/SemWeb/Full/` module is imported and no definitions were copied from one; the small pieces of RDF (literals, an interpretation with IS, LV, IEXT, IC) are written afresh in `PowderS`.

## Summary

- Inventory: 129 items: 92 full, 19 simplified, 10 parameter, 1 omitted, 7 informative.
- Lean: 3,755 lines in 12 files; 115 theorems (no `example` declarations): 20 general theorems in `Theorems`, 91 checks and theorems about the documents' examples and tables (36 FORMAL, 35 GROUP, 20 DR), almost all closed by `decide +kernel`, a few by proof (the Example 4-4 entailment, the strict-syntax emptiness, the two-names model). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`.
- Main results: the POWDER to POWDER-BASE transformation reproduces the printed regular expressions of FORMAL 4.1, Examples 4-1, 4-4, 4-6, GROUP Examples 2-2 (scheme), 2-5 (exclude), 2-13 and DR 5-2 character for character; the POWDER-BASE to POWDER-S transformation reproduces Examples 3-2, 3-4, 3-6, 3-8/3-8b, 3-10, 3-11, 3-12, 4-5 and 4-6 up to statement order. Under the semantic extension, an IRI-set class contains exactly the resources whose (unique) name satisfies every regular expression (`iriset_ext_iff`), and ordered-list classes are pairwise exclusive (`ol_exclusive`), but only for resources with one name; with two names both are false (`two_names_breaks_exclusivity`, a concrete model).
- The three most important limits, in plain words: (1) regular-expression matching is a parameter; the reference engine shipped with the translation covers the XSD/XQuery fragment the documents use (character classes, groups, alternation, `* + ? {n,m}`, `^ $`) but not Unicode category escapes or back-references, and checks run with a "lenient" engine that also accepts the escapes `\: \/ \# \@` the templates use; (2) canonicalisation's Unicode steps (NFC, ToASCII/IDNA) and the XML Schema datatype tests are parameters, filled in the checks only by simple ASCII stand-ins; (3) the XML syntax, the GRDDL/XSLT transformation, RDF/XML serialisation, HTTP linking and the trust mechanisms are not modelled: documents are abstract syntax trees and POWDER-S is a small OWL class-expression syntax.

## Coverage table

### POWDER: Formal Semantics

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Three encodings: POWDER, POWDER-BASE (restricted POWDER), POWDER-S (OWL) | `Doc`, `Doc.isBase`, `SAxiom`, `toBase`, `toS`, `powderToS` | full | |
| 1.1 | Namespaces wdr, wdrs, rdf, rdfs, owl, xsd | `nsWdr` ... `nsXsd`, `wdrs` | full | |
| 1.1 | Regular-expression syntax "defined by XML schema as modified by XQuery 1.0 and XPath 2.0 Functions and Operators" | `RegexEngine`, `refEngine`, `strictEngine`, `strictSyntax`, `parseRe` | parameter | Engine is a parameter; strict reference parser for the fragment used (Observation 1). |
| 1.1 | Lenient reading accepting `\: \/ \# \@` | `lenientEngine`, `Mode.lenient` | informative | The sentence is not in the saved text; added so the templates mean something. |
| 1.2 | Conformance of POWDER-S processing: query results indistinguishable from a POWDER processor | `indistinguishable` | simplified | Stated as a predicate; not proved (see Stated claims; Observation 4 shows cases where it fails). |
| 2.1 | Attribution elements carry provenance; `issuedby` | `AttrItem`, `Doc.attribution` | full | |
| 2.2 | Attribution to ontology header: issuedby, issued, validfrom, validuntil, certifiedby, supportedby, other children | `attrAxioms`, `SAxiom.ontAnnot` | full | Example 2-1, 2-2 checks. |
| 2.2 | `more` becomes `rdfs:seeAlso` | `attrAxioms` (via `toS`) | full | `more_seeAlso`. |
| 2.2 | Values of `issued`, `validfrom`, `validuntil` conformant with the XML dateTime datatype; annotation properties created with these values | `Value.plain` in `attrAxioms`, `temporallyValid` | full | The text asks for annotation properties "with these values"; the value is kept as the literal written (as Example 4-4), dateTime conformance is the document-conformance test. |
| 3 | Each DR: IRI-set classes, descriptor-set classes, subclass axioms | `drAxioms`, `irisetName`, `dsName` | full | |
| 3 | Traversal policy free | `traversal_policy_free`, `not_in_scope_iff_all_fail` | full | Any ordering of the iriset elements gives the same decision; "not applicable" needs every set tried. |
| 3.1 | Several DRs simultaneously asserted | `itemsAxioms` | full | Example 3-6. |
| 3.1 | Ordered list: first-match semantics | `olAxioms`, `olCE`, `ol_scope_iff` | full | |
| 3.1 | `iriset_k_not` classes: union of complementary restrictions; the last omitted | `olAxioms`, `notCE`, `notRestrOf`, `notCE_ext_iff` | full | Example 3-8/3-8b. |
| 3.1 | Classes of an ordered list are exclusive | `ol_exclusive` | full | Holds only for resources with a unique name (Observation 2). |
| 3.1 | Complement of an `excluderegex` in `_not` classes | `notRestrOf` | simplified | Not specified; choice: `matchesregex` (Observation 18). |
| 3.2 | Descriptor set to an anonymous or named class (`rdf:ID` from `xml:id`, `descriptorset_n`) | `dsName`, `Ctr`, `dsListAxioms` | full | |
| 3.2.1 | Properties and values as `owl:hasValue` restrictions in an intersection | `setAxioms`, `renderDescriptor` | full | |
| 3.2.1 | Only properties whose value is an RDF literal or resource, no blank nodes | `Value`, `Violation.blankNode` | full | |
| 3.2.1 | XML literal values | `Value.xmlLiteral` | simplified | Kept as a string. |
| 3.2.2 | `typeof` as class in the intersection; `rdf:type` treated the same | `renderDescriptor`, `rdftype_same_as_typeof` | full | Example 3-10. |
| 3.2.3 | External descriptor set by `src`: used directly as superclass | `dsName` | full | Example 3-11. |
| 3.2.3 | Same-document reference by `include`/`node` | `dsName` | full | |
| 3.2.4 | `displaytext`, `displayicon` to `wdrs:text`, `wdrs:logo` annotations | `renderDescriptor` | full | |
| 3.2.4 | `seealso`, `label`, `comment` to rdfs annotations | `renderDescriptor` | full | |
| 3.2.4 | `sha1sum`, `certified` | `renderDescriptor` | full | |
| 3.2.4 | `supportedby` inside a descriptor set | `renderDescriptor` | simplified | Not in FORMAL; rendered as a restriction (Observation 20). |
| 3.3 | Tag sets: `wdrs:tag` restrictions, annotations, `tagset_n` | `tagListAxioms` | full | Example 3-12 (Observation 12). |
| 4.1 | White space, lists, escaping of `.` etc., vertical-bar alternation in a group | `isPowderWs`, `tokens`, `escapeChars`, `listToRegex` | full | Observation 8 on U+0124. |
| 4.2 | Table 3 templates for the list constraints | `template`, `tplAuth`, `constraintToBase` | full | Example 4-1. |
| 4.2 | Data encoding before insertion (canonical forms) | `encodedList` | full | |
| 4.2.1 | `querycontains` split at the delimiter, one regex per pair | `queryRegexes`, `queryTemplate` | full | Example 4-2 (Observation 9); exclude case Observation 7. |
| 4.2.2 | `iripattern`: match against the given expression, build `^s\:\/\/` + host + port | `matchIriPatternRe`, `patternRest`, `iriPatternRegex` | full | Hand-written matcher for the one fixed expression; Example 4-3. |
| 4.2 | `includeregex`/`excluderegex` copied; `resources` with `^var$` | `constraintToBase` | full | |
| 4.3 | POWDER-S IRI sets: intersection of `matchesregex` / `notmatchesregex` hasValue restrictions | `irisetCE`, `restrOf` | full | |
| 4.3 | Declarations of `matchesregex`, `notmatchesregex` (DatatypeProperty, range xsd:string) | `formalDeclarations`, `RangeOK` | full | |
| 4.3 | Semantic extension: conditions on IEXT of the two properties | `SE`, `Interp`, `ext`, `satAx`, `satDoc` | full | Existential over URI names, as written (Observations 1, 2). |
| 4.3 | "1:1 correspondence between URI references and their string representation" | `SE` (name string = URI reference) | simplified | Identity. |
| 4.3 | Documents using the extension recognisable by the properties | `usesExtension`, `ceUsesExtension` | full | |
| 4.4 | Direct descriptions: no IRI set; classes by `rdf:ID` only | `itemsAxioms`, `directDescription` | full | Example 4-5. |
| 4.5 | `abouthosts` to `aboutregex`; `aboutset` intersected into descriptor sets | `attrToBase`, `setAxioms`, `aboutsetName` | full | Example 4-6 (tag sets: Observation 19). |
| 4.6 | (Informative) `hasIRI`, functional, range `xsd:anyURI`; user-defined datatypes | `hasIRIP`, `SE2`, `Functional`, `irisetCE2`, `se2_two_names`, `se2_someDT_empty` | simplified | Datatype facets as a parameter `pat` (Observation 17). |
| 5 | Processor semantics by SPARQL queries over POWDER-S | `formalAnswer` | simplified | Queries as a predicate; SPARQL not modelled. |
| 5 | Descriptions include annotations of the descriptor set | `itemTriples`, `describe` | full | DR Example 3-1 differs (Observation 15). |
| 6-8 | Acknowledgements, references, change log | - | informative | Acknowledgements, references and change log state no requirement. |
| A | GRDDL/XSLT transformation | `toBase`, `toS` | parameter | Re-implemented from the prose; the XSLT itself not consulted. |
| 4.3 | RDF datatype `xsd:string` literals | `reLit`, `xsdString` | parameter | Lexical forms only. |

### POWDER: Grouping of Resources

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | White-space separated lists (collapse, split) | `collapseWs`, `tokens` | full | |
| 1.2 | IRI set = intersection of constraint extensions; empty definition gives empty set | `member`, `memberCanonical` | full | Observation 16. |
| 1.3 | Operational semantics: constraints applied to IRI components | `constraintHit`, `IriParts.component` | full | |
| 1.4 | Formal semantics via FORMAL | `toBase`, `toS` | full | |
| 2.1 | IRI components (Table 2) | `IriParts`, `splitIri` | full | Hand-written RFC 3986 splitter; `table2`. |
| 2.1 | Table 3: constraint, component, rule (startsWith, endsWith, exact, contains) | `ListKind`, `ListKind.rule`, `MatchRule.test` | full | Observation 5 on hosts. |
| 2.1 | Include and exclude polarity | `Polarity`, `constraintSat` | full | |
| 2.1 | Cardinality footnotes of Table 3 | `IriConstraint.repeatable`, `xmlConformant` | full | Observation 14. |
| 2.1.1 | Ports, default port counts for `includeports` | `effectivePort`, `listHit` | full | Observation 4. |
| 2.1.2 | `querycontains`: delimiter (default &), all pairs present as complete conjuncts | `delimOf`, `queryConjuncts`, `queryPairs`, `queryHit` | full | Bullets checked. |
| 2.1.3 | Internationalised host names: ToASCII values | `CanonParams.toAscii`, `hostValueShould` | parameter | |
| 2.1.4 | Canonicalisation applies to candidate and constraint values | `canonicalize`, `encodeData` | full | |
| 2.1.4.1 | Percent-decoding except `%20` and reserved | `percentDecode`, `pctDecode`, `isReserved` | full | Observation 11 (Table 5). |
| 2.1.4.1 | NFC normalisation | `CanonParams.nfc` | parameter | |
| 2.1.4.2 | Default scheme http when authority without scheme | `canonParts` | full | Observation 11 (Table 6 row 1). |
| 2.1.4.2 | Path `/` appended, trailing dots removed, lower case scheme and host, default port removed | `canonParts`, `dropTrailingDots`, `asciiLower` | full | |
| 2.1.4.2 | ToASCII when host not ASCII; failure undefined | `canonParts`, `toAscii_failure` | parameter | Failure = no canonical form. |
| 2.1.4.2 | Default ports per scheme | `CanonParams.defaultPort`, `asciiParams` | parameter | http 80, https 443, ftp 21 in checks. |
| 2.1.5 | Data encoding of constraint values (path prefix `/`, hosts) | `DataKind`, `encodeData` | full | |
| 2.2 | `iripattern`: host with optional wildcard subdomain, scheme, port | `IriPattern`, `parseIriPattern`, `hostInDomain`, `patternHit` | full | |
| 2.2 | "paths and query strings MUST NOT be included in the pattern" | `singleValueOk` | full | |
| 2.2 | `includehosts` and `includeiripattern` with a bare host equivalent | `hosts_vs_iripattern` | simplified | Holds operationally on the sample, not through the templates (Observation 6). |
| 2.3 | `includeregex`/`excluderegex` | `IriConstraint.regex`, `constraintHit` | full | |
| 2.3 | Escaping advice for safe regular expressions | `examples26_27_syntax` | simplified | The advice yields strictly invalid expressions (Observation 1); translated as written, the defect is proved in Lean. |
| 2.3.1 | Bad regex examples 2-8 to 2-10 | `examples28_210` | full | |
| 2.4 | IP-address hosts treated as strings | `listHit` (strings) | full | No special case, as stated. |
| 2.4 | DNS lookups MAY be done | - | informative | Pure permission (MAY), application-specific. |
| 2.5 | `includeresources`/`excluderesources`, `^var$` | `ListKind.resources`, `template` | full | Example 2-13. |
| 2.6 | Negation by complementary constraints; exclude = complement | `constraintSat`, `IriConstraint.polarity` | full | Observation 7. |
| 2.6 | Conjunction inside an iriset, disjunction over several irisets | `member`, `memberAny`, `irisetCE` | full | |
| 2.6 | "POWDER allows the expression of any proposition" | - | omitted | Claim not proved (see below). |
| 3 | Extension by elements of other namespaces | `IriConstraint.foreign` | simplified | Unknown elements make the set invalid here. |
| 3.1-3.3 | Extension examples (custom patterns, site structure, ISAN) | `isan_precedence` | simplified | Only the ISAN regular expression checked (Observation 25). |
| 4 | Conformance: schema validity | `xmlConformant`, `singleValueOk`, `listsConformant` | simplified | Structure only, not the XML Schema. |
| 4 | Conformance: hosts SHOULD be ToASCII output | `hostValueShould` | full | |
| A | Schema of the iriset element | `xmlConformant` | simplified | Observation 14. |
| 2.1 | Matching an IRI only after canonicalisation | `member` | full | |
| 2.1.2 | `delimiter` is a single character | `IriConstraint.querycontains` (type `Option Char`) | full | |

### POWDER: Description Resources

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2 | White-space lists | `tokens` | full | Shared with GROUP. |
| 2.1 | Document structure: attribution, DRs, iriset, descriptorset, tagset | `Doc`, `Item`, `DR`, `DescriptorSet`, `TagSet` | full | |
| 2.1 | Exactly one `issuedby` | `attributionViolations`, `Violation.issuedbyCount` | full | |
| 2.1 | Operational meaning: every DR whose IRI set contains u applies | `drDescription`, `docDescription` | full | Example 2-2 additive. |
| 2.1 | Descriptor set: RDF properties with literal or resource values | `Descriptor.prop`, `Value` | full | |
| 2.2 | POWDER-S by GRDDL | `powderToS` | parameter | See FORMAL A. |
| 2.3 | Ordered lists: first match | `firstMatch` | full | Example 2-6. |
| 2.3 | `abouthosts`: processors MUST ignore documents for other hosts | `aboutOk`, `hostEndsWithLabels` | full | Observation 23. |
| 2.4 | Several IRI sets in one DR (union) | `memberAny`, `inScope` | full | |
| 2.5 | Direct description by a fragment `d` | `splitFragment`, `directDescription` | full | Example 2-9. |
| 2.6 | Descriptor sets in other documents by `src`, SHOULD be used | `dsTriples`, `ProcParams.resolve` | parameter | Retrieval is a parameter. |
| 2.6 | Abouthosts of the defining document respected (error 101) | `dsTriples`, `errOutOfScopeDescriptorSet` | full | Example 2-10. |
| 2.6 | Pre-defined descriptors displaytext, displayicon, typeof | `Descriptor` | full | |
| 2.7 | Tags, seealso, label, comment; tag only in tagsets | `Violation.tagInDescriptorSet`, `tagSetViolations` | full | |
| 2.7 | A DR MUST contain a tagset or descriptorset | `drViolations` | full | |
| 2.8.1 | Several descriptor sets; `include`/`node` | `dsTriples`, `Doc.localNodes`, `Violation.includeUnresolved` | full | Example 2-14. |
| 2.8.2 | XML data in POWDER (XML literals) | `Value.xmlLiteral` | simplified | |
| 2.8.3 | Extensibility by other namespaces | `AttrItem.other`, `Descriptor.prop` | simplified | |
| 2.8.4 | Localisation, `xml:lang` | `Value.plain` (language tag) | simplified | |
| 2.9 | Document conformance = sections 2.1-2.8, 5.2, 5.3 | `docViolations`, `conformant` | full | Advisory "displaytext more than once" not counted. |
| 2.9 | POWDER-S documents conform if produced by the transform | `powderToS` | simplified | |
| 3 | `describe(u)` returns triples about u | `describe`, `DescribeResult` | full | |
| 3 | `notknownto` answer | `describe` | full | Example 3-2. |
| 3 | HTTP GET interface with `u`, `d`, URL-encoding | `requestIri` | parameter | URL-encoding a parameter. |
| 3 | `u=referer` | `effectiveU` | full | |
| 3 | Response formats (RDF/XML etc.) | - | informative | The text only lists what an implementation MAY do (alternative serialisations, HTML); no requirement. |
| 3.1 | Error types and codes 100/200, 101 | `ErrorType`, `errorTypeOf`, `errUnavailable`, `errOutOfScopeDescriptorSet`, `errorProperty` | full | |
| 3.2 | Processor conformance clauses | `processorClauses`, `describe` | simplified | Clauses listed; those with formal content implemented in `describe`. |
| 3.2 | Optional `wdrs:describedby` triples | `ProcParams.withDescribedby` | full | |
| 4.1 | Media types `application/powder+xml`, `application/powder-s+xml` (with erratum) | `MediaType`, `mediaTypePowder`, `mediaTypePowderS`, `Encoding` | full | |
| 4.1.1-4.1.3 | HTML/ATOM link elements, HTTP Link headers | `LinkElem`, `HtmlHead`, `htmlLinkShould`, `authoritativeIssuedby`, `atomDescribedby`, `linkHeaderToElem`, `example41_should`, `example41_header` | full | HTML profile SHOULD, meta attribution SHOULD equal the document, POWDER document authoritative, ATOM relation IRI, HTTP Link header equivalent to the HTML link (Example 4-1 checked). |
| 4.1.4 | `wdrs:describedby` property (domain; range removed by erratum) | `describedbyRangeOriginal`, `describedbyRangeErrata`, `describedbyNames` | full | Observation 26. |
| 4.2 | Linking a resource to a processor | - | informative | States what can be done (may be set up; the simplest way is `?u=referer`); no requirement. |
| 4.3 | Linking POWDER documents (`more`) | `Doc.more`, `attrAxioms` | full | |
| 4.4 | Requesting a DR from a repository | `newIriOnEdit` | full | The one SHOULD (an edited document is published at a new IRI) as a predicate on a publication list; "encouraged" and documentation advice state no requirement. |
| 5.1 | `authenticate` property | `vocabularyA2` | full | Domain `dcterms:Agent`/`foaf:Agent` and range `rdfs:Resource` as stated. |
| 5.2 | Certification: `certifiedby`, `sha1sum`, `certified`; temporal validity | `temporallyValid`, `Violation.sha1sumRepeated` | full | Example 5-1, date order a parameter. |
| 5.3 | `supportedby` | `AttrItem.supportedby`, `Descriptor.supportedby` | full | |
| 5.4-5.6 | Trusted sources, machine learning, summary | - | informative | Informal. |
| A.1 | XML elements (content models) | `Doc`, `docViolations` | simplified | |
| A.2 | RDF/OWL vocabulary of wdrs (21 terms) | `vocabularyA2`, `VocabTerm` | full | |
| B, C | Media type registrations | `mediaTypePowder`, `mediaTypePowderS` | full | |
| D | `describedby` relation registration | `describedbyNames` | full | |
| 6-8 | References, acknowledgements, change log | - | informative | References, acknowledgements and change log state no requirement. |

## Validation

- FORMAL (file `ExamplesFormal`, 36 theorems): 4.1 list and restriction; Example 4-1 exactly; Example 4-2 host exact and query expressions per the algorithm (and shown to mean the same as the printed `\&` version on a sample); Example 4-3 per the algorithm and its missing boundary; Example 4-4: POWDER-BASE exactly, POWDER-S equal to the printed one after two corrections (datatype IRI, `issued` value), and the entailment "`http://www.example.com/foo` is red" proved for every interpretation satisfying the semantic extension (lenient engine, unique name); under the strict engine the IRI-set class is empty (`example44_strict_empty`); Examples 3-2, 3-4, 3-6, 3-8/3-8b, 3-10, 3-11, 3-12, 4-5, 4-6 (aboutregex exact, POWDER-S up to `example\.net`), 2-1, 2-2; a concrete model showing exclusivity fails with two names.
- GROUP (file `ExamplesGrouping`, 35 theorems): Table 2; Tables 5 and 6 row by row (agreements and the listed disagreements); 2.1.2 query bullets operationally and through the templates; Examples 2-2, 2-5, 2-6/2-7, 2-8 to 2-10, 2-12/2-13, 3-4; four cases where the operational meaning and the templates disagree; conformance checks.
- DR (file `ExamplesDR`, 20 theorems): Examples 2-1 (conformance and `describe`, compared with Example 3-1), 3-2 (`notknownto`), the request IRIs of section 3, 2-2 (additive), 2-6 (first match, also after POWDER-BASE), 2-9 (direct description, abouthosts, error 101), 2-10 (external descriptor sets, error 101 and 100), 2-14 (`include`/`node`, tags), 5-1/5-2 (certificate, temporal validity); conformance violations; media types and error types.
- Expected values were transcribed from the documents (regular expressions extracted mechanically from the saved text). `#print axioms` (scratch file `tests/axioms.lean`) on the main theorems and a sample of example checks shows only `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

- FORMAL 1.2: POWDER-S processing gives results "indistinguishable" from a POWDER processor. Stated as `indistinguishable`; not proved, and false in the cases of Observations 1-4 and 7.
- GROUP 2.6: "POWDER allows the expression of any proposition" (via the DNF theorem). Not formalised; negation of complex constraints is excluded by the text itself.
- FORMAL 3.1 / Example 3-8: exclusivity of ordered-list classes. Proved only under unique names (`ol_exclusive`); refuted in general (`two_names_breaks_exclusivity`).
- That the hand-written `splitIri` and `matchIriPatternRe` compute exactly what the regular expressions of GROUP 2.1 and FORMAL 4.2.2 compute: checked on examples, not proved.
- That the reference regular-expression engine implements XQuery 7.6.1 on its fragment: checked on the documents' examples only.

## Observations

1. "The regular expression syntax used is defined by XML schema as modified by XQuery 1.0 and XPath 2.0 Functions and Operators" (FORMAL 1.1), with templates such as `\:\/\/(([^\/\?\#]*)\@)?...` (FORMAL 4.2, Table 3). `\:`, `\/`, `\#`, `\@` are not escapes of that syntax, so every template-based expression fails the condition "reg conforms with regular expression syntax" (4.3) and every IRI-set class built from a template is empty. Choice: strict and lenient engines both provided; checks use the lenient one; `example44_strict_empty` shows the strict reading. Rating: possible defect in normative text.
2. "there exist literal sss^^xsd:string and URI reference uuu such that ... sss matches the regular expression reg, AND I(uuu)=x" and the same with "does not match" (FORMAL 4.3). A resource with two names, one matching and one not, is in both a restriction and its complement, so `iriset_k` and `iriset_k_not` overlap and the ordered-list classes are not exclusive (FORMAL 3.1, Example 3-8). Choice: translated as written; `two_names_breaks_exclusivity` gives a model. Rating: possible defect in normative text.
3. Table 3 templates begin `\:\/\/` with no anchor (FORMAL 4.2), so the host template matches `://example.com/` inside a query string: `http://evil.example.net/?r=://example.com/` is in `includehosts example.com` via POWDER-BASE but not operationally (`disagree_unanchored`). Rating: possible defect in normative text.
4. "if the default port for the candidate resource's IRI is present in the list of supplied values, but the candidate resource's IRI does not specify the port, the candidate resource IS an element of the set" (GROUP 2.1.5) while "If the port is specified, but it is the default port for the scheme, it is removed" (2.1.4.2) and the ports template requires an explicit `\:(80|...)` (FORMAL Table 3). `http://www.example.com/` is in `includeports 80` operationally and not through the template (`disagree_default_port`), contrary to FORMAL 1.2. Rating: possible defect in normative text.
5. "endsWith, meaning that the IRI component ends with any of the strings listed" (GROUP 2.1, Table 3) for hosts, against DR 2.1 "a host having 'example.com' as its last two components". `badexample.com` ends with `example.com` (`disagree_host_suffix`). Choice: operational member follows Table 3; `hostEndsWithLabels` provided for the label reading. Rating: narrow (ambiguity).
6. GROUP 2.2 says `includehosts example.com` and `includeiripattern example.com` are equivalent; FORMAL 4.2.2's expression ends after host (and optional port) with no boundary, so `http://example.com.evil.net/` matches the pattern's regex (`hosts_vs_iripattern`). Rating: narrow (ambiguity).
7. "For each resulting sub string, q, create an includeregex or excluderegex as appropriate" (FORMAL 4.2.1) versus "Atomic negation is achieved by complementing each IRI constraint" (GROUP 2.6): for `excludequerycontains a=1&b=2` the transform excludes IRIs containing either pair, the complement excludes only those with both (`disagree_exclude_query`). Choice: operational = complement. Rating: possible defect in normative text.
8. "Replace each remaining space (U+0020) character with the vertical bar character | (U+0124)" (FORMAL 4.1): the vertical bar is U+007C. Choice: `|`. Rating: narrow (example).
9. Example 4-2 prints `([^\#]*\&)?id=123456(\&|$)` although the template inserts `d` unchanged ("([^\#]*d)?q(d|$)", FORMAL 4.2.1); Example 4-3 prints `example.org:8080` although the algorithm says "else let p be \:p"; GROUP Example 2-5 prints `)+example.org` for `http://example.org` where the algorithm gives `)*`; FORMAL 4.2 first example prints `(:([0-9]+))?` for Table 3's `(\:([0-9]+))?`. Choice: algorithm text. Rating: narrow (example).
10. Example 4-4 POWDER-S has `<wdrs:issued>2007-12-14</wdrs:issued>` for the input `2007-12-14T00:00:00` and the datatype `.../XMLSchema-datatypes#string`; FORMAL Example 2-2 output has issued `2008-12-23T00:00:00` for input `2007-12-23T00:00:00`; Example 2-1 gives `ex:property3` the value of `ex:property2`; Example 4-6 aboutset regex has `example\.net` for `example.com` (FORMAL 2.2, 4.5). Rating: narrow (example).
11. GROUP Table 5 gives `http://example.com/my%20doc.doc` the canonical form `http://www.example.com/my doc.doc`, contradicting "space characters (%20) ... must not be converted to literals" (2.1.4.1), and adds `www.` to two hosts; Table 6 maps `www.example.com` (no authority in RFC 3986) to `http://www.example.com/` and gives `http://xn--sigma-kde.example.org` without the appended `/`. Rating: narrow (example).
12. FORMAL 3.3 text uses `wdrs:tag` but Example 3-12 has `owl:onProperty rdf:resource="http://www.w3.org/2007/05/powder#tag"` (the `wdr` namespace). Rating: narrow (example).
13. FORMAL change log: "Added a short note providing the rational behind the MUST NOT in Section 3.2.1" but 3.2.1 contains no MUST NOT. Rating: none.
14. GROUP Appendix A content model of iriset omits some constraints, and Table 3's footnote allows repetition only for `includepathcontains` while the schema gives `excludepathcontains` "any number". Choice: Appendix A. Rating: narrow (schema).
15. DR Example 3-1's `describe` output lists colour, shape and `describedby` only, while FORMAL 5 returns the annotation properties of the descriptor set too (`wdrs:text`, `wdrs:logo`) (`example31_omits_annotations`). Rating: narrow (example).
16. GROUP 1.2 "if D_IS = ∅, then IS = ∅" while the POWDER-S intersection of no restrictions is `owl:Thing`. Such an iriset is invalid by the schema anyway. Rating: narrow (ambiguity).
17. FORMAL 4.6 (informative): user-defined datatypes on `xsd:anyURI` with patterns, whereas `xsd:pattern` is anchored and the POWDER expressions are unanchored searches, and `hasIRI` is functional so two names (`owl:sameAs`) make the ontology inconsistent (`se2_two_names`). Rating: narrow (informative section).
18. The `_not` class of an IRI set with an `excluderegex` is not specified (FORMAL 3.1 describes `notmatchesregex` for include restrictions). Choice: `matchesregex` for exclude. Rating: narrow (ambiguity).
19. FORMAL 4.5 intersects the aboutset into descriptor-set classes; tag sets are not mentioned. Choice: not applied to tag sets. Rating: narrow (ambiguity).
20. `supportedby` inside a descriptor set (DR 5.3) has no rendering in FORMAL 3.2. Choice: hasValue restriction. Rating: narrow (ambiguity).
21. "The issued, validfrom, and validuntil elements in POWDER documents MUST contain a value conformant with the XML dateTime datatype" (FORMAL 2.1) against "the dates and times given SHOULD be conformant with the XML dateTime datatype" (DR 2.1). Choice: conformance check reports a non-dateTime value (the stronger reading), with the datatype test a parameter. Rating: narrow (ambiguity).
22. DR Example 2-11 defines `rdf:ID="ks_1"` while Example 2-10 uses `#ks1`, and uses `rdfs:subClassOf` where the transform gives the class directly. Rating: narrow (example).
23. DR 2.3 abouthosts: "a host having ... included in the list" vs DR 3.2 "the same as or a subdomain of": both read as label-suffix match. Rating: narrow (ambiguity).
24. FORMAL 4.2.2's expression `(([^:/\?\.]+):)?(//)?([^:/\?#@]+)(:([0-9]+))?` reads `localhost:8080` as scheme `localhost`, host `8080` (`iripattern_localhost`). Rating: narrow (ambiguity).
25. GROUP Example 3-4 `^urn:isan:(1881-66C7-3420)|(1881-66C7-3421)`: alternation binds loosest, so the second root matches anywhere in any IRI (`isan_precedence`). Rating: narrow (example).
26. Errata page: range `wdrs:Document` of `describedby` removed (8 November 2010); the REC text still has it. Choice: erratum applied, original kept as `describedbyRangeOriginal`. Rating: none.
