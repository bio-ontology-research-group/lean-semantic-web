# RDF 1.1 Concepts and Abstract Syntax: Lean translation coverage

## Documents

- **RDF 1.1 Concepts and Abstract Syntax**, W3C Recommendation 25 February 2014,
  https://www.w3.org/TR/rdf11-concepts/ (saved: `$DATA/semweb-audit-scratch/full/rdf-concepts/src/concepts.html`,
  text version `concepts.txt`). All sections read: 1-8, Appendix A. Normative: sections 2, 3, 4, 4.1,
  5, 5.1, 5.4 (section 2: "Everything else in this specification is normative" apart from sections,
  notes, examples and diagrams marked non-normative). Sections 1, 4.2, 5.2, 5.3, 6, 7, 8 and
  Appendix A are marked non-normative; 1.7, 4.2, 5.2, 5.3, 6, 7 are translated anyway.
- **RDF 1.1 errata page** https://www.w3.org/2001/sw/wiki/RDF1.1_Errata (saved: `errata.html`, `errata.txt`).
  Entries touching Concepts: no. 27 "Error in the Dataset isomorphism definition" (technical, fixed in
  RDF 1.2; saved mail `err21.txt`), no. 29 "Terminology about IRIs" (editorial); the other entries concern other documents.
- Earlier fragment: `Owl2Verify/SemWeb/RdfModel.lean`, report `audit/semweb/rdf-model.md` (Part 0
  graph isomorphism, Part 1 language tags, finding RDFMODEL-5). Not edited, not imported.

- Delegated sources transcribed in the completion pass (saved under
  `$DATA/semweb-audit-scratch/full/rdf-concepts/complete/src/`): RFC 3987 (IRIs, January 2005,
  https://www.rfc-editor.org/rfc/rfc3987.txt, sections 2.2 and 3.1), RFC 3986 (URI generic syntax,
  https://www.rfc-editor.org/rfc/rfc3986.txt, Appendix B, sections 5.2-5.4), RFC 5646 (BCP 47,
  https://www.rfc-editor.org/rfc/rfc5646.txt, sections 2.1, 2.2.9, Appendix A), XML Schema 1.1 Part 2
  (https://www.w3.org/TR/xmlschema11-2/, sections 3.3.3, 3.3.16, 3.3.17, 3.4.3-3.4.7), XML 1.0 fifth
  edition (https://www.w3.org/TR/xml/, productions [4]-[7]).

Lean files (namespace `Owl2Verify.SemWeb.Full.RdfConcepts`): `Owl2Verify/SemWeb/Full/RdfConcepts.lean`
(imports and checks), `.../RdfConcepts/Syntax.lean`, `.../RdfConcepts/Datatypes.lean`,
`.../RdfConcepts/Comparison.lean`, and from the completion pass `.../RdfConcepts/Abnf.lean` (grammar
recogniser), `.../RdfConcepts/LangTag.lean` (BCP 47), `.../RdfConcepts/Iri.lean` (RFC 3987, RFC 3986,
IRI items of sections 1.4, 3.2, 3.5, 6).

## Summary

- Inventory: 64 items: full 47, simplified 0, parameter 7, omitted 0, informative 10 (counted from the table below).
- Lean: 3,254 lines in 7 files; about 300 definitions; all theorems proved, no
  `sorry`/`axiom`/`native_decide`; every theorem of the earlier development depends only on `propext`,
  `Classical.choice`, `Quot.sound` (checked with `#print axioms` on 39 headline theorems, December 2026).
- Limits, in plain words:
  1. Most of what the document borrows is now transcribed (IRI grammar, IRI-to-URI mapping, relative
     resolution, BCP 47 well-formedness, 25 of the 39 XSD types). Still parameters: Unicode NFC, the 14 XSD
     float/double and date/time/duration types, DOM4/HTML5/XML parsing for rdf:HTML and rdf:XMLLiteral,
     and the entailment relation of section 1.7.
  2. The statement that Skolemization "does not appreciably change the meaning" needs RDF Semantics and is
     not modelled (the row is informative); only the syntactic part (replace and map back) is proved.
     What an IRI denotes (section 1.3) and the ToASCII conversion of host names are parameters.
  3. Dataset isomorphism is transcribed with condition 6 read as the erratum proposes; I proved reflexivity
     and that it extends graph isomorphism, not symmetry or transitivity. Graphs are sets of any size
     (no finiteness), so examples use a list-based checker.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1-1.6, 1.8 | Informal introduction (resources, referents, change over time, RDF documents) | none | informative | non-normative prose, no formal content |
| 1.3 | Referent of an IRI, IRI collision | `Referents`, `Referents.fixed_referent`, `IriCollision`, `no_collision_of_referents` | parameter | what an IRI denotes is the parameter `Referents.referent` (the document leaves it to other specifications and to the IRI owner); the fixed referents are `fixed`, which `referent` respects; an IRI collision is two appearances of one IRI with different referents, which no `Referents` allows |
| 1.4 | Namespace IRIs rdf, rdfs, xsd | `rdfNs`, `rdfsNs`, `xsdNs` | full | |
| 1.4 | Abbreviation by namespace prefix (not valid IRIs) | `abbreviate`, `prefixTable`, `expandPName`, `abbreviateIri`, `xmlLiteral_abbreviation`, `abbreviations_match_IRI_grammar` | full | the document's example both ways; "must not be used in contexts where IRIs are expected" is advice; "not valid IRIs" is false against the RFC 3987 grammar (Observation 12) |
| 1.5 | "adding or removing triples from an RDF graph yields a different RDF graph" | `adding_triple_changes_graph` | full | non-normative |
| 1.7 | Entailment, equivalence, inconsistency | `Entailment`, `Entailment.Equivalent` | parameter | relation supplied by RDF Semantics; only "equivalent iff entails both ways" is defined |
| 2 | Conformance (implementations cannot conform directly; RFC 2119 keywords) | none | informative | no formal content |
| 3 | An RDF graph is a set of RDF triples | `Graph`, `Graph.Wf` | full | sets of any size; generalized and RDF graphs differ by `Graph.Wf` |
| 3.1 | Triple: subject IRI or blank node, predicate IRI, object IRI/literal/blank node | `Triple`, `Triple.Wf` | full | checks `literal_subject_not_wf`, `bnode_predicate_not_wf`, `object_any_term` |
| 3.1 | Set of nodes = subjects and objects | `Graph.nodes` | full | |
| 3.1 | Predicate IRI may also be a node | `predicate_may_be_node` | full | |
| 3.1 | RDF terms; IRIs, literals, blank nodes distinct; the `http://example.org/` example | `Term`, `term_distinct`, `section31_example` | full | |
| 3.2 | IRI = Unicode string conforming to RFC 3987, absolute, may have a fragment | `Rfc3987.*` (every production of RFC 3987 section 2.2), `isIri3987`, `isIriRef3987`, `Params.isIRI`, `Params.IriFaithful`, `iri_grammar_examples`, `iri_host_examples`, `iprivate_only_in_query` | full | the `IRI` production (absolute, optional fragment); `Params.isIRI` stays the interface, tied to the grammar by `Params.IriFaithful` |
| 3.2 | IRI equality = simple string comparison, no normalization | `IriEq`, `iriEq_no_normalisation` | full | |
| 3.2 | Note: URIs vs IRIs, IRI-to-URI mapping (UTF-8, Punycode) | `utf8Octets`, `pctOctet`, `mapChar`, `iriToUri`, `iriToUriWith`, `iriToUri_idempotent`, `iriToUri_ascii`, `iriToUri_examples`, `iriToUriWith_examples` | parameter | RFC 3987 section 3.1 steps 1-2 in full; the ToASCII/Punycode conversion of the `ireg-name` is the explicit argument `toAscii` of `iriToUriWith` (it needs the IDNA/Nameprep tables of RFC 3490/3491) |
| 3.2 | Relative IRIs resolved against a base IRI | `Rfc3986.parse`, `recompose`, `merge`, `removeDotSegments`, `resolve`, `resolveStr`, `Params.resolve`, `Params.IriFaithful`, `normalExamples_ok_1`..`_4`, `abnormalExamples_ok_1`..`_4`, `removeDotSegments_examples`, `resolve_results_are_iris` | full | RFC 3986 Appendix B, 5.2.1-5.2.4, 5.3 (strict parser); all 42 examples of 5.4; that results are IRIs (`Params.resolve_isIRI`) is checked on six examples, not proved |
| 3.2 | IRI normalization advice (list of forms to avoid) | `NormIssue`, `normIssues`, `pctRuns`, `decodeUtf8`, `needlessCp`, `MintingAdvice`, `normalization_examples` | full | all eight bullets; NFC through `Params.isNFC`; "/./" and "/../" read literally as substrings of the path; Punycode = a host label with the ACE prefix `xn--` |
| 3.2 | Fragment identifier part of an IRI | `splitFragment` | full | |
| 3.3 | Literal = lexical form, datatype IRI, language tag iff rdf:langString | `Literal`, `Literal.Wf` | full | |
| 3.3 | Lexical form SHOULD be NFC | `Params.isNFC`, `Literal.LexNFC` | parameter | Unicode normalization tables |
| 3.3 | Language tag non-empty and well-formed per BCP 47 section 2.2.9 | `LangTag.*` (every production of RFC 5646 Figure 1), `LangTag.wellFormed`, `Params.isLangTag`, `Params.LangFaithful`, `Literal.Wf`, `appendixA_wellFormed_1`..`_9`, `appendixA_invalid`, `langTag_misc`, `lang_wf_faithful` | full | well-formed = matches the ABNF (2.2.9); validity (registry) not required by RDF |
| 3.3 | Language-tagged string; tags MAY be lower-cased; value-space tags lower case | `Literal.isLangTagged`, `Literal.lowerLang`, `lowerAscii` | full | ASCII lower-casing (BCP 47 tags are ASCII) |
| 3.3 | Simple literals are sugar for xsd:string; language-tagged strings have rdf:langString | `Literal.simple`, `Literal.langString` | full | |
| 3.3 | Literal value: language pair; datatype case; ill-typed; unrecognized | `LiteralValue`, `IllTyped`, `ValueUndefined`, `literalValue_unique`, `literal_cases_exclusive`, `literal_cases_exhaustive` | full | tag lower-cased in the value (Observation 2) |
| 3.3 | Ill-typed literals: "not syntactically ill-formed"; implementations MUST accept them; MAY warn | `illTyped_triple_wf`, `AcceptsIllTyped`, `AcceptsGraphsSuchThat`, `HasIllTypedLiteral`, `acceptsIllTyped_identity`, `rejecting_processor_not_acceptsIllTyped` | full | the abstract-syntax half (an ill-typed literal in an RDF triple) and the MUST accept: a processor (input reading and produced graph are parameters) produces the graph of every input that encodes a well-formed graph with an ill-typed literal; warnings (MAY) place no obligation |
| 3.3 | Literal term equality, "1" vs "01" example | `Literal.TermEq`, `termEq_iff`, `section33_example` | full | |
| 3.4 | Blank nodes disjoint from IRIs and literals, otherwise arbitrary | type parameter `B`, `blank_disjoint` | full | |
| 3.4 | Note: blank node identifiers are not abstract syntax | none | informative | a note: concrete syntax only, states no requirement |
| 3.5 | Replacing blank nodes by Skolem IRIs, fresh and unique, map back | `skolemTerm`, `skolemTermSome`, `skolemize`, `SkolemInjective`, `SkolemFresh`, `deskolemize`, `IsInverse`, `skolemize_no_blank`, `deskolemize_skolemize` | full | the syntactic content; global uniqueness approximated by freshness in the graph |
| 3.5 | "does not appreciably change the meaning of an RDF graph" | none | informative | a remark about meaning (RDF Semantics); states no requirement |
| 3.5 | Well-known IRI `/.well-known/genid/` for HTTP, HTTPS or other schemes, judged after IRI-to-URI mapping (Note) | `isWellKnownGenid`, `isWellKnownGenidIri`, `SkolemWellKnown`, `genid_example`, `genid_iri_examples` | full | HTTP and HTTPS fixed; "another scheme that has been specified to use well-known IRIs" is the argument `others` (an open registry by the text's own wording) |
| 3.6 | Graph isomorphism (bijection M on nodes, blank to blank, identity on IRIs and literals, triple condition) | `Graph.Iso` | full | |
| 3.6 | (not stated) isomorphism is an equivalence | `Graph.iso_refl`, `iso_symm`, `iso_trans`, `iso_equivalence` | full | proved, used by the earlier audit only for refl and trans |
| 3.6 | "See also: IRI equality, literal term equality" (node identity) | `term_identity` | full | |
| 3.6 | M "shows how each blank node can be replaced" | `iso_rename_blank`, `not_iso_merge_blanks`, `isoCheck`, `iso_of_check` | full | executable checker for finite graphs, soundness proved |
| 4 | Dataset: one default graph (may be empty) and named graphs (IRI or blank node name, graph) | `Dataset`, `Dataset.Wf` | full | |
| 4 | Graph names unique | `Dataset.NamesUnique` | full | |
| 4 | Blank nodes can be shared between graphs | `Dataset.sharesBlank`, `dataset_not_iso_shared_blank` | full | |
| 4 | Notes: name need not denote the graph; empty named graphs; SPARQL difference; Skolemizing names | none | informative | non-normative notes |
| 4.1 | Dataset isomorphism, conditions 1-6 | `Dataset.Iso`, `mapTriple`, `mapGraph` | full | condition 6 read as pair-set (Observation 4); nodes include graph names (Observation 5) |
| 4.1 | (not stated) isomorphism of datasets | `Dataset.iso_refl`, `Dataset.iso_of_graph_iso`, `dataset_iso_renamed` | full | symmetry and transitivity not proved |
| 4.2 | Consumer expecting a graph uses the default graph | `Dataset.asGraph`, `asGraph_ofGraph` | full | non-normative |
| 5 | Datatype = lexical space, value space, lexical-to-value mapping (each lexical form exactly one value) | `Datatype`, `Datatype.value`, `value_spec`, `value_eq` | full | value equality `veq` added (Observation 9) |
| 5 | "Any datatype definition that conforms to this abstraction MAY be used"; a datatype "is denoted by one or more IRIs" | `Datatype`, `RecognizedMap` | full | any `Datatype` value may be a referent; several IRIs may map to one datatype |
| 5 | rdf:langString value space = pairs of strings and language tags; no datatype formally defined | `LitVal.langPair`, `langStringValueSpace`, `langValue_in_space` | full | no `Datatype` object, as in the text (Observation 7) |
| 5 | xsd:boolean example (lexical space, value space, mapping, literal table) | `dtBoolean`, `boolean_lexical_space`, `boolean_l2v`, `boolean_literal_table` | full | |
| 5.1 | Table of 39 RDF-compatible XSD types (name, IRI, group, value space) | `XsdType`, `XsdType.name`, `XsdType.iri`, `xsdTable`, `xsdTable_rows`, `XsdType.all_length` | full | informative value-space column kept as text |
| 5.1 | xsd:string, normalizedString, token, boolean | `dtString`, `dtNormalizedString`, `dtToken`, `dtBoolean` | full | my reading of XSD 1.1 (lexical space over XML Char); string excludes e.g. U+0000, `string_not_all_unicode` |
| 5.1 | integer and 12 limited-range integer types with the listed bounds | `intDatatype`, `dtInteger`, `dtByte`, ... `dtUnsignedLong`, `integer_ranges` | full | |
| 5.1 | xsd:hexBinary | `dtHexBinary`, `hexBinary_example` | full | |
| 5.1 | decimal, base64Binary, anyURI, language, NMTOKEN, Name, NCName | `dtDecimal`, `parseDecimal`, `normDec`, `dtBase64Binary`, `base64Grammar`, `b64Decode`, `dtAnyURI`, `dtLanguage`, `languagePattern`, `dtNMTOKEN`, `dtName`, `dtNCName`, `xmlName`, `xmlNmtoken`, `decimal_examples`, `base64_examples`, `name_examples`, `ncname_example`, `decimal_literals` | full | transcribed from XSD 1.1 Part 2 (3.3.3, 3.3.16, 3.3.17, 3.4.3-3.4.7), XML 1.0 fifth edition [4]-[7] and Namespaces in XML [4]; Name/NCName/NMTOKEN use the XML 1.0 fifth-edition productions (XSD leaves the XML version implementation-defined) |
| 5.1 | float, double, date, time, dateTime, dateTimeStamp, gYear, gMonth, gDay, gYearMonth, gMonthDay, duration, yearMonthDuration, dayTimeDuration | `XsdParams.dt`, `XsdParams.agrees` | parameter | 14 types; float/double need IEEE 754 rounding of decimal numerals, the other twelve the seven-property date/time value model with time-zone normalisation and partial orders of XSD 1.1 Part 2 appendix D; too large to transcribe here |
| 5.1 | Discouraged XSD types (QName, ENTITY, ID, IDREF, NOTATION, IDREFS, ENTITIES, NMTOKENS) | `xsdDiscouraged`, `discouraged_disjoint` | full | "SHOULD NOT": data only |
| 5.1 | "Their use is RECOMMENDED" | `IsRecommendedDatatype`, `recommended_datatypes` | full | a datatype IRI is recommended iff it is a row of the 39-row table |
| 5.2 | rdf:HTML: IRI, lexical space, value space (DocumentFragment, isEqualNode), mapping | `htmlDatatype`, `DomParams.htmlFragment`, `DomParams.normalize`, `DomParams.isEqualNode` | parameter | non-normative; DOM4 and HTML5 parsing are parameters |
| 5.2 | Note: additional equivalence relations (xsd:string vs single-text-node rdf:HTML) | none | informative | a note about what applications "may use"; states no requirement |
| 5.3 | rdf:XMLLiteral: lexical space, value space, mapping, canonical mapping | `xmlLiteralDatatype`, `DomParams.xmlWellFormed`, `xmlFragment`, `canonical`, `xmlLiteral_canonical` | parameter | non-normative; XML well-formedness and exclusive C14N are parameters, canonical-mapping laws assumed as fields |
| 5.4 | Recognized datatype IRIs; fixed referents; xsd IRIs MUST refer to the XSD type; rdf:XMLLiteral, rdf:HTML IRIs | `RecognizedMap`, `Recognition`, `Recognition.empty`, `concreteMap`, `concreteMap_fixed` | full | |
| 5.4 | Unrecognized IRI treated as unknown; SHOULD NOT reject | `ValueUndefined`, `unrecognized_example`, `DoesNotRejectUnrecognized`, `doesNotReject_identity` | full | the value is undefined (treated as an unknown thing); the SHOULD NOT reject is a property of a processor (input reading and produced graph are parameters): it produces the graph of every well-formed graph with a literal typed with an unrecognized IRI |
| 5.4 | Other specifications may add constraints; OWL custom datatypes | none | informative | notes about other specifications |
| 6 | Fragment identifiers: `<foo#bar>` denotes the secondary resource; `<#chapter1>` | `secondaryResourceIri`, `secondary_fragment_roundtrip`, `fragment_examples` | informative | the section states that it is non-normative; the IRI construction and the resolution of `<#chapter1>` are translated and checked anyway |
| 7 | Generalized RDF triples, graphs, datasets | `Triple`, `Graph`, `Dataset` (unrestricted), `GeneralizedTriple`, `GeneralizedGraph`, `GeneralizedDataset` | full | non-normative |
| 7 | Note: no tool is required to accept generalized RDF | none | informative | a note about tools; states no requirement |
| 8, A, B | Acknowledgments, changes from RDF 1.0, references | none | informative | non-normative, no formal content |

## Validation

No official test suite exists for Concepts itself (the RDF 1.1 test cases exercise syntaxes and use
graph isomorphism to compare results; none were sampled). Checked instead:

| Spec example or definition | Theorem |
|---|---|
| 3.1 `http://example.org/` as literal, IRI, blank node are three different terms | `section31_example` |
| 3.1 literal subject / blank predicate are not RDF triples | `literal_subject_not_wf`, `bnode_predicate_not_wf` |
| 3.2 IRIs compared by string only | `iriEq_no_normalisation` |
| 3.3 `"1"^^xsd:integer` and `"01"^^xsd:integer` same value, not term-equal | `section33_example` |
| 3.3 ill-typed (`"abc"^^xsd:integer`, `"128"^^xsd:byte`), undefined (`xsd:date`, not recognized) | `illTyped_examples`, `unrecognized_example` |
| 3.3 value of `"chat"@FR` is ("chat", "fr") | `lang_value_example` |
| 3.5 example IRI `http://example.com/.well-known/genid/d26a...` | `genid_example` |
| 3.5 Skolemize then map back, concrete Bool instance with well-known IRIs | `skolem_roundtrip_example`, `skT_wellKnown`, `skT_injective` |
| 3.6 blank node renaming is an isomorphism; merging two blank nodes is not | `iso_rename_blank`, `not_iso_merge_blanks` |
| 4 same name, different graphs violates name uniqueness | `dataset_names_unique_example` |
| 4.1 consistent renaming is an isomorphism; shared blank node vs split blank nodes is not | `dataset_iso_renamed`, `dataset_not_iso_shared_blank` |
| 5 xsd:boolean lexical space, mapping and literal table, exactly as printed | `boolean_lexical_space`, `boolean_l2v`, `boolean_literal_table` |
| 5.1 integer bounds (byte, unsignedByte, positive/negative/nonNegative/nonPositive, unsignedLong), hexBinary, string vs NUL | `integer_ranges`, `hexBinary_example`, `string_not_all_unicode` |
| 5.1 table has 39 rows in order; names and IRIs distinct | `xsdTable_rows`, `XsdType.all_length`, `XsdType.iri_injective` |
| 5.3 canonical mapping law | `xmlLiteral_canonical` (from the assumed fields) |
| 6 `<foo>` + `bar` gives `<foo#bar>` and splits back | `secondary_fragment_roundtrip` |
| Structural: literal value is unique; three cases exhaustive and exclusive | `literalValue_unique`, `literal_cases_exhaustive`, `literal_cases_exclusive` |
| Structural: graph isomorphism is an equivalence; dataset isomorphism reflexive; graph iso gives dataset iso | `Graph.iso_equivalence`, `Dataset.iso_refl`, `Dataset.iso_of_graph_iso` |
| Earlier audit (RDFMODEL-5) reproduced in the full model: `"chat"@fr` and `"chat"@FR` are different terms with the same value, and the graph with both triples is not isomorphic to its lower-cased version | `lang_terms_differ_values_equal`, `lang_lowercasing_not_iso` |
| `Params` is inhabited (the hypotheses are consistent) | `toyParams`, `wf_examples` (a toy instance, not a model of RFC 3987) |
| RFC 5646 Appendix A: all 33 example tags well-formed; `de-419-DE`, `a-DE` not; `ar-a-aaa-b-bbb-a-ccc` well-formed (only invalid) | `appendixA_wellFormed_1`..`_9`, `appendixA_invalid`, `langTag_misc` |
| 3.3 with faithful parameters: `"chat"@fr` well-formed, a tag with a space not | `lang_wf_faithful` |
| RFC 3987 grammar: absolute/relative, fragment, non-ASCII, IPv4/IPv6/port/userinfo, iprivate only in the query | `iri_grammar_examples`, `iri_host_examples`, `iprivate_only_in_query` |
| RFC 3986: Appendix B parsing example; both remove_dot_segments traces of 5.2.4; all 23 normal and 19 abnormal examples of 5.4 (strict) | `parse_example`, `removeDotSegments_examples`, `normalExamples_ok_1`..`_4`, `abnormalExamples_ok_1`..`_4` |
| RFC 3987 3.1: UTF-8 percent-encoding examples; idempotence and identity on ASCII (stated by the RFC), proved | `iriToUri_examples`, `iriToUri_idempotent`, `iriToUri_ascii` |
| 3.2 normalization advice: each example of the list is flagged, its "preferable" form is not | `normalization_examples` |
| 1.4 `rdf:XMLLiteral` abbreviation both ways; abbreviations match the IRI grammar | `xmlLiteral_abbreviation`, `abbreviations_match_IRI_grammar` |
| 3.5 example genid IRI after IRI-to-URI mapping, a non-ASCII host, two non-examples | `genid_iri_examples` |
| 6 `<foo#bar>`, `<#chapter1>` resolved against the document IRI | `fragment_examples` |
| XSD 1.1 3.3.3.1 decimal examples ('-1.23', '12678967.543233', '+100000.00', '210'); base64Binary grammar and decoding; Name/NCName/NMTOKEN/language; decimal literal values | `decimal_examples`, `base64_examples`, `name_examples`, `ncname_example`, `decimal_literals` |
| 3.3 an ill-typed literal sits in an RDF triple | `illTyped_triple_wf` |
| 1.5 adding a triple changes the graph; 3.6 node identity = IRI equality and literal term equality | `adding_triple_changes_graph`, `term_identity` |

## Stated claims not proved

- 3.5: Skolemization "does not appreciably change the meaning of an RDF graph" (needs RDF Semantics).
- 3.5: Skolem IRIs are "globally unique": only freshness within the graph is modelled.
- 4.1: dataset isomorphism symmetric and transitive: not stated by the document, not proved (only reflexivity
  and that graph isomorphism induces it). The text's "bijection between ... triples and graphs" is stated as
  surjectivity plus injectivity on graphs; injectivity of `mapTriple M` is a consequence for triples
  of the dataset (`M` injective on nodes, predicates kept), not proved separately.
- 5: for the 14 parameterised XSD types, that XSD 1.1 Part 2 gives a `Datatype` (it is the content of the field
  `XsdParams.dt`, assumed).
- 3.2 / RFC 3986 section 5: resolving a valid IRI reference against a valid base IRI gives an IRI (assumed as the
  field `Params.resolve_isIRI`; checked for six of the RFC 3986 examples by `resolve_results_are_iris`, not
  proved in general). Hence no `Params` record is exhibited that satisfies `Params.Faithful`; the toy
  instance `toyParams` is not faithful.
- 3.3/5.3: canonical-mapping laws of rdf:XMLLiteral are fields of `DomParams`, assumed.

## Observations

1. **Language tag case** (3.3). Quote: "Lexical representations of language tags MAY be converted to lower
   case." and "Two literals are term-equal ... if and only if the two lexical forms, the two datatype IRIs,
   and the two language tags (if any) compare equal, character by character." Choice: terms compare
   character by character (`Literal.TermEq`), `Literal.lowerLang` is the permitted conversion; `"chat"@fr`
   and `"chat"@FR` are different terms (`lang_terms_differ_values_equal`) and the two processings are not
   isomorphic (`lang_lowercasing_not_iso`). Already in the earlier audit (RDFMODEL-5, known, fixed in RDF 1.2).
2. **Value of a language-tagged literal** (3.3). Quote: "the literal value is a pair consisting of its
   lexical form and its language tag, in that order" against "The value space of language tags is always in
   lower case." Choice: the value pair carries the lower-cased tag (`LiteralValue.lang`), so `@fr` and `@FR`
   have equal values. The text does not say whether the pair holds the tag as written. New (closely related to 1).
   Review: refuted (NRDF-33), "The value space of language tags is always in lower case" settles it; the
   model's choice is that reading.
3. **M applied to predicates** (4.1). Quote: "For every triple <s p o>, M(<s, p, o>)= <M(s), M(p), M(o)>;" with
   "a bijection M between the nodes, triples and graphs". A predicate need not be a node, so `M(p)` is not
   defined by the bijection on nodes. Choice: `M(p) = p`, justified by "M is the identity map on literals and
   URIs" (`mapTriple`). Also "URIs" should be IRIs (RDF 1.1 errata no. 29, terminology). New to the audit.
4. **Condition 6 of dataset isomorphism** (4.1). Quote: "<n, G> is in NG1 if and only if <M(n), M(G)> is in NG2"
   where the lead-in introduces "any named graph NG1", a single graph. Choice: NG1, NG2 are the sets of
   named-graph pairs, the reading proposed in RDF 1.1 errata no. 27 (technical, fixed in RDF 1.2, mail of
   29 August 2019); `Dataset.Iso` states it as two implications because `M` is only defined on the nodes of D1.
   New to the audit; the erratum is known to W3C.
5. **Nodes of a dataset** (4.1). The text speaks of "the nodes" of a dataset but defines nodes only for graphs
   (3.1). Choice: nodes of the default graph, of the named graphs and the graph names (`Dataset.nodes`);
   without the names a graph name occurring in no triple would be unconstrained by the bijection. New.
6. **Normative text about non-normative datatypes** (5, 5.4). Quote: "defines two additional non-normative
   datatypes, rdf:HTML and rdf:XMLLiteral" and (5.4, a normative section) "the following IRIs are allocated for
   non-normative datatypes". Choice: `Recognition.html_fixed`/`xml_fixed` state the allocation as a condition
   that applies only when the IRI is recognized. Editorial; new. Review: refuted (NRDF-35), allocating an IRI
   for a non-normative datatype in a normative section is coherent.
7. **rdf:langString has no datatype** (5, 5.4, 3.3). Quote: "No datatype is formally defined for this IRI
   because the definition of datatypes does not accommodate language tags in the lexical space." Yet 3.3 requires
   this IRI as the datatype IRI of language-tagged literals and 5.4 says recognized IRIs have fixed referents.
   Choice: the literal value of a language-tagged literal is given by its own clause and `rdf:langString` is
   never looked up in `RecognizedMap`. New.
8. **Ill-typed vs unrecognized for language-tagged literals** (3.3). The value clauses are phrased by
   cases on "language-tagged string" first; a literal with a language tag but datatype other than
   rdf:langString is excluded only by the well-formedness clause ("if and only if"). Choice: `LiteralValue.lang`
   does not require the datatype IRI to be rdf:langString; `Literal.Wf` does. New, editorial. Review: refuted
   (NRDF-36), the "if and only if" well-formedness clause excludes the case.
9. **Exactly one value for DOM-valued datatypes** (5, 5.2, 5.3). Quote: "Each member of the lexical space is paired
   with exactly one value" against "Two DocumentFragment nodes A and B are considered equal if and only if ...
   A.isEqualNode(B) returns true." Parsing the same string twice gives distinct DOM node objects that are only
   equal under `isEqualNode`. Choice: `Datatype` has a value-equality `veq` (`isEqualNode` for the two DOM
   datatypes, `=` for all others) and, for the two DOM datatypes, the parameter functions are functions, so the
   mapping is unique up to `=` in the model. New (informal point, both datatypes are non-normative). Review:
   refuted (NRDF-37), the document defines value equality by isEqualNode, so "exactly one value" holds up to it.
10. **"Do not occur anywhere else"** (3.5). Quote: "provided that the Skolem IRIs do not occur anywhere else".
    The condition is global; the model checks it against the graph at hand only (`SkolemFresh`). New, minor.
    Review: refuted (NRDF-38), a global freshness condition is intended and cannot be checked locally.
11. **xsd:string value space** (5.1). Quote: "Character strings (but not all Unicode character strings)". The
    exclusion is not specified in Concepts; Choice: lexical space is the XML 1.0 `Char` production
    (`isXmlChar`), taken from XSD. New, minor. Review: refuted (NRDF-39), the informative column points to XSD,
    which defines the exclusion.

12. **"These abbreviations are not valid IRIs"** (1.4, non-normative). Quote: "the IRI
    http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral would be abbreviated as rdf:XMLLiteral. Note however
    that these abbreviations are not valid IRIs, and must not be used in contexts where IRIs are expected."
    Against the RFC 3987 grammar that section 3.2 adopts, `rdf:XMLLiteral` and `xsd:string` are syntactically
    valid absolute IRIs (scheme `rdf`/`xsd`, rootless path) (`abbreviations_match_IRI_grammar`). The sentence is
    right in intent (the string is a different IRI, not the namespace one) but wrong as stated; the danger is
    precisely that a parser cannot reject it. Choice: transcribed the abbreviation as string rewriting and kept
    the advice as text. New; minor and editorial (section 1 is non-normative). Review (2nd round): KNOWN,
    XRDF-1 (raised in the review of w3c/rdf-concepts PR 194, 2025; RDF 1.2 Concepts rewords the sentence).
    `abbreviations_match_IRI_grammar` was judged faithful.

No observation is rated a new specification defect; 3 and 4 are editorial gaps in the dataset-isomorphism
definition (4 is already an acknowledged erratum). Review (rdf-core, 10 December 2026): 1, 4, 5 already audited
(NRDF-34, 29, 30); 3 and 7 confirmed narrow (NRDF-31, 32); 2, 6, 8, 9, 10, 11 refuted (marked above). Observation
12 is new from the completion pass and is at most editorial.

## Completion pass (December 2026)

Corrections from the review report `audit/semweb/newdefects/rdf-core.md`:
- Observations 2, 6, 8, 9, 10, 11 were refuted (NRDF-33, 35, 36, 37, 38, 39); each now ends with "Review:
  refuted" and the reason. No Lean theorem claimed any of them as a defect: the doc comment of `LiteralValue`
  calls the lower-cased tag a modelling choice and the review confirms it is the text's reading;
  `SkolemFresh` and `dtString` describe modelling choices only. Nothing was renamed or removed.
- The review found no mis-transcription in this module; observations 3 and 7 were confirmed narrow, 1, 4, 5
  already audited.

Rows moved to full:
- 1.4 namespace prefixes (was simplified): prefix table, expansion and abbreviation, with the document's
  example.
- 3.2 IRI syntax (was parameter): every production of RFC 3987 section 2.2 transcribed as grammar data over a
  total backtracking recogniser (`Abnf.lean`).
- 3.2 relative IRIs (was parameter): RFC 3986 Appendix B parsing, 5.2.2 transform, 5.2.3 merge, 5.2.4
  remove_dot_segments, 5.3 recomposition; all 42 RFC examples checked.
- 3.2 normalization advice (was omitted): all eight bullet points as decidable checks (percent-encoded runs are
  UTF-8 decoded), NFC via the parameter.
- 3.3 BCP 47 well-formedness (was parameter): every production of RFC 5646 Figure 1; Appendix A checked.
- 3.5 well-known IRIs (was simplified): judged after IRI-to-URI mapping and RFC 3986 parsing, as the Note says.
- 5.1: decimal, base64Binary, anyURI, language, NMTOKEN, Name, NCName (were parameter) defined from XSD 1.1
  Part 2 and XML 1.0, and added to `xsdConcrete`, so `concreteMap` now recognizes 25 XSD IRIs.

Rows moved from omitted to simplified: 3.2 IRI-to-URI note (RFC 3987 3.1 in full except the optional Punycode
step); 3.3 "MUST accept ill-typed literals" (the abstract-syntax half, `illTyped_triple_wf`).

Rows added (re-inventory): 1.5 adding/removing triples gives a different graph (full); 3.6 "See also: IRI
equality, literal term equality" (full); 5 "Any datatype definition that conforms to this abstraction MAY be
used", datatypes "denoted by one or more IRIs" (full); 5.1 split into the 7 new concrete types (full) and the 14
remaining parameter types; 5.2 Note on additional equivalence relations (omitted); 7 Note on tools (omitted).

New interface predicates: `Params.IriFaithful`, `Params.LangFaithful`, `Params.Faithful` tie the existing
parameter record to the transcriptions; the record itself and all existing declaration names are unchanged
(new names only; the grammar recognisers are `isIri3987`/`isIriRef3987` so as not to clash with the fields
`Params.isIRI`/`Params.isIRIRef`).

New observation: 12 (section 1.4 says prefix abbreviations "are not valid IRIs"; they match the RFC 3987
grammar).

What remains simplified or omitted, and why:
- simplified, 3.2 IRI-to-URI note: the optional ToASCII/Punycode conversion needs the IDNA and Nameprep tables
  (RFC 3490/3491), i.e. Unicode data.
- simplified, 3.3 accepting ill-typed literals, and 5.4 "SHOULD NOT reject" unrecognized datatype IRIs: these
  are requirements on implementations; the document has no processor model to state them against.
- simplified, 6 fragment identifiers: the "consistent with" requirements refer to the fragment semantics of
  HTML, RDFa and content negotiation.
- parameter: NFC (Unicode normalization tables); 14 XSD types (IEEE 754 rounding; the XSD date/time value
  model); rdf:HTML and rdf:XMLLiteral (DOM4, HTML5 parsing, XML well-formedness, exclusive canonicalization);
  1.7 entailment (RDF Semantics, which this module may not import).
- omitted: introductory prose (1.1-1.6, 1.8), referents (1.3, needs semantics), conformance (2), the blank-node
  identifier note (3.4), the "meaning" claim of Skolemization (3.5, needs RDF Semantics), dataset notes (4),
  "Their use is RECOMMENDED" (5.1), notes on other specifications (5.2, 5.4, 7), acknowledgments and
  appendices: no formal content or another specification.

Compile notes: the new decision checks are run with `decide +kernel` in small groups; checking many strings
in one declaration exhausted the machine's memory.

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-rdf.md` (XRDF-n). Only XRDF-1 concerns this module.

- Corrections: none needed. XRDF-1 (Observation 12) is KNOWN; the review judged
  `abbreviations_match_IRI_grammar` faithful. "Review (2nd round): KNOWN, XRDF-1" added to Observation 12.
- Reviewer claims not followed: none.
- Rows moved to full: none. The remaining simplified, parameter and omitted rows were re-checked against the
  reasons listed in the completion pass above; each still needs another specification (IDNA/Nameprep tables,
  NFC, XSD float/date-time value models, DOM4/HTML5/XML parsing, RDF Semantics) or is a requirement on
  implementations without a processor model, so none was moved.
- Counts unchanged: 64 items, full 44, simplified 4, parameter 5, omitted 11 (recounted from the table). No Lean file of this module was
  changed in this pass, so none was recompiled.
