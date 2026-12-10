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

Lean files (namespace `Owl2Verify.SemWeb.Full.RdfConcepts`): `Owl2Verify/SemWeb/Full/RdfConcepts.lean`
(imports and checks), `.../RdfConcepts/Syntax.lean`, `.../RdfConcepts/Datatypes.lean`,
`.../RdfConcepts/Comparison.lean`.

## Summary

- Inventory: 58 items. full 34, simplified 4, parameter 8, omitted 12 (counted from the table below).
- Lean: 1,793 lines in 4 files; 73 theorems/examples (all proved, no `sorry`/`axiom`/`native_decide`),
  about 133 definitions; every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`
  (checked with `#print axioms` on 26 headline theorems).
- Limits, in plain words:
  1. Everything the document borrows is a parameter, not a model: IRI syntax (RFC 3987), BCP 47 tags,
     NFC, and 21 of the 39 XSD datatypes (decimal, float, double, all date/time and duration types,
     base64Binary, anyURI, language, NMTOKEN, Name, NCName), plus DOM4/HTML5/XML parsing for
     rdf:HTML and rdf:XMLLiteral. The 18 XSD types defined concretely (string, normalizedString, token,
     boolean, 13 integer types, hexBinary) follow my reading of XSD 1.1.
  2. The statement that Skolemization "does not appreciably change the meaning" needs RDF Semantics and is
     not modelled; only the syntactic part (replace and map back) is proved.
  3. Dataset isomorphism is transcribed with condition 6 read as the erratum proposes; I proved reflexivity
     and that it extends graph isomorphism, not symmetry or transitivity. Graphs are sets of any size
     (no finiteness), so examples use a list-based checker.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1-1.6, 1.8 | Informal introduction (resources, referents, change over time, RDF documents) | none | omitted | non-normative prose, no formal content |
| 1.3 | Referent of an IRI, IRI collision | none | omitted | needs a notion of interpretation; RDF Semantics |
| 1.4 | Namespace IRIs rdf, rdfs, xsd | `rdfNs`, `rdfsNs`, `xsdNs` | full | |
| 1.4 | Abbreviation by namespace prefix (not valid IRIs) | `abbreviate` | simplified | string concatenation only; the "must not be used where IRIs are expected" part is not formal |
| 1.7 | Entailment, equivalence, inconsistency | `Entailment`, `Entailment.Equivalent` | parameter | relation supplied by RDF Semantics; only "equivalent iff entails both ways" is defined |
| 2 | Conformance (implementations cannot conform directly; RFC 2119 keywords) | none | omitted | no formal content |
| 3 | An RDF graph is a set of RDF triples | `Graph`, `Graph.Wf` | full | sets of any size; generalized and RDF graphs differ by `Graph.Wf` |
| 3.1 | Triple: subject IRI or blank node, predicate IRI, object IRI/literal/blank node | `Triple`, `Triple.Wf` | full | checks `literal_subject_not_wf`, `bnode_predicate_not_wf`, `object_any_term` |
| 3.1 | Set of nodes = subjects and objects | `Graph.nodes` | full | |
| 3.1 | Predicate IRI may also be a node | `predicate_may_be_node` | full | |
| 3.1 | RDF terms; IRIs, literals, blank nodes distinct; the `http://example.org/` example | `Term`, `term_distinct`, `section31_example` | full | |
| 3.2 | IRI = Unicode string conforming to RFC 3987, absolute, may have a fragment | `Params.isIRI` | parameter | RFC 3987 grammar is not transcribed |
| 3.2 | IRI equality = simple string comparison, no normalization | `IriEq`, `iriEq_no_normalisation` | full | |
| 3.2 | Note: URIs vs IRIs, IRI-to-URI mapping (UTF-8, Punycode) | none | omitted | informative note; mapping is another specification |
| 3.2 | Relative IRIs resolved against a base IRI | `Params.resolve`, `Params.isIRIRef`, `resolve_isIRI` | parameter | RFC 3986 section 5 |
| 3.2 | IRI normalization advice (list of forms to avoid) | none | omitted | guidance ("best avoided"), no condition |
| 3.2 | Fragment identifier part of an IRI | `splitFragment` | full | |
| 3.3 | Literal = lexical form, datatype IRI, language tag iff rdf:langString | `Literal`, `Literal.Wf` | full | |
| 3.3 | Lexical form SHOULD be NFC | `Params.isNFC`, `Literal.LexNFC` | parameter | Unicode normalization tables |
| 3.3 | Language tag non-empty and well-formed per BCP 47 section 2.2.9 | `Params.isLangTag`, `Literal.Wf` | parameter | |
| 3.3 | Language-tagged string; tags MAY be lower-cased; value-space tags lower case | `Literal.isLangTagged`, `Literal.lowerLang`, `lowerAscii` | full | ASCII lower-casing (BCP 47 tags are ASCII) |
| 3.3 | Simple literals are sugar for xsd:string; language-tagged strings have rdf:langString | `Literal.simple`, `Literal.langString` | full | |
| 3.3 | Literal value: language pair; datatype case; ill-typed; unrecognized | `LiteralValue`, `IllTyped`, `ValueUndefined`, `literalValue_unique`, `literal_cases_exclusive`, `literal_cases_exhaustive` | full | tag lower-cased in the value (Observation 2) |
| 3.3 | Implementations MUST accept ill-typed literals; MAY warn | none | omitted | implementation behaviour |
| 3.3 | Literal term equality, "1" vs "01" example | `Literal.TermEq`, `termEq_iff`, `section33_example` | full | |
| 3.4 | Blank nodes disjoint from IRIs and literals, otherwise arbitrary | type parameter `B`, `blank_disjoint` | full | |
| 3.4 | Note: blank node identifiers are not abstract syntax | none | omitted | concrete syntax only |
| 3.5 | Replacing blank nodes by Skolem IRIs, fresh and unique, map back | `skolemTerm`, `skolemTermSome`, `skolemize`, `SkolemInjective`, `SkolemFresh`, `deskolemize`, `IsInverse`, `skolemize_no_blank`, `deskolemize_skolemize` | full | the syntactic content; global uniqueness approximated by freshness in the graph |
| 3.5 | "does not appreciably change the meaning of an RDF graph" | none | omitted | needs RDF Semantics (listed under unproved claims) |
| 3.5 | Well-known IRI `/.well-known/genid/` for HTTP, HTTPS or other schemes | `isWellKnownGenid`, `SkolemWellKnown`, `genid_example` | simplified | scheme list is an argument; IRI-to-URI mapping of the note not applied; RFC 5785 delegated |
| 3.6 | Graph isomorphism (bijection M on nodes, blank to blank, identity on IRIs and literals, triple condition) | `Graph.Iso` | full | |
| 3.6 | (not stated) isomorphism is an equivalence | `Graph.iso_refl`, `iso_symm`, `iso_trans`, `iso_equivalence` | full | proved, used by the earlier audit only for refl and trans |
| 3.6 | M "shows how each blank node can be replaced" | `iso_rename_blank`, `not_iso_merge_blanks`, `isoCheck`, `iso_of_check` | full | executable checker for finite graphs, soundness proved |
| 4 | Dataset: one default graph (may be empty) and named graphs (IRI or blank node name, graph) | `Dataset`, `Dataset.Wf` | full | |
| 4 | Graph names unique | `Dataset.NamesUnique` | full | |
| 4 | Blank nodes can be shared between graphs | `Dataset.sharesBlank`, `dataset_not_iso_shared_blank` | full | |
| 4 | Notes: name need not denote the graph; empty named graphs; SPARQL difference; Skolemizing names | none | omitted | non-normative notes |
| 4.1 | Dataset isomorphism, conditions 1-6 | `Dataset.Iso`, `mapTriple`, `mapGraph` | full | condition 6 read as pair-set (Observation 4); nodes include graph names (Observation 5) |
| 4.1 | (not stated) isomorphism of datasets | `Dataset.iso_refl`, `Dataset.iso_of_graph_iso`, `dataset_iso_renamed` | full | symmetry and transitivity not proved |
| 4.2 | Consumer expecting a graph uses the default graph | `Dataset.asGraph`, `asGraph_ofGraph` | full | non-normative |
| 5 | Datatype = lexical space, value space, lexical-to-value mapping (each lexical form exactly one value) | `Datatype`, `Datatype.value`, `value_spec`, `value_eq` | full | value equality `veq` added (Observation 9) |
| 5 | rdf:langString value space = pairs of strings and language tags; no datatype formally defined | `LitVal.langPair`, `langStringValueSpace`, `langValue_in_space` | full | no `Datatype` object, as in the text (Observation 7) |
| 5 | xsd:boolean example (lexical space, value space, mapping, literal table) | `dtBoolean`, `boolean_lexical_space`, `boolean_l2v`, `boolean_literal_table` | full | |
| 5.1 | Table of 39 RDF-compatible XSD types (name, IRI, group, value space) | `XsdType`, `XsdType.name`, `XsdType.iri`, `xsdTable`, `xsdTable_rows`, `XsdType.all_length` | full | informative value-space column kept as text |
| 5.1 | xsd:string, normalizedString, token, boolean | `dtString`, `dtNormalizedString`, `dtToken`, `dtBoolean` | full | my reading of XSD 1.1 (lexical space over XML Char); string excludes e.g. U+0000, `string_not_all_unicode` |
| 5.1 | integer and 12 limited-range integer types with the listed bounds | `intDatatype`, `dtInteger`, `dtByte`, ... `dtUnsignedLong`, `integer_ranges` | full | |
| 5.1 | xsd:hexBinary | `dtHexBinary`, `hexBinary_example` | full | |
| 5.1 | decimal, float, double, date, time, dateTime, dateTimeStamp, gYear, gMonth, gDay, gYearMonth, gMonthDay, duration, yearMonthDuration, dayTimeDuration, base64Binary, anyURI, language, NMTOKEN, Name, NCName | `XsdParams.dt`, `XsdParams.agrees` | parameter | 21 types; XSD 1.1 Part 2 not transcribed |
| 5.1 | Discouraged XSD types (QName, ENTITY, ID, IDREF, NOTATION, IDREFS, ENTITIES, NMTOKENS) | `xsdDiscouraged`, `discouraged_disjoint` | full | "SHOULD NOT": data only |
| 5.1 | "Their use is RECOMMENDED" | none | omitted | recommendation |
| 5.2 | rdf:HTML: IRI, lexical space, value space (DocumentFragment, isEqualNode), mapping | `htmlDatatype`, `DomParams.htmlFragment`, `DomParams.normalize`, `DomParams.isEqualNode` | parameter | non-normative; DOM4 and HTML5 parsing are parameters |
| 5.3 | rdf:XMLLiteral: lexical space, value space, mapping, canonical mapping | `xmlLiteralDatatype`, `DomParams.xmlWellFormed`, `xmlFragment`, `canonical`, `xmlLiteral_canonical` | parameter | non-normative; XML well-formedness and exclusive C14N are parameters, canonical-mapping laws assumed as fields |
| 5.4 | Recognized datatype IRIs; fixed referents; xsd IRIs MUST refer to the XSD type; rdf:XMLLiteral, rdf:HTML IRIs | `RecognizedMap`, `Recognition`, `Recognition.empty`, `concreteMap`, `concreteMap_fixed` | full | |
| 5.4 | Unrecognized IRI treated as unknown; SHOULD NOT reject | `ValueUndefined`, `unrecognized_example` | simplified | value-level only; the no-rejection advice is implementation behaviour |
| 5.4 | Other specifications may add constraints; OWL custom datatypes | none | omitted | notes about other specifications |
| 6 | Fragment identifiers: `<foo#bar>` denotes the secondary resource | `secondaryResourceIri`, `secondary_fragment_roundtrip` | simplified | the IRI construction only; consistency with HTML/RDFa fragment semantics is not formal |
| 7 | Generalized RDF triples, graphs, datasets | `Triple`, `Graph`, `Dataset` (unrestricted), `GeneralizedTriple`, `GeneralizedGraph`, `GeneralizedDataset` | full | non-normative |
| 8, A, B | Acknowledgments, changes from RDF 1.0, references | none | omitted | non-normative, no formal content |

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

## Stated claims not proved

- 3.5: Skolemization "does not appreciably change the meaning of an RDF graph" (needs RDF Semantics).
- 3.5: Skolem IRIs are "globally unique": only freshness within the graph is modelled.
- 4.1: dataset isomorphism symmetric and transitive: not stated by the document, not proved (only reflexivity
  and that graph isomorphism induces it). The text's "bijection between ... triples and graphs" is stated as
  surjectivity plus injectivity on graphs; injectivity of `mapTriple M` is a consequence for triples
  of the dataset (`M` injective on nodes, predicates kept), not proved separately.
- 5: for the 21 parameterised XSD types, that XSD 1.1 Part 2 gives a `Datatype` (it is the content of the field
  `XsdParams.dt`, assumed).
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
   that applies only when the IRI is recognized. Editorial; new.
7. **rdf:langString has no datatype** (5, 5.4, 3.3). Quote: "No datatype is formally defined for this IRI
   because the definition of datatypes does not accommodate language tags in the lexical space." Yet 3.3 requires
   this IRI as the datatype IRI of language-tagged literals and 5.4 says recognized IRIs have fixed referents.
   Choice: the literal value of a language-tagged literal is given by its own clause and `rdf:langString` is
   never looked up in `RecognizedMap`. New.
8. **Ill-typed vs unrecognized for language-tagged literals** (3.3). The value clauses are phrased by
   cases on "language-tagged string" first; a literal with a language tag but datatype other than
   rdf:langString is excluded only by the well-formedness clause ("if and only if"). Choice: `LiteralValue.lang`
   does not require the datatype IRI to be rdf:langString; `Literal.Wf` does. New, editorial.
9. **Exactly one value for DOM-valued datatypes** (5, 5.2, 5.3). Quote: "Each member of the lexical space is paired
   with exactly one value" against "Two DocumentFragment nodes A and B are considered equal if and only if ...
   A.isEqualNode(B) returns true." Parsing the same string twice gives distinct DOM node objects that are only
   equal under `isEqualNode`. Choice: `Datatype` has a value-equality `veq` (`isEqualNode` for the two DOM
   datatypes, `=` for all others) and, for the two DOM datatypes, the parameter functions are functions, so the
   mapping is unique up to `=` in the model. New (informal point, both datatypes are non-normative).
10. **"Do not occur anywhere else"** (3.5). Quote: "provided that the Skolem IRIs do not occur anywhere else".
    The condition is global; the model checks it against the graph at hand only (`SkolemFresh`). New, minor.
11. **xsd:string value space** (5.1). Quote: "Character strings (but not all Unicode character strings)". The
    exclusion is not specified in Concepts; Choice: lexical space is the XML 1.0 `Char` production
    (`isXmlChar`), taken from XSD. New, minor.

No observation is rated a new specification defect; 3 and 4 are editorial gaps in the dataset-isomorphism
definition (4 is already an acknowledged erratum).
