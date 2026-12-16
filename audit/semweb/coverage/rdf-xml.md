# RDF 1.1 XML Syntax: Lean translation coverage

## Documents

| Title | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.1 XML Syntax | W3C Recommendation, 25 February 2014 | https://www.w3.org/TR/rdf-syntax-grammar/ | semweb-audit-scratch/full/rdf-xml/src/rdf-syntax-grammar.html (text dump: rdf-syntax-grammar.txt) |
| RDF 1.1 Errata (consulted; two editorial entries for this document, items 18 and 20, both typos, nothing to transcribe) | wiki page | https://www.w3.org/2001/sw/wiki/RDF1.1_Errata | .../src/errata.html |
| Example inputs and outputs linked from section 2 (2004 files) | 2004 Recommendation | https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/exampleNN.{rdf,nt} | .../src/examples/ |
| RDF/XML test suite (manifest and all 298 files) | 2014 | https://www.w3.org/2013/RDFXMLTests/ | .../src/tests/ |
| RDF 1.1 N-Triples (productions [141s], [157s], [158s], [160s], delegated to by §6.1.7) | W3C Recommendation, 25 February 2014 | https://www.w3.org/TR/2014/REC-n-triples-20140225/ | .../complete/dl/n-triples-2014.html |
| XML 1.0 (Fifth Edition), Appendix B productions [84]–[86] ("Letter", used by §8) | W3C Recommendation, 26 November 2008 | https://www.w3.org/TR/xml/ | .../complete/dl/xml10.html |

Lean files (namespace `Owl2Verify.SemWeb.Full.RdfXml`):
`Owl2Verify/SemWeb/Full/RdfXml.lean` (entry; structural facts, sections 4 and 8, observations),
`RdfXml/Model.lean` (sections 3, 5, 6), `RdfXml/Grammar.lean` (section 7, 5.5),
`RdfXml/Harness.lean` (test parameters, builders, isomorphism certificate),
`RdfXml/Examples.lean` (Examples 1–20), `RdfXml/Suite.lean` (test-suite sample),
`RdfXml/Suite2.lean` (rest of the test suite, exclusive-canonical XML-literal instance),
`RdfXml/Completion.lean` (BLANK_NODE_LABEL and label proofs, strict §5.1, NFC, notes, §8 with
XML's Letter class), `RdfXml/Schema.lean` (Appendix C.1 RELAX NG schema as a validator).
No other `SemWeb` module is imported; IRIs, literals, triples and graphs are defined locally.

## Summary

- 97 rows in the inventory: 88 full, 0 simplified, 6 parameter, 3 omitted (no formal content:
  introduction, RFC 2119 keywords, the non-normative sections 9, A, B). Before the completion
  pass the table had 93 rows: 79 full, 3 simplified, 5 parameter, 6 omitted (the earlier
  summary said 92 and 78, a miscount).
- 3968 lines of Lean in nine files (before: 2692 in six); 175 theorems and 8 examples (before:
  115 and 8), all by kernel evaluation or short proofs. Only propext, Classical.choice,
  Quot.sound occur (checked with `#print axioms` on 28 representative theorems, old and new);
  no sorry, axiom, native_decide, unsafe, partial, opaque.
- Validation: all 20 examples of section 2; all 169 files of the official test suite (128
  positive, 41 negative), plus own cases for rules the suite does not reach.
- Three most important limits:
  1. XML parsing, relative IRI resolution, the XML-literal serialisation (XPath data model
     plus fn:serialize) and Unicode NFC are parameters; tests use a sample RFC 3986 resolver
     and two sample serialisers, so literal and relative-IRI results are only as right as
     those samples.
  2. The processor runs on fuel (3 × nesting depth + 4); that this always suffices, that the
     tree-form execution equals matching the flat event sequence, that the property element
     alternatives coincide with the grammar's derivations, and that every output triple has an
     IRI or blank node subject are argued or checked on examples, not proved.
  3. Test documents are hand-transcribed Information Sets (white space normalised to one
     layout; comments in file headers dropped).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | – | informative | no formal content |
| 2.1–2.17 | informal description and Examples 1–20 | `Examples.lean`: `example01` … `example20`, `example*_graph` | full | used as validation (all 20); section 2 yields to 6 and 7 in conflicts (its own rule) |
| 3 | RFC 2119 keywords | – | informative | no formal content |
| 3 | "string" = Unicode character string | `String` (Lean strings are sequences of Unicode scalar values) | full | |
| 4 | media type, extension, Mac file type | `mediaType`, `fileExtension`, `macFileType` | full | constants only |
| 5.1 | RDF namespace IRI | `rdfNS` | full | |
| 5.1 | notation rdf:name | `rdf` | full | |
| 5.1 | syntax names | `syntaxNames` | full | |
| 5.1 | class names | `classNames` | full | |
| 5.1 | property names, `_n` (decimal > 0, no leading zeros) | `propertyNames`, `isMembershipName` | full | `membership_names` |
| 5.1 | resource names | `resourceNames` | full | |
| 5.1 | "Any other names ... SHOULD generate a warning" | `isRdfVocabularyName`, `rdfNameNeedsWarning`, `warnRdfName`, `Output.warnings` | full | warn-001, warn-003 checked |
| 5.1 | namespaces extending the RDF namespace IRI not permitted | `isForbiddenNamespace`, checks in `sortAttrs`, `checkElementName`; strict reading `Item.usesForbiddenNamespace`, `DocumentII.usesForbiddenNamespace`, `parseStrict`, `IsConformingStrict` | full | both readings of "use" (RDFXML-12b): `parse` checks element and attribute names outside XML literals, `parseStrict` also declarations and XML-literal content; `forbidden_namespace_readings` |
| 5.2 | IRIs from attribute values (resolved), QNames (namespace ++ local), rdf:ID ("#" ++ value, resolved) | `ElementEvent.uri`, `AttributeEvent.uri?`, `resolveE`, `nodeElement` | full | |
| 5.2 | literals always have a datatype (rdf:langString / xsd:string) | `Term.datatype?` | full | |
| 5.2 | roles: IRIs as node and predicate, literals only as objects, blank nodes as subject and object | `Term.isSubjectTerm`, `subjectsWellFormed`, `Triple.p : String` | full | checked on Examples 7, 8, 9, 19, 20 (`subjects_well_formed_examples`); the general statement is under "Stated claims not proved" |
| 5.2 | blank nodes, document-scoped identifiers, generated identifiers must not clash with rdf:nodeID ones | `BNodeId` (`named` / `gen`), `genBNode`, `label_named_ne_gen` | full | the "constant prefix" method of the text, as constructor tags |
| 5.3 | relative IRI resolution per XML Base / RFC 2396 (3986) | `Params.resolveRef`; sample `rfc3986Resolve` | parameter | sample resolver implements RFC 3986 5.2.2–5.2.4, checked on RFC examples |
| 5.3 | fragment-only reference: append to base; "" = base; base fragment ignored | `resolve53` | full | choice RDFXML-3 |
| 5.3 | base without path: add "/" (implementation note) | `mergePaths` in the sample resolver | parameter | xmlbase/test011 |
| 5.4 | constraint-id: (string-value, base-uri) unique per document | `St.ids`, `checkIdAttr` | full | base-uri of the element (RDFXML-8); id_and_about_error1, xmlbase_test014 |
| 5.4 | names must match rdf-id | `checkIdAttr` → `isNCName` | full | |
| 5.5 | RDF Document, RDF/XML Document (definitions) | `DocumentII` | full | |
| 5.5 | conformance | `IsConforming` | full | relative to the parameters; XML well-formedness is a property of the input Infoset |
| 6 | grammar on an alphabet of events; actions define a transformation to N-Triples | `parse`, `Triple.toNTriples` | full | `example07_ntriples` checks the N-Triples text |
| 6 | any representation, any construction order, duplicates MAY be eliminated | `isoWith`, `sameGraph` (graphs compared as sets) | full | |
| 6 | non-well-formed XML / no Infoset not supported | input type `DocumentII` | parameter | XML parsing is outside the model |
| 6 | required Infoset items and properties (document, element, attribute, character) | `DocumentII`, `Item`, `AttrII` | full | [parent] implicit in the tree; [prefix] and namespace declarations added (needed by section 6 and 7.2.17) |
| 6 | items without mapping (PI, unexpanded entity ref, comment, doctype, unparsed entity, notation, namespace) | `Item.pi`, `Item.comment`, `Item.other`, `mapChildren` | full | namespace items are not attributes in `AttrII` |
| 6 | reserved-name elements not mapped | `isReservedXmlName`, `mapChildren` | full | content dropped with them (RDFXML-12) |
| 6 | parseType Literal content not mapped | `propertyElt` passes raw `Item`s to `serializeLiteral` | full | |
| 6 | XML Base support, [base URI] | `Item.withBase`, `xmlBaseAttr`, `DocumentII.mk'` | full | resolution itself is the parameter |
| 6.1 | nine event types, accessors | `RootEvent`, `ElementEvent`, `Ev.endElement`, `AttributeEvent`, `Child.text`, `Term.iri`/`bnode`/`plain`/`typed` | full | events have no separate identity (not needed: no action compares events) |
| 6.1.1 | Root Event: document-element, children, base-uri, language "" | `RootEvent`, `RootEvent.ofII` | full | |
| 6.1.2 | Element Event: local-name, namespace-name, children, base-uri | `ElementEvent`, `ElementEvent.ofII` | full | |
| 6.1.2 | parent | processing context (`propertyElt`'s `parent` argument, `childEvent`) | full | |
| 6.1.2 | attributes: remove xml:lang (→ language), remove reserved names, make Attribute Events | `xmlLangOf`, `attributeEvents` | full | `attribute_events_example` |
| 6.1.2 | URI, URI-string-value | `ElementEvent.uri`, `ElementEvent.uriStringValue` | full | |
| 6.1.2 | li-counter (1), language (inherited), subject | `ElementEvent.liCounter`, `.language`, `.subject` | full | |
| 6.1.3 | End Element Event | `Ev.endElement` | full | |
| 6.1.4 | Attribute Event: local-name, namespace-name, string-value | `AttributeEvent`, `AttributeEvent.ofII` | full | |
| 6.1.4 | URI accessor incl. the five unqualified names; others forbidden | `AttributeEvent.uri?`, `Err.forbiddenUnqualifiedAttribute` | full | `attribute_uri_examples`, `own_unqualified_attributes` |
| 6.1.4 | MAY warn on unqualified attributes | `sortAttrs` (warning) | full | |
| 6.1.4 | same IRI from different attributes: illegal | `Err.duplicateAttributeURI` | full | `own_about_twice` |
| 6.1.4 | URI-string-value | `AttributeEvent.uriStringValue` | full | |
| 6.1.5 | Text Event from consecutive character items | `Child.text`, `mapChildren` | full | RDFXML-6 |
| 6.1.6 | IRI Event: identifier, string-value | `Term.iri`, `Term.stringValue`, `escapeIri` | full | N-Triples UCHAR escapes for the IRIREF-excluded characters |
| 6.1.7 | Blank Node Identifier Event; string-value matches BLANK_NODE_LABEL, preserves distinctness | `Term.bnode`, `BNodeId.label`, `bnode_stringValue_matches`, `bnode_stringValue_injective`, `label_injective` | full | proved for all identifiers the grammar produces (nodeID values are NCNames, checked by nodeIdAttr); label choice RDFXML-13 |
| 6.1.7 (delegated) | N-Triples [141s] BLANK_NODE_LABEL, [157s] PN_CHARS_BASE, [158s] PN_CHARS_U, [160s] PN_CHARS | `isBlankNodeLabel`, `isBlankNodeLabelBody`, `isPNCharsBase`, `isPNCharsU`, `isPNChars` | full | transcribed from RDF 1.1 N-Triples; `blank_node_label_examples` |
| 6.1.8 | Plain Literal Event, string-value (with/without language) | `Term.plain`, `Term.stringValue`, `escapeString` | full | `stringValue_examples` |
| 6.1.9 | Typed Literal Event, string-value | `Term.typed`, `Term.stringValue` | full | |
| 7.2.11, 7.2.16, 7.2.17 step 4, 7.2.21 | literal values "SHOULD be in Normal Form C" | `literalValues`, `nfcViolations` (NFC test as argument; sample `sampleIsNFC`) | parameter | Unicode normalisation needs the Unicode character database; a SHOULD does not change the graph, the model lists violating values; `nfc_examples` |
| 6.1.8, 6.1.9 notes | "Literals beginning with a Unicode combining character are allowed" | `combining_character_literal_allowed` | full | informative note, stated as a check on the transformation |
| 6.1.9 note | "the whiteSpace facet formally has no further effect" | `whitespace_facet_no_effect` | full | informative note, stated as a check (lexical form kept with its spaces) |
| 6.2 | Infoset mapping to an event sequence in document order | `Item.events`, `Items.events`, `DocumentII.events`, `flatten_element` | full | the grammar runs on the tree form; `flatten_element` states the replacement rule |
| 6.3.1 | general notation (event.accessor, rdf:X, "ABC") | Lean field access, `rdf`, string literals | full | |
| 6.3.2 | matching notation (==, !=, \|, -, anyURI, anyString, list, set, *, ?, +, root, start-element, attribute, text) | `isNodeElementURI` etc., `sortAttrs`/`absent` (set patterns), `propKind`, list loops | full | set patterns checked by sorting attributes and rejecting the ones a production does not list |
| 6.3.3 | action notation: :=, concat, resolve, generated-blank-node-id, uri(), bnodeid(), literal(), typed-literal() | `resolveE`, `genBNode`, `Term` constructors | full | |
| 7.1 | grammar summary | same declarations as 7.2 | full | |
| 7.2.1 | grammar start: standalone (doc or nodeElement) | `grammarStart`, `parse` | full | element_not_mandatory_test001 |
| 7.2.1 | embedded start at RDF or nodeElementList, base from containing XML | `parseEmbeddedRDF`, `parseEmbeddedNodeElementList` | full | `example03_graph` |
| 7.2.2 | coreSyntaxTerms | `coreSyntaxTerms` | full | |
| 7.2.3 | syntaxTerms | `syntaxTerms` | full | `syntaxTerms_eq_syntaxNames` |
| 7.2.4 | oldTerms | `oldTerms` | full | abouteach, rdf-id error006/007, names-use errors |
| 7.2.5 | nodeElementURIs | `isNodeElementURI` | full | names-use error-001..010 |
| 7.2.6 | propertyElementURIs | `isPropertyElementURI` | full | names-use error-011..020 |
| 7.2.7 | propertyAttributeURIs | `isPropertyAttributeURI` | full | containers_error001; `propertyAttributeURI_sub_propertyElementURI` |
| 7.2.8 | doc | `docProduction` | full | |
| 7.2.9 | RDF (attributes == set()) | `rdfProduction` | full | `own_rdf_attributes` |
| 7.2.10 | nodeElementList | `nodeElementList` (and the loop in the Collection case) | full | |
| 7.2.11 | nodeElement, pattern and action (subject, typed node, property attributes, children) | `nodeElement` | full | |
| 7.2.12 | ws | `isWs` | full | |
| 7.2.13 | propertyEltList | `propertyEltList` | full | li-counter threaded |
| 7.2.14 | propertyElt, rdf:li expansion first | `propertyElt`, `propKind` | full | alternatives are disjoint (`propKind` is a function) |
| 7.2.15 | resourcePropertyElt | `propertyElt` case `.resourcePropertyElt` | full | |
| 7.2.16 | literalPropertyElt | case `.literalPropertyElt` | full | datatype not resolved (RDFXML-5) |
| 7.2.17 | parseTypeLiteralPropertyElt (marked non-normative) | case `.parseTypeLiteralPropertyElt`; steps 1–2 `Params.serializeLiteral` | parameter | XPath data model + fn:serialize are a parameter; samples `sampleSerialize` (all in-scope namespaces) and `exclSerialize` (exclusive canonical form, as the 2004 outputs and the suite); NFC of step 4 in the NFC row (RDFXML-2) |
| 7.2.18 | parseTypeResourcePropertyElt incl. the new rdf:Description event | case `.parseTypeResourcePropertyElt` | full | the new event is the parent of the content (RDFXML-11, narrowed by review: base-uri and language of the content come from the content's own Infoset and parent anyway) |
| 7.2.19 | parseTypeCollectionPropertyElt | case `.parseTypeCollectionPropertyElt` | full | `f.string-value` read as `f.subject.string-value` (RDFXML-10) |
| 7.2.20 | parseTypeOtherPropertyElt (as Literal) | case `.parseTypeOtherPropertyElt` | full | content: any XML (RDFXML-9) |
| 7.2.21 | emptyPropertyElt | case `.emptyPropertyElt` | full | rdf:datatype alone gives a blank node (RDFXML-4) |
| 7.2.22 | idAttr (+ constraint-id) | `checkIdAttr`, `Attrs.idA` | full | |
| 7.2.23 | nodeIdAttr | `checkNodeIdAttr`, `Attrs.nodeIdA` | full | |
| 7.2.24 | aboutAttr | `checkIriAttr`, `Attrs.aboutA` | full | |
| 7.2.25 | propertyAttr | `addAttr`, `Attrs.props` | full | |
| 7.2.26 | resourceAttr | `Attrs.resourceA` | full | |
| 7.2.27 | datatypeAttr | `Attrs.datatypeA` | full | |
| 7.2.28–7.2.31 | parseLiteral, parseResource, parseCollection, parseOther | `Attrs.parseTypeA`, `propKind` | full | |
| 7.2.32 | URI-reference / IRI | `Params.isIriRef` | parameter | test instance accepts every string |
| 7.2.33 | literal (any XML element content) | raw `List Item` | full | well-formedness is a property of the input |
| 7.2.34 | rdf-id (NCName) | `isNCName`, `isNCNameStartChar`, `isNCNameChar` | full | XML 1.0 Fifth Edition character classes; `ncname_examples` |
| 7.3 | reification rules | `reificationTriples`, `reify` | full | `reification_shape` |
| 7.4 | list expansion rules | `listExpand` | full | `listExpand_examples` |
| 8 | graphs that cannot be serialised (QName split, reserved names, rdf:HTML) | `qnameSplitWith`, `serializableWith`; literal reading `qnameSplitXml`, `serializableXml`; NCName-start reading `qnameSplit`, `serializable` (`qnameSplit_eq_with`) | full | "Letter" = XML 1.0 Appendix B [84] Letter ::= BaseChar \| Ideographic, transcribed (`xmlBaseCharRanges`, 202 ranges; `xmlIdeographicRanges`); `qnameSplitXml_examples`. The document gives no serialiser, only these conditions |
| 8 | implementation note: XSD-typed literals "SHOULD be written in a form that does not require whitespace processing" | `needsNoWhitespaceProcessing`, `xsdWhitespaceWarnings` | full | informative; read as "unchanged by the datatype's whiteSpace facet" (preserve for xsd:string, replace for xsd:normalizedString, collapse otherwise); `xsd_whitespace_examples` |
| 9, A, B | SVG, acknowledgements, changes | – | informative | non-normative |
| C.1 | RELAX NG compact schema (informative), every definition | `Rng.rdfElement`, `Rng.nodeElement`, `Rng.nodeElementList`, `Rng.propertyEltList`, `Rng.propertyElt`, `Rng.oneNodeElement`, `Rng.*Attrs`, `Rng.idAttr` … `Rng.parseOther`, `Rng.isNmtoken`, `Rng.valid` | full | transcribed definition by definition as a validator with the RELAX NG semantics the schema relies on (not a general RELAX NG engine); `schema_accepts_examples`, `schema_agrees_on_errors`, `schema_vs_grammar` (RDFXML-16) |

## Validation

All checks are `theorem`s proved by `decide +kernel` (kernel evaluation of the executable
transformation) or by short proofs.

- Section 2 examples, all 20 (`Examples.lean`): `example01_graph` … `example20_graph`; Examples
  4, 5, 6 give the same graph (`examples_4_5_6_same`), as do 14/15 and 17/18 (same expected
  graph); `example07_ntriples` checks the produced N-Triples text of Example 7; Example 3 is
  started at nodeElementList (it has three top-level elements).
- Test suite sample (`Suite.lean`), 45 positive test files and 40 negative cases:
  - positive: amp-in-url/test001; datatypes/test001, test002; rdf-containers-syntax-vs-schema
    test001, test004, test006; rdf-element-not-mandatory/test001; rdf-ns-prefix-confusion
    test0005, test0010, test0014; rdf-charmod-uris/test001; rdf-charmod-literals/test001;
    rdfms-difference-between-ID-and-about/test1; rdfms-duplicate-member-props/test001;
    rdfms-empty-property-elements test001, 002, 004, 012, 013, 016, 017; rdfms-syntax-incomplete
    test001–004; rdfms-rdf-names-use test-010, test-015, test-034, warn-001, warn-003 (with the
    warning); rdfms-seq-representation/test001; rdfms-para196/test001;
    rdfms-identity-anon-resources/test001; rdfms-not-id-and-resource-attr test001, test002;
    rdfms-reification-required/test001; xmlbase test001, 002, 004, 008, 011, 013, 014;
    rdfms-xmllang test001, test004, test006; unrecognised-xml-attributes test001, test002;
    xml-canon/test001 (45 test files; warn-001 and warn-003 also check the warning).
  - negative: rdf-containers-syntax-vs-schema/error001; rdfms-abouteach error001, error002;
    rdfms-difference-between-ID-and-about/error1; rdfms-empty-property-elements error001/002
    (identical Infosets), error003; rdfms-syntax-incomplete error001–006; rdfms-rdf-id
    error001–007; rdfms-rdf-names-use error-001 – error-020.
  - expected graphs are compared with an explicit injective blank-node renaming
    (`isoWith`), i.e. an isomorphism certificate.
- Rest of the test suite (`Suite2.lean`, completion pass), 79 positive test files and 1
  negative case, so that all 169 files of the suite are now checked (the first sample was 49
  positive files, not 45 as said before, and 40 negative cases):
  - positive: rdf-charmod-uris/test002; rdf-containers-syntax-vs-schema test002, 003, 007, 008;
    rdfms-difference-between-ID-and-about test2, test3; rdfms-empty-property-elements test003,
    005–011, 014, 015; rdfms-identity-anon-resources test002–005; rdfms-not-id-and-resource-attr
    test004, test005; rdfms-uri-substructure/test001; rdfms-xmllang test002, 003, 005;
    rdf-ns-prefix-confusion test0001, 0003, 0004, 0006, 0009, 0011, 0012, 0013;
    rdfms-rdf-names-use test-001–009, 011–014, 016–033, 035–037, warn-002 (with the warning);
    xmlbase test003, 006, 007, 009, 010; rdfs-domain-and-range test001, test002;
    rdfms-xml-literal-namespaces test001, test002 (with the exclusive-canonical serialiser
    `exclSerialize`, the form the expected outputs use).
  - negative: rdf-containers-syntax-vs-schema/error002.
  - also `example09_excl` (Example 9 with the exclusive-canonical serialiser gives the
    namespace declarations of the linked example09.nt) and `xml_canon_test001_excl`.
- Completion pass checks (`Completion.lean`): BLANK_NODE_LABEL on sample labels
  (`blank_node_label_examples`) and proved for every label (`bnode_stringValue_matches`,
  `bnode_stringValue_injective`); both readings of §5.1 (`forbidden_namespace_readings`);
  term roles on five examples; NFC violations with a sample NFC test; the two informative
  notes of §6.1.8/6.1.9; §8 with XML's Letter class and with an ASCII class
  (`qnameSplitXml_examples`, `qnameSplitWith_examples`); the §8 white-space note.
- Appendix C.1 (`Schema.lean`): the schema accepts the 19 complete example documents of
  section 2; agrees with the grammar on four negative cases; differs on four documents
  (`schema_vs_grammar`, RDFXML-16); NMTOKEN, token and name classes on single values.
- Own checks for rules the sample does not reach: forbidden namespace, unqualified
  attributes, duplicate about, attributes on rdf:RDF, empty collection, unknown parseType,
  text between property elements, white-space-only literal (`own_*` in `Suite.lean`).
- Structural facts (`RdfXml.lean`): syntaxTerms = §5.1 syntax names; oldTerms outside the
  vocabulary; propertyAttributeURIs ⊆ propertyElementURIs; the three URI sets on rdf:li,
  rdf:Description, rdf:type; coreSyntaxTerms and oldTerms excluded everywhere; `_n` names;
  list expansion; reification shape; freshness of generated blank nodes; string-value
  accessors; datatypes of literal events; the property-element alternatives; NCName and ws;
  §8 serialisability.
- Sample resolver checked on RFC 3986 section 5.4 examples (`Model.lean`).
- No earlier fragment module exists for RDF/XML (the earlier audit has none), so no headline
  finding is re-stated.

## Stated claims not proved

- §6: "Taken together these actions define a transformation from any syntactically
  well-formed RDF/XML sequence of events into an RDF graph" — the transformation is total by
  construction, but that every produced triple has a non-literal subject, and that the
  default fuel always suffices, are not proved (fuel exhaustion is a distinct error that no
  test produces).
- §7.2.14: the grammar is unambiguous — the code decides the alternatives by a function
  (`propKind`); that this function agrees with every possible derivation of the grammar as
  written is argued in comments, not proved.
- §6.2: equivalence between running the grammar on the flat event sequence and on the tree
  form is not proved (only the replacement rule `flatten_element`).
- §5.2: "Literals can only act as object nodes" for every output graph: checked on five
  examples (`subjects_well_formed_examples`), not proved for all documents.
- (Proved in the completion pass and removed from this list: the §6.1.7 claims that the blank
  node label matches BLANK_NODE_LABEL and is injective.)

## Observations

- RDFXML-1 (new, editorial): the RDF 1.1 document links its example outputs to the 2004
  files (e.g. "example07.rdf, output example07.nt" →
  `/TR/2004/REC-rdf-syntax-grammar-20040210/example07.nt`), which no longer match the 1.1
  example text: titles ("RDF/XML Syntax Specification (Revised)" vs "RDF 1.1 XML Syntax"),
  the language tag (`en-us` in the output vs `xml:lang="en-US"`), Example 9's XML literal
  (exclusive canonicalisation, only `xmlns:a`, vs the fn:serialize of 7.2.17) and white
  space. Example 7 itself prints `dc:title="RDF1.1 XML Syntax"` (no space) while Examples 3–6
  and 11–13 print "RDF 1.1 XML Syntax". Choice: expected graphs from the 1.1 text.
  Review (2nd round): CONFIRMED-NARROW (editorial), NRDFM-11.
- RDFXML-2 (new): 7.2.17 parseTypeLiteralPropertyElt says "This section is non-normative."
  although it is a grammar production whose action defines the triples of every
  `rdf:parseType="Literal"` (and, via 7.2.20, every unknown parseType). Choice: treated as
  normative.
  Review (2nd round): CONFIRMED-NARROW, NRDFM-12.
- RDFXML-3 (new, minor): §5.3 "a fragment identifier is transformed into an IRI by appending
  the fragment identifier to the in-scope base URI. The empty string is transformed into an
  IRI by substituting the in-scope base URI" vs the Note "An empty same document reference ""
  resolves against the URI part of the base URI; any fragment part is ignored". Read
  literally, the first sentence turns base `…/file#frag` and `#foo` into `…/file#frag#foo`.
  Choice: the base's fragment is removed in both cases (xmlbase/test013 agrees).
  Review (2nd round): CONFIRMED-NARROW, NRDFM-13.
- RDFXML-4 (new, possible defect): 7.2.21 allows `datatypeAttr` on an empty property element
  (`set(idAttr?, ( resourceAttr | nodeIdAttr | datatypeAttr )?, propertyAttr*)`), but the
  action only has "If there are no attributes or only the optional rdf:ID attribute ... o :=
  literal(literal-value:="", ...)" and "Otherwise ... If neither, r :=
  bnodeid(identifier := generated-blank-node-id())". So `<ex:p rdf:datatype="…#string"/>`
  gives a fresh blank node object and the datatype is silently dropped, where an empty typed
  literal is the evident intent. Choice: literal reading; `obs_empty_datatype` reproduces it.
  Not compared with the RDF 1.2 draft.
  Review (2nd round): CONFIRMED-NORMATIVE, NRDFM-14.
- RDFXML-5 (new, possible defect): 2.14 "The base URI applies to all RDF/XML attributes that
  deal with IRIs which are rdf:about, rdf:resource, rdf:ID and rdf:datatype", but 7.2.16 sets
  `literal-datatype := d.string-value` without `resolve(e, …)` (unlike rdf:about and
  rdf:resource). Section 2 states that sections 6 and 7 take precedence. Choice: not
  resolved; `obs_datatype_not_resolved` shows a relative datatype `#t` kept as is.
  Review (2nd round): CONFIRMED-NORMATIVE, NRDFM-15.
- RDFXML-6 (new): §6.1.5 builds a Text Event from "a sequence of one or more consecutive
  character information items"; a comment or processing instruction between character runs
  (`<ex:p>ab<!--c-->cd</ex:p>`) therefore yields two text events, and literalPropertyElt
  (`text()`) does not match, so the document is rejected; common parsers concatenate.
  Choice: literal reading (`obs_comment_splits_text`).
  Review (2nd round): CONFIRMED-NARROW, NRDFM-16.
- RDFXML-7 (new): 6.1.4 forbids most non-namespaced attributes, but nothing forbids
  non-namespaced elements; 6.1.2's URI is then the bare local name, a relative IRI, used as
  predicate or type (`<p>v</p>` gives predicate `p`). "anyURI" in 7.2.5–7.2.7 does not
  exclude it. Choice: accepted (`obs_no_namespace_element`).
  Review (2nd round): CONFIRMED-NARROW, NRDFM-17.
- RDFXML-8 (new, editorial): constraint-id speaks of "the ·base-uri· accessor of the matched
  attribute", but Attribute Events (6.1.4) have no base-uri accessor. Choice: the element's.
  Review (2nd round): CONFIRMED-NARROW (editorial), NRDFM-18.
- RDFXML-9 (new): 7.2.20 parseTypeOtherPropertyElt has content `propertyEltList` in its
  pattern, but "This production matches and acts as if production
  parseTypeLiteralPropertyElt was matched", whose content is any XML. Choice: any content.
  Review (2nd round): CONFIRMED-NARROW, NRDFM-19.
- RDFXML-10 (new, editorial): 7.2.19 writes `n.string-value <…#first> f.string-value` for an
  element event f, which has no string-value; and never says that f is processed by
  nodeElement. Choice: f is processed by nodeElement and `f.subject` is used.
  Review (2nd round): CONFIRMED-NARROW (editorial), NRDFM-20.
- RDFXML-11 (new): the event built in 7.2.18 (`start-element(URI := rdf:Description, subject
  := n, attributes := set())`) sets no base-uri, language, li-counter or parent, which its
  children need (relative IRIs, inherited xml:lang, rdf:li). Choice: inherit base-uri and
  language from e, li-counter 1. Correction after review: base-uri and language are not really
  missing, since the content's element events take base-uri from their own Infoset [base URI]
  and language from their Infoset parent (the property element), which equal what the model
  gives; li-counter starts at 1 for every element event. What the text leaves open is only the
  parent link: the content's `parent` is the Infoset parent e, not the new rdf:Description
  event, so `e.parent.subject` read literally is the property element's subject. The model
  makes the new event the parent (the evident intent); its Lean behaviour is unchanged.
  Review (2nd round): CONFIRMED-NARROW, narrowed, NRDFM-21.
- RDFXML-12 (new, minor): §6 says reserved-name element items "are not mapped to data model
  element events" without saying what happens to their content. Choice: dropped with their
  content. (12b) §5.1 "it is not permitted to use XML namespaces whose namespace name is the
  RDF namespace IRI concatenated with additional characters" does not say whether declaring
  such a namespace is "use". Choice: only element and attribute names are checked by `parse`;
  since the completion pass the strict reading (declarations and XML-literal content too) is
  modelled as well (`parseStrict`, `forbidden_namespace_readings`).
  Review (2nd round): CONFIRMED-NARROW, NRDFM-22.
- RDFXML-13 (new, minor): §6.1.7 requires the blank node string-value to be "a function of
  the value of the ·identifier· accessor" matching BLANK_NODE_LABEL; rdf:nodeID values are
  NCNames, which may end in ".", which BLANK_NODE_LABEL forbids, so the identity mapping is
  not enough. Choice: label `n<id>_` for nodeID values, `g<k>` for generated ones.
  Review (2nd round): KNOWN (w3c/rdf-xml#127), NRDFM-23.
- RDFXML-14 (new, test suite): xml-canon/test001 expects `"<br></br>"`, the canonical-XML form
  of RDF 2004, while RDF 1.1's 7.2.17 uses fn:serialize, which does not fix the form of empty
  elements; rdfms-xml-literal-namespaces/test001 says namespace treatment "is implementation
  dependent". Choice: the serialiser is a parameter; the sample writes `<x></x>`.
  Review (2nd round): CONFIRMED-NARROW, NRDFM-24.
- RDFXML-15 (new, consequence of the grammar): white-space-only content with rdf:resource,
  `<ex:p rdf:resource="x"> </ex:p>`, matches no production (literalPropertyElt does not allow
  rdf:resource, emptyPropertyElt allows no text event). Choice: rejected, as the grammar says
  (`obs_ws_with_resource`).
  Review (2nd round): CONFIRMED-NARROW, NRDFM-25.
- RDFXML-16 (new, informative appendix): the RELAX NG schema of Appendix C.1 ("updated to
  attempt to match the grammar but this has not been checked or used to validate RDF/XML")
  does not match the grammar of section 7 on four kinds of document (`schema_vs_grammar`):
  (a) unqualified `about` etc., which §6.1.4 accepts as RDF names ("The support for a limited
  set of non-namespaced names is REQUIRED"), are rejected by the schema (`aboutAttr = attribute
  rdf:about`, and `propertyAttr` excludes `local:*`); (b) `<ex:p rdf:resource="x"> </ex:p>`,
  rejected by the grammar (RDFXML-15), is valid for the schema, since RELAX NG ignores the white
  space; (c) elements without namespace, accepted by the grammar (RDFXML-7), are rejected
  (`local:*`); (d) `rdf:ID="333-555-666"`, rejected by the grammar (rdf-id is an NCName,
  test rdfms-rdf-id/error001), is valid for the schema (`IDsymbol = xsd:NMTOKEN`). Also the
  `nodeElement` name class does not exclude `xml:*`, unlike the six property element classes.
  Choice: the schema is transcribed as written; it is informative, so the grammar decides.
- RDFXML-17 (new, editorial): §6.1.7 says the value "MUST match the N-Triples
  BLANK_NODE_LABELD production"; the production is BLANK_NODE_LABEL (as in Appendix B item 19).
  Not in errata items 18 and 20. Choice: BLANK_NODE_LABEL.

## Completion pass (December 2026)

Corrections from review (audit/semweb/newdefects/rdf-more.md, NRDFM-11 to NRDFM-25):
- No RDF/XML observation was refuted, and the review found every Lean encoding it checked
  faithful (`obs_empty_datatype`, `obs_datatype_not_resolved`, `obs_comment_splits_text`,
  `obs_no_namespace_element`, `obs_ws_with_resource`). Each observation now carries its
  review verdict.
- RDFXML-11 was narrowed by the review (only the parent link of the content is unspecified);
  the observation text and the 7.2.18 row are corrected. The Lean behaviour was already the
  one the review calls intended; no code change.
- Counts in the old summary were wrong (92 rows / 78 full / 45 positive test files; the table
  had 93 / 79 and the sample 49). Fixed.

Rows moved to full:
- 5.1 extended RDF namespaces (simplified → full): the strict reading is modelled next to the
  lenient one (`parseStrict`, `IsConformingStrict`).
- 6.1.7 blank node identifier event (simplified → full): BLANK_NODE_LABEL conformance and
  injectivity proved for every label the grammar produces.
- 8 unserialisable graphs (simplified → full): "Letter" transcribed from XML 1.0 Appendix B
  [84]–[86]; the split is defined for any letter class, the old NCName-start reading kept as an
  instance (`qnameSplit_eq_with`).
- 8 implementation note on XSD white space (omitted → full).
- C.1 RELAX NG schema (omitted → full): a validator transcribed definition by definition.
- 6.1 notes (omitted) split into three rows: combining-character note (full), whiteSpace-facet
  note (full), and the NFC "SHOULD"s of 7.2.11/7.2.16/7.2.17/7.2.21 (parameter).

Rows added: 5.2 roles of the terms (full); 6.1.7 delegated N-Triples productions [141s],
[157s], [158s], [160s] (full); the NFC row above.

New Lean files: `RdfXml/Completion.lean`, `RdfXml/Schema.lean`, `RdfXml/Suite2.lean`; the entry
module imports them and adds `qnameSplit_eq_with`, `serializable_eq_with`. No existing
declaration was renamed or deleted.

Validation added: the remaining 80 files of the official test suite (all 169 now checked),
a second instance of the XML-literal parameter (exclusive canonical form) that reproduces the
two rdfms-xml-literal-namespaces tests and the namespace declarations of the 2004 Example 9
output, and checks for every new row.

New observations: RDFXML-16 (schema of C.1 disagrees with the grammar), RDFXML-17 (typo
"BLANK_NODE_LABELD").

What remains, and why:
- omitted: section 1 (introduction), section 3 (RFC 2119 keywords), sections 9, A, B
  (non-normative, no formal content).
- parameter: RFC 3986 / XML Base resolution (5.3 and its implementation note), XML parsing
  into an Infoset (6), the XML-literal serialisation (7.2.17: XPath data model and
  fn:serialize, another specification in full), the IRI production (7.2.32: RFC 3987 grammar),
  Unicode NFC (needs the Unicode character database).
- not proved (listed above): sufficiency of the fuel, flat-sequence vs tree execution,
  agreement of `propKind` with all grammar derivations, non-literal subjects for all documents.
