# RDF 1.1 XML Syntax: Lean translation coverage

## Documents

| Title | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.1 XML Syntax | W3C Recommendation, 25 February 2014 | https://www.w3.org/TR/rdf-syntax-grammar/ | semweb-audit-scratch/full/rdf-xml/src/rdf-syntax-grammar.html (text dump: rdf-syntax-grammar.txt) |
| RDF 1.1 Errata (consulted; two editorial entries for this document, items 18 and 20, both typos, nothing to transcribe) | wiki page | https://www.w3.org/2001/sw/wiki/RDF1.1_Errata | .../src/errata.html |
| Example inputs and outputs linked from section 2 (2004 files) | 2004 Recommendation | https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/exampleNN.{rdf,nt} | .../src/examples/ |
| RDF/XML test suite (manifest and all 298 files) | 2014 | https://www.w3.org/2013/RDFXMLTests/ | .../src/tests/ |

Lean files (namespace `Owl2Verify.SemWeb.Full.RdfXml`):
`Owl2Verify/SemWeb/Full/RdfXml.lean` (entry; structural facts, sections 4 and 8, observations),
`RdfXml/Model.lean` (sections 3, 5, 6), `RdfXml/Grammar.lean` (section 7, 5.5),
`RdfXml/Harness.lean` (test parameters, builders, isomorphism certificate),
`RdfXml/Examples.lean` (Examples 1–20), `RdfXml/Suite.lean` (test-suite sample).
No other `SemWeb` module is imported; IRIs, literals, triples and graphs are defined locally.

## Summary

- 92 rows in the inventory: 78 full, 3 simplified, 5 parameter, 6 omitted (no formal content,
  informative or non-normative parts).
- 2692 lines of Lean in six files; 115 theorems and 8 examples, all by kernel evaluation or
  short proofs. Only propext, Classical.choice, Quot.sound occur (checked with `#print axioms`
  on representative theorems); no sorry, axiom, native_decide, unsafe, partial, opaque.
- Validation: all 20 examples of section 2; 45 files of the official test suite (positive) and
  40 negative cases, plus own cases for rules the sample does not reach.
- Three most important limits:
  1. XML parsing, relative IRI resolution and the XML-literal serialisation (XPath data model
     plus fn:serialize) are parameters; tests use a sample RFC 3986 resolver and a simple
     serialiser, so literal and relative-IRI results are only as right as those samples.
  2. The processor runs on fuel (3 × nesting depth + 4); that this always suffices, that the
     tree-form execution equals matching the flat event sequence, and that the property
     element alternatives coincide with the grammar's derivations are argued, not proved.
  3. Test documents are hand-transcribed Information Sets (white space normalised to one
     layout), and the test sample is about half of the suite (85 of 169 cases).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Introduction | – | omitted | no formal content |
| 2.1–2.17 | informal description and Examples 1–20 | `Examples.lean`: `example01` … `example20`, `example*_graph` | full | used as validation (all 20); section 2 yields to 6 and 7 in conflicts (its own rule) |
| 3 | RFC 2119 keywords | – | omitted | no formal content |
| 3 | "string" = Unicode character string | `String` (Lean strings are sequences of Unicode scalar values) | full | |
| 4 | media type, extension, Mac file type | `mediaType`, `fileExtension`, `macFileType` | full | constants only |
| 5.1 | RDF namespace IRI | `rdfNS` | full | |
| 5.1 | notation rdf:name | `rdf` | full | |
| 5.1 | syntax names | `syntaxNames` | full | |
| 5.1 | class names | `classNames` | full | |
| 5.1 | property names, `_n` (decimal > 0, no leading zeros) | `propertyNames`, `isMembershipName` | full | `membership_names` |
| 5.1 | resource names | `resourceNames` | full | |
| 5.1 | "Any other names ... SHOULD generate a warning" | `isRdfVocabularyName`, `rdfNameNeedsWarning`, `warnRdfName`, `Output.warnings` | full | warn-001, warn-003 checked |
| 5.1 | namespaces extending the RDF namespace IRI not permitted | `isForbiddenNamespace`, checks in `sortAttrs`, `checkElementName` | simplified | applied to element and attribute namespace names outside XML literals; namespace declarations that are never used are not checked (RDFXML-12b) |
| 5.2 | IRIs from attribute values (resolved), QNames (namespace ++ local), rdf:ID ("#" ++ value, resolved) | `ElementEvent.uri`, `AttributeEvent.uri?`, `resolveE`, `nodeElement` | full | |
| 5.2 | literals always have a datatype (rdf:langString / xsd:string) | `Term.datatype?` | full | |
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
| 6.1.7 | Blank Node Identifier Event; string-value matches BLANK_NODE_LABEL, preserves distinctness | `Term.bnode`, `BNodeId.label` | simplified | the label function is defined (RDFXML-13); BLANK_NODE_LABEL conformance and injectivity are not proved in general (only named ≠ generated, `label_named_ne_gen`) |
| 6.1.8 | Plain Literal Event, string-value (with/without language) | `Term.plain`, `Term.stringValue`, `escapeString` | full | `stringValue_examples` |
| 6.1.9 | Typed Literal Event, string-value | `Term.typed`, `Term.stringValue` | full | |
| 6.1 notes | NFC "SHOULD", combining characters, XSD whitespace | – | omitted | no effect on the mapping; Unicode normalisation not modelled |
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
| 7.2.17 | parseTypeLiteralPropertyElt (marked non-normative) | case `.parseTypeLiteralPropertyElt`; steps 1–2 `Params.serializeLiteral` | parameter | XPath data model + fn:serialize are a parameter; sample `sampleSerialize`; NFC SHOULD not modelled (RDFXML-2) |
| 7.2.18 | parseTypeResourcePropertyElt incl. the new rdf:Description event | case `.parseTypeResourcePropertyElt` | full | unspecified accessors of the new event inherited (RDFXML-11) |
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
| 8 | graphs that cannot be serialised (QName split, reserved names, rdf:HTML) | `qnameSplit`, `serializable` | simplified | "Letter or '_'" read as NCName start character; a serialiser is not given by the document |
| 8 | implementation note on XSD whitespace | – | omitted | informative |
| 9, A, B | SVG, acknowledgements, changes | – | omitted | non-normative |
| C.1 | RELAX NG compact schema | – | omitted | informative; the grammar of section 7 is the normative one |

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
- §6.1.7: the blank node label function matches BLANK_NODE_LABEL and is injective — only the
  separation of named and generated labels is proved.
- §7.2.14: the grammar is unambiguous — the code decides the alternatives by a function
  (`propKind`); that this function agrees with every possible derivation of the grammar as
  written is argued in comments, not proved.
- §6.2: equivalence between running the grammar on the flat event sequence and on the tree
  form is not proved (only the replacement rule `flatten_element`).

## Observations

- RDFXML-1 (new, editorial): the RDF 1.1 document links its example outputs to the 2004
  files (e.g. "example07.rdf, output example07.nt" →
  `/TR/2004/REC-rdf-syntax-grammar-20040210/example07.nt`), which no longer match the 1.1
  example text: titles ("RDF/XML Syntax Specification (Revised)" vs "RDF 1.1 XML Syntax"),
  the language tag (`en-us` in the output vs `xml:lang="en-US"`), Example 9's XML literal
  (exclusive canonicalisation, only `xmlns:a`, vs the fn:serialize of 7.2.17) and white
  space. Example 7 itself prints `dc:title="RDF1.1 XML Syntax"` (no space) while Examples 3–6
  and 11–13 print "RDF 1.1 XML Syntax". Choice: expected graphs from the 1.1 text.
- RDFXML-2 (new): 7.2.17 parseTypeLiteralPropertyElt says "This section is non-normative."
  although it is a grammar production whose action defines the triples of every
  `rdf:parseType="Literal"` (and, via 7.2.20, every unknown parseType). Choice: treated as
  normative.
- RDFXML-3 (new, minor): §5.3 "a fragment identifier is transformed into an IRI by appending
  the fragment identifier to the in-scope base URI. The empty string is transformed into an
  IRI by substituting the in-scope base URI" vs the Note "An empty same document reference ""
  resolves against the URI part of the base URI; any fragment part is ignored". Read
  literally, the first sentence turns base `…/file#frag` and `#foo` into `…/file#frag#foo`.
  Choice: the base's fragment is removed in both cases (xmlbase/test013 agrees).
- RDFXML-4 (new, possible defect): 7.2.21 allows `datatypeAttr` on an empty property element
  (`set(idAttr?, ( resourceAttr | nodeIdAttr | datatypeAttr )?, propertyAttr*)`), but the
  action only has "If there are no attributes or only the optional rdf:ID attribute ... o :=
  literal(literal-value:="", ...)" and "Otherwise ... If neither, r :=
  bnodeid(identifier := generated-blank-node-id())". So `<ex:p rdf:datatype="…#string"/>`
  gives a fresh blank node object and the datatype is silently dropped, where an empty typed
  literal is the evident intent. Choice: literal reading; `obs_empty_datatype` reproduces it.
  Not compared with the RDF 1.2 draft.
- RDFXML-5 (new, possible defect): 2.14 "The base URI applies to all RDF/XML attributes that
  deal with IRIs which are rdf:about, rdf:resource, rdf:ID and rdf:datatype", but 7.2.16 sets
  `literal-datatype := d.string-value` without `resolve(e, …)` (unlike rdf:about and
  rdf:resource). Section 2 states that sections 6 and 7 take precedence. Choice: not
  resolved; `obs_datatype_not_resolved` shows a relative datatype `#t` kept as is.
- RDFXML-6 (new): §6.1.5 builds a Text Event from "a sequence of one or more consecutive
  character information items"; a comment or processing instruction between character runs
  (`<ex:p>ab<!--c-->cd</ex:p>`) therefore yields two text events, and literalPropertyElt
  (`text()`) does not match, so the document is rejected; common parsers concatenate.
  Choice: literal reading (`obs_comment_splits_text`).
- RDFXML-7 (new): 6.1.4 forbids most non-namespaced attributes, but nothing forbids
  non-namespaced elements; 6.1.2's URI is then the bare local name, a relative IRI, used as
  predicate or type (`<p>v</p>` gives predicate `p`). "anyURI" in 7.2.5–7.2.7 does not
  exclude it. Choice: accepted (`obs_no_namespace_element`).
- RDFXML-8 (new, editorial): constraint-id speaks of "the ·base-uri· accessor of the matched
  attribute", but Attribute Events (6.1.4) have no base-uri accessor. Choice: the element's.
- RDFXML-9 (new): 7.2.20 parseTypeOtherPropertyElt has content `propertyEltList` in its
  pattern, but "This production matches and acts as if production
  parseTypeLiteralPropertyElt was matched", whose content is any XML. Choice: any content.
- RDFXML-10 (new, editorial): 7.2.19 writes `n.string-value <…#first> f.string-value` for an
  element event f, which has no string-value; and never says that f is processed by
  nodeElement. Choice: f is processed by nodeElement and `f.subject` is used.
- RDFXML-11 (new): the event built in 7.2.18 (`start-element(URI := rdf:Description, subject
  := n, attributes := set())`) sets no base-uri, language, li-counter or parent, which its
  children need (relative IRIs, inherited xml:lang, rdf:li). Choice: inherit base-uri and
  language from e, li-counter 1.
- RDFXML-12 (new, minor): §6 says reserved-name element items "are not mapped to data model
  element events" without saying what happens to their content. Choice: dropped with their
  content. (12b) §5.1 "it is not permitted to use XML namespaces whose namespace name is the
  RDF namespace IRI concatenated with additional characters" does not say whether declaring
  such a namespace is "use". Choice: only element and attribute names are checked.
- RDFXML-13 (new, minor): §6.1.7 requires the blank node string-value to be "a function of
  the value of the ·identifier· accessor" matching BLANK_NODE_LABEL; rdf:nodeID values are
  NCNames, which may end in ".", which BLANK_NODE_LABEL forbids, so the identity mapping is
  not enough. Choice: label `n<id>_` for nodeID values, `g<k>` for generated ones.
- RDFXML-14 (new, test suite): xml-canon/test001 expects `"<br></br>"`, the canonical-XML form
  of RDF 2004, while RDF 1.1's 7.2.17 uses fn:serialize, which does not fix the form of empty
  elements; rdfms-xml-literal-namespaces/test001 says namespace treatment "is implementation
  dependent". Choice: the serialiser is a parameter; the sample writes `<x></x>`.
- RDFXML-15 (new, consequence of the grammar): white-space-only content with rdf:resource,
  `<ex:p rdf:resource="x"> </ex:p>`, matches no production (literalPropertyElt does not allow
  rdf:resource, emptyPropertyElt allows no text event). Choice: rejected, as the grammar says
  (`obs_ws_with_resource`).
