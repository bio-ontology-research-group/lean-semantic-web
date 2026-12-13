# RDF 1.2 syntaxes, RDF datasets note, N3, IRIs and language tags, Web RFCs, HDT: audit of translation observations

## Summary

22 observations (ids NRDX-1 to NRDX-22), all rated "possible defect in normative text" by the translators; reviewed 12 Dec 2026.

Verdicts: CONFIRMED-NORMATIVE 3 (NRDX-8, 14, 19); CONFIRMED-NARROW 10 (NRDX-1, 5, 6, 7, 9, 10, 11, 20, 21, 22); KNOWN 9 (NRDX-2, 3, 4, 12, 13, 15, 16, 17, 18); REFUTED 0. ALREADY AUDITED is not used.

Impact classes: WRONG-OR-DIVERGENT-REAL 0; DIVERGENT-CONSTRUCTED 4 (NRDX-2, 3, 4, 7); UNIFORM-REPAIR 8 (NRDX-1, 8, 11, 12, 13, 15, 16, 19); FOLLOWS-TEXT 0; NO-EFFECT 4 (NRDX-14, 18, 20, 21); NOT-TESTED 6 (NRDX-5, 6, 9, 10, 17, 22).

Results that matter most, in plain words:

- RDF/XML 1.2 (a working draft, all issues still open on 12 Dec 2026): the version handling and the `rdf:parseType="Triple"` text are so unclear that the two RDF 1.2 parsers I could run disagree on official W3C test files. Jena 6.3.0 gives `"bar"@en--ltr` for `rdf12-xml-dir-02` where the test (and pyoxigraph 0.5.14) expect `"bar"@en`, and Jena emits a triple term for `rdf12-xml-tt-01` where the test expects an empty graph. All three RDF/XML points were already reported by the editors on GitHub (NRDX-2, 3, 4).
- N3 (community group report): the printed grammar has unsigned numbers, but every parser accepts `-2` and the spec's own builtin examples use it (NRDX-8, CONFIRMED-NORMATIVE). The "decisions" list promises `@a`, `@is`, `@has`, and rdflib accepts them while N3.js, EYE and Eyeling reject them as the grammar says (NRDX-7). The `string:replace` definition says literal replacement but its example, EYE and Eyeling use regular expressions (NRDX-11).
- HDT (W3C member submission, not a standard): the printed Check&Find algorithm cannot find any triple of the specification's own Example 6, while hdt-java 3.0.10 answers the same kind of query correctly (NRDX-19). No earlier report found.
- The RFC observations (RFC 5646, 4647, 6570, 7240, 8288) are all already known errata; implementations tested all repair them the same way.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NRDX-1 | `rdf12-syntax` Obs 7; RDF 1.2 Turtle, section 7.1 to 7.3 (parser state and triple constructors) | The state machine never restores curSubject and curPredicate for reified and triple terms, and never clears curReifier, so read literally nested and object-position reified triples come out wrong | CONFIRMED-NARROW | none found; related rdf-turtle issues 62, 81, 103, 114 | UNIFORM-REPAIR |
| NRDX-2 | `rdf12-syntax` Obs 12; RDF 1.2 XML, sections 6.1 and 6.2.2 (coreSyntaxTerms) | The summary list of coreSyntaxTerms contains rdf:annotation and rdf:annotationNodeID, the production in 6.2.2 does not | KNOWN | rdf-xml issue 85 (open) | DIVERGENT-CONSTRUCTED |
| NRDX-3 | `rdf12-syntax` Obs 14; RDF 1.2 XML, section 5.1 and 3.1 (rdf:version and its:dir) | rdf:version is never defined as an attribute, the version requirement and the its:dir rule disagree with the test suite | KNOWN | rdf-xml issues 87, 90, 92, 108, 111 (open); rdf-tests 303 | DIVERGENT-CONSTRUCTED |
| NRDX-4 | `rdf12-syntax` Obs 15; RDF 1.2 XML, section 6.2.19 and 6.2.35 (parseType Triple) | The Triple production has wrong content model, checks the wrong graph, parseOther does not exclude Triple, test tt-01 matches no reading | KNOWN | rdf-xml issues 84, 106, 107, 118, 119 (open); rdf-tests 296 | DIVERGENT-CONSTRUCTED |
| NRDX-5 | `rdf-misc` Obs 1; RDF 1.1 Semantics of Datasets (Note), section 3.3.3 | The note says a named graph pair entails only itself or an equivalent graph if the name is a blank node, the formalization makes blank-named pairs vacuously true | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDX-6 | `rdf-misc` Obs 2; RDF 1.1 Semantics of Datasets (Note), sections 3.5.1 and 3.5.2 | With an empty dereferenced graph the formal relations make every named graph true, the examples say only empty ones are | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDX-7 | `n3` Obs 1; Notation3 Language report, section EBNF Grammar (list of decisions) | The decisions list promises verbs and booleans with and without "@", the grammar and the change list have only the bare forms | CONFIRMED-NARROW | none found in w3c/N3 issues | DIVERGENT-CONSTRUCTED |
| NRDX-8 | `n3` Obs 2; Notation3 Language report, grammar document, terminal [146s] INTEGER | INTEGER, DECIMAL and DOUBLE have no sign, but the builtins report and every parser use negative numbers | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NRDX-9 | `n3` Obs 7; Notation3 Semantics report, section 2.5 (total application) | Read literally, the total application replaces a variable that an enclosing graph term quantifies, at nesting depth two or more | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDX-10 | `n3` Obs 8; Notation3 Semantics report, section 4 (log semantics) | The satisfaction definition recurses into graph terms bound to variables, which are not smaller than the graph being checked | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDX-11 | `n3` Obs 11; Notation3 Builtin Functions report, section 4.5.14 (string:replace) | Defined as replacing all occurrences of a string, but the example needs a regular expression with a group reference | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NRDX-12 | `iri-lang` Obs 5; RFC 5646 (BCP 47), section 2.2.9 against 2.2.2 | The definition of a valid tag omits the rule that extended language subtags in the second and third position are invalid, so zh-cmn-yue is valid by one and invalid by the other | KNOWN | RFC 5646 erratum 5457 (reported, not verified) | UNIFORM-REPAIR |
| NRDX-13 | `iri-lang` Obs 6; RFC 4647 (BCP 47), sections 3.1 and 3.4 | Section 3.1 says lookup uses basic ranges, section 3.4 describes extended ranges in lookup | KNOWN | RFC 4647 erratum 8287 (reported, not verified) | UNIFORM-REPAIR |
| NRDX-14 | `iri-lang` Obs 9; RFC 5646 (BCP 47), sections 3.1.1 and 3.7 | The extensions registry must use the record-jar ABNF, but its own field names Contact_Email and Mailing_List do not match field-name | CONFIRMED-NORMATIVE | not in the RFC 5646 errata list on 12 Dec 2026 | NO-EFFECT |
| NRDX-15 | `web-rfcs` Obs 1; RFC 6570 (URI Template), section 2.1 (literals) | The printed literals rule excludes the apostrophe | KNOWN | RFC 6570 erratum 6937 (verified) | UNIFORM-REPAIR |
| NRDX-16 | `web-rfcs` Obs 7; RFC 8288 (Web Linking), appendix B.2 and B.3 | The parsing algorithm never consumes the comma between two links, so a combined field yields only the first link | KNOWN | RFC 8288 erratum 9381 (held for document update) | UNIFORM-REPAIR |
| NRDX-17 | `web-rfcs` Obs 15; RFC 7240 (Prefer), section 1.1 | The grammar imports the rule word from RFC 7230, which does not define it | KNOWN | RFC 7240 erratum 4439 (verified) | NOT-TESTED |
| NRDX-18 | `web-rfcs` Obs 17; RFC 8288 (Web Linking), appendix B.2 steps 15 and 16 | The asterisk handling changes link_parameters after target_attributes was built, so it has no effect | KNOWN | RFC 8288 erratum 5878 (verified) | NO-EFFECT |
| NRDX-19 | `hdt` Obs 1; HDT member submission, section 6 (Algorithm 1) | The printed Check&Find offsets are off by one or two, so the algorithm finds none of the triples of Example 6 | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NRDX-20 | `hdt` Obs 3; HDT member submission, section 3.2.4 (default codification table) | The default codification globalBitmap for a combined stream is said to be defined in section 3.4 but is not | CONFIRMED-NARROW | none found | NO-EFFECT |
| NRDX-21 | `hdt` Obs 4; HDT member submission, sections 3.2.4 and 3.3.2 (property naming) | The rule "dollar sign followed by alphanumeric characters" is broken by the document's own $dictionaryPrefixLabel_1 | CONFIRMED-NARROW | none found | NO-EFFECT |
| NRDX-22 | `hdt` Obs 7; HDT member submission, sections 5 and 3.2.4 (default media types) | Section 5 says plain/text by default, section 3.2.4 says text/plain, and application/octetstream is not a registered type | CONFIRMED-NARROW | none found | NOT-TESTED |

## Details

### NRDX-1: Turtle 1.2 parser state does not save and restore subject and predicate

- Source observation: `rdf12-syntax` coverage file, Observation 7.
- Status of document: RDF 1.2 Turtle is a W3C Working Draft (saved copy 11 November 2026). Section 7 ("RDF Terms and Triples Constructors") has no "non-normative" mark; the conformance rule of the draft makes everything except marked sections normative. The current editor's draft (https://w3c.github.io/rdf-turtle/spec/, fetched 12 Dec 2026) still has the same sentences.
- Spec text (`rdf12-turtle.txt`, section 7.1 and 7.3.2): "Beginning the reifiedTriple production records the curTripleTerm." and "Finishing the reifiedTriple production, if the curReifier is not set, it is assigned a fresh RDF blank node" and "The curSubject is bound to the subject, rtSubject, ttSubject, blankNodePropertyList, collection,and annotationBlock productions."
- Review: 7.3.2 records and restores only `curTripleTerm`. The `verb` production inside `<< ... >>` overwrites `curPredicate`, `rtSubject` overwrites `curSubject`, and nothing restores them, so read word for word `:s :p << :a :b :c >> .` produces `:a :b _:r` instead of `:s :p _:r`, and Example 22 produces `_:e38 :jobTitle <<( _:e38 :jobTitle "Designer" )>>` instead of `_:anno rdf:reifies <<( ... )>>` (the Lean model's result). Likewise `curReifier` is set by the inner reified triple and not cleared, so `<< << :a :b :c >> :d :e >>` would reuse one reifier. The sentence about 7.3.4 lacking a full stop is a typo. Every other state-keeping production (annotation, blankNodePropertyList, collection) does save and restore, the examples in section 2 and the examples of 7.4 show the intended result, and every implementation produces it. This is an incomplete procedural description with a clear intended reading, informative examples and tests agreeing, not a place where two reasonable readings differ. Verdict CONFIRMED-NARROW. I did not find an earlier issue about it.
- Lean: `literal_reading_differs_triple_term` and `literal_reading_differs_reified` (`Owl2Verify/SemWeb/Full/Rdf12Syntax/Examples.lean`) compare an evaluator `ttlL` that applies the state rules literally with the intended one `ttl`, and show the outputs are not isomorphic. They express the defect faithfully as "the literal state machine is not what the examples mean"; they say nothing about whether a careful reader would take that reading.
- Prior knowledge: searched w3c/rdf-turtle issues for curSubject, curReifier, nested, restore. Hits: issue 62 (added the state machine text), 81 (annotation block ambiguity), 103 and 114 (reifier syntax), all closed and about other points. https://github.com/w3c/rdf-turtle/issues
- Minimal input: `cases/turtle_ex22.ttl`, `cases/turtle_objreified.ttl`, `cases/turtle_nested_reified.ttl`, `cases/turtle_nested_tt.ttl`, `cases/turtle_bnplist_in_rt.ttl`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Jena riot | 6.3.0 | sensible reading on all five files; nested case: `_:b2 <...rdf-syntax-ns#reifies> <<( _:b1 <http://www.example.org/d> <http://www.example.org/e> )>> .` |
| pyoxigraph | 0.5.14 | same graph; Example 22: `_:anno <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:e38 <http://www.example.org/jobTitle> "Designer" )>>` |
| N3.js | 2.13.12 | same number of triples (3 for the nested case, two reifying triples plus one `f g` triple) |
| rdflib | 7.2.1 | no RDF 1.2 support: syntax error at the VERSION line (not informative) |

  Decisive lines are in `outputs/NRDX-1.jena.txt` and `outputs/NRDX-1.pyoxigraph.txt`.
- Field evidence: none searched beyond the issue tracker; no user reports found.
- Impact class UNIFORM-REPAIR: all three RDF 1.2 Turtle parsers ignore the literal state machine; only parser authors reading section 7 closely are affected.

### NRDX-2: coreSyntaxTerms differ between the summary and production 6.2.2 of RDF/XML 1.2

- Source observation: `rdf12-syntax`, Observation 12.
- Status of document: RDF 1.2 XML Syntax, W3C Working Draft (saved copy 10 December 2026); the productions are normative (the draft marks only examples, notes, diagrams and marked sections as informative). The editor's draft fetched 12 Dec 2026 (https://w3c.github.io/rdf-xml/spec/) still has both lists unchanged.
- Spec text (`rdf12-xml.txt`, 6.1 and 6.2.2): "rdf:RDF | rdf:ID | rdf:about | rdf:annotation | rdf:annotationNodeID | rdf:parseType | rdf:resource | rdf:nodeID | rdf:datatype | rdf:version" in the summary, against "rdf:RDF | rdf:ID | rdf:about | rdf:parseType | rdf:resource | rdf:nodeID | rdf:datatype | rdf:version" in 6.2.2.
- Review: 6.2.5 to 6.2.7 build `nodeElementIRIs`, `propertyElementURIs` and `propertyAttributeIRIs` by subtracting `coreSyntaxTerms`. With 6.2.2 as printed `rdf:annotation` is an allowed property attribute IRI (so `<rdf:Description rdf:about="s" rdf:annotation="r"/>` makes a literal triple) and an allowed property element name; with the summary list it is excluded and the node-element attribute is an error. The two lists give different results on a concrete input. The editors already know: rdf-xml issue 85 asks to add `rdf:annotation` and `rdf:annotationNodeID` to coreSyntaxTerms. Second part of the observation (4.1 vocabulary list lacks reifies, langString, dirLangString, HTML, JSON; the non-normative registry lacks the syntax names) is a list-completeness gap with the "any other names ... SHOULD generate a warning" rule; I did not test warnings. Verdict KNOWN (open).
- Lean: `core_syntax_terms_disagree` (`Rdf12Syntax/XmlChecks.lean`) states `coreSyntaxTerms.contains rdfAnnotation = true`, the 6.2.2 version false and `propertyAttrIRI rdfAnnotation = false`; faithful to the two lists. `registry_vs_xml_vocabulary` (`Schema.lean`) compares the two vocabulary lists; faithful.
- Prior knowledge: https://github.com/w3c/rdf-xml/issues/85 (open, "`rdf:annotationID` and `rdf:annotationNodeID` should be added to coreSyntaxTerms"), https://github.com/w3c/rdf-xml/issues/80 (open, confusion with RDF 1.1 parsers).
- Minimal input: `cases/xml_annot_on_node.rdf`, `cases/xml_annot_as_property.rdf`, control `cases/xml_ex23_annotation.rdf`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Jena riot | 6.3.0 | property element `<rdf:annotation>`: `QName not allowed for property: rdf:annotation`, exit 1; attribute on node element: no triple, exit 0 |
| pyoxigraph | 0.5.14 | property element: `<http://example.org/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#annotation> "v"`; attribute on node element: `OK 0` (no triple) |
| rdflib | 7.6.0 (RDF 1.1 parser) | both inputs give a literal triple `rdf-syntax-ns#annotation` |
| rapper | 2.0.16 (RDF 1.1 parser) | warning `rdf:annotation is an unknown RDF namespaced element`, literal triple |

  Jena and pyoxigraph (the two RDF 1.2 parsers) disagree on the property element: error against triple. The RDF 1.1 parsers show the literal reading of 6.2.2. Decisive lines: `outputs/NRDX-2.jena.txt` (`QName not allowed for property: rdf:annotation`), `outputs/NRDX-2.pyoxigraph.txt`.
- Field evidence: issue 80 and 85 above are the editors' own reports; no user reports found.
- Impact class DIVERGENT-CONSTRUCTED: only documents using `rdf:annotation` as an element name, which nobody should write, are affected, but Section 2.20 of the draft tells authors to use `rdf:annotation` as an attribute, and old parsers read it as data.

### NRDX-3: rdf:version and its:dir handling in RDF/XML 1.2

- Source observation: `rdf12-syntax`, Observation 14.
- Status of document: as NRDX-2 (Working Draft, normative section 3.1 and 5.1).
- Spec text (`rdf12-xml.txt`, 3.1): "Features introduced in RDF 1.2 require a version announcement on an in-scope node element with an rdf:version attribute with a defined value other than "1.1"."
- Review: the version accessor of an element is described as "Set from the ·attributes· as described above" but nothing above describes `rdf:version`; production RDF requires an empty attribute set while the draft's own examples put `rdf:version` on `rdf:RDF`; `its:dir` is removed only for version 1.2 or greater, so `its:dir` without `rdf:version` is read as an ordinary property attribute by a literal reader, while test `rdf12-xml-dir-02` (no `rdf:version`) expects `"bar"@en`. On the other side the annotation tests of the same suite use no `rdf:version`, against the sentence quoted. These are contradictions inside normative text with different outputs on a concrete input, but the editors have reported every one of them (issues below), so the verdict is KNOWN, not a new finding.
- Lean: not cited by the translator for this observation (the choices are documented in the coverage file); no theorem to check.
- Prior knowledge: https://github.com/w3c/rdf-xml/issues/87 (`rdf:version` handling, open), /90 (Requiring `rdf:version` for ITS, open), /92 (Remove `rdf:version` from the attributes set, open), /108 (Allow `rdf:version` where RDF 1.2 features require an in-scope version announcement, open), /111 (add a section to describe `rdf:version`, open), https://github.com/w3c/rdf-tests/issues/303 (rdf12-xml-dir-* tests, open).
- Minimal input: `cases/t_rdf12-xml-dir-02.rdf` (W3C test file), `cases/xml_its_dir_withversion.rdf`, `cases/xml_version_on_node.rdf`, `cases/xml_annot_noversion.rdf`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Jena riot | 6.3.0 | `rdf12-xml-dir-02`: `<http://example.org/joe> <http://example.org/name> "bar"@en--ltr .` (expected by the suite: `"bar"@en`) |
| pyoxigraph | 0.5.14 | `rdf12-xml-dir-02`: `<http://example.org/joe> <http://example.org/name> "bar"@en` (matches the suite) |
| rdflib | 7.6.0 (RDF 1.1) | `"bar"@en`; `rdf:version` read as a property: `rdf-syntax-ns#version "1.2"` |
| rapper | 2.0.16 (RDF 1.1) | `"bar"` without language; `Unknown RDF namespace property attribute 'version'` |

  With `rdf:version="1.2"` and `its:dir="rtl"` both RDF 1.2 parsers give `"bar"@en--rtl`; annotation without version: both accept it.
- Field evidence: the suite file itself (rdf-tests, https://github.com/w3c/rdf-tests/tree/main/rdf/rdf12/rdf-xml/eval) is disputed in the open issues above.
- Impact class DIVERGENT-CONSTRUCTED: the divergence is on an official test file, between the two RDF 1.2 RDF/XML parsers; affects only RDF/XML 1.2 documents with `its:dir` and no `rdf:version`.

### NRDX-4: rdf:parseType="Triple" production

- Source observation: `rdf12-syntax`, Observation 15.
- Status of document: as NRDX-2.
- Spec text (`rdf12-xml.txt`, 6.2.19 and 6.2.35): "After processing the node sequence, e.parent.graph MUST be an RDF graph containing a single triple." and `attribute(IRI == rdf:parseType, string-value == anyString - ("Resource" | "Literal" | "Collection") )`.
- Review: confirmed in the saved and the current draft: the content model says `propertyEltList` while Example 22 has a node element; the check is on `e.parent.graph` (the enclosing graph) rather than on the new graph; `parseOther` does not exclude "Triple" although the prose of 6.2.21 does. Test `rdf12-xml-tt-01` (no `rdf:version`) expects an empty graph, which neither production gives. The parseOther part is reported (issues 107 and 119, with a pull request), the RELAX NG part too (106 and 118), `rdf:ID` inside Triple too (84); I found no issue for the `propertyEltList` content model, the set-valued `IRI := nodeElementIRIs` or the `e.parent.graph` check. Verdict KNOWN (partly new points, minor, same section).
- Lean: not cited by the translator; choices recorded in the coverage file.
- Prior knowledge: https://github.com/w3c/rdf-xml/issues/84, /106, /107, /118, /119 (all open); test discussion https://github.com/w3c/rdf-tests/issues/296 (open).
- Minimal input: `cases/t_rdf12-xml-tt-01.rdf`, `cases/t_rdf12-xml-tt-02.rdf`, `cases/xml_ex22_parsetype_triple.rdf`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Jena riot | 6.3.0 | `tt-01` (no version): `<http://example.org/> <http://example.org/stuff/1.0/prop> <<( <http://example.org/stuff/1.0/s> <http://example.org/stuff/1.0/p> <http://example.org/stuff/1.0/o> )>> .` (suite expects empty graph) |
| pyoxigraph | 0.5.14 | `t_rdf12-xml-tt-01.rdf OK 0` (matches suite); `tt-02` with `rdf:version="1.2"` gives the triple term |
| rdflib, rapper | 7.6.0, 2.0.16 (RDF 1.1) | `Unknown rdf:parseType value 'Triple' taken as 'Literal'`: the literal reading of `parseOther` |

- Field evidence: as above (suite entries and open issues).
- Impact class DIVERGENT-CONSTRUCTED: the RDF 1.2 parsers disagree on the official file `tt-01`; the RDF 1.1 parsers show what the unexcluded `parseOther` would do.

### NRDX-5: blank-node graph names in the "graph name denotes the pair" semantics

- Source observation: `rdf-misc`, Observation 1.
- Status of document: "RDF 1.1: On Semantics of RDF Datasets", a W3C Working Group Note (25 February 2014); the whole document is informative (a Note has no normative content). The current version at https://www.w3.org/TR/rdf11-datasets/ is the same text.
- Spec text (`rdf11-datasets.txt`, 3.3.3): "a named graph pair can only entail itself or a graph that is structurally equivalent if the graph name is a blank node."
- Review: under 3.3.1 a dataset is true when some mapping of blank nodes makes `[I+A](n) = (n,g)` hold for every pair. For a blank-node name the mapping can send the node to the pair itself, so nothing ties the pair to the data and a pair `(_:b, g)` is entailed by every dataset, including the empty one, for any `g`; Example 10 holds for this reason and not by structural equivalence. The sentence can be read two ways ("only ... if the name is a blank node" or "... unless the name is a blank node"); the formalization is incomplete (it never says that pairs are elements of the universe, which the Lean model assumes). Informative text, ambiguous sentence, formal gap: CONFIRMED-NARROW. Search for earlier critique found only general criticism of the Note's approach (https://www.w3.org/2012/09/26-rdf-wg-minutes.html, https://lists.w3.org/Archives/Public/www-archive/2013Oct/att-0031/fo.html), not this point.
- Lean: `pair_blank_name_vacuous` and `empty_entails_blank_pair` (`RdfMisc/Semantics.lean`, `DatasetExamples.lean`): any dataset entails `(_:b, g)`. The proof maps `_:b` to `J.quote (b, g)`, so it depends on the modelling choice that interpretations contain a `quote` of pairs; faithful to 3.3.1 only if pairs are in the universe, which the text implies but does not state.
- Minimal input: none (a semantic statement, no system implements dataset entailment of this Note).
- Implementations: NOT-TESTED, no implementation of this semantics exists; SPARQL engines evaluate datasets by pattern matching, not by this entailment.
- Field evidence: none found.
- Impact class NOT-TESTED; the formalization matters only to people who build on the Note.

### NRDX-6: offline dereferencing semantics, relation direction

- Source observation: `rdf-misc`, Observation 2.
- Status of document: same Note, informative.
- Spec text (`rdf11-datasets.txt`, 3.5.1 and 3.5.2): "I(ng) is true if d(n) equals (respectively, is a subgraph of, is entailed by) G" and "if the relation is “equals” or “subgraph of”, only empty named graphs can be true".
- Review: offline `d(n)` is the empty graph. "d(n) is a subgraph of G" and "d(n) is entailed by G" then hold for every `G`, so every named graph is true, the opposite of 3.5.2. The 3.5.2 claims are right if the relations are read in the other direction (G subgraph of d(n); d(n) entails G). A genuine internal contradiction, but in an informative Note whose intended reading is recoverable. CONFIRMED-NARROW. No earlier report found (searched the web and w3c/rdf-concepts issues).
- Lean: `offline_subgraph_literal` and `offline_entailedBy_literal` show every `G` is true offline under the literal relations; `offline_subgraph_rev` shows only `G = []` under the reversed one. Faithful, plain set theory.
- Minimal input: none (derivable by hand).
- Implementations: NOT-TESTED, no implementation of this semantics.
- Field evidence: none.
- Impact class NOT-TESTED.

### NRDX-7: "@a", "@is", "@of", "@has" promised by the decisions list but not in the grammar

- Source observation: `n3`, Observation 1.
- Status of document: "Notation3 Language", Final Community Group Report of the W3C N3 Community Group, maintained on GitHub (https://github.com/w3c/N3, rendered at https://w3c-cg.github.io/N3/spec/). Not a W3C Standard. The grammar is the normative part; the "decisions" list is explanatory prose in the grammar section. The current repository version (commit 1d29dea7, 23 Aug 2026) still has both statements.
- Spec text (`spec-cg.txt`, EBNF Grammar): "Supporting all verb and boolean keywords (is .. of, has, a, true, false) both with and without "@" prefix." and, in "Changes since the Team Submission": "Removed `@a`, `@is`, `@of`, and `@has` in favor of `a`, `is`, `of` and `has`."
- Review: the two statements contradict each other; the grammar (`grammar-n3.txt`) and the change list agree with each other, and EYE and N3.js agree with them. The decisions text is a leftover of an earlier design. The reading with the clear intended answer is "bare forms only". CONFIRMED-NARROW (explanatory text against grammar). No issue found in https://github.com/w3c/N3/issues (listed all 238 issues and searched for keyword, @a, @is; issue 197 and 32 are about other things).
- Lean: `at_keywords_rejected` (`N3/Syntax.lean`): `wellFormed ":x @has :p :y ." = false` and `":x @a :C ."` false, bare forms true. Faithful to the grammar reading.
- Minimal input: `cases/n3_at_keywords.n3`, `n3_at_is_of.n3`, `n3_at_has.n3`, `n3_at_true.n3`, control `n3_bare_keywords.n3`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| N3.js | 2.13.12 | `n3_at_keywords.n3 ERROR Expected entity but got @a on line 2.` (same for @is, @has, @true) |
| EYE (eyereasoner, swipl-wasm) | 21.1.28 | `n3_at_keywords.n3 ERROR Error while executing query: ** ERROR ** file:///data_0.n3s ** invalid_document(after_line(1))` |
| Eyeling | 2.35.31 | `Syntax error in ...n3_at_keywords.n3:2:4: Unknown directive @a` |
| rdflib (n3 parser) | 7.6.0 | `n3_at_keywords.n3 OK 1` with `rdf:type`; @is/@of, @has, @true also accepted |

- Field evidence: none beyond the tools; rdflib's n3 parser descends from cwm and keeps the Team Submission forms.
- Impact class DIVERGENT-CONSTRUCTED: documents using `@a` or `@has` (old N3 from cwm) load in rdflib and fail in the three tools that follow the report.

### NRDX-8: N3 numbers are unsigned in the printed grammar

- Source observation: `n3`, Observation 2.
- Status of document: Notation3 Language report (community report, as NRDX-7); the grammar document `grammar-n3.txt` is the normative grammar. In the repository at commit 1d29dea7 the HTML grammar still has `[146s] INTEGER ::= [ 0-9] +` while the linked ANTLR grammar `grammar/n3.g4` has `INTEGER : [+-]? [0-9]+`.
- Spec text (`grammar-n3.txt`, terminals): "[146s] INTEGER ::= [ 0-9] +". The builtins report (`builtins-cg.txt`) uses ":Let :param -2 ." and ":result :is -42 .".
- Review: the grammar the report prints as normative cannot produce a negative or explicitly positive number, although Turtle (the grammar's starting point), the ANTLR grammar and the report's own examples have signs. The statement "the syntax is this grammar" is false for the report's examples. All parsers read signs. The same change would fix DECIMAL and DOUBLE. Clear observable consequence (a document using `-2` is not in the language of the printed grammar). Verdict CONFIRMED-NORMATIVE. No issue found in w3c/N3 about it (issue 237 is about canonical lexical forms in a test, not the grammar).
- Lean: `integer_unsigned` (`N3/Base.lean`): `INTEGER.accepts "-2" = false` and `INTEGER_g4.accepts "-2" = true`. Faithful.
- Prior knowledge: grammar and spec at https://github.com/w3c/N3 (commit 1d29dea7); issue list searched, no hit.
- Minimal input: `cases/n3_negative_number.n3`, `cases/n3_negative_rule.n3` (adds `(-2 5) math:sum` as a rule).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| N3.js | 2.13.12 | `<http://example.org/Let> <http://example.org/param> "-2"^^<http://www.w3.org/2001/XMLSchema#integer>` |
| EYE | 21.1.28 | `:Let :param -2 .` and the rule gives `:r :sum 3 .` |
| Eyeling | 2.35.31 | `:r :sum 3 .` (rule over -2 and 5) |
| rdflib | 7.6.0 | `Literal('-2', datatype=...integer)` |

- Field evidence: the builtins report's examples (`-2`, `-42`) and the test results above; no tool follows the printed grammar.
- Impact class UNIFORM-REPAIR: all tools accept signs; the printed grammar is wrong, practice is consistent. Affects people implementing from the printed grammar.

### NRDX-9: total application in the N3 semantics and nested variable scope

- Source observation: `n3`, Observation 7.
- Status of document: Notation3 Semantics, community group report (normative by the report's own rules, a formalization). The current repository copy has the same definition.
- Spec text (`semantics-cg.txt`, section on total application): "If $x\in FV(G)$ then $M^t(x)=M(x)$." and "If $x=<H>$ is a graph term then $M^t(x) = <M^t(H)>$."
- Review: the recursion re-reads `G` as the nested graph `H`, and in isolation the innermost graph sees an outer-quantified variable as free (the report itself says so in the paragraph on leaked variables). So at depth two a variable that the middle graph quantifies is replaced inside the innermost graph by a literal reading. The capture-avoiding reading is clearly intended, the worked example has depth one only, and N3 concrete syntax rarely produces a shadowed name at depth two; no concrete system disagrees. CONFIRMED-NARROW. No issue found.
- Lean: `totalApp_readings_differ` (`N3/Abstract.lean`): the capture-avoiding `totalApp` leaves the graph unchanged and the literal `appLit` changes it. Faithful to the two readings; whether the literal one is "the" reading is a judgment, as noted.
- Minimal input: none; no reasoner implements this model-theoretic substitution (they implement rule application directly).
- Implementations: NOT-TESTED, no implementation of the formal semantics.
- Field evidence: none.
- Impact class NOT-TESTED.

### NRDX-10: log satisfaction is not defined by structural recursion

- Source observation: `n3`, Observation 8.
- Status of document: as NRDX-9.
- Spec text (`semantics-cg.txt`, section Log Semantics): "* for all triples $(s,p,o)\in F$ with $p\in LP$, $I[A\bullet B]\models_{log}(s,p,o)$."
- Review: for `log:implies` the condition refers to satisfaction of the graph terms `G1` and `G2` obtained from `I[A.B](s)` and `I[A.B](o)`. Because `A` ranges over all assignments for universal variables, those graph terms can be arbitrarily large, so satisfaction of a graph depends on satisfaction of larger graphs: the definition is a system of conditions, not a recursion on the formula. I tried to build a "liar" (a graph satisfied iff it is not) with `log:implies` and `false` only and found none, so no input is known on which two relations satisfying the conditions differ. A real gap in the formal definition, with no observable consequence found: CONFIRMED-NARROW. No issue found.
- Lean: `LP`, `logSatN` with fuel equal to nesting depth (`N3/Abstract.lean`); the choice of fuel is a modelling choice and the Lean does not state non-well-foundedness as a theorem.
- Minimal input: none.
- Implementations: NOT-TESTED, nothing implements this definition.
- Field evidence: none.
- Impact class NOT-TESTED.

### NRDX-11: string:replace definition versus its example

- Source observation: `n3`, Observation 11.
- Status of document: Notation3 Builtin Functions, community group report; builtin definitions are normative, examples informative. The current repository version (spec/builtins.html) has the same definition and example.
- Spec text (`builtins-cg.txt`, 4.5.14): "true if and only if $o is the result of replacing all occurrences of $s.2 in $s.1 with $s.3" and the example `:Let :search "(l)" .` with `:Let :replace "[$1]" .` giving `"he[l][l]o wor[l]d!"`.
- Review: "(l)" does not occur in "hello world!", so literal replacement yields the unchanged string; the example result needs a regular expression with a capture group. The definition does not say regular expression or which dialect. Intended reading is clear from the example, but the definition is under-specified and wrong as printed. I keep CONFIRMED-NARROW because the example is informative, the definition is ambiguous rather than contradictory in a way that breaks anything, and the dialect question (not tested) may matter more. No issue found.
- Lean: `replace_literal_vs_example` (`N3/Builtins.lean`): literal `bStrReplace` returns the input for `"(l)"`, and replaces `"l"` as expected. Faithful to the literal reading.
- Minimal input: `cases/n3_replace.n3` (the example, plus `"l"` to `"L"`, plus `"."` to `"-"` on `"a.b.c"`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| EYE | 21.1.28 | `:r :out "he[l][l]o wor[l]d!".`, `:r3 :out "-----".` |
| Eyeling | 2.35.31 | `:r :out "he[l][l]o wor[l]d!" .`, `:r3 :out "-----" .` |

  Both treat the second argument as a regular expression (the dot matches every character), which literal replacement would not give (it would give "a-b-c").
- Field evidence: none beyond the tools.
- Impact class UNIFORM-REPAIR (two tools; dialect differences not tested).

### NRDX-12: RFC 5646 "valid" omits the rule on extended language subtags

- Source observation: `iri-lang`, Observation 5.
- Status of document: RFC 5646 (BCP 47), Best Current Practice; the whole text is normative except where marked. The RFC is not updated in place; errata are the correction channel.
- Spec text (`rfc5646.txt`, 2.2.9 and 2.2.2): "There are no duplicate variant subtags." (last-but-one condition of "valid") against "tags that include those subtags in that position are, and will" (always remain, invalid).
- Review: 2.2.9 lists four conditions for "valid" and none excludes an extended language subtag in second or third position; so "zh-cmn-yue" (all subtags in the registry, no duplicates) is valid by 2.2.9 and invalid by 2.2.2 (rule 4). Verbatim reported as erratum 5457 (Peter Occil, 2018), status "Reported" (not verified or held; no fix after eight years). KNOWN.
- Lean: `valid` against `valid5457` (`IriLang/Registry.lean`), two definitions; faithful.
- Prior knowledge: https://www.rfc-editor.org/errata/eid5457 (listed on https://www.rfc-editor.org/errata/rfc5646, checked 12 Dec 2026; also errata 8711 and 8712, held, on other points).
- Minimal input: tag `zh-cmn-yue` in `scripts/lang_valid.py` and `scripts/lang_valid.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| language_tags (Python port) | 1.3.2 | `zh-cmn-yue valid=False errors=["Extra extlang subtag 'yue' found."]` |
| language-tags (npm) | 2.1.0 | `zh-cmn-yue valid=false ["Extra extlang subtag 'yue' found."]` |

  Both libraries share a lineage (the Python one is a port), so this is weaker than two independent implementations.
- Field evidence: none searched beyond the erratum.
- Impact class UNIFORM-REPAIR.

### NRDX-13: RFC 4647 lookup with basic or extended ranges

- Source observation: `iri-lang`, Observation 6.
- Status of document: RFC 4647 (BCP 47), normative.
- Spec text (`rfc4647.txt`, 3.1 and 3.4): "Lookup (Section 3.4) matches a language priority list consisting" (of basic language ranges) and "language ranges MUST define which item is returned when more than one" (in 3.4, in the paragraph about extended ranges in the lookup scheme).
- Review: the observation says "MUST use basic ranges"; the text has no MUST there: 3.1 is an overview sentence, and 2.1 requires only that an application using basic ranges choose how to treat extended ones. 3.4 then allows extended ranges in lookup if the application defines the result. So the contradiction is between an overview sentence and detail, which is exactly erratum 8287 (reported 2025, status "Reported"). KNOWN; the stated "MUST" in the observation is an overstatement.
- Lean: parameter `ExtLookupPolicy`; not a theorem about the contradiction.
- Prior knowledge: https://www.rfc-editor.org/errata/eid8287 (https://www.rfc-editor.org/errata/rfc4647, checked 12 Dec 2026).
- Minimal input: `scripts/Lookup.java`: ranges `de-*-DE` and `*-CH`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Java `Locale.lookup` | OpenJDK 21.0.11 | `range=*-CH ... lookup -> de_CH` for tags de-CH, fr-CH, it-CH (the RFC's own example result); `de-*-DE` gives `de_DE` |

  One implementation only: it accepts extended ranges in lookup, as 3.4 describes.
- Field evidence: none.
- Impact class UNIFORM-REPAIR (n = 1).

### NRDX-14: extension registry field names contradict the record-jar ABNF

- Source observation: `iri-lang`, Observation 9.
- Status of document: RFC 5646 (BCP 47), normative.
- Spec text (`rfc5646.txt`, 3.7 and 3.1.1): "This registry MUST use the record-jar format" (described by the ABNF in section 3.1.1) and "field-name = (ALPHA / DIGIT) [*(ALPHA / DIGIT / "-") (ALPHA / DIGIT)]"; Figure 6 lists `Contact_Email:` and `Mailing_List:`.
- Review: the field-name production does not allow `_`, so the two field names of the mandatory registration form do not parse with the mandated format, and the real IANA registry (https://www.iana.org/assignments/language-tag-extensions-registry, saved copy in `cases/`) uses both names. Checked by regular expression of the production: `Contact_Email x2 field-name production: DOES NOT MATCH`. A normative claim (registry follows the ABNF) is false for the published registry; the intended reading (allow underscore) is obvious but the text is wrong. Not in the RFC 5646 errata list (5457, 8711, 8712) on 12 Dec 2026, and I found no other report. I choose CONFIRMED-NORMATIVE because the published data contradict the mandated format, though the harm is nil.
- Lean: `extension_field_names_not_in_figure_3` (`IriLang/RegistryChecks.lean`): `field-name` rejects both names, accepts `Preferred-Value`. Faithful.
- Minimal input: `cases/iana_language_tag_extensions_registry.txt`, `scripts/fieldname_check.py`.
- Implementations: no independent record-jar parser applied (the Subtag Registry readers I know do not validate field names); my regular expression of the ABNF is the only check, so this is not an implementation test. Output line: `Contact_Email  x2   field-name production: DOES NOT MATCH` (`outputs/NRDX-14.abnf_regex.txt`).
- Field evidence: the IANA file itself (version File-Date 2014-04-02 as fetched); no tool reports found.
- Impact class NO-EFFECT (no system found that is affected); the registry and the RFC disagree.

### NRDX-15: RFC 6570 literals exclude the apostrophe

- Source observation: `web-rfcs`, Observation 1.
- Status of document: RFC 6570, Proposed Standard, normative grammar; not edited in place.
- Spec text (`rfc6570.txt`, 2.1): "%x21 / %x23-24 / %x26 / %x28-3B / %x3D / %x3F-5B" (literals; the comment excludes "'" explicitly).
- Review: a template such as `http://example.com/it's/{x}` is outside the printed grammar, although 3.1 says reserved characters in literals are copied. Erratum 6937 (verified 2022) changes `%x26 / %x28-3B` to `%x26-3B`. The RFC text is unchanged. KNOWN.
- Lean: `literal_erratum_ascii` (`WebRfcs/UriTemplate.lean`): the corrected predicate differs from the printed one only at 0x27. Faithful.
- Prior knowledge: https://www.rfc-editor.org/errata/eid6937 (listed on https://www.rfc-editor.org/errata/rfc6570, 12 Dec 2026).
- Minimal input: templates in `scripts/uritpl.py` and `scripts/uritpl.mjs` (`http://example.com/it's/{x}`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| uri-template (Python) | 1.3.0 | `http://example.com/it's/a%20b` |
| uritemplate (Python) | 4.2.0 | `http://example.com/it's/a%20b` |
| url-template (npm) | 3.1.1 | `http://example.com/it's/a%20b` |
| uri-templates (npm) | 0.2.0 | `http://example.com/it's/a%20b` |
| uri-template-lite (npm) | 26.11.0 | `http://example.com/it's/a%20b` |

- Field evidence: none beyond the verified erratum.
- Impact class UNIFORM-REPAIR: five libraries accept the apostrophe.

### NRDX-16: RFC 8288 appendix B never consumes the separating comma

- Source observation: `web-rfcs`, Observation 7.
- Status of document: RFC 8288 (Proposed Standard). Appendix B is stated to be non-normative: "This appendix outlines a set of non-normative algorithms".
- Spec text (`rfc8288.txt`, B.3 step 12 and B.2 step 2.2): "If the next character is "," or the end of input, stop" (B.3, with "processing input and return parameters.") and "If the first character is not "<", return links." (B.2).
- Review: confirmed by tracing: after the first link the field value starts with "," and B.2 step 2.2 returns. Section 3.5 says the combined field is equivalent to two fields. Erratum 9381 (reported 2026-11-28, held for document update 2026-12-02) adds step 18. Non-normative text, KNOWN.
- Lean: `appB_combined_field` (`WebRfcs/LinkingExamples.lean`): the algorithm returns 1 link for the combined field, 2 for separate fields, 2 with the erratum's step. Faithful.
- Prior knowledge: https://www.rfc-editor.org/errata/eid9381 (https://www.rfc-editor.org/errata/rfc8288).
- Minimal input: `scripts/links.py`, `scripts/links.mjs`, case "combined".
- Implementations:

| Tool | Version | Result |
|---|---|---|
| http-link-header (npm) | 2.0.0 | `[{"uri":"https://example.org/","rel":"start"},{"uri":"https://example.org/index","rel":"index"}]` |
| parse-link-header (npm) | 2.0.0 | both `start` and `index` returned |
| requests.utils.parse_header_links | 2.34.2 | `[{'url': 'https://example.org/', 'rel': 'start'}, {'url': 'https://example.org/index', 'rel': 'index'}]` |

- Field evidence: none beyond the erratum.
- Impact class UNIFORM-REPAIR: no tool implements the literal algorithm.

### NRDX-17: RFC 7240 imports a rule "word" that RFC 7230 does not define

- Source observation: `web-rfcs`, Observation 15.
- Status of document: RFC 7240, Proposed Standard, normative grammar.
- Spec text (`rfc7240.txt`, 1.1): 'includes, by reference, the "token",' followed by '"word", "OWS", and "BWS" rules'.
- Review: RFC 7230 has no rule `word` (grep of the RFC 7230 text shows no `word =` line, `outputs/NRDX-17.rfc7230_grep.txt`: `# lines defining a rule named word:` / `0`). Erratum 4439 (verified 2016) says the same and gives a grammar without `word`. KNOWN.
- Lean: `erratum_4439` is the alternative grammar (not a theorem); no faithfulness question.
- Prior knowledge: https://www.rfc-editor.org/errata/eid4439 (https://www.rfc-editor.org/errata/rfc7240).
- Minimal input: none.
- Implementations: NOT-TESTED (a missing grammar import affects only grammar tools; I did not find a Prefer-header library that depends on the definition).
- Field evidence: none.
- Impact class NOT-TESTED.

### NRDX-18: RFC 8288 asterisk parameters handled on the wrong list

- Source observation: `web-rfcs`, Observation 17.
- Status of document: as NRDX-16 (non-normative appendix).
- Spec text (`rfc8288.txt`, B.2 steps 15 and 16): "Let star_param_names be the set of param_names in the" and "For each star_param_name in star_param_names:".
- Review: step 14 builds `target_attributes`; steps 15 and 16 edit `link_parameters`, which is not used afterwards, so internationalised parameters never replace the plain ones in the result. Erratum 5878 (verified) moves the handling to `target_attributes`. KNOWN.
- Lean: not cited as a theorem; the Lean follows erratum 5878 (a choice).
- Prior knowledge: https://www.rfc-editor.org/errata/eid5878 (https://www.rfc-editor.org/errata/rfc8288).
- Minimal input: `title="plain"; title*=UTF-8''%e2%82%ac%20rates` in `scripts/links.py` and `scripts/links.mjs`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| http-link-header | 2.0.0 | keeps both: `"title":"plain","title*":{"language":"","encoding":null,"value":"€ rates"}` |
| parse-link-header | 2.0.0 | `"title":"plain","title*":"UTF-8''%e2%82%ac%20rates"` |
| requests.utils.parse_header_links | 2.34.2 | `'title': 'plain', 'title*': "UTF-8''%e2%82%ac%20rates"` |

  None of the three merges `title*` into `title` as the corrected steps would; their output equals what the printed steps (which change nothing) give, but they do not implement steps 15 and 16 under either reading, so this is not evidence that anyone follows the text.
- Field evidence: none.
- Impact class NO-EFFECT.

### NRDX-19: Algorithm 1 of the HDT submission is off by one or two

- Source observation: `hdt`, Observation 1.
- Status of document: "Binary RDF Representation for Publication and Exchange (HDT)", W3C Member Submission, 30 March 2011 (not a standard, no errata process, unchanged at https://www.w3.org/submissions/HDT/). The document uses MUST in places; section 6 is not marked informative.
- Spec text (`hdt.txt`, section 6): "begin ← select1(Bp, s-1) + 2;" and "end ← select1(Bp, s) - 1;" followed by "sizePs ← end - begin;".
- Review: with the bitmap of Example 6, Bp = 001000101, and rank and select counted from 1 as section 6 defines, the predicate list of subject 2 occupies positions 4 to 6 (three entries, "P2={1,2,4}" in 3.4.3). The printed lines give begin 5, end 6, size 1 and retrieve the single entry `[4]` (and subject 1 gives an empty list, subject 3 a negative size). Counting from 0 does not repair it either (begin would be 4 where the list starts at 3). The text of 3.4.3 and the prose below the algorithm describe the correct result; the pseudo-code does not. It is the document's own worked algorithm, wrong on its own example. I rate CONFIRMED-NORMATIVE because the algorithm is the specification's only operational definition of Check&Find and section 6 is not marked as informative; the submission has no conformance section, so a reader could take it as illustrative, which is the doubt. No earlier report found (the HDT GitHub repositories were not searched exhaustively).
- Lean: `algorithm1_literal_misses_all` (`Hdt/Examples.lean`): the literal transcription finds none of the seven triples; `algorithm1_fixed_example` checks the corrected arithmetic on triple (2,2,4). Faithful, given the decision to start `select1(Bp,0)` at 0.
- Prior knowledge: searched the saved document for errata (none); no public issue found for the member submission.
- Minimal input: `scripts/hdt_algorithm1.py` (Example 6 bitmaps), `cases/hdt_example1.nt` (the Example 1 graph).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| printed Algorithm 1 (my transcription) | python | `subject 2 printed (begin, end, size, Ps) = (5, 6, 1, [4]) \| prose-consistent = (4, 6, 3, [1, 2, 4])` |
| hdt-java (rdf2hdt, hdtSearch) | 3.0.10 | `http://dbpedia.org/resource/page2 http://www.w3.org/2000/01/rdf-schema#label "Label3"@en` and the `broader` triple: both triples of subject page2 found |

  hdt-java does not implement the printed pseudo-code (it is correct), so the difference is between the document and its reference implementation.
- Field evidence: none searched beyond the implementation.
- Impact class UNIFORM-REPAIR (n = 1): the reference implementation is correct; only a reader implementing from the pseudo-code is affected.

### NRDX-20: default codification "globalBitmap" has no definition

- Source observation: `hdt`, Observation 3.
- Status of document: as NRDX-19.
- Spec text (`hdt.txt`, 3.2.4, default codification table): "http://purl.org/HDT/hdt#globalBitmap".
- Review: the table row says "both Dictionary and Triples Component ... Section 3.4"; section 3.4 defines only the three Triples codifications and says a stream with both components carries another Control Information between them. The default has no definition. CONFIRMED-NARROW: a dangling reference, no behaviour depends on it. No earlier report found.
- Lean: `HdtStream.WF` decodes a combined stream through its two sections; no theorem on the missing default.
- Minimal input: `cases/hdt_example1.nt` converted with hdt-java.
- Implementations: hdt-java 3.0.10 writes a global control information with format `<http://purl.org/HDT/hdt#HDTv1>`, not `globalBitmap` (`outputs/NRDX-20.hdt_java_strings.txt`, line 2: `<http://purl.org/HDT/hdt#HDTv1>`). It reads and writes combined files fine, so the missing definition is not an obstacle in practice.
- Field evidence: none.
- Impact class NO-EFFECT.

### NRDX-21: property naming rule broken by the document's own properties

- Source observation: `hdt`, Observation 4.
- Status of document: as NRDX-19.
- Spec text (`hdt.txt`, 3.2.4 and 3.3.2): "Property names MUST start with one unique dollar sign('$') character followed by alphanumeric characters." and "$dictionaryPrefixLabel_1, $dictionaryPrefixLabel_2, etc."
- Review: the underscore is not alphanumeric, so two of the document's own dictionary properties fail its rule. A drafting slip with an obvious intended reading (names with underscores). CONFIRMED-NARROW.
- Lean: `dictionaryProperties_naming` (`Hdt/Dictionary.lean`): the two names fail `validUserName`. Faithful.
- Minimal input: none.
- Implementations: hdt-java 3.0.10 writes its own control properties without a dollar prefix (`elements=12;`, `order=1;`, `length=2200;` in `outputs/NRDX-20.hdt_java_strings.txt`), these are not user-defined properties, and I did not find a tool that reads prefix labels. NO-EFFECT observed, nothing to compare.
- Field evidence: none.
- Impact class NO-EFFECT.

### NRDX-22: default media types of the dictionary

- Source observation: `hdt`, Observation 7.
- Status of document: as NRDX-19.
- Spec text (`hdt.txt`, 5 and 3.2.4): "(utf8 and plain/text by default respectively)" and "application/octetstream".
- Review: section 5 gives `plain/text` for the dictionary, the table in 3.2.4 gives `text/plain`; `plain/text` and `application/octetstream` are not registered media types (`text/plain`, `application/octet-stream` are). Typo-level disagreement; no real consequence. CONFIRMED-NARROW.
- Lean: `section5_vs_3_2_4` (`Hdt/Control.lean`): the defaults differ. Faithful.
- Minimal input: none.
- Implementations: NOT-TESTED, no tool reads these defaults (hdt-java and the files it produced carry no media type).
- Field evidence: none.
- Impact class NOT-TESTED.

## Tools and versions

Jena riot 6.3.0; pyoxigraph 0.5.14; rdflib 7.2.1 (Turtle) and 7.6.0 (RDF/XML, N3); N3.js 2.13.12; rapper (Raptor) 2.0.16; EYE through eyereasoner 21.1.28 (swipl-wasm); Eyeling 2.35.31; Python language_tags 1.3.2; npm language-tags 2.1.0; OpenJDK 21.0.11; uri-template 1.3.0; uritemplate 4.2.0; url-template 3.1.1; uri-templates 0.2.0; uri-template-lite 26.11.0; http-link-header 2.0.0; parse-link-header 2.0.0; requests 2.34.2; hdt-java 3.0.10; node 20.19.2; Python 3.12.12. Exact commands in `semweb_ext/newdefects/new-rdf/COMMANDS.md`, inputs in `cases/`, raw outputs in `outputs/` (file name `<id>.<tool>.txt`).

## Not done

- Obs about the RDF 1.1 datasets Note (NRDX-5, NRDX-6), the N3 semantics (NRDX-9, NRDX-10), RFC 7240 (NRDX-17), HDT media types and property names (NRDX-21, NRDX-22): no implementation exists or none depends on the passage; reasoned only.
- NRDX-1: no run of the RDF 1.2 Turtle test suite as such; only five hand-made files. rdflib has no RDF 1.2 support.
- RDF/XML: only two RDF 1.2 parsers (Jena, pyoxigraph) could be run; Rio, N3.js and others do not parse RDF/XML 1.2. The part of NRDX-2 about the 4.1 vocabulary list (warnings for unknown rdf: names) was not tested.
- NRDX-11: only two N3 reasoners with regular-expression replacement; the regular-expression dialect differences were not tested; cwm was not installable here.
- NRDX-12: both libraries are of one lineage.
- NRDX-14: no real record-jar parser was found; the ABNF check is my own regular expression.
- NRDX-19 and NRDX-20: the hdt-cpp implementation and pyHDT were not installed (no wheel; no build attempted); only hdt-java.
- GitHub searches of the HDT repositories for earlier reports of the HDT observations were limited by the rate limit of the search API and not exhaustive.
- The hdt-java index file created by hdtSearch and package caches were deleted; the install sizes are under 1.5 GB in total.
